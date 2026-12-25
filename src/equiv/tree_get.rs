//! The template of a lookup in a tagged tree's keyed list. The C function
//! takes a tree and a key as a `struct bstr`, which it keeps in a stack
//! slot. It checks that the tree is the list constructor with keys, and
//! loops over the entries until a key equals the given one, by a callee
//! that has a theorem of its own. The port returns an `Option` of the
//! tree. The C result is NULL where the port's is `none`, and otherwise
//! points to a node related to the port's value (`Equiv.OrNull`). A
//! lookup by a C string first makes the `struct bstr` by a callee, and
//! then looks up by the lookup above.
//!
//! One lemma (`<theorem>.lookup`) proves the lookup at every fuel from
//! `2 ^ 32` on: the loop runs at most `2 ^ 31` times, as the count is an
//! `int`. It takes the theorem of the comparison of keys as a hypothesis,
//! so the scripts can give it the callee's theorem whatever the order of
//! that theorem's binders.

use super::tree::Tree;

/// The names a lookup's proof uses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the relations.
    pub(crate) ns: String,
    /// The C lookup by a `struct bstr`, and the port's lookup and its
    /// loop.
    pub(crate) c_get: String,
    pub(crate) r_get: String,
    pub(crate) r_loop: String,
    /// The comparison of keys: the C callee, the port's function, and the
    /// name of the callee's theorem.
    pub(crate) c_eq: String,
    pub(crate) r_eq: String,
    pub(crate) eq: String,
    /// The constructor the port looks in.
    pub(crate) ctor: String,
}

/// The lookup by a C string: the callee that makes the `struct bstr`,
/// the port's function for it, and the name of the callee's theorem; and
/// the C and port's functions of the lookup by a C string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Make {
    pub(crate) c_mk: String,
    pub(crate) r_mk: String,
    pub(crate) mk: String,
    pub(crate) c_wrap: String,
    pub(crate) r_wrap: String,
}

/// Fills the placeholders of `text`.
fn fill(text: &str, pairs: &[(&str, String)]) -> String {
    let mut s = text.to_owned();
    for (k, v) in pairs {
        s = s.replace(k, v);
    }
    s
}

/// The placeholders of the lemma and the scripts of the theorem `g`.
fn pairs(tree: &Tree, n: &Names, g: &str) -> Vec<(&'static str, String)> {
    let ns = &n.ns;
    let list = tree.list.as_ref();
    vec![
        ("@G@", g.to_owned()),
        ("@T@", tree.rust.clone()),
        ("@REL@", format!("{ns}.{}", tree.rel())),
        (
            "@RELL@",
            list.map_or_else(String::new, |l| format!("{ns}.Rel_{}", l.tag)),
        ),
        ("@TAG@", format!("{ns}.{}", tree.tag_fn())),
        ("@KAT@", tree.kind_at.to_string()),
        ("@KTY@", tree.kind_ty.clone()),
        ("@CTOR@", n.ctor.clone()),
        (
            "@VALS@",
            list.map_or_else(String::new, |l| l.values.0.clone()),
        ),
        (
            "@KEYS@",
            list.and_then(|l| l.keys.as_ref())
                .map_or_else(String::new, |k| k.0.clone()),
        ),
        ("@CGET@", n.c_get.clone()),
        ("@RGET@", n.r_get.clone()),
        ("@RLOOP@", n.r_loop.clone()),
        ("@CEQ@", n.c_eq.clone()),
        ("@REQ@", n.r_eq.clone()),
        ("@EQ@", n.eq.clone()),
    ]
}

/// The lemma: the lookup by a `struct bstr`, from the fuel `2 ^ 32` on.
const LOOKUP: &str = "\
open Achates Equiv Equiv.Loop Equiv.Tree in
/-- The lookup agrees from the fuel `2 ^ 32` on, given the theorem of the
comparison of keys. -/
theorem @G@.lookup [Achates.Adjacency]
    (h_eq : ∀ (m : Mem) (a : Agg) (sa : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m a sa →
      ∀ (b : Ptr) (sb : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m b sb →
      Equal (fun r m' y => Unchanged m m' ∧ y = r) (fun fuel => @CEQ@ fuel a b) m (@REQ@ sa sb))
    (P : @T@ → Prop) (m : Mem) (src : Ptr) (v_src : @T@)
    (h_src : Equiv.Tree.Holds (@REL@ P) m src v_src)
    (key : Agg) (s_key : Aeneas.Std.Slice Aeneas.Std.U8) (h_key : IsBstr m key s_key)
    (fuel : Nat) (hfuel : 2 ^ 32 ≤ fuel) :
    Agree (fun r m' y => Unchanged m m' ∧ OrNull IsNull (Equiv.Tree.Holds (@REL@ P) m') r y)
      ((@CGET@ fuel src key).run m) (@RGET@ v_src s_key) := by
  obtain ⟨d, hd⟩ := h_src
  have hks : key.bytes.size = 16 := h_key.1
  -- The stack slot of the key, as the C side leaves it.
  let m2 : Mem := { m with blocks := m.blocks.push { data := key.bytes, align := 8, kind := .stack } }
  have hstore : (Mem.storeAgg (.obj m.blocks.size 0) key 8).run
      { m with blocks := m.blocks.push { data := Array.replicate 16 .undef, align := 8, kind := .stack } } =
      .ok ((), m2) := by
    unfold Mem.storeAgg
    rw [s_storeBytes (by simp [AccessOk, hks])]
    simp only [m2, push_modify_size, Int.toNat_zero, write_fresh' _ _ _ hks]
  have hk2 : CStr.Kept m.blocks m2.blocks := CStr.kept_push (CStr.kept_refl _) _
  rw [@CGET@]
  simp only [StateT.run_bind, Equiv.s_alloca 16 8 m (by decide), except_bind_ok, hstore]
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
    cases d with
    | zero => simp [@REL@] at hd
    | succ d' => exact ⟨d', rfl⟩
  have htag : FieldIs m2 src @KAT@ @KTY@ (UInt.ofInt 32 (@TAG@ v_src)) :=
    kept_fieldIs hk2 (by simp only [@REL@] at hd; exact hd.2.1)
  obtain ⟨q8, hq8, hl8⟩ := htag
  simp only [hq8, hl8, except_bind_ok]
  cases v_src
  case @CTOR@ x =>
    have hm := hd
    simp only [@REL@, @RELL@] at hm
    obtain ⟨-, -, q, hq, hnum, hlen, ⟨qv, hqv, hvals⟩, ⟨qk, hqk, hkeys⟩⟩ := hm
    simp (config := {decide := true}) only [@TAG@, ↓reduceIte]
    rw [@RGET@]
    simp only [StateT.run_bind, bind_assoc]
    refine agree_bind_left (Q := fun (st : Option Ptr × I32) (M : Mem) (y : Option @T@) =>
        Unchanged m2 M ∧ OrNull (fun o => o = none) (fun o v => ∃ e, o = some e ∧
          Equiv.Tree.Holds (@REL@ P) m e v) st.1 y)
      (forIn_agree (rf := fun s => @RLOOP@ s_key x s)
        (Inv := fun (st : Option Ptr × I32) (M : Mem) (s : Aeneas.Std.Usize) =>
          Unchanged m2 M ∧ st.1 = none ∧ st.2 = SInt.ofInt 32 s.val ∧
            s.val ≤ x.@VALS@.val.length)
        (μ := fun s => x.@VALS@.val.length + 1 - s.val) _ ?step fuel _ m2 0#usize ?inv ?mu) ?k
    case inv => exact ⟨unchanged_refl _, rfl, rfl, Nat.zero_le _⟩
    case mu =>
      have h0 : (0#usize).val = 0 := rfl
      show x.@VALS@.val.length + 1 - (0#usize).val < fuel
      rw [h0]; omega
    case k =>
      rintro ⟨o, i⟩ M y ⟨hU, hy⟩
      cases y with
      | none =>
        simp only [orNull_none] at hy
        subst hy
        simp only [StateT.run_pure, except_bind_ok, s_popFrame, List.foldl_cons, List.foldl_nil,
          pure_bind]
        exact Or.inl ⟨_, _, rfl, _, rfl, unchanged_pop1 hU, rfl⟩
      | some v =>
        simp only [orNull_some] at hy
        obtain ⟨e, rfl, d', he⟩ := hy
        simp only [StateT.run_pure, except_bind_ok, s_popFrame, List.foldl_cons, List.foldl_nil,
          pure_bind]
        exact Or.inl ⟨_, _, rfl, _, rfl, unchanged_pop1 hU,
          ⟨d', @REL@.kept P (unchanged_frame (unchanged_pop1 hU)) _ _ _ he⟩⟩
    case step =>
      rintro ⟨o, i⟩ M s ⟨hU, ho, hi, hs⟩
      simp only at ho hi
      subst ho hi
      have hkM : CStr.Kept m.blocks M.blocks := fun j hj => by
        rw [unchanged_frame hU j (by simp only [m2, Array.size_push]; omega), hk2 j hj]
      have hqM := (fieldIs_zero.mp (kept_fieldIs hkM hq)).2
      have hnumM := (fieldIs_zero.mp (kept_fieldIs hkM hnum)).2
      simp only [StateT.run_bind, hqM, hnumM, except_bind_ok]
      rw [@RLOOP@]
      have hs32 : (s.val : Int) < 2 ^ 31 := by omega
      by_cases hlt : s.val < x.@VALS@.val.length
      · rw [if_pos (show s < Aeneas.Std.alloc.vec.Vec.len x.@VALS@ by scalar_tac)]
        have hcl : (BitVec.ofInt 32 (s.val : Int)).slt
            (BitVec.ofInt 32 (x.@VALS@.val.length : Int)) = true := by
          rw [Equiv.Tree.bv_slt_small _ _ (by omega) hs32 (by omega) (by omega)]; simp [hlt]
        simp only [SInt.ofInt, Equiv.c_slt, hcl, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Equiv.once_forIn]
        have hkeyM : (Mem.loadAgg (.obj m.blocks.size 0) 16 8).run M = .ok (key, M) := by
          rw [u_loadAgg hU (by simp [AccessOk, m2, hks])]
          simp [blockOf, m2, extract_all _ _ hks]
        obtain ⟨q16, hq16a, hq16l⟩ := kept_fieldIs hkM hqk
        have hs_int : (BitVec.ofInt 32 (s.val : Int)).toInt = (s.val : Int) :=
          Equiv.Tree.bv_toInt_small _ (by omega) hs32
        simp only [StateT.run_bind, hkeyM, hqM, hq16a, hq16l, except_bind_ok, SInt.toInt, hs_int]
        rcases hkeys with ⟨rfl, -⟩ | ⟨hklen, hkel⟩
        · obtain ⟨e, he, hu⟩ := Equiv.Tree.run_add_null (m := M) (es := 8) (i := (s.val : Int))
          simp only [he, except_bind_error]
          exact pass_undef hu
        obtain ⟨ek, hek, kp, hkp, hrk⟩ := hkel s.val (by omega)
        have hekM := kept_add hkM hek
        have hkpM := (fieldIs_zero.mp (kept_fieldIs hkM hkp)).2
        rw [vec_index_ok x.@KEYS@ s (by omega)]
        simp only [hekM, hkpM, except_bind_ok, Aeneas.Std.bind_ok, bind_assoc]
        have hkeyB : IsBstr M key s_key := by
          obtain ⟨h1, p, h2, h3, h4⟩ := h_key
          exact ⟨h1, p, h2, h3, region_frame h4 hkM⟩
        have hkpC : IsCStr M kp (Aeneas.Std.alloc.vec.Vec.deref x.@KEYS@.val[s.val]) := by
          unfold IsCStr; rw [Equiv.Tree.deref_val]; exact region_frame hrk hkM
        refine pass_bind (Equiv.equal_any_fuel (by intros; rfl)
          (h_eq M key s_key hkeyB kp _ hkpC) fuel) ?_
        rintro b M' yb ⟨hU', rfl⟩
        have hMs : m.blocks.size < M.blocks.size := by
          have := hU.1; simp only [m2, Array.size_push] at this; omega
        have hkM' : CStr.Kept m.blocks M'.blocks := fun j hj => by
          rw [unchanged_frame hU' j (by omega), hkM j hj]
        cases yb with
        | true =>
          rcases hvals with ⟨rfl, hvnil⟩ | ⟨hvlen, hvel⟩
          · exfalso; have := congrArg List.length hvnil; simp only [List.length_nil] at this; omega
          obtain ⟨ev, hev, hRe⟩ := hvel s.val hlt
          have hqM' := (fieldIs_zero.mp (kept_fieldIs hkM' hq)).2
          obtain ⟨q8', hq8a, hq8l⟩ := kept_fieldIs hkM' hqv
          have hevM' := kept_add hkM' hev
          rw [vec_index_ok x.@VALS@ s hlt]
          simp only [↓reduceIte, StateT.run_bind, hqM', hq8a, hq8l, hevM', except_bind_ok,
            StateT.run_pure, Aeneas.Std.bind_ok]
          exact pass_done ⟨unchanged_trans hU hU', ev, rfl, d, hRe⟩
        | false =>
          have hsucc := Equiv.Tree.bv_succ_small (s.val : Int) (by omega) (by omega)
          have hone : (1 : SInt 32).bv = 1#32 := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, except_bind_ok, pure_bind,
            StateT.run_bind, Equiv.s_lift, Equiv.c_sadd, hone, hsucc.1, hsucc.2]
          have h1v : (1#usize).val = 1 := rfl
          have hxm : x.@VALS@.val.length ≤ Aeneas.Std.Usize.max := x.@VALS@.property
          obtain ⟨j, hj, hjv⟩ := spec_exists (Aeneas.Std.Usize.add_spec (x := s) (y := 1#usize) (by
            rw [h1v]; omega))
          rw [hj, Aeneas.Std.bind_ok]
          refine pass_yield (rf := fun s => @RLOOP@ s_key x s) j
            ⟨unchanged_trans hU hU', rfl, ?_, ?_⟩ ?_
          · rw [hjv, h1v]; rfl
          · rw [hjv, h1v]; omega
          · show x.@VALS@.val.length + 1 - j.val < x.@VALS@.val.length + 1 - s.val
            rw [hjv, h1v]; omega
      · rw [if_neg (show ¬ s < Aeneas.Std.alloc.vec.Vec.len x.@VALS@ by scalar_tac)]
        have hcl : (BitVec.ofInt 32 (s.val : Int)).slt
            (BitVec.ofInt 32 (x.@VALS@.val.length : Int)) = false := by
          rw [Equiv.Tree.bv_slt_small _ _ (by omega) hs32 (by omega) (by omega)]; simp; omega
        simp only [SInt.ofInt, Equiv.c_slt, hcl, decide_false, Bool.not_false, ↓reduceIte,
          StateT.run_pure]
        exact pass_done ⟨hU, rfl⟩
  all_goals
    simp (config := {decide := true}) only [@TAG@, ↓reduceIte, StateT.run_pure, except_bind_ok,
      s_popFrame, List.foldl_cons, List.foldl_nil, pure_bind]
    rw [@RGET@]
    exact Or.inl ⟨_, _, rfl, _, rfl, unchanged_pop1 (unchanged_refl _), rfl⟩
";

/// The theorem of the comparison of keys, as the lemma takes it.
const EQ_ARG: &str = "(fun m a sa ha b sb hb => by apply h_@EQ@; all_goals assumption)";

/// The proof of the lookup by a `struct bstr`, after the callee's `have`.
const BSTR_SCRIPT: &str = "\
exact ⟨2 ^ 32, fun fuel hf => @G@.lookup @EQARG@
  P m @S@ v_@S@ h_@S@ @K@ s_@K@ h_@K@ fuel hf⟩";

/// The proof of the lookup by a C string, after the callees' `have`s: the
/// `struct bstr` the first callee makes, and then the lookup in the
/// memory it leaves.
const CSTR_SCRIPT: &str = "\
refine ⟨2 ^ 32, fun fuel hf => ?_⟩
beta_reduce
rw [@CWRAP@, @RWRAP@]
simp only [StateT.run_bind, bind_pure]
have h_mk : Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
    (fun fuel => @CMK@ fuel @K@) m (@RMK@ s_@K@) := by
  apply h_@MK@; all_goals assumption
refine Equiv.agree_bind (Equiv.equal_any_fuel (by intros; rfl) h_mk fuel) ?_
rintro kb m1 skb ⟨hU, hkb⟩
refine Equiv.agree_mono (@G@.lookup @EQARG@
  P m1 @S@ v_@S@ ?_ kb skb hkb fuel hf) ?_
· obtain ⟨d, hd⟩ := h_@S@
  exact ⟨d, @REL@.kept P (Equiv.unchanged_frame hU) d @S@ v_@S@ hd⟩
· rintro r m' y ⟨hU', hy⟩
  exact ⟨Equiv.unchanged_trans hU hU', hy⟩";

/// The declarations the theorem `g` of a lookup states and proves before
/// it, under the tier's budget.
pub(crate) fn aux(tree: &Tree, n: &Names, g: &str) -> String {
    format!(
        "{}{}",
        super::prove::STEP_BUDGET,
        fill(LOOKUP, &pairs(tree, n, g))
    )
}

/// The proof of the theorem `g` of a lookup by a `struct bstr` (`make` is
/// `None`) or by a C string, whose C parameters are `src` and `key`;
/// `haves` are the callees' theorems, stated and proved where they are
/// used.
pub(crate) fn script(
    tree: &Tree,
    n: &Names,
    g: &str,
    (src, key): (&str, &str),
    make: Option<&Make>,
    haves: &str,
) -> String {
    let mut p = pairs(tree, n, g);
    p.insert(0, ("@EQARG@", EQ_ARG.to_owned()));
    p.extend([("@S@", src.to_owned()), ("@K@", key.to_owned())]);
    let body = match make {
        None => fill(BSTR_SCRIPT, &p),
        Some(mk) => {
            p.extend([
                ("@CMK@", mk.c_mk.clone()),
                ("@RMK@", mk.r_mk.clone()),
                ("@MK@", mk.mk.clone()),
                ("@CWRAP@", mk.c_wrap.clone()),
                ("@RWRAP@", mk.r_wrap.clone()),
            ]);
            fill(CSTR_SCRIPT, &p)
        }
    };
    format!("{haves}{body}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::tree::{List, Payload, Variant};

    fn tree() -> Tree {
        Tree {
            tag: "n".to_owned(),
            rust: "R.T".to_owned(),
            size: 16,
            align: 8,
            kind_at: 8,
            kind_ty: "U32".to_owned(),
            variants: vec![Variant {
                name: "Map".to_owned(),
                constant: "K_MAP".to_owned(),
                tag: 8,
                payload: Payload::List,
            }],
            list: Some(List {
                tag: "n_list".to_owned(),
                rust: "R.L".to_owned(),
                count_at: 0,
                values: ("values".to_owned(), 8),
                keys: Some(("keys".to_owned(), 16)),
            }),
            whole: None,
            consts: vec![],
        }
    }

    fn names() -> Names {
        Names {
            ns: "NS".to_owned(),
            c_get: "C.get".to_owned(),
            r_get: "R.get".to_owned(),
            r_loop: "R.get_loop".to_owned(),
            c_eq: "C.eq".to_owned(),
            r_eq: "R.eq".to_owned(),
            eq: "eq".to_owned(),
            ctor: "Map".to_owned(),
        }
    }

    /// The placeholders `text` still has.
    fn unfilled(text: &str) -> Vec<&str> {
        text.split('@')
            .skip(1)
            .step_by(2)
            .filter(|w| w.chars().all(|c| c.is_ascii_uppercase()))
            .collect()
    }

    #[test]
    fn the_lemma_takes_the_comparison_of_keys_and_loops_over_the_constructor() {
        let text = aux(&tree(), &names(), "get");
        assert!(text.starts_with(crate::equiv::prove::STEP_BUDGET), "{text}");
        assert!(unfilled(&text).is_empty(), "{:?}", unfilled(&text));
        for part in [
            "theorem get.lookup [Achates.Adjacency]",
            "Equal (fun r m' y => Unchanged m m' ∧ y = r) (fun fuel => C.eq fuel a b) m (R.eq sa sb))",
            "(h_src : Equiv.Tree.Holds (NS.Rel_n P) m src v_src)",
            "((C.get fuel src key).run m) (R.get v_src s_key)",
            "case Map x =>",
            "simp only [NS.Rel_n, NS.Rel_n_list] at hm",
            "(rf := fun s => R.get_loop s_key x s)",
            "rw [vec_index_ok x.keys s (by omega)]",
            "NS.Rel_n.kept P",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }

    #[test]
    fn the_scripts_give_the_lemma_the_callees_theorems() {
        let haves = "have h_eq (m : Achates.Mem) : True := by\n  trivial\n";
        let text = script(&tree(), &names(), "get", ("t", "k"), None, haves);
        assert!(unfilled(&text).is_empty(), "{:?}", unfilled(&text));
        assert!(text.starts_with(haves), "{text}");
        assert!(
            text.contains(
                "get.lookup (fun m a sa ha b sb hb => by apply h_eq; all_goals assumption)\n  \
                 P m t v_t h_t k s_k h_k fuel hf⟩"
            ),
            "{text}"
        );
        let mk = Make {
            c_mk: "C.mk".to_owned(),
            r_mk: "R.mk".to_owned(),
            mk: "mk".to_owned(),
            c_wrap: "C.wrap".to_owned(),
            r_wrap: "R.wrap".to_owned(),
        };
        let text = script(&tree(), &names(), "wrap", ("t", "k"), Some(&mk), haves);
        assert!(unfilled(&text).is_empty(), "{:?}", unfilled(&text));
        for part in [
            "rw [C.wrap, R.wrap]",
            "(fun fuel => C.mk fuel k) m (R.mk s_k) := by\n  apply h_mk; all_goals assumption",
            "wrap.lookup (fun m a sa ha b sb hb => by apply h_eq; all_goals assumption)\n  \
             P m1 t v_t ?_ kb skb hkb fuel hf) ?_",
            "exact ⟨d, NS.Rel_n.kept P (Equiv.unchanged_frame hU) d t v_t hd⟩",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }
}
