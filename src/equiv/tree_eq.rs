//! The template of a tagged tree's comparison: two C functions that call
//! each other (`equal_mpv_node`, which compares the tags, and
//! `equal_mpv_value`, which compares the values of one tag and loops over
//! lists), against the port's two. One induction over the relation's
//! depth proves both: a value of depth `d + 1` holds nodes of depth `d`,
//! and a node of depth `d + 1` a value of the same depth. The steps for
//! each constructor follow its payload: nothing, a C string (`strcmp`),
//! an integer, or a list, whose loop compares the keys (when the list has
//! them) and then the elements, by the node comparison of the depth
//! below.
//!
//! The statements take both trees as `Equiv.Tree.Holds`: the relation, to
//! some depth, with the constructors the template follows (`Cmp_<tag>`).

use std::fmt::Write as _;

use super::prove::STEP_BUDGET;
use super::tree::{Payload, Tree};

/// The names a comparison's proof uses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the relations.
    pub(crate) ns: String,
    /// The C node comparison and the C value comparison, by their Lean
    /// names.
    pub(crate) c_node: String,
    pub(crate) c_value: String,
    /// The port's node and value comparisons, list comparison and its
    /// loop, and the function that gives a node's tag.
    pub(crate) r_node: String,
    pub(crate) r_value: String,
    pub(crate) r_lists: String,
    pub(crate) r_loop: String,
    pub(crate) r_format: String,
    /// For each list constructor, whether the port compares its keys.
    pub(crate) keyed: Vec<(String, bool)>,
}

/// Which of the two functions a theorem is of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Side {
    Node,
    Value,
}

/// Fills the placeholders of `text`.
fn fill(text: &str, pairs: &[(&str, String)]) -> String {
    let mut s = text.to_owned();
    for (k, v) in pairs {
        s = s.replace(k, v);
    }
    s
}

/// The placeholders every part of the template has.
fn pairs(tree: &Tree, n: &Names, g: &str) -> Vec<(&'static str, String)> {
    let ns = &n.ns;
    let list = tree.list.as_ref();
    vec![
        ("@G@", g.to_owned()),
        ("@T@", tree.rust.clone()),
        ("@L@", list.map_or_else(String::new, |l| l.rust.clone())),
        (
            "@RELL@",
            list.map_or_else(String::new, |l| format!("{ns}.Rel_{}", l.tag)),
        ),
        ("@REL@", format!("{ns}.{}", tree.rel())),
        ("@TAG@", format!("{ns}.{}", tree.tag_fn())),
        ("@CMP@", format!("{ns}.{}", tree.cmp())),
        ("@CN@", n.c_node.clone()),
        ("@CV@", n.c_value.clone()),
        ("@RN@", n.r_node.clone()),
        ("@RV@", n.r_value.clone()),
        ("@RLISTS@", n.r_lists.clone()),
        ("@RLOOP@", n.r_loop.clone()),
        ("@RFMT@", n.r_format.clone()),
        ("@CONSTS@", tree.consts.join(", ")),
        ("@KAT@", tree.kind_at.to_string()),
        (
            "@VALS@",
            list.map_or_else(String::new, |l| l.values.0.clone()),
        ),
        (
            "@KEYS@",
            list.and_then(|l| l.keys.as_ref())
                .map_or_else(String::new, |k| k.0.clone()),
        ),
    ]
}

/// The definitions both inductions share: what the node and value steps
/// prove at a depth.
const DEFS: &str = "\
/-- The node comparisons agree on trees of depth `d`. -/
def @G@.NodeOK (d : Nat) : Prop :=
  ∀ m a b va vb, @REL@ @CMP@ d m a va → @REL@ @CMP@ d m b vb →
    ∀ fuel, 2 ^ 32 + 2 * d + 1 ≤ fuel →
    Equiv.Agree (fun r m' y => m' = m ∧ y = r) ((@CN@ fuel a b).run m) (@RN@ va vb)

/-- The value comparisons agree on trees of depth `d` and their tag. -/
def @G@.ValueOK (d : Nat) : Prop :=
  ∀ m a b va vb (fmt : Achates.I32), @REL@ @CMP@ d m a va → @REL@ @CMP@ d m b vb →
    fmt.toInt = @TAG@ va → fmt.toInt = @TAG@ vb → ∀ fuel, 2 ^ 32 + 2 * d ≤ fuel →
    Equiv.Agree (fun r m' y => m' = m ∧ y = r) ((@CV@ fuel a b fmt).run m)
      (@RV@ va vb (Equiv.i32 fmt))
";

/// The comparison of two lists of one constructor (`@CTOR@`, tag `@K@`):
/// the counts, then a loop over the keys (`@KEYBLOCK@`) and elements.
const LIST: &str = "\
open Achates Equiv.Loop Equiv.Tree in
/-- The value comparisons agree on two `@CTOR@` of depth `d + 1`. -/
theorem @G@.list_@CTOR@ (d f : Nat) (m : Mem) (a b : Ptr) (x y : @L@)
    (ih : @G@.NodeOK d) (hf : 2 ^ 32 + 2 * d + 1 ≤ f)
    (ha : @REL@ @CMP@ (d + 1) m a (.@CTOR@ x)) (hb : @REL@ @CMP@ (d + 1) m b (.@CTOR@ y)) :
    Agree (fun r m' y => m' = m ∧ y = r) ((@CV@ (f + 1) a b @K@).run m)
      (@RV@ (.@CTOR@ x) (.@CTOR@ y) (Equiv.i32 @K@)) := by
  simp only [@REL@, @RELL@] at ha hb
  obtain ⟨-, -, qa, ha, hna, hlena, ⟨va, hva, hvsa⟩@KEYPAT_A@⟩ := ha
  obtain ⟨-, -, qb, hb, hnb, hlenb, ⟨vb, hvb, hvsb⟩@KEYPAT_B@⟩ := hb
  rw [fieldIs_zero] at ha hb hna hnb
  rw [@CV@.eq_2]
  simp (config := {decide := true}) only [equiv_unfold, StateT.run_bind, ha.1, ha.2, hb.2,
    hna.1, hna.2, hnb.2,
    except_bind_ok, ↓reduceIte, Nat.reduceLeDiff, Bool.or_false, Bool.false_or, Bool.or_true,
    Nat.le_eq, Nat.not_succ_le_zero]
  rw [@RV@]
  simp only [@CONSTS@, Aeneas.Std.massert, equiv_unfold, Aeneas.Std.lift]
  simp (config := {decide := true}) only [↓reduceIte, Aeneas.Std.alloc.vec.Vec.len,
    Aeneas.Std.bind_ok]
  have hinj := Equiv.Tree.bv_ofInt_inj x.@VALS@.val.length y.@VALS@.val.length
    (by omega) (by omega) (by omega) (by omega)
  have hinjr : ((Aeneas.Std.Usize.ofNatCore x.@VALS@.val.length (by scalar_tac)).bv =
      (Aeneas.Std.Usize.ofNatCore y.@VALS@.val.length (by scalar_tac)).bv) ↔
      x.@VALS@.val.length = y.@VALS@.val.length := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [Aeneas.Std.UScalar.bv_toNat, Aeneas.Std.UScalar.ofNatCore_val_eq] at this
      exact this
    · intro h; simp only [h]
  simp only [hinj, hinjr, Nat.cast_inj]
  by_cases hlen : x.@VALS@.val.length = y.@VALS@.val.length
  · simp only [hlen, decide_true, Bool.true_eq_false, ↓reduceIte]
    rw [@RLISTS@]
    simp only [bind_assoc]
    refine agree_bind_left (Q := fun (st : Option Bool × I32) (m' : Mem) (yv : Bool) =>
        m' = m ∧ st.1 = (if yv then none else some false))
      (forIn_agree (rf := fun s => @RLOOP@ x y @ISMAP@ s)
        (Inv := fun (st : Option Bool × I32) (m' : Mem) (s : Aeneas.Std.Usize) =>
          m' = m ∧ st.1 = none ∧ st.2 = SInt.ofInt 32 s.val ∧ s.val ≤ x.@VALS@.val.length)
        (μ := fun s => x.@VALS@.val.length + 1 - s.val) _ ?step f _ m 0#usize ?inv ?mu) ?k
    case inv => exact ⟨rfl, rfl, rfl, Nat.zero_le _⟩
    case mu =>
      have h0 : (0#usize).val = 0 := rfl
      show x.@VALS@.val.length + 1 - (0#usize).val < f
      rw [h0]; omega
    case k =>
      rintro ⟨o, n⟩ m' yv ⟨rfl, ho⟩
      simp only at ho
      subst ho
      cases yv <;> exact Or.inl ⟨_, _, rfl, _, rfl, rfl, rfl⟩
    case step =>
      rintro ⟨o, n⟩ m' s ⟨rfl, ho, hn, hs⟩
      simp only at ho hn
      subst ho hn
      rw [@RLOOP@]
      have hlenx : x.@VALS@.val.length < 2 ^ 31 := hlena
      have hs32 : (s.val : Int) < 2 ^ 31 := by omega
      by_cases hlt : s.val < x.@VALS@.val.length
      · rw [if_pos (show s < Aeneas.Std.alloc.vec.Vec.len x.@VALS@ by scalar_tac)]
        have hcl : (BitVec.ofInt 32 (s.val : Int)).slt
            (BitVec.ofInt 32 (x.@VALS@.val.length : Int)) = true := by
          rw [Equiv.Tree.bv_slt_small _ _ (by omega) hs32 (by omega) (by omega)]; simp [hlt]
        simp only [StateT.run_bind, hna.2, except_bind_ok, SInt.ofInt, hcl, decide_true,
          Bool.true_eq_false, ↓reduceIte]
        have hs_int : (BitVec.ofInt 32 (s.val : Int)).toInt = (s.val : Int) :=
          Equiv.Tree.bv_toInt_small _ (by omega) hs32
        rw [hs_int]
@KEYBLOCK@        obtain ⟨qva, hqva1, hqva2⟩ := hva
        obtain ⟨qvb, hqvb1, hqvb2⟩ := hvb
        rcases hvsa with ⟨-, hnil⟩ | ⟨-, hvela⟩
        · exfalso; have := congrArg List.length hnil; simp only [List.length_nil] at this; omega
        rcases hvsb with ⟨-, hnil⟩ | ⟨-, hvelb⟩
        · exfalso; have := congrArg List.length hnil; simp only [List.length_nil] at this; omega
        obtain ⟨ea, hea, hRa⟩ := hvela s.val hlt
        obtain ⟨eb, heb, hRb⟩ := hvelb s.val (by omega)
        rw [vec_index_ok x.@VALS@ s hlt, vec_index_ok y.@VALS@ s (by omega)]
        simp only [StateT.run_bind, hqva1, hqva2, hea, except_bind_ok, Aeneas.Std.bind_ok]
        simp only [hqvb1, hqvb2, heb, except_bind_ok]
        try simp only [bind_assoc]
        refine pass_bind (ih m' ea eb _ _ hRa hRb f (by omega)) ?_
        rintro r m'' yb ⟨rfl, hyr⟩
        subst hyr
        cases yb
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, except_bind_ok]
          exact pass_done ⟨rfl, rfl⟩
        · have hsucc := Equiv.Tree.bv_succ_small (s.val : Int) (by omega) (by omega)
          simp only [Bool.true_eq_false, ↓reduceIte, StateT.run_pure, except_bind_ok, hsucc.1,
            hsucc.2]
          have h1v : (1#usize).val = 1 := rfl
          have hxm : x.@VALS@.val.length ≤ Aeneas.Std.Usize.max := x.@VALS@.property
          obtain ⟨j, hj, hjv⟩ := spec_exists (Aeneas.Std.Usize.add_spec (x := s) (y := 1#usize) (by
            rw [h1v]; omega))
          rw [hj, Aeneas.Std.bind_ok]
          refine pass_yield (rf := fun s => @RLOOP@ x y @ISMAP@ s) j ⟨rfl, rfl, ?_, ?_⟩ ?_
          · rw [hjv, h1v]; rfl
          · rw [hjv, h1v]; omega
          · show x.@VALS@.val.length + 1 - j.val < x.@VALS@.val.length + 1 - s.val
            rw [hjv, h1v]; omega
      · rw [if_neg (show ¬ s < Aeneas.Std.alloc.vec.Vec.len x.@VALS@ by scalar_tac)]
        have hcl : (BitVec.ofInt 32 (s.val : Int)).slt
            (BitVec.ofInt 32 (x.@VALS@.val.length : Int)) = false := by
          rw [Equiv.Tree.bv_slt_small _ _ (by omega) hs32 (by omega) (by omega)]; simp; omega
        simp only [StateT.run_bind, hna.2, except_bind_ok, SInt.ofInt, hcl, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact pass_done ⟨rfl, rfl⟩
  · simp only [hlen, decide_false, ↓reduceIte]
    exact Or.inl ⟨_, _, rfl, _, rfl, rfl, rfl⟩
";

/// The keys of a keyed list, compared by `strcmp`; a null array of keys
/// of a list with elements is undefined in C.
const KEYS: &str = "        obtain ⟨qka, hqka1, hqka2⟩ := hka
        obtain ⟨qkb, hqkb1, hqkb2⟩ := hkb
        simp only [hqka1, hqka2, hqkb1, hqkb2, except_bind_ok]
        rcases hksa with ⟨rfl, -⟩ | ⟨hklena, hkela⟩
        · obtain ⟨e, he, hu⟩ := Equiv.Tree.run_add_null (m := m') (es := 8) (i := (s.val : Int))
          simp only [he, except_bind_error]
          exact pass_undef hu
        obtain ⟨eka, heka, kpa, hkpa, hrka⟩ := hkela s.val (by omega)
        rw [fieldIs_zero] at hkpa
        rw [vec_index_ok x.@KEYS@ s (by omega)]
        simp only [heka, hkpa.2, except_bind_ok, Aeneas.Std.bind_ok]
        simp only [hqkb1, hqkb2, except_bind_ok]
        rcases hksb with ⟨rfl, -⟩ | ⟨hklenb, hkelb⟩
        · obtain ⟨e, he, hu⟩ := Equiv.Tree.run_add_null (m := m') (es := 8) (i := (s.val : Int))
          simp only [he, except_bind_error]
          exact pass_undef hu
        obtain ⟨ekb, hekb, kpb, hkpb, hrkb⟩ := hkelb s.val (by omega)
        rw [fieldIs_zero] at hkpb
        rw [vec_index_ok y.@KEYS@ s (by omega)]
        simp only [hekb, hkpb.2, except_bind_ok, Aeneas.Std.bind_ok]
        obtain ⟨ys, hrs, hcs⟩ := Equiv.Tree.strcmp_eq
          (s := Aeneas.Std.alloc.vec.Vec.deref x.@KEYS@.val[s.val])
          (t := Aeneas.Std.alloc.vec.Vec.deref y.@KEYS@.val[s.val])
          (by rw [Equiv.Tree.deref_val]; exact hrka) (by rw [Equiv.Tree.deref_val]; exact hrkb)
        simp only [hrs, hcs, except_bind_ok, Aeneas.Std.bind_ok]
        by_cases hy : ys = 0#i32
        swap
        · have hyb : (Equiv.Tree.cI32 ys).bv = 0#32 ↔ False := by
            rw [iff_false]; intro h; apply hy
            exact (Equiv.Tree.cI32_eq_zero ys).mp (by cases h' : Equiv.Tree.cI32 ys; simp_all; rfl)
          have hyr : (ys != 0#i32) = true := by simp [hy]
          simp only [hyb, decide_false, ↓reduceIte, hyr, StateT.run_pure, except_bind_ok,
            Except.ok.injEq]
          exact pass_done ⟨rfl, rfl⟩
        subst hy
        have hyr : ((0#i32 : Aeneas.Std.I32) != 0#i32) = false := by simp
        have hyb : (Equiv.Tree.cI32 0#i32).bv = 0#32 := rfl
        simp only [hyb, decide_true, Bool.true_eq_false, ↓reduceIte, hyr]
";

/// The head of the value step: one goal for each constructor, in order.
const VALUE_HEAD: &str = "\
open Achates Equiv.Loop Equiv.Tree in
/-- A value step: node comparisons at depth `d` give value comparisons at
`d + 1`. -/
theorem @G@.value_step (d : Nat) (ih : @G@.NodeOK d) : @G@.ValueOK (d + 1) := by
  intro m a b va vb fmt ha hb hfa hfb fuel hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  cases va <;> cases vb <;> simp only [@TAG@] at hfa hfb <;> (try omega)
";

/// A constructor without a payload, or with an integer.
const CASE_PLAIN: &str = "  · obtain rfl := Equiv.Tree.fmt_lit (k := @K@) hfa (by norm_num)
    simp only [@REL@] at ha hb
    obtain ⟨-, -, ha⟩ := ha
    obtain ⟨-, -, hb⟩ := hb
    try rw [fieldIs_zero] at ha hb
    rw [@CV@.eq_2]
    tree_eval [@FACTS@]
    rw [@RV@]
    tree_rust [@CONSTS@]
    tree_close
";

/// A C string, compared by `strcmp`.
const CASE_CSTR: &str = "  · obtain rfl := Equiv.Tree.fmt_lit (k := @K@) hfa (by norm_num)
    simp only [@REL@, CStrField] at ha hb
    obtain ⟨-, -, qa, hqa, hra⟩ := ha
    obtain ⟨-, -, qb, hqb, hrb⟩ := hb
    rw [fieldIs_zero] at hqa hqb
    rename_i x y
    obtain ⟨ys, hrs, hcs⟩ := Equiv.Tree.strcmp_eq
      (s := Aeneas.Std.alloc.vec.Vec.deref x) (t := Aeneas.Std.alloc.vec.Vec.deref y)
      (by rw [Equiv.Tree.deref_val]; exact hra) (by rw [Equiv.Tree.deref_val]; exact hrb)
    rw [@CV@.eq_2]
    tree_eval [hqa.2, hqb.2, hcs]
    rw [@RV@]
    tree_rust [@CONSTS@]
    simp only [hrs, Aeneas.Std.bind_ok]
    apply Equiv.Tree.agree_ok_eq
    by_cases hy : ys = 0#i32
    · subst hy; rfl
    · simp
      exact Iff.rfl
";

/// A constructor the template does not follow: the relation excludes it.
const CASE_OUT: &str = "  · simp only [@REL@, @CMP@] at ha
    exact ha.1.elim
";

/// A list.
const CASE_LIST: &str = "  · obtain rfl := Equiv.Tree.fmt_lit (k := @K@) hfa (by norm_num)
    exact @G@.list_@CTOR@ d f m a b _ _ ih (by omega) ha hb
";

/// The node step, the induction, and the facts of the tag they use.
const NODE: &str = "\
open Achates in
/-- The port's tag of a node is the C tag. -/
theorem @G@.format_tag (v : @T@) :
    @RFMT@ v = .ok ⟨BitVec.ofInt 32 (@TAG@ v)⟩ := by
  cases v <;> simp only [@RFMT@, @CONSTS@, @TAG@] <;> rfl

open Achates in
/-- The C tag, as the `int` the value comparison takes. -/
theorem @G@.tag_toS (v : @T@) :
    (UInt.toS 32 (UInt.ofInt 32 (@TAG@ v))).toInt = @TAG@ v ∧
      Equiv.i32 (UInt.toS 32 (UInt.ofInt 32 (@TAG@ v))) = ⟨BitVec.ofInt 32 (@TAG@ v)⟩ := by
  cases v <;> exact ⟨rfl, rfl⟩

EQUIV_STEP_BUDGET
open Achates Equiv.Loop Equiv.Tree in
/-- A node step: value comparisons at depth `d + 1` give node comparisons
there. -/
theorem @G@.node_step (d : Nat) (hv : @G@.ValueOK (d + 1)) : @G@.NodeOK (d + 1) := by
  intro m a b va vb ha hb fuel hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hta : FieldIs m a @KAT@ U32 (UInt.ofInt 32 (@TAG@ va)) := by
    simp only [@REL@] at ha; exact ha.2.1
  have htb : FieldIs m b @KAT@ U32 (UInt.ofInt 32 (@TAG@ vb)) := by
    simp only [@REL@] at hb; exact hb.2.1
  obtain ⟨qa, hqa1, hqa2⟩ := hta
  obtain ⟨qb, hqb1, hqb2⟩ := htb
  rw [@CN@.eq_2]
  simp only [StateT.run_bind, hqa1, hqa2, hqb1, hqb2, except_bind_ok]
  rw [@RN@]
  simp only [@G@.format_tag, Aeneas.Std.bind_ok]
  have tag_a := @TAG@.bound va
  have tag_b := @TAG@.bound vb
  by_cases ht : @TAG@ va = @TAG@ vb
  · have hc : (UInt.ofInt 32 (@TAG@ va) != UInt.ofInt 32 (@TAG@ vb)) = false := by
      rw [ht]; simp
    have hr : ((⟨BitVec.ofInt 32 (@TAG@ va)⟩ : Aeneas.Std.I32) !=
        ⟨BitVec.ofInt 32 (@TAG@ vb)⟩) = false := by rw [ht]; simp
    simp only [hc, hr, Bool.false_eq_true, ↓reduceIte]
    have h := hv m a b va vb _ ha hb (@G@.tag_toS va).1 ((@G@.tag_toS va).1.trans ht) f
      (by omega)
    rw [(@G@.tag_toS va).2] at h
    simp only [StateT.run_bind, hqa1, hqa2, except_bind_ok]
    exact h
  · have hinj := Equiv.Tree.bv_ofInt_inj _ _ tag_a.1 tag_a.2 tag_b.1 tag_b.2
    have hc : (UInt.ofInt 32 (@TAG@ va) != UInt.ofInt 32 (@TAG@ vb)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; exact ht (hinj.mp (congrArg UInt.bv h))
    have hr : ((⟨BitVec.ofInt 32 (@TAG@ va)⟩ : Aeneas.Std.I32) !=
        ⟨BitVec.ofInt 32 (@TAG@ vb)⟩) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; exact ht (hinj.mp (congrArg Aeneas.Std.IScalar.bv h))
    simp only [hc, hr, ↓reduceIte, StateT.run_pure]
    exact Equiv.Tree.agree_ok_eq rfl

/-- Both comparisons agree at every depth. -/
theorem @G@.both : ∀ d, @G@.NodeOK d ∧ @G@.ValueOK d
  | 0 => ⟨fun _ _ _ _ _ ha => by simp [@REL@] at ha,
          fun _ _ _ _ _ _ ha => by simp [@REL@] at ha⟩
  | d + 1 =>
    have hv := @G@.value_step d (@G@.both d).1
    ⟨@G@.node_step d hv, hv⟩
";

/// The proof of the node comparison's theorem.
const NODE_SCRIPT: &str = "\
obtain ⟨da, ha⟩ := h_a
obtain ⟨db, hb⟩ := h_b
refine ⟨2 ^ 32 + 2 * (da + db) + 1, fun fuel hf => ?_⟩
refine Equiv.agree_mono ((@G@.both (da + db)).1 m a b v_a v_b
  (@REL@.mono _ (by omega) ha) (@REL@.mono _ (by omega) hb) fuel hf) ?_
rintro r m' y ⟨rfl, rfl⟩
exact ⟨Equiv.unchanged_refl _, rfl⟩";

/// The proof of the value comparison's theorem: the tag that names the
/// tree itself (`@WHOLE@`) makes it the node comparison.
const VALUE_SCRIPT: &str = "\
obtain ⟨da, ha⟩ := h_a
obtain ⟨db, hb⟩ := h_b
have ha' := @REL@.mono _ (show da ≤ da + db by omega) ha
have hb' := @REL@.mono _ (show db ≤ da + db by omega) hb
refine ⟨2 ^ 32 + 2 * (da + db) + 2, fun fuel hf => ?_⟩
refine Equiv.agree_mono (Q := fun r m' y => m' = m ∧ y = r) ?_ ?_
· rcases h_format with h6 | ⟨hfa, hfb⟩
  · obtain rfl := Equiv.Tree.fmt_lit (k := @WHOLE@) h6 (by norm_num)
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    beta_reduce
    rw [@CV@.eq_2]
    tree_eval []
    rw [@RV@.eq_def]
    tree_rust [@CONSTS@]
    simp only [map_eq_pure_bind, bind_assoc]
    refine Equiv.agree_bind_left ((@G@.both (da + db)).1 m a b v_a v_b ha' hb' f (by omega)) ?_
    rintro r m' y ⟨rfl, rfl⟩
    simp only [pure_bind, StateT.run_pure]
    exact Equiv.Tree.agree_ok_eq rfl
  · exact (@G@.both (da + db)).2 m a b v_a v_b format ha' hb' hfa hfb fuel (by omega)
· rintro r m' y ⟨rfl, rfl⟩
  exact ⟨Equiv.unchanged_refl _, rfl⟩";

/// The declarations the theorem `g` of the comparison states and proves
/// before it, each theorem under the tier's budget.
pub(crate) fn aux(tree: &Tree, n: &Names, g: &str) -> String {
    let base = pairs(tree, n, g);
    let mut s = fill(DEFS, &base);
    for v in &tree.variants {
        if v.payload != Payload::List || !Tree::compared(v) {
            continue;
        }
        let keyed = n.keyed.iter().any(|(c, k)| *c == v.name && *k);
        let mut p = base.clone();
        p.push(("@CTOR@", v.name.clone()));
        p.push(("@K@", v.tag.to_string()));
        p.push(("@ISMAP@", keyed.to_string()));
        let has_keys = tree.list.as_ref().is_some_and(|l| l.keys.is_some());
        let (pat_a, pat_b) = if has_keys {
            (", ⟨ka, hka, hksa⟩", ", ⟨kb, hkb, hksb⟩")
        } else {
            ("", "")
        };
        let block = if keyed && has_keys {
            fill(KEYS, &base)
        } else {
            String::new()
        };
        p.push(("@KEYBLOCK@", block));
        p.push(("@KEYPAT_A@", pat_a.to_owned()));
        p.push(("@KEYPAT_B@", pat_b.to_owned()));
        let _ = write!(s, "\n{STEP_BUDGET}{}", fill(LIST, &p));
    }
    let _ = write!(s, "\n{STEP_BUDGET}{}", fill(VALUE_HEAD, &base));
    for v in &tree.variants {
        let mut p = base.clone();
        p.push(("@CTOR@", v.name.clone()));
        p.push(("@K@", v.tag.to_string()));
        let case = match &v.payload {
            _ if !Tree::compared(v) => CASE_OUT,
            Payload::Unit => {
                p.push(("@FACTS@", String::new()));
                CASE_PLAIN
            }
            Payload::Scalar(_) | Payload::Bits(_) | Payload::Bytes => {
                p.push(("@FACTS@", "ha.2, hb.2".to_owned()));
                CASE_PLAIN
            }
            Payload::CStr => CASE_CSTR,
            Payload::List => CASE_LIST,
        };
        s.push_str(&fill(case, &p));
    }
    let _ = write!(s, "\n{}", fill(NODE, &base));
    s
}

/// The proof of the theorem `g` of the comparison `side`.
pub(crate) fn script(tree: &Tree, n: &Names, g: &str, side: Side) -> String {
    let mut p = pairs(tree, n, g);
    p.push((
        "@WHOLE@",
        tree.whole
            .as_ref()
            .map_or_else(String::new, |w| w.1.to_string()),
    ));
    match side {
        Side::Node => fill(NODE_SCRIPT, &p),
        Side::Value => fill(VALUE_SCRIPT, &p),
    }
}
