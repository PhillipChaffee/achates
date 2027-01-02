//! The proofs of the closing theorems ([`super`]): the declarations the file
//! of each states and proves before it, under its own name `<theorem>`, and
//! the theorem's own script.
//!
//! * `<theorem>.cyc`, `.at`: the C program's recursion, as [`chain`] writes
//!   it, and the freeing function at one fuel;
//! * `<theorem>.code`: the emitted code of each function of the cycle is one
//!   of `Equiv/Closing.lean`'s, by definition;
//! * `<theorem>.port_free`, `.port_<variant>`, `.kid_<stem>`,
//!   `.kids_<stem>`: what the port's functions do;
//! * `<theorem>.member`: one struct, from what the calls on those it keeps
//!   do; `<theorem>.all`: all of them, by the induction of
//!   `Equiv.wraps_agree`.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Arm, Closing, Keeps, Leaf, fill, kept_by};
use crate::equiv::chain::{self, Link};
use crate::equiv::links::Linked;
use crate::equiv::seen::resolve;

/// The names the steps bind, which no C parameter may have.
const NAMES: [&str; 16] = [
    "b", "c", "calls", "h", "hn", "hw", "inst", "ks", "m", "own", "q", "rs", "rss", "us", "w", "xs",
];

/// The theorem of a closing function that keeps no struct, and its
/// arguments, as the steps give them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LeafProof {
    thm: String,
    args: String,
}

impl LeafProof {
    /// The theorem of `text`, whose struct parameter is `arg`; none for one
    /// that takes anything the steps do not have.
    fn of(text: &str, arg: &str, world: &[String]) -> Option<Self> {
        let after = text.split_once("\ntheorem ")?.1;
        let (head, _) = after.split_once(" :\n    Equiv.Equal ")?;
        let (thm, binders) = head.split_once(' ')?;
        let args: Vec<String> = chain::binder_groups(binders)
            .iter()
            .filter(|g| !g.starts_with('['))
            .map(|g| {
                let n = chain::bound(g)?;
                let given = match n {
                    "H" | "inst" | "names" | "cbs" => n,
                    "h" => "h⟪ sees⟫",
                    "m" => "M⟪ h_sees⟫",
                    _ if n == arg => "(.obj b 0)",
                    _ if n == format!("v_{arg}") => "v",
                    _ if n == format!("h_{arg}") => "hrel'",
                    _ if n == format!("h_{arg}_backend") => "hb",
                    _ if n == format!("h_{arg}_own") => "hown'",
                    // The block that a function that ends a context frees.
                    "c" => "c",
                    "h_c" => "hq'",
                    "h_c_open" => "(hx c (by simp))",
                    _ if world.contains(g) => n,
                    _ => return None,
                };
                Some(given.to_owned())
            })
            .collect::<Option<_>>()?;
        Some(Self {
            thm: thm.to_owned(),
            args: args.join(" "),
        })
    }
}

/// The steps leave the C parameter's name `arg` free.
pub(crate) fn takes(arg: &str) -> bool {
    !NAMES.contains(&arg)
}

/// How the world is seen, and that the port's `talloc_free` leaves it so, as
/// the steps of a proof for a world that goes on bind them.
const KEEPS: &str =
    "(sees : Nat → H → Prop) (h_keeps : Equiv.Host.Seen.tallocFree sees inst.@DROP@)";

/// Everything the closing theorems' steps say.
#[derive(Debug, Clone)]
pub(crate) struct Steps {
    pub(crate) closing: Closing,
    /// The binders of the contracts, the cycle's left out.
    world: Vec<String>,
    /// The freeing function's head with `CYC` for the closure's name, and
    /// each keeper's, in the order of the cycle's links.
    head: String,
    heads: Vec<String>,
    /// The theorem of each closing function that keeps no struct, in the
    /// order of [`Closing::leaves`].
    leaves: Vec<LeafProof>,
    /// The contract of `av_free` and the class it is of, which the
    /// destructor's run takes.
    freer: (String, String),
}

/// The freeing function at one fuel.
const AT: &str = "
/-- `@D@` at the fuel `fuel`, with the functions of its cycle given. -/
abbrev @P@.at @CLASSES@ (fuel : Nat) (s : Achates.Ptr) : Achates.M Unit :=
  @HEAD@ fuel s
";

/// The emitted code of the cycle's functions, each by definition.
const CODE: &str = "
@BUDGET@/-- The emitted code of `@D@` at one call more: `Equiv.freeStruct`, the
destructor it may run, and the function each variant of `@F@` stands for, whose
calls back are at one call less. -/
theorem @P@.code @CLASSES@ (fuel : Nat) :
    ∃ call run : Achates.Ptr → Achates.Ptr → Achates.M Unit,
    (∀ s, @P@.at (fuel + 1) s = Equiv.freeStruct @BYTE@ call run s) ∧
    (∀ s, run Equiv.aesPrivDtor s = Equiv.freeField 8 @AVFREE@ s)@CODES@ :=
  ⟨_, _, fun _ => rfl, fun _ => rfl@RFLS@⟩
";

/// The port's closing function where the member holds no function.
const PORT_NULL: &str = "
@BUDGET@/-- The port's `@CLOSE@` on a struct whose `@F@` is `Null` returns. -/
theorem @P@.port_Null (H : Type) (inst : @HOST@ H) (h : H) (v : @T@) (hc : v.@F@ = .Null) :
    ∃ y, @CLOSE@ inst h v = .ok y⟪ ∧ y.1 = h⟫ := by
  cases v
  cases hc
  rw [@CLOSE@]
  exact ⟨_, rfl⟪, rfl⟫⟩
";

/// The port's closing function at each other variant.
const PORT: &str = "
@BUDGET@/-- The port's `@CLOSE@` on a struct whose `@F@` is `@V@`. -/
theorem @P@.port_@V@ (H : Type) (inst : @HOST@ H) (h : H) (v : @T@) (hc : v.@F@ = .@V@) :
    @CLOSE@ inst h v = @RUST@ inst h v := by
  cases v
  cases hc
  rw [@CLOSE@]
  change @CALL@ inst h _ = _
  rw [@CALL@]
  rfl
";

/// The port's freeing function on a struct: its closing function, and the
/// world's method on what that gives back.
const PORT_FREE: &str = "
@BUDGET@/-- The port's `@FREE@` on a struct. -/
theorem @P@.port_free (H : Type) (inst : @HOST@ H) (h : H) (v : @T@) :
    @FREE@ inst h (some v) =
      (@CLOSE@ inst h v >>= fun y => inst.@DROP@ y.1 y.2) := by
  rw [@FREE@]
  exact congrArg _ (funext fun ⟨_, _⟩ => rfl)
";

/// What the port's function of a backend that keeps one struct returns.
const KID: &str = "
@BUDGET@/-- What the port's `@RUST@` returns, from what `@FREE@` gives for the
struct its state keeps. -/
theorem @P@.kid_@STEM@ (H : Type) (inst : @HOST@ H) (h : H) (v : @T@)
    (w : @PAYLOAD@) (hw : v.@FIELD@ = @CTOR@ w) :
    Equiv.OneClosed⟪Seen (fun y => y.1)⟫ (fun h v => @FREE@ inst h (some v)) h w.@INNER@ (@RUST@ inst h v)
      (fun y => ∀ m p, @REL@ m p v → @REL@ m p y.2) := by
  rw [@RUST@]
  simp only [hw]
  rcases w.@INNER@ with _ | iv
  · exact ⟨_, rfl, fun _ _ h => h⟪, rfl⟫⟩
  · exact ⟨_, rfl, fun _ => ⟨_, rfl, fun _ _ h => h⟪, rfl⟫⟩⟩
";

/// The port's loop over a vector of structs.
const KIDS: &str = "
@BUDGET@/-- The port's loop `@RUST@_loop` frees each struct of the vector it is given in
turn. -/
theorem @P@.kids_@STEM@ (H : Type) (inst : @HOST@ H) :
    Equiv.EachLoop⟪Seen⟫ (fun h v => @FREE@ inst h (some v)) (@RUST@_loop inst)
      Equiv.toCome (fun _ => True) :=
  Equiv.EachLoop⟪Seen⟫.of_eq fun it h => by
    refine (@RUST@_loop.eq_1 inst it h).trans (congrArg _ (funext fun ⟨o, _⟩ => ?_))
    cases o <;> rfl

@BUDGET@/-- The port's `@RUST@` is that loop on the vector its state keeps, and
returns after it. -/
theorem @P@.taken_@STEM@ (H : Type) (inst : @HOST@ H) (h : H) (v : @T@)
    (w : @PAYLOAD@) (hw : v.@FIELD@ = @CTOR@ w) :
    ∃ g : H → _, @RUST@ inst h v = (@RUST@_loop inst w.@INNER@ h >>= g) ∧
      ∀ z, ∃ y, g z = .ok y ∧ ⟪(⟫∀ m p, @REL@ m p v → @REL@ m p y.2⟪) ∧ y.1 = z⟫ := by
  rw [@RUST@]
  simp only [hw]
  exact ⟨_, Aeneas.Std.bind_ok _ _, fun _ => ⟨_, rfl, fun _ _ h => h⟪, rfl⟫⟩⟩
";

/// One struct, from what the calls on those it keeps do.
const MEMBER: &str = "
/-- The blocks of a struct's own talloc tree, and those its closing function
frees, are among those `@CLOSES@` names. -/
theorem @P@.tree @TAKES@{m : Achates.Mem} {b : Nat} {v : @T@} {own : Nat → Prop} {xs : List Nat}
    (h : @CLOSES@@A@ m b v own xs) : ∀ r ∈ b :: xs, ∀ i, Equiv.InTree m r i → own i := by
  obtain ⟨-, -, -, -, htin, hpriv, hctx@BACKENDS@, hends⟩ := h
  intro r hr i hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact htin i hi
  · obtain rfl := (hctx r hr).alone hi
@ENDSIN@    rw [hends@NOTC@] at hr
    cases hr

@BUDGET@/-- `@D@` on one struct at one call more, from what the calls on those it keeps
do (`calls`). -/
theorem @P@.member @WORLD@
    (m M : Achates.Mem) (fuel b : Nat) (v : @T@) (own : Nat → Prop) (xs : List Nat)
    (ks : List (Achates.Ptr × @T@)) (rss : Nat → List Nat)
    (hn : @CLOSES@@A@ m b v own xs) (hkids : @KEPT@ m own (.obj b 0) v ks)
    (hK : Equiv.KeepsIn m M own) (hlen : ks.length < fuel)
    (calls : Equiv.KidCalls⟪Seen sees⟫ m M own ks rss (@P@.at fuel)
      fun h v => @FREE@ inst h (some v))
    (hd : ∀ i, Equiv.InTree M b i → ∀ r ∈ Equiv.rootsTo rss ks.length, ¬ Equiv.InTree M r i)
    (h : H)⟪ (h_sees : sees M.world h)⟫ :
    Equiv.Agree (fun _ m' ⟪y⟫_ => Equiv.Freed M m' (b :: (xs ++ Equiv.rootsTo rss ks.length))⟪ ∧ sees m'.world y_⟫)
      ((@P@.at (fuel + 1) (.obj b 0)).run M) (@FREE@ inst h (some v)) := by
  rw [@P@.port_free]
  refine Equiv.agree_freed⟪_w (S := fun n y => sees n y.1) (S' := sees)⟫ ?_ fun y _ => ⟪(⟫h_free y.1 y.2⟪).imp fun _ e => ⟨e, fun _ hn => h_keeps _ _ _ _ hn e⟩⟫
  have hins := @P@.tree@A@ hn
  obtain ⟨hrel, hown, hap, htree, htin, hpriv, hctx@BACKENDS@, hends⟩ := hn
  obtain ⟨call, run, hat, hrun@CALLS@⟩ := @P@.code fuel
  have hp : Equiv.PtrIn own (.obj b 0) := fun _ _ he => by cases he; exact htin b .root
  have hrel' : @REL@ M (.obj b 0) v := by
    rel_keeps @REL@ @APART@ hK hp hap hrel
  have hown' : @OWN@ M (.obj b 0) v := by
    own_keeps @OWN@ hK hown
  have htree' := Equiv.taTree_keeps hK htin htree
  have hx : ∀ x ∈ xs, Equiv.CtxAt M x := fun x h' => by
    exact (hctx x h').keeps hK (hins x (List.mem_cons_of_mem _ h') x .root)
  have hlt := Equiv.taTree_lt htree'
  have hroot : ∀ r ∈ Equiv.rootsTo rss ks.length, ¬ Equiv.InTree M r b := hd b .root
  have hnull : ∀ M', (@P@.at fuel .null).run M' = .ok ((), M') := fun _ => rfl
  have hmem : Equiv.FieldIs M (.obj b 0) @BYTE@ Achates.Ptr (@MAP@ v.@F@) := by
    rel_get @REL@ hrel'
  rw [hat]
  refine Equiv.freeStruct_agree⟪_w (S := fun n (y : H × _) => sees n y.1)⟫ hmem htree' (Equiv.apart_contexts htree' hx hd)
    (fun M' i hx => by rw [hrun]; exact Equiv.run_freeField @FREER@⟪.1⟫ hx) ⟪(fun y s => by rw [hrun]; exact Equiv.KeepsSeen.freeField (@FREER@.2 y.1) s) ⟫?_
  cases hc : v.@F@ with
  | Null =>
    have hk0 : ks = [] := by simpa only [@KEPT@, hc] using hkids
    have hx0 : xs = [] := hends@NOTEND@
    subst hk0 hx0
    exact .inl ⟨rfl, rfl, ⟪by
      obtain ⟨y, e1, e2⟩ := ⟫@P@.port_Null H inst h v hc⟪
      exact ⟨y, e1, by change sees _ y.1; rw [e2]; exact h_sees⟩⟫⟩
";

/// The struct's member holds a function that frees one kept struct.
const MEMBER_ONE: &str = "  | @V@ =>
    obtain ⟨q, w, hw, hq, hk⟩ : @KEPTBY@ := by
      simpa only [@KEPT@, hc] using hkids
    have hx0 : xs = [] := hends@NOTEND@
    subst hx0
    refine .inr ⟨by simp [@MAP@], ?_⟩
    rw [hcode_@V@, @P@.port_@V@ H inst h v hc]
    exact Equiv.agree_mono (Equiv.@CLOSER@⟪_w⟫ hK hp hq (hpriv q hq) hk calls hnull
      (@P@.kid_@STEM@ H inst h v w hw)⟪ h_sees⟫) fun _ _ _ hy => ⟪⟨⟫Equiv.closed_of_freed hy⟪.1⟫.1 hlt hroot⟪, hy.2⟩⟫
";

/// The struct's member holds a function that frees each struct of an array.
const MEMBER_EACH: &str = "  | @V@ =>
    obtain ⟨q, w, hw, hq, hk⟩ : @KEPTBY@ := by
      simpa only [@KEPT@, hc] using hkids
    have hx0 : xs = [] := hends@NOTEND@
    subst hx0
    refine .inr ⟨by simp [@MAP@], ?_⟩
    obtain ⟨g, hg, hz⟩ := @P@.taken_@STEM@ H inst h v w hw
    rw [hcode_@V@, @P@.port_@V@ H inst h v hc, hg]
    exact Equiv.agree_mono (Equiv.closeEach_agree⟪_w (st := fun y => y.1)⟫ (fun z _ => hz z) hK hp hq (hpriv q hq) hk calls hlen
      (@P@.kids_@STEM@ H inst) rfl⟪ h_sees⟫) fun _ _ _ hy => ⟪⟨⟫Equiv.closed_of_freed hy⟪.1⟫.1 hlt hroot⟪, hy.2⟩⟫
";

/// The struct's member holds a function that keeps no struct, which has a
/// theorem of its own.
const MEMBER_LEAF: &str = "  | @V@ =>
    have hk0 : ks = [] := by simpa only [@KEPT@, hc] using hkids
    have hx0 : xs = [] := hends@NOTEND@
    subst hk0 hx0
    refine .inr ⟨by simp [@MAP@], ?_⟩
    rw [hcode_@V@, @P@.port_@V@ H inst h v hc]
    have hb : @PRED@ M (.obj b 0) v := by
      obtain ⟨q, w, hw, hq, hr⟩ := hb_@V@ hc
      refine ⟨q, w, hw, Equiv.fieldIs_keeps hK hp hq, ?_⟩
      @BACK@
    exact Equiv.agree_mono (Equiv.agree_of_equal_const (Equiv.equal_at_fuel (fun _ _ => rfl)
      (@THM@⟪_seen⟫ @ARGS@) (fuel + 1)))
      fun _ _ _ hy => ⟪⟨⟫Equiv.closed_of_unchangedIn hy⟪.1⟫.1 hlt⟪, hy.2⟩⟫
";

/// The struct's member holds a function that keeps no struct and frees the
/// context its record is.
const MEMBER_ENDS: &str = "  | @V@ =>
    have hk0 : ks = [] := by simpa only [@KEPT@, hc] using hkids
    subst hk0
    refine .inr ⟨by simp [@MAP@], ?_⟩
    rw [hcode_@V@, @P@.port_@V@ H inst h v hc]
    obtain ⟨c, rfl, hq, hb⟩ := hb_@V@ hc
    have hq' := Equiv.fieldIs_keeps hK hp hq
    have hb : @PRED@ M (.obj b 0) v := by
      obtain ⟨q, w, hw, hq, hr⟩ := hb
      exact ⟨q, w, hw, Equiv.fieldIs_keeps hK hp hq, hr⟩
    exact Equiv.agree_mono (Equiv.agree_of_equal_const (Equiv.equal_at_fuel (fun _ _ => rfl)
      (@THM@⟪_seen⟫ @ARGS@) (fuel + 1)))
      fun _ _ _ hy => ⟪⟨⟫Equiv.closed_of_freed hy⟪.1⟫.1 hlt fun r hr =>
        Equiv.apart_contexts htree' hx hd b .root r (List.mem_append_left _ hr)⟪, hy.2⟩⟫
";

/// Every struct, by the induction over the ones kept.
const ALL: &str = "
/-- `@D@` on a struct and each one it keeps, and those they keep, at any fuel
above their number: by induction over them. -/
theorem @P@.all @WORLD@
    {m : Achates.Mem} {p : Achates.Ptr} {v : @T@} {rs : List Nat} {us : Nat → Prop}
    (h : Equiv.Wraps (@CLOSES@@A@) @KEPT@ m p v rs us) :
    ∀ M, Equiv.KeepsIn m M us → ∀ fuel, rs.length < fuel → ∀ h : H,⟪ sees M.world h →⟫
      Equiv.Agree (fun _ m' ⟪y⟫_ => Equiv.Freed M m' rs⟪ ∧ sees m'.world y_⟫) ((@P@.at fuel p).run M)
        (@FREE@ inst h (some v)) :=
  Equiv.wraps_agree⟪_w⟫ (@P@.tree@A@) (@P@.member @ARGS@) h
";

/// The freeing function's script: the run is that of a world whose method
/// always returns.
const FREE_SCRIPT: &str = "\
rw [h_free]
cases v_@S@ with
| none =>
  obtain ⟨rfl, rfl⟩ := h_@S@
  exact ⟨0, fun _ _ => .inl ⟨(), m, rfl, h, by rw [@FREE@], ⟪⟨⟫Equiv.freed_refl m⟪, h_sees⟩⟫⟩⟩
| some v =>
  obtain ⟨us, hw⟩ := h_@S@
  exact ⟨rs.length + 1, fun fuel hf =>
    @P@.all @FREED@ hw m (Equiv.keeps_refl m us) fuel hf h⟪ h_sees⟫⟩";

/// The script of a closing function that calls the freeing one back.
const KEEPER_SCRIPT: &str = "\
rw [h_free]
obtain ⟨us, hw⟩ := h_@S@
obtain ⟨b, own, xs, ks, rss, rfl, rfl, hn, hkids, hcalls⟩ := Equiv.wraps_closer⟪_w⟫
  (@P@.tree@A@) (fun h => @P@.all @FREED@ h) hw
obtain ⟨hrel, hown, hap, htree, htin, hpriv, -@BACKENDS@, hends⟩ := hn
obtain rfl : xs = [] := hends@NOTENDS@
have hp : Equiv.PtrIn own (.obj b 0) := fun _ _ he => by cases he; exact htin b .root
obtain ⟨q, w, hw, hq, hk⟩ : @KEPTBY@ := by
  simpa only [@KEPT@, h_@S@_@F@] using hkids
refine ⟨(b :: Equiv.rootsTo rss ks.length).length, fun fuel hf => ?_⟩
obtain ⟨hlen, calls⟩ := hcalls fuel hf
@CLOSED@ fun _ m' y ⟪⟨⟫hy⟪, hw1⟩⟫ => ⟪⟨⟫⟨hy.1, hy.2 _ _ ?_⟩⟪, hw1⟩⟫
have hK := calls.keep ks.length (Nat.le_refl _) m' hy.1
rel_keeps @REL@ @APART@ hK hp hap hrel";

/// Its call on the one struct it keeps.
const CLOSED_ONE: &str = "\
refine Equiv.agree_mono (Equiv.@CLOSER@⟪_w⟫ (Equiv.keeps_refl m own) hp hq (hpriv q hq) hk
  calls (fun _ => rfl) (@P@.kid_@STEM@ H (Equiv.frees inst) h v_@S@ w hw)⟪ h_sees⟫)";

/// Its loop over the array it keeps.
const CLOSED_EACH: &str = "\
obtain ⟨g, hg, hz⟩ := @P@.taken_@STEM@ H (Equiv.frees inst) h v_@S@ w hw
rw [hg]
refine Equiv.agree_mono (Equiv.closeEach_agree⟪_w (st := fun y => y.1)⟫ (fun z _ => hz z) (Equiv.keeps_refl m own) hp hq (hpriv q hq) hk
  calls hlen (@P@.kids_@STEM@ H (Equiv.frees inst)) rfl⟪ h_sees⟫)";

impl Steps {
    /// The steps of `closing`, from the freeing function's values `linked`
    /// and the classes of its instance binders `classes`, each keeper's head
    /// and classes (`links`, by its C function), and the statement and the
    /// struct parameter of the theorem of each closing function that keeps
    /// no struct (`leaves`, by the C function); none for a shape the steps
    /// do not take.
    pub(crate) fn new(
        closing: &Closing,
        linked: &Linked,
        classes: &[String],
        links: &BTreeMap<String, (String, Vec<String>)>,
        leaves: &BTreeMap<String, (String, String)>,
    ) -> Option<Self> {
        let cycle = &closing.cycle;
        let world = chain::open_binders(linked, cycle);
        let mut heads = Vec::new();
        for l in &cycle.links {
            let (head, cs) = links.get(&l.c)?;
            heads.push(chain::closed_head(head, cs, cycle, "CYC")?);
        }
        let mut proofs = Vec::new();
        for l in closing.leaves() {
            let (text, arg) = leaves.get(&l.c)?;
            proofs.push(LeafProof::of(text, arg, &world)?);
        }
        let freer = world.iter().find_map(|g| {
            let (name, ty) = g.strip_prefix('(')?.strip_suffix(')')?.split_once(" : ")?;
            let call = ty.strip_prefix(crate::equiv::calleefn::AV_FREE)?.trim();
            Some((name.to_owned(), call.to_owned()))
        })?;
        Some(Self {
            closing: closing.clone(),
            head: chain::closed_head(&linked.head, classes, cycle, "CYC")?,
            heads,
            leaves: proofs,
            world,
            freer,
        })
    }

    /// A name the steps take that the statement `text` does not bind.
    pub(crate) fn unbound(&self, text: &str) -> Option<String> {
        let head = text
            .split_once("\ntheorem ")
            .and_then(|(_, t)| t.split_once(" :\n    Equiv.Equal "))
            .map_or("", |(h, _)| h);
        let groups = chain::binder_groups(head);
        let bound: Vec<&str> = groups.iter().filter_map(|g| chain::bound(g)).collect();
        resolve(&self.args(false), false)
            .split_whitespace()
            .find(|a| !bound.contains(a))
            .map(str::to_owned)
    }

    /// The binders each step starts with: the world, whose state each step
    /// binds itself, and its contracts.
    fn binders(&self) -> String {
        let world = self.closing.world().replacen("(h : H) ", "", 1);
        format!(
            "{world}(h_free : ∀ h1 v1, ∃ h2, inst.@DROP@ h1 v1 = .ok h2) ⟪{KEEPS} ⟫{}",
            self.world.join(" ")
        )
    }

    /// The arguments for [`Self::binders`]: those of the step itself, or,
    /// where the world's freeing method is made to return (`freed`), of the
    /// theorem's script.
    fn args(&self, freed: bool) -> String {
        let world = if freed {
            [
                "(Equiv.frees inst)",
                "(Equiv.frees_ok inst)⟪ sees (Equiv.Host.Seen.tallocFree_frees contract_talloc_free)⟫",
            ]
        } else {
            ["inst", "h_free⟪ sees h_keeps⟫"]
        };
        let mut out = format!("H {}{} {}", world[0], self.closing.takes_args(), world[1]);
        for n in self.world.iter().filter_map(|g| chain::bound(g)) {
            out.push(' ');
            out.push_str(n);
        }
        out
    }

    /// The values the templates share, in the file of `prefix`, each step
    /// under `budget`.
    fn vars(&self, prefix: &str, budget: &str) -> Vec<(&'static str, String)> {
        let cyc = format!("{prefix}.cyc");
        let mut out = vec![
            ("WORLD", self.binders()),
            ("ARGS", self.args(false)),
            ("FREED", self.args(true)),
            ("CLASSES", chain::classes(&self.world)),
            ("HEAD", self.head.replace("CYC", &cyc)),
            ("AVFREE", self.freer.1.clone()),
            ("FREER", self.freer.0.clone()),
            ("BUDGET", budget.to_owned()),
            ("D", self.closing.c_name().to_owned()),
        ];
        out.extend(self.leaf_vars());
        out.extend(self.closing.vars());
        // Last: the values above name it.
        out.push(("P", prefix.to_owned()));
        out
    }

    /// The declarations the proof of a theorem of the cycle, `prefix`,
    /// starts with, each step under `budget` (a line that sets one).
    pub(crate) fn aux(&self, prefix: &str, budget: &str) -> String {
        let c = &self.closing;
        let mut s = chain::closure(&c.cycle, &self.world, &self.heads, prefix);
        s.push_str(AT);
        s.push_str(&self.code());
        s.push_str(PORT_FREE);
        s.push_str(PORT_NULL);
        for a in &c.arms {
            s.push_str(&fill(PORT, &arm_vars(a)));
        }
        for a in &c.arms {
            s.push_str(&kid(a));
        }
        s.push_str(&self.member());
        s.push_str(ALL);
        fill(&s, &self.vars(prefix, budget))
    }

    /// What the templates say of the closing functions that keep no struct:
    /// the names of their backends' facts, and of the ones among them that
    /// free a context, by which the others free none.
    fn leaf_vars(&self) -> Vec<(&'static str, String)> {
        let leaves: Vec<&Leaf> = self.closing.leaves().collect();
        let ends: Vec<&str> = leaves
            .iter()
            .filter(|l| l.ends)
            .map(|l| l.variant.as_str())
            .collect();
        let backends = leaves.iter().map(|l| format!(", hb_{}", l.variant));
        // A struct on the backend of one frees the context its record is.
        let within = ends.iter().map(|v| {
            format!(
                "    by_cases hc_{v} : v.@F@ = .{v}
    · obtain ⟨c, rfl, hq, -⟩ := hb_{v} hc_{v}
      obtain rfl := List.mem_singleton.mp hr
      exact hpriv _ hq _ _ rfl\n"
            )
        });
        vec![
            ("BACKENDS", backends.collect()),
            ("ENDSIN", within.collect()),
            ("NOTC", ends.iter().flat_map(|v| [" hc_", v]).collect()),
            ("NOTEND", " (by rw [hc]; exact nofun)".repeat(ends.len())),
            (
                "NOTENDS",
                " (by rw [h_@S@_@F@]; exact nofun)".repeat(ends.len()),
            ),
        ]
    }

    /// What each function of the cycle is, by definition.
    fn code(&self) -> String {
        let codes: Vec<String> = self
            .closing
            .arms
            .iter()
            .map(|a| {
                let is = match a {
                    Arm::Keeper(l, Keeps::One) if l.wrapper.byte == 0 => {
                        "Equiv.closeFirst @SLOT@ (@P@.at fuel) s".to_owned()
                    }
                    Arm::Keeper(l, Keeps::One) => {
                        format!("Equiv.closeAt @SLOT@ {} (@P@.at fuel) s", l.wrapper.byte)
                    }
                    Arm::Keeper(_, Keeps::Each { count, .. }) => {
                        format!("Equiv.closeEach @SLOT@ {count} fuel (@P@.at fuel) s")
                    }
                    Arm::Leaf(l) => format!("{} (fuel + 1) s", l.c),
                };
                format!(
                    " ∧\n    (∀ s, call (@MAP@ .{}) s =\n      {is})",
                    a.variant()
                )
            })
            .collect();
        CODE.replace("@CODES@", &codes.concat())
            .replace("@RFLS@", &", fun _ => rfl".repeat(codes.len()))
    }

    /// One struct's step.
    fn member(&self) -> String {
        let arms = &self.closing.arms;
        let mut calls = String::new();
        for a in arms {
            let _ = write!(calls, ", hcode_{}", a.variant());
        }
        let mut s = MEMBER.replace("@CALLS@", &calls);
        let mut proofs = self.leaves.iter();
        for a in arms {
            match a {
                Arm::Keeper(l, k) => s.push_str(&member_keeper(l, k, a)),
                Arm::Leaf(l) => {
                    if let Some(p) = proofs.next() {
                        s.push_str(&member_leaf(l, p, a));
                    }
                }
            }
        }
        s
    }

    /// The freeing function's script in the file of `prefix`, its argument
    /// `arg`.
    pub(crate) fn free_script(&self, prefix: &str, arg: &str) -> String {
        let mut vars = vec![("S", arg.to_owned())];
        vars.extend(self.vars(prefix, ""));
        fill(FREE_SCRIPT, &vars)
    }

    /// The script of the theorem of the closing function of `link`, which
    /// keeps its structs as `keeps` says.
    pub(crate) fn keeper_script(
        &self,
        prefix: &str,
        link: &Link,
        keeps: &Keeps,
        arg: &str,
    ) -> String {
        let closed = match keeps {
            Keeps::One => CLOSED_ONE,
            Keeps::Each { .. } => CLOSED_EACH,
        };
        let mut vars = vec![
            ("CLOSED", closed.to_owned()),
            (
                "KEPTBY",
                kept_by(link, keeps, "(.obj b 0)", &format!("v_{arg}")),
            ),
        ];
        vars.extend(keeper_vars(link));
        vars.extend(self.vars(prefix, ""));
        vars.push(("S", arg.to_owned()));
        fill(KEEPER_SCRIPT, &vars)
    }
}

impl Arm {
    /// The variant of the member's enum.
    fn variant(&self) -> &str {
        match self {
            Self::Keeper(l, _) => &l.variant,
            Self::Leaf(l) => &l.variant,
        }
    }
}

/// The values every template of one arm takes.
fn arm_vars(a: &Arm) -> Vec<(&'static str, String)> {
    let rust = match a {
        Arm::Keeper(l, _) => &l.rust,
        Arm::Leaf(l) => &l.rust,
    };
    vec![("V", a.variant().to_owned()), ("RUST", rust.clone())]
}

/// The values the templates of a closing function that calls the freeing one
/// back take.
fn keeper_vars(l: &Link) -> Vec<(&'static str, String)> {
    let w = &l.wrapper;
    let closer = if w.byte == 0 {
        "closeFirst_agree"
    } else {
        "closeAt_agree"
    };
    vec![
        ("V", l.variant.clone()),
        ("RUST", l.rust.clone()),
        ("STEM", w.stem.clone()),
        ("PAYLOAD", w.payload.clone()),
        ("FIELD", w.field.clone()),
        ("CTOR", w.ctor.clone()),
        ("INNER", w.inner.clone()),
        ("CLOSER", closer.to_owned()),
    ]
}

/// What the port's function of the arm `a` does with the structs it keeps.
fn kid(a: &Arm) -> String {
    match a {
        Arm::Keeper(l, k) => {
            let template = match k {
                Keeps::One => KID,
                Keeps::Each { .. } => KIDS,
            };
            fill(template, &keeper_vars(l))
        }
        Arm::Leaf(_) => String::new(),
    }
}

/// The case of [`MEMBER`] for a function that calls the freeing one back.
fn member_keeper(l: &Link, k: &Keeps, a: &Arm) -> String {
    let template = match k {
        Keeps::One => MEMBER_ONE,
        Keeps::Each { .. } => MEMBER_EACH,
    };
    let mut vars = vec![("KEPTBY", kept_by(l, k, "(.obj b 0)", "v"))];
    vars.extend(keeper_vars(l));
    vars.extend(arm_vars(a));
    fill(template, &vars)
}

/// The case of [`MEMBER`] for a function with a theorem of its own.
fn member_leaf(l: &Leaf, p: &LeafProof, a: &Arm) -> String {
    let b = &l.backend;
    let pred = b
        .takes
        .map_or_else(|| b.pred.clone(), |t| format!("{} {}", b.pred, t.arg()));
    // What the state holds in its own record is read in the memory; the
    // name of an object of the world is not.
    let back = b.rel.as_ref().map_or_else(
        || "exact hr".to_owned(),
        |rel| format!("rec_keeps {rel} hK (hpriv q hq) hr"),
    );
    let mut vars = vec![
        ("PRED", pred),
        ("BACK", back),
        ("THM", p.thm.clone()),
        ("ARGS", p.args.clone()),
    ];
    vars.extend(arm_vars(a));
    fill(if l.ends { MEMBER_ENDS } else { MEMBER_LEAF }, &vars)
}
