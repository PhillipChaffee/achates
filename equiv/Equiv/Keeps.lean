import Equiv.Wraps
import Equiv.Ring
/-!
# What a later memory keeps of the memory before

A function that frees one stream of several reads the others after it, in a
memory where some blocks are gone. `KeepsIn m M U` says what that memory `M`
keeps of the memory `m` at the start: the blocks of the set `U`, as they were,
and no live block that `m` had not, as it is. What a relation says of a
struct holds in `M` when everything it reads is in `U`; that is what
`Apart_<tag>` says when it holds of every byte of every block outside `U`.

* `fieldIs_keeps` and the lemmas after it carry one member's predicate.
* `rel_keeps`, `own_keeps` and `rec_keeps` carry a relation, member by member.

Only the proofs of the functions that free a stream import this module.
-/

namespace Equiv
open Achates

/-- The memory `M` has the blocks of `U` that `m` has, as they were, and each
block of `M` that is live is one of `m`, as it was. -/
def KeepsIn (m M : Mem) (U : Nat → Prop) : Prop :=
  m.blocks.size ≤ M.blocks.size ∧
  (∀ i, i < m.blocks.size → U i → M.blocks[i]? = m.blocks[i]?) ∧
  (∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true →
    m.blocks[i]? = some blk)

theorem keeps_refl (m : Mem) (U : Nat → Prop) : KeepsIn m m U :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ h _ => h⟩

theorem keeps_mono {m M : Mem} {U U' : Nat → Prop} (h : KeepsIn m M U) (hs : ∀ i, U' i → U i) :
    KeepsIn m M U' :=
  ⟨h.1, fun i hi hu => h.2.1 i hi (hs i hu), h.2.2⟩

theorem keeps_trans {m M M' : Mem} {U : Nat → Prop} (h : KeepsIn m M U) (h' : KeepsIn M M' U) :
    KeepsIn m M' U :=
  ⟨Nat.le_trans h.1 h'.1,
    fun i hi hu => (h'.2.1 i (Nat.lt_of_lt_of_le hi h.1) hu).trans (h.2.1 i hi hu),
    fun i blk hb hl => h.2.2 i blk (h'.2.2 i blk hb hl) hl⟩

/-- A call that frees trees none of whose blocks is in `U` keeps `U`. -/
theorem keeps_freed {m M : Mem} {U : Nat → Prop} {rs : List Nat} (h : Freed m M rs)
    (hn : ∀ i, U i → ∀ r ∈ rs, ¬ InTree m r i) : KeepsIn m M U :=
  ⟨h.1, fun i hi hu => h.2.1 i hi (hn i hu), fun _ _ hb hl => (freed_live h hb hl).1⟩

/-- A tree whose blocks are kept is the same tree. -/
theorem inTree_keeps {m M : Mem} {U : Nat → Prop} (h : KeepsIn m M U) {r : Nat}
    (hU : ∀ i, InTree m r i → U i) (i : Nat) : InTree M r i ↔ InTree m r i := by
  constructor
  · refine inTree_congr fun j blk _ hb hl hk => ?_
    exact ⟨blk, h.2.2 j blk hb hl, hl, hk, rfl⟩
  · refine inTree_congr fun j blk hj hb hl hk => ?_
    exact ⟨blk, (h.2.1 j (Array.getElem?_eq_some_iff.mp hb).1 (hU j hj)).trans hb, hl, hk, rfl⟩

/-! ## Members -/

/-- Some byte of a block is not apart from `n` bytes of that block. -/
theorem ne_of_apart {b i : Nat} {o : Int} {n : Nat}
    (h : ∀ (o' : Int) (k : Nat), ApartAt (.obj b o) n (.obj i o') k) : b ≠ i := by
  intro he
  subst he
  have := h (o - 1) 2
  simp only [ApartAt, ne_eq, not_true_eq_false, false_or] at this
  omega

/-- The pointer a member holds points into `U`, when its bytes are apart from
every byte of every block outside `U`. -/
theorem ptrIn_of_apart {m : Mem} {U : Nat → Prop} {p q : Ptr} {o : Int} {n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : FieldIs m p o Ptr q) : PtrIn U q := by
  rintro b off rfl
  by_contra hn
  exact ne_of_apart (fun o' k => ha b hn o' k _ hf) rfl

section
variable {m M : Mem} {U : Nat → Prop}

/-- The block a member is read in: it is live, and the same in both. -/
theorem keeps_block (h : KeepsIn m M U) {b : Nat} {blk : Block} (hb : M.blocks[b]? = some blk)
    (hl : blk.live = true) : m.blocks[b]? = M.blocks[b]? :=
  (h.2.2 b blk hb hl).trans hb.symm

theorem addOk_live {m : Mem} {b : Nat} {off : Int} {es : Nat} {i : Int} (h : AddOk m b off es i) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true := by
  unfold AddOk at h
  split at h
  · rename_i blk hb; exact ⟨blk, hb, h.1⟩
  · exact h.elim

theorem fieldIs_of_block {m M : Mem} {b : Nat} {off o : Int} {α : Type} [CVal α] {x : α}
    (hb : M.blocks[b]? = m.blocks[b]?) (h : FieldIs m (.obj b off) o α x) :
    FieldIs M (.obj b off) o α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, -⟩ := run_add_ok_obj hq
  cases he
  exact ⟨_, by rw [run_add_local hb, hq]; rfl, by rw [run_load_local hb, hl]; rfl⟩

theorem bitsAre_same {m M : Mem} {b : Nat} {off o : Int} {shift width n : Nat}
    (hb : M.blocks[b]? = m.blocks[b]?) (h : BitsAre m (.obj b off) o shift width n) :
    BitsAre M (.obj b off) o shift width n := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, -⟩ := run_add_ok_obj hq
  cases he
  exact ⟨_, by rw [run_add_local hb, hq]; rfl, by rw [run_loadBits_local hb, hl]; rfl⟩

theorem fieldIs_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int} {α : Type} [CVal α]
    {x : α} (hf : FieldIs m p o α x) : FieldIs M p o α x := by
  obtain ⟨q, hq, -⟩ := id hf
  obtain ⟨b, off, rfl, -, hok⟩ := run_add_ok_obj hq
  exact fieldIs_of_block (h.2.1 b (addOk_lt hok) (hp b off rfl)) hf

/-- A member read in the later memory is what it was. -/
theorem fieldIs_keeps_back (h : KeepsIn m M U) {p : Ptr} {o : Int} {α : Type} [CVal α] {x : α}
    (hf : FieldIs M p o α x) : FieldIs m p o α x := by
  obtain ⟨q, hq, -⟩ := id hf
  obtain ⟨b, off, rfl, -, hok⟩ := run_add_ok_obj hq
  obtain ⟨blk, hb, hl⟩ := addOk_live hok
  exact fieldIs_of_block (keeps_block h hb hl) hf

theorem bitsAre_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int} {shift width n : Nat}
    (hf : BitsAre m p o shift width n) : BitsAre M p o shift width n := by
  obtain ⟨q, hq, -⟩ := id hf
  obtain ⟨b, off, rfl, -, hok⟩ := run_add_ok_obj hq
  exact bitsAre_same (h.2.1 b (addOk_lt hok) (hp b off rfl)) hf

theorem region_keeps (h : KeepsIn m M U) {q : Ptr} (hq : PtrIn U q) {bs : List Aeneas.Std.U8}
    (hr : Region m q bs) : Region M q bs := by
  obtain ⟨b, off, blk, rfl, hb, rest⟩ := hr
  exact ⟨b, off, blk, rfl,
    (h.2.1 b (Array.getElem?_eq_some_iff.mp hb).1 (hq b off rfl)).trans hb, rest⟩

theorem cStrField_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int}
    {s : List Aeneas.Std.U8} {n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : CStrField m p o s) : CStrField M p o s := by
  obtain ⟨q, hq, hr⟩ := hf
  exact ⟨q, fieldIs_keeps h hp hq, region_keeps h (ptrIn_of_apart ha hq) hr⟩

theorem optCStrField_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int}
    {s : Option (List Aeneas.Std.U8)} {n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : OptCStrField m p o s) : OptCStrField M p o s := by
  cases s with
  | none => exact fieldIs_keeps h hp hf
  | some s => exact cStrField_keeps h hp ha hf

theorem wholeRegion_keeps (h : KeepsIn m M U) {b : Nat} (hb : U b) {s : List Aeneas.Std.U8}
    (hr : WholeRegion m b s) : WholeRegion M b s := by
  obtain ⟨hr, hs⟩ := hr
  have hlt := region_lt hr
  refine ⟨region_keeps h (fun b' off he => by cases he; exact hb) hr, ?_⟩
  rw [blockOf_local (h.2.1 b hlt hb)]
  exact hs

theorem bytesField_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int}
    {s : List Aeneas.Std.U8} {n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : BytesField m p o s) : BytesField M p o s := by
  obtain ⟨b, hq, hr⟩ := hf
  exact ⟨b, fieldIs_keeps h hp hq, wholeRegion_keeps h (ptrIn_of_apart ha hq b 0 rfl) hr⟩

theorem bstrField_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int}
    {s : List Aeneas.Std.U8} {n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : BstrField m p o s) : BstrField M p o s := by
  obtain ⟨q, hq, hn, hr⟩ := hf
  refine ⟨q, fieldIs_keeps h hp hq, fieldIs_keeps h hp hn, ?_⟩
  exact hr.imp id (region_keeps h (ptrIn_of_apart ha hq))

theorem taLeaf_keeps (h : KeepsIn m M U) {b : Nat} (hb : U b) (hlt : b < m.blocks.size)
    (ht : TaLeaf m b) : TaLeaf M b := by
  obtain ⟨hk, hd, hc⟩ := ht
  rw [← blockOf_local (h.2.1 b hlt hb)] at hk hd
  refine ⟨hk, hd, fun i hi hl hkd q hq => ?_⟩
  have hm := h.2.2 i _ (Array.getElem?_eq_getElem hi) hl
  obtain ⟨him, he⟩ := Array.getElem?_eq_some_iff.mp hm
  have := hc i him (by rw [he]; exact hl) (by rw [he]; exact hkd) q (by rw [he]; exact hq)
  exact ⟨Nat.lt_of_lt_of_le this.1 h.1, this.2⟩

theorem ringField_keeps (h : KeepsIn m M U) {p : Ptr} (hp : PtrIn U p) {o : Int}
    {s : List Aeneas.Std.U8} {e k n : Nat}
    (ha : ∀ i, ¬ U i → ∀ (o' : Int) (k : Nat), FieldApart m p o n (.obj i o') k)
    (hf : RingField m p o s e k) : RingField M p o s e k := by
  obtain ⟨b, hq, hr⟩ := hf
  have hb := ptrIn_of_apart ha hq b 0 rfl
  have hlt := ringAt_lt hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨b, fieldIs_keeps h hp hq,
    region_keeps h (fun b' off he => by cases he; exact hb) h1, ?_, h3, h4,
    taLeaf_keeps h hb hlt h5⟩
  rw [blockOf_local (h.2.1 b hlt hb)]
  exact h2

theorem fieldApart_keeps (h : KeepsIn m M U) {p : Ptr} {o : Int} {n : Nat} {q : Ptr} {k : Nat}
    (ha : FieldApart m p o n q k) : FieldApart M p o n q k :=
  fun r hr => ha r (fieldIs_keeps_back h hr)

theorem ringApart_keeps (h : KeepsIn m M U) {p : Ptr} {o ro : Int} {n k : Nat}
    (ha : RingApart m p o n ro k) : RingApart M p o n ro k :=
  fun r q hr hq => ha r q (fieldIs_keeps_back h hr) (fieldIs_keeps_back h hq)

/-- What `talloc_free` can free it can free later, when its tree is kept. -/
theorem taTree_keeps (h : KeepsIn m M U) {b : Nat} (hU : ∀ i, InTree m b i → U i)
    (ht : TaTree m b) : TaTree M b := by
  have htree := inTree_keeps h hU
  obtain ⟨⟨blk, hb, hl, hk⟩, h1, h2⟩ := ht
  have hget : ∀ i blk', InTree M b i → M.blocks[i]? = some blk' → m.blocks[i]? = some blk' := by
    intro i blk' hi hb'
    obtain ⟨x, hx, -⟩ := inTree_block ⟨blk, hb, hl, hk⟩ ((htree i).mp hi)
    rw [← h.2.1 i (Array.getElem?_eq_some_iff.mp hx).1 (hU i ((htree i).mp hi))]
    exact hb'
  refine ⟨⟨blk, (h.2.1 b (Array.getElem?_eq_some_iff.mp hb).1 (hU b .root)).trans hb, hl, hk⟩,
    fun i j bi bj hi hj hbi hbj => h1 i j bi bj ((htree i).mp hi) ((htree j).mp hj)
      (hget i bi hi hbi) (hget j bj hj hbj), fun i x d hi hx hd => ?_⟩
  obtain ⟨hne, hdt, v, hv, hout⟩ := h2 i x d ((htree i).mp hi) (hget i x hi hx) hd
  exact ⟨hne, hdt, v,
    fieldIs_keeps h (fun b' off he => by cases he; exact hU i ((htree i).mp hi)) hv, hout⟩

end

end Equiv

namespace Equiv.KeepsTac
open Lean Elab Tactic Meta

/-- The lemma that carries a member's predicate. -/
def lemma? : Name → Option Name
  | ``Equiv.FieldIs => some ``Equiv.fieldIs_keeps
  | ``Equiv.BitsAre => some ``Equiv.bitsAre_keeps
  | ``Equiv.CStrField => some ``Equiv.cStrField_keeps
  | ``Equiv.OptCStrField => some ``Equiv.optCStrField_keeps
  | ``Equiv.BytesField => some ``Equiv.bytesField_keeps
  | ``Equiv.BstrField => some ``Equiv.bstrField_keeps
  | ``Equiv.RingField => some ``Equiv.ringField_keeps
  | _ => none

/-- The struct and the member of `∀ i, ¬ U i → ∀ o' k, FieldApart m p o n (.obj i o') k`. -/
def fieldApart? (ty : Expr) : MetaM (Option (Expr × Expr)) :=
  forallTelescope ty fun xs b => do
    unless xs.size == 4 && b.isAppOfArity ``Equiv.FieldApart 6 do return none
    return some (b.getArg! 1, b.getArg! 2)

/-- `Rel_<tag> M p v` from `h : Rel_<tag> m p v`, when `M` keeps the blocks `U` of
`m` (`hk : KeepsIn m M U`), `p` points into one of them (`hp : PtrIn U p`) and
`Apart_<tag>` keeps the struct and what its members point to apart from every
byte of every other block (`ha : ∀ i, ¬ U i → ∀ o' k, Apart_<tag> m p v (.obj i o') k`):
each member's predicate on its own, each with the facts it needs named, so
that no premise is searched for. -/
syntax "rel_keeps " ident ident term:max term:max term:max term:max : tactic
elab_rules : tactic
  | `(tactic| rel_keeps $rel $apart $hk $hp $ha $h) => do
    evalTactic (← `(tactic| (
      have ha' := $ha
      have h' := $h
      simp only [$rel:ident] at h' ⊢
      simp only [$apart:ident, imp_and, forall_and] at ha'
      casesm* _ ∧ _
      and_intros)))
    let hkE ← withMainContext do elabTerm hk none
    let kt ← withMainContext do instantiateMVars (← inferType hkE)
    unless kt.isAppOfArity ``Equiv.KeepsIn 3 do throwError "rel_keeps: no `KeepsIn`"
    let m0 := kt.getArg! 0
    for g in ← getGoals do
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        let some c := t.getAppFn.constName? | throwError "rel_keeps: {t}"
        let some lem := lemma? c | throwError "rel_keeps: no lemma for {c}"
        let args := t.getAppArgs
        let old := mkAppN t.getAppFn (args.set! 0 m0)
        let mut fact? : Option Expr := none
        let mut field? : Option Expr := none
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty == old then fact? := some d.toExpr
          let some (p, o) ← fieldApart? ty | continue
          if p == args[1]! && o == args[2]! then field? := some d.toExpr
        let some fact := fact? | throwError "rel_keeps: no fact {old}"
        let factS ← Term.exprToSyntax fact
        let lemS := mkIdent lem
        setGoals [g]
        if c == ``Equiv.FieldIs || c == ``Equiv.BitsAre then
          evalTactic (← `(tactic| exact $lemS $hk $hp $factS))
        else
          let some field := field? | throwError "rel_keeps: no apartness of the member at {args[2]!}"
          let fieldS ← Term.exprToSyntax field
          evalTactic (← `(tactic| exact $lemS $hk $hp $fieldS $factS))
    setGoals []

/-- `Own_<tag> M p v` from `h : Own_<tag> m p v`, when `M` keeps blocks of `m`
(`hk`): its parts say nothing of a memory in which a pointer is not read. -/
macro "own_keeps " rel:ident hk:term:max h:term:max : tactic => `(tactic| (
  have h' := $h
  simp only [$rel:ident] at h' ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | exact Equiv.fieldApart_keeps $hk (by assumption)
    | exact Equiv.ringApart_keeps $hk (by assumption)))

/-- A relation of a record that has only members read in the record itself
(and facts that read no memory), at the pointer `q` (`hq : PtrIn U q`). -/
macro "rec_keeps " rel:ident hk:term:max hq:term:max h:term:max : tactic => `(tactic| (
  have h' := $h
  simp only [$rel:ident] at h' ⊢
  casesm* _ ∧ _
  and_intros
  all_goals first
    | assumption
    | exact Equiv.fieldIs_keeps $hk $hq (by assumption)
    | exact Equiv.bitsAre_keeps $hk $hq (by assumption)))

/-- One member's fact out of the relation `h`. -/
macro "rel_get " rel:ident h:term:max : tactic => `(tactic| (
  have h' := $h
  simp only [$rel:ident] at h'
  casesm* _ ∧ _
  assumption))

end Equiv.KeepsTac
