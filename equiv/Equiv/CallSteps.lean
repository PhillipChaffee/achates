import Equiv.LoopTactic
/-!
Steps for a function whose work is calls, with any number of locals.

* `pop_frame`: where the function ends, the caller's memory is `Unchanged`
  from the memory after `Mem.popFrame`, whatever the number of locals.
  `Mem.popFrame` kills the locals in the order the function made them; the
  memory before it is `Unchanged` from a normal form (the caller's blocks,
  the locals pushed after them, the stores into the locals). The proof
  peels one kill, push or store at a time; `UnchangedBut` holds the locals
  that are still live.
* The sizes of three to six pushed locals compared (`eq_add_one_add_one`,
  `lt_add_one_add_one`, ...), so that a store into the first of them
  evaluates.
* `aggEta`: a local that holds a whole `bstr`, read back, is the `bstr`.
* `hcast_zero_sub_len`: minus a length passed as an `int`; `sadd_one`: C's
  `x + 1` on an `int` a callee returned.
* `bstr_arg` for a `bstr` a callee returned, passed on to another callee:
  it points into a block of an argument, which every memory since keeps
  (`IsBstr.move`), or of a C string argument (`PtrBlock`,
  `IsBstr.move_ptr`: `bstr0`'s result).
* `lit_call_step`: a call the C side makes on a static string where the
  port uses the literal's slice itself (`bstr0("utf16")` against
  `b"utf16"`); the port's `bstr0` returns such a slice unchanged
  (`bstr0_lit`).
-/
open Achates
namespace Equiv.Loop

/-- `m'` keeps the blocks of `m`, and the blocks after them are dead but
those at the indices `L`: the locals that are still to be killed. -/
def UnchangedBut (m m' : Mem) (L : List Nat) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → i ∉ L → m'.blocks[i].live = false)

theorem unchanged_of_but {m m' : Mem} (h : UnchangedBut m m' []) : Unchanged m m' :=
  ⟨h.1, h.2.1, fun i hi hk => h.2.2 i hi hk List.not_mem_nil⟩

/-- The last kill of a pop: the local `j` is dead after it. -/
theorem but_kill {m w : Mem} {bs : Array Block} {j : Nat} {L : List Nat}
    (h : UnchangedBut m { w with blocks := bs } (j :: L)) (hj : m.blocks.size ≤ j) :
    UnchangedBut m { w with blocks := bs.modify j kill } L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa only [Array.size_modify] using h1, ?_, ?_⟩
  · intro i hi
    have := h2 i hi
    simp only [Array.getElem?_modify, show ¬ j = i by omega, ↓reduceIte]
    exact this
  · intro i hi hk hL
    simp only [Array.size_modify] at hi
    show (bs.modify j kill)[i].live = false
    rw [Array.getElem_modify]
    split
    · rfl
    · exact h3 i hi hk (by simp only [List.mem_cons, not_or]; exact ⟨by omega, hL⟩)

/-- The memory after the locals' last use, from the normal form it is
`Unchanged` from. -/
theorem but_trans {m m₀ m' : Mem} {L : List Nat} (h0 : UnchangedBut m m₀ L)
    (h : Unchanged m₀ m') : UnchangedBut m m' L := by
  obtain ⟨a1, a2, a3⟩ := h0
  obtain ⟨b1, b2, b3⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have hi0 : i < m₀.blocks.size := by omega
    rw [b2 i hi0]
    have := a2 i hi
    rw [Array.getElem?_eq_getElem hi0] at this
    exact this
  · intro i hi hk hL
    by_cases hi0 : i < m₀.blocks.size
    · have h' := b2 i hi0
      rw [Array.getElem?_eq_getElem hi] at h'
      rw [Option.some.inj h']
      exact a3 i hi0 hk hL
    · exact b3 i hi (by omega)

theorem but_refl (m : Mem) (L : List Nat) : UnchangedBut m { m with blocks := m.blocks } L :=
  ⟨Nat.le_refl _, fun i h => by simp [h], fun i h h' _ => absurd h (by show ¬ i < m.blocks.size; omega)⟩

/-- A local of the normal form: a block pushed at one of the indices `L`. -/
theorem but_push {m X : Mem} {bs : Array Block} {b : Block} {L : List Nat}
    (h : UnchangedBut m { X with blocks := bs } L) (hL : bs.size ∈ L) :
    UnchangedBut m { X with blocks := bs.push b } L := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  refine ⟨by simp only [Array.size_push]; omega, ?_, ?_⟩
  · intro i hi
    have := h2 i hi
    simp only [Array.getElem?_push, show ¬ i = bs.size by omega, ↓reduceIte]
    exact this
  · intro i hi hk hi'
    simp only [Array.size_push] at hi
    show (bs.push b)[i].live = false
    rw [Array.getElem_push]
    split
    · exact h3 i (by assumption) hk hi'
    · exact absurd ((show i = bs.size by omega) ▸ hL) hi'

/-- A store into a local of the normal form. -/
theorem but_modify {m X : Mem} {bs : Array Block} {j : Nat} {f : Block → Block}
    {L : List Nat} (h : UnchangedBut m { X with blocks := bs } L) (hj : m.blocks.size ≤ j)
    (hL : j ∈ L) : UnchangedBut m { X with blocks := bs.modify j f } L := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  refine ⟨by simp only [Array.size_modify]; omega, ?_, ?_⟩
  · intro i hi
    simp only [Array.getElem?_modify, show ¬ j = i by omega, ↓reduceIte]
    exact h2 i hi
  · intro i hi hk hi'
    simp only [Array.size_modify] at hi
    show (bs.modify j f)[i].live = false
    rw [Array.getElem_modify]
    split
    · rename_i hji
      exact absurd (hji ▸ hL) hi'
    · exact h3 i hi hk hi'

/-- The sizes of a memory with three to six locals pushed, compared: a
store into one of the first locals evaluates. -/
theorem eq_add_one_add_one (a : Nat) : (a = a + 1 + 1) = False := eq_false (by omega)
theorem eq_add_one_add_one_add_one (a : Nat) : (a = a + 1 + 1 + 1) = False := eq_false (by omega)
theorem eq_add_four (a : Nat) : (a = a + 1 + 1 + 1 + 1) = False := eq_false (by omega)
theorem eq_add_five (a : Nat) : (a = a + 1 + 1 + 1 + 1 + 1) = False := eq_false (by omega)
theorem add_one_add_one_eq (a : Nat) : (a + 1 + 1 = a) = False := eq_false (by omega)
theorem add_one_add_one_add_one_eq (a : Nat) : (a + 1 + 1 + 1 = a) = False := eq_false (by omega)
theorem add_four_eq (a : Nat) : (a + 1 + 1 + 1 + 1 = a) = False := eq_false (by omega)
theorem add_five_eq (a : Nat) : (a + 1 + 1 + 1 + 1 + 1 = a) = False := eq_false (by omega)
theorem lt_add_one_add_one (a : Nat) : (a < a + 1 + 1) = True := eq_true (by omega)
theorem lt_add_one_add_one_add_one (a : Nat) : (a < a + 1 + 1 + 1) = True := eq_true (by omega)
theorem lt_add_four (a : Nat) : (a < a + 1 + 1 + 1 + 1) = True := eq_true (by omega)
theorem lt_add_five (a : Nat) : (a < a + 1 + 1 + 1 + 1 + 1) = True := eq_true (by omega)

/-- C's `x + 1` on an `int` a callee returned, as the port's `i32` `x + 1`
(`sadd_cI32` for a value that is not written `cI32 i`). -/
theorem sadd_one (x : Achates.I32) :
    Achates.SInt.add x 1 =
      if (Equiv.i32 x).bv.saddOverflow (1#i32 : Aeneas.Std.IScalar .I32).bv then
        .error (.ub (saddMsg (Equiv.i32 x)))
      else .ok (cI32 (isucc (Equiv.i32 x))) := sadd_cI32 (Equiv.i32 x)

attribute [equiv_loop] eq_add_one_add_one eq_add_one_add_one_add_one eq_add_four eq_add_five
  add_one_add_one_eq add_one_add_one_add_one_eq add_four_eq add_five_eq lt_add_one_add_one
  lt_add_one_add_one_add_one lt_add_four lt_add_five

open Lean Meta in
/-- A local that holds a whole aggregate, read back: `⟨a.bytes⟩` is `a`.
Simp takes no equation whose two sides are equal by structure eta, so this
is a `dsimproc`. -/
dsimproc [equiv_loop] aggEta (Agg.mk (Agg.bytes _)) := fun e => do
  let_expr Agg.mk b := e | return .continue
  let_expr Agg.bytes a := b | return .continue
  return .done a

end Equiv.Loop

namespace Equiv

/-- Minus a slice's length, computed as `usize` and passed as an `i32`:
what the C side computes as `-len` in `size_t` and passes as `int`
(`bstr_case_endswith`). -/
theorem hcast_zero_sub_len {α : Type} (s : Aeneas.Std.Slice α) :
    Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.core.num.Usize.wrapping_sub 0#usize (Aeneas.Std.Slice.len s)) =
      Equiv.i32 (UInt.toS 32 (UInt.neg (UInt.ofNat 64 s.val.length))) := by
  have hlen : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  have hb := (Aeneas.Std.Slice.len s).bv.isLt
  show (⟨(@HSub.hSub (BitVec System.Platform.numBits) (BitVec System.Platform.numBits) _ _
      (0#usize : Aeneas.Std.Usize).bv (Aeneas.Std.Slice.len s).bv).setWidth 32⟩ : Aeneas.Std.I32) =
    ⟨(-(BitVec.ofNat 64 s.val.length)).setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  have h0 : (0#usize : Aeneas.Std.Usize).bv.toNat = 0 := by simp
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat, hlen, h0]
  rw [hlen] at hb
  rcases System.Platform.numBits_eq with h | h <;> simp only [h] at hb ⊢ <;> omega

end Equiv

macro_rules
  | `(tactic| pop_frame) => `(tactic| (
      refine Equiv.Loop.unchanged_of_but ?_
      repeat (refine Equiv.Loop.but_kill ?_ (by omega))
      refine Equiv.Loop.but_trans ?_ (by unchanged_from_start)
      repeat (first
        | (refine Equiv.Loop.but_push ?_ ?_
           on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
             List.not_mem_nil, or_false, or_true, true_or] <;> omega))
        | (refine Equiv.Loop.but_modify ?_ ?_ ?_
           on_goal 2 => omega
           on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
             List.not_mem_nil, or_false, or_true, true_or] <;> omega)))
      exact Equiv.Loop.but_refl _ _))

/-- A `bstr` a callee returned (`hbstr`, `hblock` from `call_facts`), passed
to another callee: it points into a block of an argument of the caller's,
and the memory at the call keeps that block. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hs => assumption
      case hargs =>
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
      case f1 => loop_frame
      case f2 => loop_frame))

namespace Equiv

/-! ## A result that points into a C string argument -/

/-- The `bstr` value `r` points into the block that one of the pointers
`ps` points into: the result of a function that returns a view of a C
string argument (`bstr0`). `SameBlock` is the same fact for `bstr`
arguments. -/
def PtrBlock (ps : List Achates.Ptr) (r : Achates.Agg) : Prop :=
  ∃ b o o', Achates.Ptr.obj b o ∈ ps ∧ Achates.Agg.get Achates.Ptr r 0 = .ok (.obj b o')

theorem ptrBlock_mk {ps : List Achates.Ptr} {r : Achates.Agg} {b : Nat} {o o' : Int}
    (hm : Achates.Ptr.obj b o ∈ ps) (hr : Achates.Agg.get Achates.Ptr r 0 = .ok (.obj b o')) :
    PtrBlock ps r := ⟨b, o, o', hm, hr⟩

/-- The last of three facts apart from the first two. -/
theorem and_last3 {a b c : Prop} (h : a ∧ b) (hc : c) : a ∧ b ∧ c := ⟨h.1, h.2, hc⟩

/-- A `bstr` a callee returned from a C string, in a later memory of the
caller: as `IsBstr.move`, for a result that points into the block of a
pointer argument. -/
theorem IsBstr.move_ptr {m m1 m2 : Achates.Mem} {ps : List Achates.Ptr} {r : Achates.Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hs : PtrBlock ps r) (hr : IsBstr m1 r y)
    (hargs : ∀ p ∈ ps, ∃ s, Region m p s)
    (f1 : ∀ i, i < m.blocks.size → m1.blocks[i]? = m.blocks[i]?)
    (f2 : ∀ i, i < m.blocks.size → m2.blocks[i]? = m.blocks[i]?) : IsBstr m2 r y := by
  obtain ⟨b, o, o', hm, hrp⟩ := hs
  obtain ⟨s, b', off, blk0, he0, hb0, -⟩ := hargs _ hm
  have hlt : b' < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb0).1
  injection he0 with hb
  rw [← hb] at hlt
  obtain ⟨hsz, p, hp, hl, hR⟩ := hr
  refine ⟨hsz, p, hp, hl, ?_⟩
  have hptr : p = .obj b o' := by
    have := hp.symm.trans hrp
    injection this
  subst hptr
  obtain ⟨_, _, blk, he, hb1, rest⟩ := hR
  cases he
  exact ⟨b, o', blk, rfl, by rw [f2 b hlt, ← f1 b hlt, hb1], rest⟩

end Equiv

open Lean Elab Tactic Meta in
/-- Succeeds when the goal says which block the result points into
(`PtrBlock`). -/
elab "ptr_block_leaf" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.PtrBlock)).isSome do
    throwError "ptr_block_leaf: the goal has no `PtrBlock`"

/-- `PtrBlock`: the C side built the result's pointer member from a pointer
argument. -/
macro "ptr_block" : tactic => `(tactic| (
    refine' Equiv.ptrBlock_mk ?hm ?hr
    case hr =>
      first
        | (with_reducible exact Equiv.get_ptr_app _ _ _)
        | (with_reducible refine Equiv.get_ptr_lit ?_ _ _ _
           first | (simp only [Equiv.size_write, Array.size_replicate]; done) | assumption)
    case hm =>
      first
        | exact List.mem_singleton_self _
        | exact List.mem_cons_self ..
        | exact List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- A leaf of a theorem stated for use as a step of a caller, whose result
points into the block of a C string argument (`PtrBlock`). -/
macro_rules
  | `(tactic| leaf_any) => `(tactic| (
      ptr_block_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
        Equiv.drop_val, Equiv.subslice_val]
      refine Equiv.and_last3 ?_ ?blk
      case blk => ptr_block
      first | leaf_same_core | leaf_view_core))

/-- A `bstr` a callee returned from a C string (`hbstr`, `hblock` from
`call_facts`), passed to another callee: as the `bstr_arg` above, by
`IsBstr.move_ptr`. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      refine' Equiv.IsBstr.move_ptr (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hs => assumption
      case hargs =>
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact ⟨_, by assumption⟩
      case f1 => loop_frame
      case f2 => loop_frame))

namespace Equiv

/-- The port's `bstr0` on a slice with no NUL byte (a literal such as
`b"utf16"`) is the slice itself. -/
theorem bstr0_lit (s : Aeneas.Std.Slice Aeneas.Std.U8) (h : ∀ x ∈ s.val, x ≠ 0#u8) :
    rmpv_misc.bstr.bstr0 s = .ok s := by
  have hloop := strlen_loop_ok s s.val [] (by simp) h (by simp) (Aeneas.Std.Slice.len s)
    (Aeneas.Std.Slice.len_val s) s.val.length 0#usize (by simp)
  simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, hloop,
    Aeneas.Std.bind_ok, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by simp)]
  congr 1
  rw [Aeneas.Std.Slice.eq_iff, Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.len_val]
  simp [List.slice]

end Equiv

open Lean Elab Tactic Meta in
/-- A call the C side makes and the port does not: the C side calls a
function that has a theorem in the context on a static string (`bstr0`
on `"utf16"`), where the port uses the string's slice itself. The
theorem's Rust side, on that slice, returns the slice (`bstr0_lit`), so
the C side steps alone and the result relation names the slice. -/
elab "lit_call_step" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "lit_call_step: not an Agree goal"
  let mut c := goal.getArg! 3
  let mut r := goal.getArg! 4
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  for _ in [0:64] do
    if r.isAppOfArity ``Bind.bind 6 then r := r.getArg! 4
    else if r.isAppOfArity ``Aeneas.Std.bind 4 then r := r.getArg! 2
  unless c.isAppOfArity ``StateT.run 5 do throwError "lit_call_step: no call"
  let some cf := (c.getArg! 3).getAppFn.constName? | throwError "lit_call_step: no call"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let body := ty.getForallBody
    unless body.isAppOfArity ``Equiv.Equal 6 do continue
    let hc := body.getArg! 3
    unless hc.isLambda && hc.bindingBody!.getAppFn.constName? == some cf do continue
    -- The port makes the call here too: `call_step`'s case.
    if (body.getArg! 5).getAppFn.constName? == r.getAppFn.constName? then continue
    let h := mkIdent d.userName
    let props ← forallTelescope ty fun xs _ => xs.mapM fun x => do
      return (← inferType (← inferType x)).isProp
    let mut args : Array (TSyntax `term) := #[]
    let mut names : Array Ident := #[]
    for p in props do
      if p then
        let nm := mkIdent (Name.mkSimple s!"harg{names.size}")
        names := names.push nm
        args := args.push (← `(?$nm))
      else args := args.push (← `(_))
    let saved ← saveState
    try
      evalTactic (← `(tactic|
        refine' Equiv.agree_call (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?hy ?hk))
      for nm in names do
        evalTactic (← `(tactic| case $nm:ident => first | assumption | cstr_arg))
      evalTactic (← `(tactic| case hy => exact Equiv.bstr0_lit _ (by decide)))
      evalTactic (← `(tactic| case' hk => intro _ _ hq))
      Equiv.Loop.callTail
      return
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  throwError "lit_call_step: no theorem in the context applies"
