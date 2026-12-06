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
* The sizes of three or four pushed locals compared (`eq_add_one_add_one`,
  `lt_add_one_add_one`, ...), so that a store into the first of them
  evaluates.
* `aggEta`: a local that holds a whole `bstr`, read back, is the `bstr`.
* `hcast_zero_sub_len`: minus a length passed as an `int`; `sadd_one`: C's
  `x + 1` on an `int` a callee returned.
* `bstr_arg` for a `bstr` a callee returned, passed on to another callee:
  it points into a block of an argument, which every memory since keeps
  (`IsBstr.move`).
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

/-- The sizes of a memory with three or four locals pushed, compared: a
store into one of the first locals evaluates. -/
theorem eq_add_one_add_one (a : Nat) : (a = a + 1 + 1) = False := eq_false (by omega)
theorem eq_add_one_add_one_add_one (a : Nat) : (a = a + 1 + 1 + 1) = False := eq_false (by omega)
theorem add_one_add_one_eq (a : Nat) : (a + 1 + 1 = a) = False := eq_false (by omega)
theorem add_one_add_one_add_one_eq (a : Nat) : (a + 1 + 1 + 1 = a) = False := eq_false (by omega)
theorem lt_add_one_add_one (a : Nat) : (a < a + 1 + 1) = True := eq_true (by omega)
theorem lt_add_one_add_one_add_one (a : Nat) : (a < a + 1 + 1 + 1) = True := eq_true (by omega)

/-- C's `x + 1` on an `int` a callee returned, as the port's `i32` `x + 1`
(`sadd_cI32` for a value that is not written `cI32 i`). -/
theorem sadd_one (x : Achates.I32) :
    Achates.SInt.add x 1 =
      if (Equiv.i32 x).bv.saddOverflow (1#i32 : Aeneas.Std.IScalar .I32).bv then
        .error (.ub (saddMsg (Equiv.i32 x)))
      else .ok (cI32 (isucc (Equiv.i32 x))) := sadd_cI32 (Equiv.i32 x)

attribute [equiv_loop] eq_add_one_add_one eq_add_one_add_one_add_one add_one_add_one_eq
  add_one_add_one_add_one_eq lt_add_one_add_one lt_add_one_add_one_add_one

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
