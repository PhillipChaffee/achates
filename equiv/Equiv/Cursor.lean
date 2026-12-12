import Equiv.Struct
import Equiv.LoopWalk
/-!
# A cursor into a C string

A C function that reads a C string through a `char **` and moves it
(`json.c`'s `eat_c (char **s, char c)`: `**s`, then `*s += 1`) has a port
that takes the string as a slice and the position as a `usize`, and gives
the position back. The statement holds the pointer `*s` as the string's
start plus the position (`FieldIs`), which the struct tier reads and
writes as it does an integer through a pointer.

The struct tier's steps for it (`struct_case`, tried before it splits a
test, so that the two sides' tests of the byte are one):
* the byte the C side reads at the cursor is the string's byte there, or
  its NUL (`walk_load`), and the port's `cstr_at` is the same byte
  (`cstr_at_eq`; the generator leaves `cstr_at` folded);
* the C side's test of that byte against a `char`, both widened to `int`,
  is the port's test of the two bytes (`sext_cI8_eq`).

Its closer (`struct_close`): the port's `pos + 1` overflows on no path,
since the string and its NUL are at most `Usize.max` bytes
(`overflow_le`), and is `pos + 1` where it does not (`add_one_toNat`).
-/
open Achates
namespace Equiv.Cursor

/-- A byte the C side read, widened to `int`, against a `char` widened
the same way: equal when the two bytes are. -/
theorem sext_cI8_eq (x : Aeneas.Std.U8) (c : Achates.I8) :
    (BitVec.signExtend 32 (Equiv.Loop.cI8 x).bv = BitVec.signExtend 32 c.bv) = (x.bv = c.bv) := by
  apply propext
  constructor
  · intro h
    have h2 := congrArg BitVec.toInt h
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)] at h2
    exact BitVec.eq_of_toInt_eq h2
  · intro h
    show BitVec.signExtend 32 x.bv = _
    rw [h]

theorem two_le_pow : 2 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

/-- The port's `pos + 1` overflows only at `usize`'s largest value. -/
theorem overflow_le {pos : Aeneas.Std.Usize}
    (h : pos.bv.uaddOverflow (1#System.Platform.numBits) = true) :
    Aeneas.Std.Usize.max ≤ pos.val := by
  have h1 : 2 ^ System.Platform.numBits ≤ pos.bv.toNat + 1 % 2 ^ System.Platform.numBits := by
    have := h
    simp only [BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_ofNat] at this
    exact this
  have h2 : 1 % 2 ^ System.Platform.numBits = 1 := Nat.mod_eq_of_lt two_le_pow
  have h3 : Aeneas.Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by
    rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def]; rfl
  show _ ≤ pos.bv.toNat
  omega

/-- The port's `pos + 1` where it does not overflow. -/
theorem add_one_toNat {pos : Aeneas.Std.Usize}
    (h : ¬pos.bv.uaddOverflow (1#System.Platform.numBits) = true) :
    (pos.bv + 1#System.Platform.numBits).toNat = pos.bv.toNat + 1 := by
  have h1 : ¬2 ^ System.Platform.numBits ≤ pos.bv.toNat + 1 % 2 ^ System.Platform.numBits := by
    have := h
    simp only [BitVec.uaddOverflow, decide_eq_true_eq, BitVec.toNat_ofNat] at this
    exact this
  have h2 : 1 % 2 ^ System.Platform.numBits = 1 := Nat.mod_eq_of_lt two_le_pow
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  show (pos.bv.toNat + 1 % 2 ^ System.Platform.numBits) % 2 ^ System.Platform.numBits =
    pos.bv.toNat + 1
  rw [h2, Nat.mod_eq_of_lt (by omega)]

end Equiv.Cursor

open Lean Elab Tactic in
/-- Every `usize` width written as the platform's (`rustCanonGoal`), so
that `omega` sees one atom for a value the two sides write two ways. -/
elab "cursor_canon" : tactic => do
  if let some g ← Equiv.rustCanonGoal (← getMainGoal) then replaceMainGoal [g]

/-- The cursor's position is at most the string's length. -/
macro "cursor_le" : tactic => `(tactic| (
    simp only [Aeneas.Std.UScalar.val, Aeneas.Std.Slice.length] at *
    omega))

/-- A path where the port's `pos + 1` overflows is impossible; elsewhere
it is `pos + 1`. -/
macro "cursor_close" : tactic => `(tactic| (
    first
      | have := Equiv.Cursor.overflow_le (by assumption)
      | have := Equiv.Cursor.add_one_toNat (by assumption)
    cursor_canon
    omega))

macro_rules | `(tactic| struct_case) => `(tactic| first
    | rw [Equiv.Loop.cstr_at_eq]
    | (rw [Equiv.Loop.walk_load ?r ?f _ ?h]
       case r => assumption
       case f => intro _ _; rfl
       case h => cursor_le)
    | simp only [Equiv.Cursor.sext_cI8_eq])

macro_rules | `(tactic| struct_close) => `(tactic| cursor_close)
