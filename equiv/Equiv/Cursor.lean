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

The struct tier's step for it (`struct_step`, tried after its own steps):
* the byte the C side reads at the cursor is the string's byte there, or
  its NUL (`walk_load`), and the port's `cstr_at` is the same byte
  (`cstr_at_eq`; the generator leaves `cstr_at` folded);
* the C side's test of that byte against a `char`, both widened to `int`,
  is the port's test of the two bytes (`sext_cI8_eq`);
* a path where the port's `pos + 1` overflows is impossible: the string
  and its NUL are fewer than 2^64 bytes (`cursor_arith`).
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

end Equiv.Cursor

/-- The bounds of a cursor: its position, the string's length, and the
port's overflow test, as `omega` reads them. -/
macro "cursor_arith" : tactic => `(tactic| (
    simp only [Aeneas.Std.UScalar.val, Aeneas.Std.Slice.length, BitVec.uaddOverflow,
      decide_eq_true_eq, Aeneas.Std.UScalarTy.numBits, System.Platform.numBits_eq] at *
    omega))

macro_rules | `(tactic| struct_step) => `(tactic| first
    | rw [Equiv.Loop.cstr_at_eq]
    | (rw [Equiv.Loop.walk_load ?r ?f _ ?h]
       case r => assumption
       case f => intro _ _; rfl
       case h => cursor_arith)
    | rw [Equiv.Cursor.sext_cI8_eq]
    | (exfalso; cursor_arith))
