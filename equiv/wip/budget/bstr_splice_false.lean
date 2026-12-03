import Equiv.Tactic
import Equiv.Lemmas
import Misc
import MiscRec
/-!
`bstr_splice` as `achates equiv` states it is false. This file proves the
negation of the generated statement, by one input.

The input: a live block of one byte, viewed as a `bstr` of length 1, with
`start = 5` and `end = 7`. The C side clamps `end` to 1, then to `start`,
and computes `str.start + 5`: four bytes past the end of a one-byte object,
which C17 6.5.6p8 leaves undefined and `Ptr.add` reports. The port tests
`start > len` first and returns the empty slice at the end (its comment
says so: "The C forms `str.start + start` beyond the buffer here"). So the
C side stops and the port returns, which `Agree` does not allow.

The two sides agree whenever `start`, after the C side's adjustments, is at
most the length, and also when the block happens to extend far enough past
the view.
-/
open Achates

namespace Equiv.Cex
/-- One live block holding the byte `A`. -/
def cexMem : Mem := { blocks := #[{ data := #[.byte 65], align := 1, kind := .malloc }] }
/-- The `bstr` value `{ start = block 0, len = 1 }`. -/
def cexStr : Agg := ⟨CVal.encode (Ptr.obj 0 0) ++ CVal.encode (1 : U64)⟩
/-- The slice the `bstr` is a view of. -/
def cexSlice : Aeneas.Std.Slice Aeneas.Std.U8 := .from [65#u8] (by scalar_tac)

/-- The input meets the theorem's hypothesis. -/
theorem cex_isBstr : Equiv.IsBstr cexMem cexStr cexSlice := by
  refine ⟨by decide, .obj 0 0, by rfl, by rfl, ?_⟩
  refine ⟨0, 0, _, rfl, rfl, rfl, by decide, by simp [cexSlice, cexMem], ?_⟩
  intro i h
  simp [cexSlice] at h
  subst h
  rfl

/-- The C side stops with undefined behaviour, for every fuel. -/
theorem cex_c (fuel : Nat) : ∃ e, (Misc.Misc.Bstr_c.bstr_splice fuel cexStr 5 7).run cexMem = .error (.ub e) :=
  ⟨_, rfl⟩

theorem i32_5 : Equiv.i32 5 = 5#i32 := by rfl
theorem i32_7 : Equiv.i32 7 = 7#i32 := by rfl
theorem cex_len : cexSlice.len = 1#usize := by
  simp [cexSlice, Aeneas.Std.Slice.len]; rfl

/-- The port returns. -/
theorem cex_rust : ∃ y, rmpv_misc.bstr.bstr_splice cexSlice (Equiv.i32 5) (Equiv.i32 7) = .ok y := by
  rw [i32_5, i32_7]
  simp [rmpv_misc.bstr.bstr_splice, cex_len, Aeneas.Std.lift, Aeneas.Std.IScalar.hcast, Aeneas.Std.UScalar.hcast,
    Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  have h5 : (BitVec.signExtend System.Platform.numBits 5#32).toNat = 5 := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hv : cexSlice.val = [65#u8] := by simp [cexSlice]
  simp [Aeneas.Std.UScalar.val, h5, hv]
  split <;> simp only [Aeneas.Std.bind_ok] <;> split <;> simp only [Aeneas.Std.bind_ok] <;> exact ⟨_, rfl⟩

/-- `bstr_splice` as generated is false: on a one-byte block viewed as a
one-byte `bstr`, with `start = 5`, the C side forms `str.start + 5`, four
bytes past the end of the object (undefined), and the port returns the
empty slice at the end. -/
theorem bstr_splice_false :
    ¬ ∀ (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8)
      (_ : Equiv.IsBstr m str s_str) (start : Achates.I32) (v_end : Achates.I32),
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_splice fuel str start v_end) m
      (rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)) := by
  intro h
  obtain ⟨n, hn⟩ := h cexMem cexStr cexSlice cex_isBstr 5 7
  obtain ⟨e, he⟩ := cex_c n
  obtain ⟨y, hy⟩ := cex_rust
  rcases hn n (Nat.le_refl n) with ⟨a, m', hc, -⟩ | ⟨e', -, -, f, hf⟩
  · rw [he] at hc; cases hc
  · rw [hy] at hf; exact Aeneas.Std.ok_not_fail hf

end Equiv.Cex
#print axioms Equiv.Cex.bstr_splice_false

