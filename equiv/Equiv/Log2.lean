import Equiv.Basic
/-!
`__builtin_clz` against Rust's `leading_zeros`.

The C model writes `__builtin_clz v` as `31 - Nat.log2 v` (undefined at 0);
Aeneas writes `u32::leading_zeros` as `BitVec.leadingZeros`, which is
`32 - Nat.log 2 v - 1`, and 32 at 0. `bvk` turns both into natural numbers
by its `bitvec_to_nat` lemmas, so these lemmas join that set: the port's
count becomes the C model's expression, and `Nat.log2` of a `w`-bit value
becomes `min (log2Of x) (w - 1)`, which tells `omega` the bound
`log2 < w` that the two sides' subtractions need.
-/
namespace Equiv
open Aeneas.Std

/-- `Nat.log2` of a bit-vector's value, under a name the rewriting below
does not match again. -/
def log2Of {w : Nat} (x : BitVec w) : Nat := Nat.log2 x.toNat

/-- `Nat.log2` of a `w`-bit value is below `w`. -/
@[bitvec_to_nat] theorem log2_toNat {w : Nat} (x : BitVec w) :
    Nat.log2 x.toNat = min (log2Of x) (w - 1) := by
  have h : Nat.log2 x.toNat ≤ w - 1 := by
    by_cases h0 : x.toNat = 0
    · simp [h0]
    · have := (Nat.log2_lt h0).2 x.isLt
      omega
  unfold log2Of
  omega

/-- Aeneas's count of leading zeros, as a natural number. -/
theorem leadingZeros_eq {w : Nat} (x : BitVec w) :
    BitVec.leadingZeros x = if x.toNat = 0 then w else w - 1 - Nat.log2 x.toNat := by
  unfold BitVec.leadingZeros
  rw [Nat.log2_eq_log_two]
  by_cases h : x.toNat = 0
  · simp [h, BitVec.toNat_eq]
  · have : x ≠ 0 := fun e => h (by simp [e])
    simp only [this, h, ↓reduceIte]
    omega

/-- Written with `UScalar.bv`, not the abbreviation `U32.bv`, so that `simp`
reduces it on a literal scalar (`UScalar.bv (UScalar.mk v)` is `v`), and with
the width 32 itself, not `UScalarTy.U32.numBits`, which `omega` would take
for an unknown. -/
@[bitvec_to_nat] theorem u32_leading_zeros_toNat (x : U32) :
    (UScalar.bv (core.num.U32.leading_zeros x)).toNat =
      if @BitVec.toNat 32 (UScalar.bv x) = 0 then 32
      else 31 - Nat.log2 (@BitVec.toNat 32 (UScalar.bv x)) := by
  have h := leadingZeros_eq (w := 32) (UScalar.bv x)
  have hle : BitVec.leadingZeros (UScalar.bv x) ≤ 32 := by rw [h]; split <;> omega
  change (BitVec.ofNat 32 (BitVec.leadingZeros (UScalar.bv x))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h]

end Equiv
