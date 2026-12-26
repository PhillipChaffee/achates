import Equiv.Image

/-! # Images of 64 bit numbers without a sign

The rest of `Equiv.Image`'s simp set `img`, for the C functions that
compare and subtract file positions as `uint64_t`. -/

open Achates
namespace Equiv

variable {x y : Aeneas.Std.I64} {a b : Aeneas.Std.U64}

@[img] theorem img_i64_u64 : SInt.toU 64 (imI64 x) = imU64 (Aeneas.Std.IScalar.hcast .U64 x) := rfl
@[img] theorem img_u64_i64 : UInt.toS 64 (imU64 a) = imI64 (Aeneas.Std.UScalar.hcast .I64 a) := rfl
@[img] theorem img_sub64 : imU64 a - imU64 b = imU64 (Aeneas.Std.core.num.U64.wrapping_sub a b) := rfl
@[img] theorem img_lt64 : (imU64 a < imU64 b) = (a < b) := rfl
@[img] theorem img_le64 : (imU64 a ≤ imU64 b) = (a ≤ b) := rfl
@[img] theorem img_gt64 : (imU64 a > imU64 b) = (a > b) := rfl
@[img] theorem img_ge64 : (imU64 a ≥ imU64 b) = (a ≥ b) := rfl
@[img] theorem img_eq64 : (imU64 a = imU64 b) = (a = b) := by
  simp only [imU64, UInt.mk.injEq]
  exact propext ⟨fun h => Aeneas.Std.UScalar.eq_of_val_eq (congrArg BitVec.toNat h), fun h => by rw [h]⟩
@[img] theorem img_beq64 : (imU64 a == imU64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, img_eq64]

end Equiv
