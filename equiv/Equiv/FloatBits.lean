import Equiv.PrintfConv
import Achates

/-!
# A `double` by its bits

The C model's `double` is Lean's `Float`, whose bits are those it was read
from, but for a NaN: Lean has one. The port holds the bits themselves.
-/

namespace Equiv.FloatBits
open Float.Model Float.Model.UnpackedFloat

theorem sign_bits (s : BitVec 1) : (Sign.ofBitVec s).toBitVec = s := by
  revert s; decide

theorem components (b : BitVec Format.binary64.numBits) :
    packComponents Format.binary64 (Sign.ofBitVec (unpackSign b)) (unpackExponent b)
      (unpackMantissa b) = b := by
  unfold packComponents
  rw [sign_bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 52
  · simp [h1]
  · by_cases h2 : i < 63
    · simp [h1, show i - 52 < 11 by omega, show 52 + (i - 52) = i by omega]
    · have : i = 63 := by
        have : i < 64 := hi
        omega
      subst this
      simp
      exact (BitVec.getLsbD_eq_getElem _).symm ▸ rfl

/-- A NaN: the exponent's bits are all set and some of the mantissa's. -/
def IsNaN (b : BitVec Format.binary64.numBits) : Prop :=
  unpackExponent b = -1#_ ∧ unpackMantissa b ≠ 0#_

theorem pack_unpack {b : BitVec Format.binary64.numBits} (h : ¬ IsNaN b) :
    UnpackedFloat.pack Format.binary64 (UnpackedFloat.unpack Format.binary64 b) = b := by
  have hc := components b
  have hm : (unpackMantissa b).toNat < 2 ^ 52 := (unpackMantissa b).isLt
  have he : (unpackExponent b).toNat < 2 ^ 11 := (unpackExponent b).isLt
  have hb : (Format.binary64.exponentBias : Int) = 1023 := rfl
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · rename_i h1
    split
    · rename_i h2
      rw [h1, h2] at hc
      exact hc
    · rename_i h2
      exact (h ⟨h1, h2⟩).elim
  · rename_i h1
    have hlt : (unpackExponent b).toNat < 2047 := by
      refine Nat.lt_of_le_of_ne (by omega) fun e => h1 ?_
      exact BitVec.eq_of_toNat_eq e
    split
    · rename_i h2
      split
      · rename_i h3
        rw [h2, h3] at hc
        exact hc
      · rename_i h3
        have hl : (unpackMantissa b).toNat.log2 < 52 := by
          refine (Nat.log2_lt fun e => h3 (BitVec.eq_of_toNat_eq e)).mpr hm
        unfold UnpackedFloat.pack
        dsimp only
        rw [ite_eq_right, ite_eq_right]
        · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h2]
          exact hc
        · show ¬ _ + 1 = 1 + 52
          omega
        · rw [h2, hb]
          decide
    · rename_i h2
      have hn : (1#1 ++ unpackMantissa b).toNat = 2 ^ 52 + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append, Nat.shiftLeft_eq]
        show 1 * 2 ^ 52 ||| _ = _
        rw [Nat.one_mul]
        have := Nat.two_pow_add_eq_or_of_lt hm 1
        rw [Nat.mul_one] at this
        exact this.symm
      have hl : (1#1 ++ unpackMantissa b).toNat.log2 = 52 := by
        rw [hn, Nat.log2_eq_iff (by omega)]
        omega
      have hx : ((((unpackExponent b).toNat : Int) - ((Format.binary64.exponentBias : Int) +
          (Format.binary64.mantissaBitsWithoutImplicit : Int))) + Format.binary64.exponentBias +
          Format.binary64.mantissaBitsWithoutImplicit).toNat = (unpackExponent b).toNat := by
        omega
      unfold UnpackedFloat.pack
      dsimp only
      rw [hx, ite_eq_right, ite_eq_left]
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hn]
        have : BitVec.ofNat Format.binary64.mantissaBitsWithoutImplicit
            (2 ^ 52 + (unpackMantissa b).toNat) = unpackMantissa b := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          show (2 ^ 52 + (unpackMantissa b).toNat) % 2 ^ 52 = _
          omega
        rw [this]
        exact hc
      · rw [hl]; rfl
      · show ¬ 2 ^ 11 ≤ _
        omega

theorem unpack_nan {b : BitVec Format.binary64.numBits} (h : IsNaN b) :
    UnpackedFloat.unpack Format.binary64 b = .notANumber := by
  unfold UnpackedFloat.unpack
  dsimp only
  rw [ite_eq_left h.1, ite_eq_right h.2]

theorem toBits_ofBits {a : UInt64} (h : ¬ IsNaN a.toBitVec) : (Float.ofBits a).toBits = a := by
  show UInt64.ofBitVec (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.unpack Format.binary64 a.toBitVec)) = a
  rw [pack_unpack h]

theorem toBits_nan {a : UInt64} (h : IsNaN a.toBitVec) :
    (Float.ofBits a).toBits = 0x7ff8000000000000 := by
  show UInt64.ofBitVec (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.unpack Format.binary64 a.toBitVec)) = _
  rw [unpack_nan h]
  decide +kernel

theorem isFinite_ofBits (a : UInt64) : (Float.ofBits a).isFinite =
    !decide (unpackExponent (spec := Format.binary64) a.toBitVec = -1#_) := by
  show (UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64
    (UnpackedFloat.unpack Format.binary64 a.toBitVec))).isFinite = _
  by_cases h : IsNaN a.toBitVec
  · rw [unpack_nan h, decide_eq_true h.1]
    decide +kernel
  · rw [pack_unpack h]
    unfold UnpackedFloat.unpack
    dsimp only
    by_cases h1 : unpackExponent (spec := Format.binary64) a.toBitVec = -1#_
    · rw [ite_eq_left h1, decide_eq_true h1]
      split <;> rfl
    · rw [ite_eq_right h1, decide_eq_false h1]
      split
      · split <;> rfl
      · rfl

theorem exponent_nat (b : BitVec Format.binary64.numBits) :
    unpackExponent b = -1#_ ↔ b.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := by
  rw [← BitVec.toNat_inj, unpackExponent, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rfl

theorem mantissa_nat (b : BitVec Format.binary64.numBits) :
    unpackMantissa b = 0#_ ↔ b.toNat % 2 ^ 52 = 0 := by
  rw [← BitVec.toNat_inj, unpackMantissa, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rfl

/-! ## Against the port's bits -/

open Aeneas Aeneas.Std Result rmpv_misc

theorem ofNat_bits (x : U64) : (UInt64.ofNat x.val).toBitVec.toNat = x.val := by
  have : x.val < 2 ^ 64 := x.bv.isLt
  show x.val % 2 ^ 64 = _
  omega

theorem and_inf (n : Nat) : n &&& 9218868437227405312 = n / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 := by
  rw [show 9218868437227405312 = (2 ^ 11 - 1) <<< 52 by decide, ← Nat.shiftLeft_eq,
    ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : 52 ≤ i
  · simp [h, show 52 + (i - 52) = i by omega]
  · simp [h]

theorem finite_iff (x : U64) : ((x &&& clib.INF_BITS) != clib.INF_BITS) =
    (Float.ofBits (UInt64.ofNat x.val)).isFinite := by
  have hv : (clib.INF_BITS : U64).val = 9218868437227405312 := by
    unfold clib.INF_BITS; rfl
  rw [isFinite_ofBits]
  have he : (x &&& clib.INF_BITS) = clib.INF_BITS ↔
      unpackExponent (spec := Format.binary64) (UInt64.ofNat x.val).toBitVec = -1#_ := by
    rw [exponent_nat, ofNat_bits]
    constructor
    · intro h
      have := congrArg UScalar.val h
      rw [UScalar.val_and, hv, and_inf] at this
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hv, and_inf]
      omega
  by_cases h : (x &&& clib.INF_BITS) = clib.INF_BITS
  · rw [decide_eq_true (he.mp h), h]
    simp
  · rw [decide_eq_false (mt he.mpr h)]
    simpa using h

theorem nan_text {x y : U64} (hx : 9218868437227405312 < x.val) (hx' : x.val < 2 ^ 63)
    (hy : 9218868437227405312 < y.val) (hy' : y.val < 2 ^ 63) :
    cfloat.format_f x = cfloat.format_f y := by
  obtain ⟨sb, hsb, hsv⟩ : ∃ sb, cfloat.SIGN_BIT = .ok sb ∧ sb.val = 2 ^ 63 := by
    unfold cfloat.SIGN_BIT
    exact ⟨_, rfl, rfl⟩
  have hv : (cfloat.INF_BITS : U64).val = 9218868437227405312 := by
    unfold cfloat.INF_BITS; rfl
  have key : ∀ z : U64, 9218868437227405312 < z.val → z.val < 2 ^ 63 →
      cfloat.format_f z = alloc.vec.Vec.extend_from_slice core.clone.CloneU8
        (alloc.vec.Vec.new U8) (Array.to_slice (Array.make 3#usize [110#u8, 97#u8, 110#u8])) := by
    intro z h1 h2
    have e1 : z &&& sb = 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hsv, Nat.and_two_pow]
      simp [Nat.testBit_lt_two_pow h2]
    have e2 : z &&& ~~~ sb = z := by
      apply UScalar.eq_of_val_eq
      have hn : (~~~ sb).val = 2 ^ 63 - 1 := by
        have : (~~~ sb).bv = ~~~ sb.bv := rfl
        show (~~~ sb).bv.toNat = _
        rw [this, BitVec.toNat_not]
        show 2 ^ 64 - 1 - sb.val = _
        rw [hsv]
        decide
      rw [UScalar.val_and, hn, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have e3 : ¬ z = cfloat.INF_BITS := fun e => by rw [e, hv] at h1; omega
    have e4 : z > cfloat.INF_BITS := by show cfloat.INF_BITS.val < z.val; omega
    unfold cfloat.format_f
    rw [hsb]
    simp only [lift, bind_ok, e1, e2, e3, e4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [key x hx hx', key y hy hy']

/-- The text of a `double` that is no NaN with its sign set, from what the
C model holds for it. -/
theorem double_text {x : U64} (hx : ¬ 0xfff0000000000000 < x.val) :
    ∃ y : U64, (Float.ofBits (UInt64.ofNat x.val)).toBits.toNat = y.val ∧
      cfloat.format_f y = cfloat.format_f x := by
  by_cases h : IsNaN (UInt64.ofNat x.val).toBitVec
  · refine ⟨0x7ff8000000000000#u64, by rw [toBits_nan h]; rfl, ?_⟩
    have h1 := (exponent_nat _).mp h.1
    have h2 := mt (mantissa_nat _).mpr h.2
    rw [ofNat_bits] at h1 h2
    have : x.val < 2 ^ 64 := x.bv.isLt
    exact nan_text (by decide) (by decide) (by omega) (by omega)
  · refine ⟨x, ?_, rfl⟩
    rw [toBits_ofBits h]
    exact ofNat_bits x

end Equiv.FloatBits
