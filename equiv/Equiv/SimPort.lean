import Equiv.SimTactic
import Equiv.LoopTactic

/-!
# The port's values and tests next to the C side's

A script takes an `if` of both sides with one rule (`sim_if`), for which
it needs that the two conditions say the same, and passes a value of the
port's on as the C side's. The facts are here, each about one test or one
conversion as the two translators write it, for any value: an `int`
against another, a `size_t` length against a constant or an index, a
`size_t` sum or half, a byte or a record read at an index.
-/

namespace Equiv
open Achates

/-! ## Tests on `int`s -/

theorem i32_neg_test (a : I32) : decide (a < (0 : I32)) = true ↔ i32 a < 0#i32 :=
  decide_eq_true_iff.trans (i32_neg_iff a).symm

theorem i32_lt_test (a b : I32) : decide (a < b) = true ↔ i32 a < i32 b :=
  decide_eq_true_iff.trans Iff.rfl

theorem i32_gt_test (a b : I32) : decide (a > b) = true ↔ i32 a > i32 b :=
  decide_eq_true_iff.trans Iff.rfl

theorem i32_le_test (a b : I32) : decide (a ≤ b) = true ↔ i32 a ≤ i32 b :=
  decide_eq_true_iff.trans Iff.rfl

theorem i32_ge_test (a b : I32) : decide (a ≥ b) = true ↔ i32 a ≥ i32 b :=
  decide_eq_true_iff.trans Iff.rfl

/-- `while (a < b)`: C leaves the loop on the negated test. -/
theorem i32_not_lt_test (a b : I32) : (!decide (a < b)) = true ↔ ¬ i32 a < i32 b := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-! ## Tests on lengths -/

theorem uint64_toNat {k : Nat} (h : k < 2 ^ 64) : (UInt.ofNat 64 k).toNat = k := by
  show (BitVec.ofNat 64 k).toNat = k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem uint64_eq_zero {k : Nat} (h : k < 2 ^ 64) : (UInt.ofNat 64 k != 0) = !decide (k = 0) := by
  rw [uofNat_bne_zero, Nat.mod_eq_of_lt h]

/-- `while (s.len)`: C leaves the loop on the negated test. -/
theorem len_zero_test {k : Nat} (h : k < 2 ^ 64) : (!(UInt.ofNat 64 k != 0)) = true ↔ k = 0 := by
  rw [uint64_eq_zero h, Bool.not_not, decide_eq_true_iff]

/-- The C side's test of a length against 0. -/
theorem len_test {k : Nat} (h : k < 2 ^ 64) :
    (UInt.ofNat 64 k == SInt.toU 64 (0 : I32)) = decide (k = 0) := by
  have h0 : SInt.toU 64 (0 : I32) = (⟨0#64⟩ : U64) := by decide
  rw [h0]
  show decide ((⟨BitVec.ofNat 64 k⟩ : U64) = ⟨0#64⟩) = decide (k = 0)
  congr 1
  rw [c_ueq]
  refine propext ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- `s.len < c` for a constant `c`. -/
theorem len_lt_test {s : Aeneas.Std.Slice Aeneas.Std.U8} {c : I32} {u : Aeneas.Std.Usize}
    (h : (SInt.toU 64 c).toNat = u.val) :
    decide (UInt.ofNat 64 s.length < SInt.toU 64 c) = true ↔ Aeneas.Std.Slice.len s < u := by
  rw [decide_eq_true_iff]
  show (UInt.ofNat 64 s.length).toNat < (SInt.toU 64 c).toNat ↔ (Aeneas.Std.Slice.len s).val < u.val
  rw [uint64_toNat (length_lt s), h, Loop.slice_len_val]

/-- `i >= s.len` for an `int` index that is not negative. -/
theorem index_ge_test (s : Aeneas.Std.Slice Aeneas.Std.U8) {n : I32} (h : 0 ≤ SInt.toInt n) :
    decide (SInt.toU 64 n ≥ UInt.ofNat 64 s.length) = true ↔
      Aeneas.Std.IScalar.hcast .Usize (i32 n) ≥ Aeneas.Std.Slice.len s := by
  have h1 : SInt.toU 64 n = UInt.ofNat 64 (SInt.toInt n).toNat := Loop.toU64_cI32 (i32 n) h
  have h2 := Loop.hcast_usize (i32 n) h
  have h3 : (SInt.toInt n).toNat < 2 ^ 64 := by
    have := (i32 n).hmax
    have h4 : (i32 n).val = SInt.toInt n := rfl
    simp only [Aeneas.Std.IScalarTy.numBits] at this
    omega
  rw [decide_eq_true_iff, h1, h2]
  show (UInt.ofNat 64 s.length).toNat ≤ (UInt.ofNat 64 (SInt.toInt n).toNat).toNat ↔
    (Aeneas.Std.Slice.len s).val ≤ (Aeneas.Std.UScalar.ofNatCore _ _).val
  rw [uint64_toNat (length_lt s), uint64_toNat h3, Aeneas.Std.UScalar.ofNatCore_val_eq,
    Loop.slice_len_val]
  exact Iff.rfl

/-! ## A `usize` as a `size_t` -/

theorem usize_bits : 32 ≤ Aeneas.Std.UScalarTy.numBits .Usize := by
  show 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

theorem usize_lt (a : Aeneas.Std.Usize) : a.val < 2 ^ 64 := by
  have h1 : a.val < 2 ^ Aeneas.Std.UScalarTy.numBits .Usize := a.hmax
  have h2 : Aeneas.Std.UScalarTy.numBits .Usize ≤ 64 := by
    show System.Platform.numBits ≤ 64
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)

/-- `while (a < b)`: C leaves the loop on the negated test. -/
theorem usize_not_lt_test (a b : Aeneas.Std.Usize) :
    (!decide (UInt.ofNat 64 a.val < UInt.ofNat 64 b.val)) = true ↔ ¬ a < b := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  show ¬ (UInt.ofNat 64 a.val).toNat < (UInt.ofNat 64 b.val).toNat ↔ ¬ a.val < b.val
  rw [uint64_toNat (usize_lt a), uint64_toNat (usize_lt b)]

/-- A sum below `2^32` fits a `usize`. -/
theorem usize_add {a b : Aeneas.Std.Usize} (h : a.val + b.val < 2 ^ 32) :
    ∃ c : Aeneas.Std.Usize, (a + b : Aeneas.Std.Result Aeneas.Std.Usize) = .ok c ∧
      c.val = a.val + b.val := by
  refine spec_exists (Aeneas.Std.UScalar.add_spec ?_)
  rw [Aeneas.Std.UScalar.max_def]
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) usize_bits
  omega

/-- `n + 1` on a `size_t`, with C's `1` an `int`. -/
theorem count_succ (k : Nat) : UInt.ofNat 64 k + SInt.toU 64 (1 : I32) = UInt.ofNat 64 (k + 1) := by
  have h1 : SInt.toU 64 (1 : I32) = UInt.ofNat 64 1 := by decide
  rw [h1]
  exact congrArg UInt.mk (BitVec.ofNat_add k 1).symm

theorem uint64_half {k : Nat} (h : k < 2 ^ 64) :
    UInt.div (UInt.ofNat 64 k) (SInt.toU 64 (2 : I32)) = .ok (UInt.ofNat 64 (k / 2)) := by
  have h2 : (SInt.toU 64 (2 : I32)).toNat = 2 := by decide
  unfold UInt.div
  rw [ite_eq_right (by rw [h2]; decide), uint64_toNat h, h2]
  rfl

/-- `(lo + up) / 2`, the middle of a range of a table of `c` entries. -/
theorem mid_ok {lo up : Aeneas.Std.Usize} {c : Nat} (hlt : lo.val < up.val) (hc : up.val ≤ c)
    (hc' : c < 2 ^ 31) :
    ∃ i idx : Aeneas.Std.Usize, (lo + up : Aeneas.Std.Result Aeneas.Std.Usize) = .ok i ∧
      (i / 2#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok idx ∧ lo.val ≤ idx.val ∧
      idx.val < up.val ∧ UInt.div (UInt.ofNat 64 lo.val + UInt.ofNat 64 up.val)
        (SInt.toU 64 (2 : I32)) = .ok (UInt.ofNat 64 idx.val) := by
  obtain ⟨i, hi, hiv⟩ := usize_add (a := lo) (b := up) (by omega)
  obtain ⟨idx, hidx, hv⟩ := Aeneas.Std.UScalar.div_spec i (y := 2#usize) (by decide)
  have hv' : idx.val = (lo.val + up.val) / 2 := by
    rw [← hiv]
    exact hv
  refine ⟨i, idx, hi, hidx, by omega, by omega, ?_⟩
  have hadd : UInt.ofNat 64 lo.val + UInt.ofNat 64 up.val = UInt.ofNat 64 (lo.val + up.val) :=
    congrArg UInt.mk (BitVec.ofNat_add _ _).symm
  rw [hadd, uint64_half (by omega), hv']

/-! ## Slices and arrays -/

/-- `&s[..d]` with `d` in range. -/
theorem index_to_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (d : Aeneas.Std.Usize)
    (h : d.val ≤ s.val.length) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
      { «end» := d } = .ok y ∧ y.val = s.val.take d.val := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left h]
  exact ⟨_, rfl, by rw [Aeneas.Std.Slice.from_val]; simp [List.slice]⟩

/-- `a[i]` of an array. -/
theorem array_index_ok {α : Type} {n i : Aeneas.Std.Usize} {a : Aeneas.Std.Array α n} {x : α}
    (h : a.val[i.val]? = some x) : Aeneas.Std.Array.index_usize a i = .ok x := by
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, h]

/-- `&a[..n as usize]` of a byte array, for a byte `n` in range. -/
theorem array_prefix {k : Aeneas.Std.Usize} (a : Aeneas.Std.Array Aeneas.Std.U8 k)
    (n : Aeneas.Std.U8) (h : n.val ≤ a.val.length) :
    ∃ y, Aeneas.Std.core.array.Array.index (Aeneas.Std.core.ops.index.IndexSlice
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8)) a
      { «end» := Aeneas.Std.UScalar.cast .Usize n } = .ok y ∧ y.val = a.val.take n.val := by
  have hn : (Aeneas.Std.UScalar.cast .Usize n).val = n.val := Aeneas.Std.U8.cast_Usize_val_eq n
  obtain ⟨y, hy, hv⟩ := index_to_ok (Aeneas.Std.Array.to_slice a) (Aeneas.Std.UScalar.cast .Usize n)
    (by rw [hn, Aeneas.Std.Array.val_to_slice]; exact h)
  exact ⟨y, hy, by rw [hv, hn, Aeneas.Std.Array.val_to_slice]⟩

theorem len_to_slice {α : Type} {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) :
    Aeneas.Std.Slice.len (Aeneas.Std.Array.to_slice a) = n := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  rw [Loop.slice_len_val, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.length_eq]

/-! ## Bytes -/

/-- `s[i]` for an index known to be `k`. -/
theorem index_at {s : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize} {k : Nat}
    (hi : i.val = k) (hk : k < s.val.length) :
    Aeneas.Std.Slice.index_usize s i = .ok s.val[k] := by
  subst hi
  exact index_ok s i hk

/-- The port's index made of an `int` that is not negative. -/
theorem hcast_index {n : I32} (h : 0 ≤ SInt.toInt n) :
    (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val = (SInt.toInt n).toNat := by
  rw [Loop.hcast_usize (i32 n) h, Aeneas.Std.UScalar.ofNatCore_val_eq]
  rfl

/-- `(b & x) != y` on a byte as an `int`. -/
theorem band_ne_test (b : Aeneas.Std.U8) (x y : I32) :
    ((SInt.band (UInt.toS 32 (Loop.cU8 b)) x) != y) = true ↔
      ((Aeneas.Std.UScalar.hcast .I32 b &&& i32 x) != i32 y) = true := by
  rw [bne_iff_ne, bne_iff_ne]
  exact not_congr ⟨fun h => by rw [← h]; rfl, fun h => by
    have h1 : i32 (SInt.band (UInt.toS 32 (Loop.cU8 b)) x) = i32 y := h
    have h2 := congrArg Aeneas.Std.IScalar.bv h1
    cases y
    exact congrArg SInt.mk h2⟩

/-! ## A length in 32 bits -/

theorem setWidth_signExtend_self {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (x.signExtend v).setWidth w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < v by omega]

/-- `-(b - n)` computed in more than 32 bits, cut to 32. -/
theorem low_neg_sub {v : Nat} (h : 32 ≤ v) (b : BitVec 32) (n : Nat) :
    (-(b.signExtend v - BitVec.ofNat v n)).setWidth 32 = -(b - BitVec.ofNat 32 n) := by
  rw [BitVec.setWidth_neg_of_le h, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h,
    BitVec.setWidth_neg_of_le h, setWidth_signExtend_self h, BitVec.setWidth_ofNat_of_le h,
    ← BitVec.sub_eq_add_neg]

/-- `-(b - s.len)` returned as an `int`: C computes it in `size_t`, the port
in `usize`. -/
theorem neg_missing (b : I32) (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.Usize.wrapping_sub 0#usize
        (Aeneas.Std.core.num.Usize.wrapping_sub (Aeneas.Std.IScalar.hcast .Usize (i32 b))
          (Aeneas.Std.Slice.len s))) =
      i32 (UInt.toS 32 (UInt.neg (SInt.toU 64 b - UInt.ofNat 64 s.length))) := by
  have hl : (Aeneas.Std.Slice.len s).bv = BitVec.ofNat _ s.length :=
    (Aeneas.Std.Usize.BitVec_ofNat_val _).symm.trans
      (congrArg (BitVec.ofNat _) (Loop.slice_len_val s))
  show (⟨((0#_ : BitVec _) - (b.bv.signExtend _ - (Aeneas.Std.Slice.len s).bv)).setWidth 32⟩ :
    Aeneas.Std.I32) = ⟨(-(b.bv.signExtend 64 - BitVec.ofNat 64 s.length)).setWidth 32⟩
  rw [hl, BitVec.zero_sub]
  congr 1
  exact (low_neg_sub usize_bits _ _).trans (low_neg_sub (by decide) _ _).symm

/-- The number of bytes missing is not 0 where an index below `b` is not in
the slice. -/
theorem neg_missing_ne {b n : I32} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h0 : 0 ≤ SInt.toInt n)
    (h1 : s.length ≤ (SInt.toInt n).toNat) (h2 : SInt.toInt n < SInt.toInt b) :
    i32 (UInt.toS 32 (UInt.neg (SInt.toU 64 b - UInt.ofNat 64 s.length))) ≠ 0#i32 := by
  intro h
  have h3 : -(b.bv - BitVec.ofNat 32 s.length) = 0#32 :=
    (low_neg_sub (v := 64) (by decide) b.bv s.length).symm.trans
      (congrArg Aeneas.Std.IScalar.bv h)
  have h4 := congrArg BitVec.toNat h3
  simp only [BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat] at h4
  have hb : SInt.toInt b = if 2 * b.bv.toNat < 2 ^ 32 then (b.bv.toNat : Int)
      else (b.bv.toNat : Int) - (2 ^ 32 : Nat) := BitVec.toInt_eq_toNat_cond _
  have := b.bv.isLt
  split at hb <;> omega

end Equiv
