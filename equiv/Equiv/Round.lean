import Equiv.Struct
import Equiv.Log2
import Misc
import StreamRec
/-!
# `mp_round_next_power_of_2`, as a value

`stream_resize_buffer` rounds the length of the ring it makes up to a
power of 2 with `mp_round_next_power_of_2` (`common/common.c`), and the
port with its copy in the stream crate. Unfolded, each side splits a
theorem that reaches it three ways (0, a power of 2, any other value),
and on the last the size is `1 << l` for an `l` that `omega` cannot
bound, so `bv_close` cannot show that the C model's `ta_alloc_size` is
asked for less than its limit.

Here both sides' calls are one value, `round v`: the least power of 2 at
or above `v`, 0 above `2^31` (`mp_round_next_power_of_2_c`,
`mp_round_next_power_of_2_port`). A theorem that unfolds both definitions
unfolds these two equations in their place (`src/equiv/round.rs`), so
neither side splits. `round_bound` tells `omega`, through the
`bitvec_to_nat` lemmas `bv_close` uses, that for `1 ≤ v ≤ 2^31` the value
is between `v` and `2v`: a length of at most 16 MiB rounds to at most
32 MiB, below the 64 MiB the C model allocates.
-/

namespace Equiv.Round
open Achates

/-- What `mp_round_next_power_of_2` returns for a 32-bit `n`: the least
power of 2 at or above it, modulo `2^32`. -/
def round (n : Nat) : Nat := n.nextPowerOfTwo % 2 ^ 32

theorem nextPowerOfTwo_zero : Nat.nextPowerOfTwo 0 = 1 :=
  Nat.nextPowerOfTwo_eq_iff.2 ⟨by omega, Nat.isPowerOfTwo_one,
    fun _ _ hk => Nat.pos_of_isPowerOfTwo hk⟩

/-- The value on 0, which `stream_drop_buffers` asks for: the theorems
that unfold the equations unfold this one too. -/
theorem round_zero : round 0 = 1 := by
  simp [round, nextPowerOfTwo_zero]

/-- The same, where the 0 is the value of a bit-vector literal, as the
port's equation gives it. -/
theorem round_bv_zero {w : Nat} : round (0#w).toNat = 1 := by
  simp [round_zero]

/-- Above a value that is not a power of 2, the next one is 2 to one more
than its `log2`. -/
theorem nextPowerOfTwo_of_not {n : Nat} (h0 : n ≠ 0) (hp : ¬ n.isPowerOfTwo) :
    n.nextPowerOfTwo = 2 ^ (Nat.log2 n + 1) := by
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
  have hne : 2 ^ Nat.log2 n ≠ n := fun e => hp ⟨_, e.symm⟩
  refine Nat.nextPowerOfTwo_eq_iff.2 ⟨by omega, ⟨_, rfl⟩, fun k hk ⟨j, hj⟩ => ?_⟩
  subst hj
  have : Nat.log2 n < j := by
    rcases Nat.lt_or_ge (Nat.log2 n) j with h | h
    · exact h
    · have := Nat.pow_le_pow_right (by omega : 0 < 2) h
      omega
  exact Nat.pow_le_pow_right (by omega) this

theorem nextPowerOfTwo_le_two_mul {n : Nat} (h0 : n ≠ 0) : n.nextPowerOfTwo ≤ 2 * n := by
  have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hle : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le h0
  have := Nat.nextPowerOfTwo_le (Nat.le_of_lt hlt) ⟨_, rfl⟩
  rw [Nat.pow_succ] at this hlt
  omega

/-- How far above `n` its rounding is: an unknown to `omega`. -/
def gap (n : Nat) : Nat := round n - n

/-- The rounding of a value above `2^31`: an unknown to `omega`. -/
def high (n : Nat) : Nat := round n

/-- `round n` as `omega` can use it: 1 at 0, between `n` and `2n` up to
`2^31`, and unknown above. -/
@[bitvec_to_nat] theorem round_bound (n : Nat) :
    round n = if n = 0 then 1 else if n ≤ 2 ^ 31 then n + min (gap n) n else high n := by
  unfold gap high
  by_cases h0 : n = 0
  · subst h0; simp [round, nextPowerOfTwo_zero]
  by_cases h1 : n ≤ 2 ^ 31
  · have hp : n.nextPowerOfTwo ≤ 2 ^ 31 := Nat.nextPowerOfTwo_le h1 ⟨31, rfl⟩
    have hr : round n = n.nextPowerOfTwo := Nat.mod_eq_of_lt (by omega)
    have h2 := nextPowerOfTwo_le_two_mul h0
    have h3 := Nat.le_nextPowerOfTwo n
    simp only [h0, h1, ↓reduceIte]
    rw [hr]
    omega
  · simp only [h0, h1, ↓reduceIte]

/-- Up to `2^31`, the rounding is a power of 2, as a ring's length must be
(`RingAt`). -/
theorem isPowerOfTwo_round {n : Nat} (h : n ≤ 2 ^ 31) : (round n).isPowerOfTwo := by
  have hp : n.nextPowerOfTwo ≤ 2 ^ 31 := Nat.nextPowerOfTwo_le h ⟨31, rfl⟩
  have hr : round n = n.nextPowerOfTwo := Nat.mod_eq_of_lt (by omega)
  rw [hr]
  exact Nat.isPowerOfTwo_nextPowerOfTwo n

/-! ## The C model -/

theorem uint_beq {w : Nat} (a c : BitVec w) :
    ((⟨a⟩ : UInt w) == ⟨c⟩) = decide (a.toNat = c.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, UInt.mk.injEq, BitVec.toNat_eq]

theorem uint_bne {w : Nat} (a c : BitVec w) :
    ((⟨a⟩ : UInt w) != ⟨c⟩) = !decide (a.toNat = c.toNat) := by
  rw [bne, uint_beq]

theorem sint_beq {w : Nat} (a c : BitVec w) :
    ((⟨a⟩ : SInt w) == ⟨c⟩) = decide (a.toNat = c.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, SInt.mk.injEq, BitVec.toNat_eq]

theorem uint_zero {w : Nat} : (0 : UInt w) = ⟨0#w⟩ := rfl
theorem sint_lit32 : (32 : SInt 32) = ⟨32#32⟩ := by decide
theorem sint_lit31 : (31 : SInt 32) = ⟨31#32⟩ := by decide
theorem toU_one : SInt.toU 32 (1 : SInt 32) = ⟨1#32⟩ := by decide
theorem toU_zero : SInt.toU 32 (0 : SInt 32) = ⟨0#32⟩ := by decide
theorem uint_band {w : Nat} (a c : BitVec w) : UInt.band ⟨a⟩ ⟨c⟩ = ⟨a &&& c⟩ := rfl
theorem uint_sub {w : Nat} (a c : BitVec w) : (⟨a⟩ - ⟨c⟩ : UInt w) = ⟨a - c⟩ := rfl
theorem uint_add {w : Nat} (a c : BitVec w) : (⟨a⟩ + ⟨c⟩ : UInt w) = ⟨a + c⟩ := rfl
theorem uint_toS {w : Nat} (a : BitVec w) : UInt.toS w ⟨a⟩ = ⟨a⟩ := by
  simp [UInt.toS, BitVec.setWidth_eq]
theorem uint_toNat {w : Nat} (a : BitVec w) : UInt.toNat ⟨a⟩ = a.toNat := rfl
theorem liftM_pure' {α : Type} (x : α) : (liftM (pure x : Except Err α) : M α) = pure x := rfl

/-- `mp_log2`'s subtraction, `31 - __builtin_clz v`, is `log2 v`. -/
theorem sub_log2 {L : Nat} (hL : L < 32) :
    SInt.sub (⟨31#32⟩ : SInt 32) (SInt.ofInt 32 (31 - (L : Int))) = pure (SInt.ofInt 32 L) := by
  have h1 : (SInt.ofInt 32 (31 - (L : Int))).toInt = 31 - L := by
    simp only [SInt.toInt, SInt.ofInt, BitVec.toInt_ofInt]
    rw [Int.bmod_def]; split <;> omega
  have h2 : (⟨31#32⟩ : SInt 32).toInt = 31 := by decide
  unfold SInt.sub SInt.checked
  rw [h1, h2, ite_cond_eq_true _ _ (eq_true (by omega)),
    show (31 : Int) - (31 - L) = L by omega]

theorem toU_ofInt_nat {L : Nat} (hL : L < 2 ^ 31) :
    SInt.toU 32 (SInt.ofInt 32 (L : Int)) = ⟨BitVec.ofNat 32 L⟩ := by
  simp only [SInt.toU, UInt.ofInt, SInt.toInt, SInt.ofInt, BitVec.toInt_ofInt]
  have h1 : (L : Int).bmod (2 ^ 32) = L := by
    rw [Int.bmod_def]; split <;> omega
  rw [h1]; rfl

theorem sint_toInt_small {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    SInt.toInt (⟨x⟩ : SInt 32) = x.toNat := by
  simp only [SInt.toInt, BitVec.toInt_eq_toNat_cond]
  rw [if_pos (by omega)]

/-- The C model's function as a value of its argument (`round`). -/
theorem mp_round_next_power_of_2_c (fuel : Nat) (v : U32) :
    Misc.Common.Common_c.mp_round_next_power_of_2 fuel v =
      pure (UInt.ofNat 32 (round v.bv.toNat)) := by
  obtain ⟨b⟩ := v
  have hlt : b.toNat < 2 ^ 32 := b.isLt
  simp only [Misc.Common.Common_c.mp_round_next_power_of_2, Misc.Common.Common_c.mp_log2,
    uint_zero, uint_bne, uint_beq, toU_one, toU_zero, uint_band, uint_sub, sint_lit32,
    sint_lit31, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, uint_toNat]
  by_cases h0 : b.toNat = 0
  · have hr : round 0 = 1 := round_zero
    simp only [h0, hr, Nat.zero_mod, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
    rfl
  have hs : (2 ^ 32 - 1 % 2 ^ 32 + b.toNat) % 2 ^ 32 = b.toNat - 1 := by omega
  rw [hs]
  by_cases hp : b.toNat &&& (b.toNat - 1) = 0
  · have hpow := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).1 hp
    have hr : round b.toNat = b.toNat := by
      rw [round, Nat.nextPowerOfTwo_eq_self hpow, Nat.mod_eq_of_lt hlt]
    simp only [h0, hp, hr, Nat.zero_mod, decide_true, decide_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    simp [UInt.ofNat, BitVec.ofNat_toNat]
  have hpow : ¬ b.toNat.isPowerOfTwo := fun h =>
    hp ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).2 h)
  have hL : Nat.log2 b.toNat < 32 := (Nat.log2_lt h0).2 hlt
  have hr : round b.toNat = 2 ^ (Nat.log2 b.toNat + 1) % 2 ^ 32 := by
    rw [round, nextPowerOfTwo_of_not h0 hpow]
  generalize Nat.log2 b.toNat = L at hL hr ⊢
  simp only [h0, hp, hr, Nat.zero_mod, decide_false, Bool.not_true, Bool.not_false,
    ↓reduceIte, Bool.false_eq_true, pure_bind, sub_log2 hL, liftM_pure',
    toU_ofInt_nat (show L < 2 ^ 31 by omega), uint_add, uint_toS, sint_beq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  by_cases h31 : L = 31
  · subst h31
    simp
    rfl
  have hc : ¬ ((L % 2 ^ 32 + 1 % 2 ^ 32) % 2 ^ 32 = 32 % 2 ^ 32) := by omega
  have hk : (BitVec.ofNat 32 L + 1#32).toNat = L + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have ht : SInt.toInt (⟨BitVec.ofNat 32 L + 1#32⟩ : SInt 32) = ((L + 1 : Nat) : Int) := by
    rw [sint_toInt_small (by omega), hk]
  simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, ht, UInt.shl]
  rw [ite_cond_eq_false _ _ (eq_false (by omega))]
  simp only [liftM_pure', bind_pure]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Int.toNat_natCast,
    Nat.shiftLeft_eq]
  omega

/-! ## The port -/

theorem port_aux (b : BitVec 32) :
    rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2 ⟨b⟩ =
      .ok ⟨BitVec.ofNat 32 (round b.toNat)⟩ := by
  have hlt : b.toNat < 2 ^ 32 := b.isLt
  simp only [rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2,
    rmpv_stream.rmpv_misc.common.mp_log2, Equiv.r_usub, Equiv.r_uadd, Equiv.r_uand,
    Equiv.r_shl_uu, Aeneas.Std.lift, Aeneas.Std.UScalar.shiftLeft_UScalar,
    Aeneas.Std.UScalar.shiftLeft, Aeneas.Std.UScalar.eq_equiv_bv_eq, Aeneas.Std.U32.ofNat_bv,
    BitVec.toNat_eq, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.uaddOverflow,
    Aeneas.Std.UScalarTy.U32_numBits_eq, Nat.zero_mod, Aeneas.Std.bind_ok]
  by_cases h0 : b.toNat = 0
  · have hr : round 0 = 1 := round_zero
    simp only [h0, hr, ↓reduceIte]
    rfl
  have hs : (b - 1#32).toNat = b.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hb1 : ¬ b.toNat < 1 % 2 ^ 32 := by omega
  simp only [h0, hb1, ↓reduceIte, Aeneas.Std.bind_ok, BitVec.toNat_and, hs]
  by_cases hp : b.toNat &&& (b.toNat - 1) = 0
  · have hpow := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).1 hp
    have hr : round b.toNat = b.toNat := by
      rw [round, Nat.nextPowerOfTwo_eq_self hpow, Nat.mod_eq_of_lt hlt]
    simp only [hp, hr, ↓reduceIte]
    congr 2
    exact (BitVec.ofNat_toNat 32 b).trans (BitVec.setWidth_eq b) |>.symm
  have hpow : ¬ b.toNat.isPowerOfTwo := fun h =>
    hp ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).2 h)
  have hL : Nat.log2 b.toNat < 32 := (Nat.log2_lt h0).2 hlt
  have hr : round b.toNat = 2 ^ (Nat.log2 b.toNat + 1) % 2 ^ 32 := by
    rw [round, nextPowerOfTwo_of_not h0 hpow]
  have hi2 : (31#32 - (Aeneas.Std.core.num.U32.leading_zeros (b#uscalar)).bv).toNat =
      Nat.log2 b.toNat := by
    rw [BitVec.toNat_sub, Equiv.u32_leading_zeros_toNat]
    dsimp only
    rw [if_neg h0, BitVec.toNat_ofNat]
    omega
  simp only [hp, ↓reduceIte, Equiv.u32_leading_zeros_toNat, h0, hr]
  generalize Nat.log2 b.toNat = L at hL hr hi2 ⊢
  have hc1 : ¬ (31 % 2 ^ 32 < 31 - L) := by omega
  have hc2 : ¬ (L + 1 % 2 ^ 32 ≥ 2 ^ 32) := by omega
  simp only [hc1, ↓reduceIte, Aeneas.Std.bind_ok, hi2, hc2, decide_false, Bool.false_eq_true,
    BitVec.toNat_add, BitVec.toNat_ofNat, Aeneas.Std.UScalar.val]
  by_cases h31 : L = 31
  · subst h31
    simp
    rfl
  simp only [BitVec.toNat_ofNat, Aeneas.Std.UScalarTy.U32_numBits_eq]
  have hk : (L + 1 % 2 ^ 32) % 2 ^ 32 = L + 1 := by omega
  simp only [hk, show ¬ (L + 1 = 32 % 2 ^ 32) by omega, show L + 1 < 32 by omega, ↓reduceIte]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  show ((1#32) <<< (L + 1)).toNat = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The port's function as a value of its argument (`round`). Written with
`UScalar.bv`, not the abbreviation `U32.bv`, so that `simp` reduces the
argument when it is a literal (`UScalar.bv (UScalar.mk v)` is `v`), and
`round_bv_zero` then gives the value on 0. -/
theorem mp_round_next_power_of_2_port (v : Aeneas.Std.U32) :
    rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2 v =
      .ok ⟨BitVec.ofNat 32 (round (@BitVec.toNat 32 (Aeneas.Std.UScalar.bv v)))⟩ := by
  cases v with | mk b => exact port_aux b

/-! ## The bound, as `bv_close` uses it -/

/-- A length of at most 16 MiB rounds to less than the C model's 64 MiB. -/
example (n : BitVec 32) (h : n.toNat ≤ 2 ^ 24) :
    (BitVec.ofNat 32 (round n.toNat)).toNat < 2 ^ 26 := by
  bv_close

/-- And to at least the length itself. -/
example (n : BitVec 32) (h : n.toNat ≤ 2 ^ 24) :
    n.toNat ≤ (BitVec.ofNat 32 (round n.toNat)).toNat := by
  bv_close

/-! ## The sign of a member of the port's `I32`

`bv_close` writes a signed comparison as the bound `2 ^ (w - 1) ≤ x` on
the bits' natural number, where `w` is the width of the bit vector. For a
member of the port's `I32`, `w` is `IScalarTy.I32.numBits`, which `omega`
takes for an unknown, so the bound tells it nothing. In the theorems that
unfold the rounding (those that may replace a ring, whose ask of a length
`requested_buffer_size` is an `I32`), `bv_close` rewrites the width to
32. -/

attribute [bitvec_to_nat] Aeneas.Std.IScalarTy.I32_numBits_eq

/-- A member of at most `2 ^ 24` is not negative. -/
example (v : Aeneas.Std.I32) (h : (Aeneas.Std.IScalar.bv v).toNat ≤ 2 ^ 24) :
    ¬ (Aeneas.Std.IScalar.bv v).slt 0#32 = true := by
  intro hc
  bv_close

/-- The port's call on the literal 0 is the literal 1 after the struct
tier's `simp only` with the equations. -/
example : rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2 (0#32#uscalar) =
    .ok (1#32#uscalar) := by
  simp only [mp_round_next_power_of_2_port, round_bv_zero]

end Equiv.Round
