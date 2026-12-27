import Equiv.ImageAttr
import Equiv.SimTactic
/-!
# C values as images of the port's

Where both sides compute the same number by the same operations, the C
side's value is always the image of the port's: `imI32 x`, `imU32 x`,
`imI64 x`, `imU64 x` is the C value with the bits of `x`. Each C operation on
images is the image of the port's operation (the rules `img`), so the C
side of a function can be read with the port's values in it: a condition
is then the port's condition as it stands, and nothing is asked of a
bit-vector procedure.

A checked `int` operation is the image of the port's where it does not
overflow, and undefined where it does (`Sim.add32` and its like).
-/

namespace Equiv
open Achates

def imI32 (x : Aeneas.Std.I32) : Achates.I32 := ⟨x.bv⟩
def imU8 (x : Aeneas.Std.U8) : Achates.U8 := ⟨x.bv⟩
def imU32 (x : Aeneas.Std.U32) : Achates.U32 := ⟨x.bv⟩
def imI64 (x : Aeneas.Std.I64) : Achates.I64 := ⟨x.bv⟩
def imU64 (x : Aeneas.Std.U64) : Achates.U64 := ⟨x.bv⟩

theorem imI32_i32 (x : Achates.I32) : imI32 (i32 x) = x := rfl
theorem imU32_u32 (x : Achates.U32) : imU32 (u32 x) = x := rfl
theorem imI64_i64 (x : Achates.I64) : imI64 (i64 x) = x := rfl
theorem i32_imI32 (x : Aeneas.Std.I32) : i32 (imI32 x) = x := rfl
theorem i64_imI64 (x : Aeneas.Std.I64) : i64 (imI64 x) = x := rfl
theorem ex_i32 (x : Achates.I32) : ∃ y, x = imI32 y := ⟨i32 x, rfl⟩
theorem ex_i64 (x : Achates.I64) : ∃ y, x = imI64 y := ⟨i64 x, rfl⟩

/-! ## Literals -/

@[img] theorem imI32_0 : (0 : Achates.I32) = imI32 0#i32 := by decide
@[img] theorem imI32_1 : (1 : Achates.I32) = imI32 1#i32 := by decide
@[img] theorem imI32_2 : (2 : Achates.I32) = imI32 2#i32 := by decide
@[img] theorem imI64_0 : (0 : Achates.I64) = imI64 0#i64 := by decide
@[img] theorem imI32_m1 : SInt.ofInt 32 (-1) = imI32 (-1)#i32 := by decide
@[img] theorem imI32_m256 : SInt.ofInt 32 (-256) = imI32 (-256)#i32 := by decide
@[img] theorem imU32_0 : (0 : Achates.U32) = imU32 0#u32 := by decide
@[img] theorem imU32_2 : (2 : Achates.U32) = imU32 2#u32 := by decide
@[img] theorem imU64_1 : (1 : Achates.U64) = imU64 1#u64 := by decide

@[img] theorem lit_u32_0 : Aeneas.Std.IScalar.hcast .U32 0#i32 = 0#u32 := by decide
@[img] theorem lit_u32_1 : Aeneas.Std.IScalar.hcast .U32 1#i32 = 1#u32 := by decide
@[img] theorem lit_u32_2 : Aeneas.Std.IScalar.hcast .U32 2#i32 = 2#u32 := by decide

/-- `STREAM_MAX_BUFFER_SIZE` as the C computes it. -/
theorem mul_512_1024 : SInt.mul (512 : Achates.I32) 1024 = .ok (imI32 524288#i32) := by rfl
theorem mul_max : SInt.mul (imI32 524288#i32) 1024 = .ok (imI32 536870912#i32) := by rfl

/-! ## Operations -/

section
variable (a b : Aeneas.Std.U32) (x y : Aeneas.Std.I32) (p q : Aeneas.Std.I64)
  (u v : Aeneas.Std.U64)

@[img] theorem img_sub32 : imU32 a - imU32 b = imU32 (Aeneas.Std.core.num.U32.wrapping_sub a b) := rfl
@[img] theorem img_add32 : imU32 a + imU32 b = imU32 (Aeneas.Std.core.num.U32.wrapping_add a b) := rfl
@[img] theorem img_add64 : imU64 u + imU64 v = imU64 (Aeneas.Std.core.num.U64.wrapping_add u v) := rfl
@[img] theorem img_band32 : Achates.UInt.band (imU32 a) (imU32 b) = imU32 (a &&& b) := rfl
@[img] theorem img_i32_u32 : SInt.toU 32 (imI32 x) = imU32 (Aeneas.Std.IScalar.hcast .U32 x) := rfl
@[img] theorem img_u8_i32 (c : Aeneas.Std.U8) :
    UInt.toS 32 (imU8 c) = imI32 (Aeneas.Std.UScalar.hcast .I32 c) := rfl
@[img] theorem img_u32_i32 : UInt.toS 32 (imU32 a) = imI32 (Aeneas.Std.UScalar.hcast .I32 a) := rfl
@[img] theorem img_i32_i64 : SInt.toS 64 (imI32 x) = imI64 (Aeneas.Std.IScalar.cast .I64 x) := rfl
@[img] theorem img_i32_u64 : SInt.toU 64 (imI32 x) = imU64 (Aeneas.Std.IScalar.hcast .U64 x) := rfl
@[img] theorem img_u32_i64 : UInt.toS 64 (imU32 a) = imI64 (Aeneas.Std.UScalar.hcast .I64 a) := rfl
@[img] theorem img_i64_u32 : SInt.toU 32 (imI64 p) = imU32 (Aeneas.Std.IScalar.hcast .U32 p) := rfl
@[img] theorem img_i64_i32 : SInt.toS 32 (imI64 p) = imI32 (Aeneas.Std.IScalar.cast .I32 p) := rfl

/-- An `int` through `unsigned` and back. -/
@[img] theorem i32_round : Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.IScalar.hcast .U32 x) = x := by
  obtain ⟨b⟩ := x
  change (⟨BitVec.setWidth 32 (BitVec.signExtend 32 b)⟩ : Aeneas.Std.I32) = ⟨b⟩
  exact congrArg _ ((BitVec.setWidth_eq _).trans (BitVec.signExtend_eq b))

@[img] theorem u32_round : Aeneas.Std.IScalar.hcast .U32 (Aeneas.Std.UScalar.hcast .I32 a) = a := by
  obtain ⟨b⟩ := a
  change (⟨BitVec.signExtend 32 (BitVec.setWidth 32 b)⟩ : Aeneas.Std.U32) = ⟨b⟩
  exact congrArg _ ((BitVec.signExtend_eq _).trans (BitVec.setWidth_eq b))

/-- An `unsigned` through `int64_t` and back. -/
@[img] theorem u32_long : Aeneas.Std.IScalar.hcast .U32 (Aeneas.Std.UScalar.hcast .I64 a) = a := by
  obtain ⟨b⟩ := a
  change (⟨BitVec.signExtend 32 (BitVec.setWidth 64 b)⟩ : Aeneas.Std.U32) = ⟨b⟩
  refine congrArg _ ((BitVec.signExtend_eq_setWidth_of_le _ (by decide)).trans ?_)
  exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq b)

@[img] theorem img_lt32 : (imU32 a < imU32 b) = (a < b) := rfl
@[img] theorem img_le32 : (imU32 a ≤ imU32 b) = (a ≤ b) := rfl
@[img] theorem img_gt32 : (imU32 a > imU32 b) = (a > b) := rfl
@[img] theorem img_ge32 : (imU32 a ≥ imU32 b) = (a ≥ b) := rfl
@[img] theorem img_slt32 : (imI32 x < imI32 y) = (x < y) := by rw [c_slt, r_ilt]; rfl
@[img] theorem img_sle32 : (imI32 x ≤ imI32 y) = (x ≤ y) := by rw [c_sle, r_ile]; rfl
@[img] theorem img_sgt32 : (imI32 x > imI32 y) = (x > y) := img_slt32 y x
@[img] theorem img_sge32 : (imI32 x ≥ imI32 y) = (x ≥ y) := img_sle32 y x
@[img] theorem img_slt64 : (imI64 p < imI64 q) = (p < q) := by rw [c_slt, r_ilt]; rfl
@[img] theorem img_sle64 : (imI64 p ≤ imI64 q) = (p ≤ q) := by rw [c_sle, r_ile]; rfl
@[img] theorem img_sgt64 : (imI64 p > imI64 q) = (p > q) := img_slt64 q p
@[img] theorem img_sge64 : (imI64 p ≥ imI64 q) = (p ≥ q) := img_sle64 q p

@[img] theorem img_eq32 : (imU32 a = imU32 b) = (a = b) := by rw [c_ueq, r_ueq]; rfl
@[img] theorem img_seq32 : (imI32 x = imI32 y) = (x = y) := by rw [c_seq, r_ieq]; rfl
@[img] theorem img_seq64 : (imI64 p = imI64 q) = (p = q) := by rw [c_seq, r_ieq]; rfl
@[img] theorem img_beq32 : (imU32 a == imU32 b) = decide (a = b) := by
  rw [c_ubeq]; exact decide_eq_decide.mpr (Eq.to_iff (img_eq32 a b ▸ (c_ueq _ _).symm))
@[img] theorem img_sbeq32 : (imI32 x == imI32 y) = decide (x = y) := by
  rw [c_sbeq]; exact decide_eq_decide.mpr (Eq.to_iff (img_seq32 x y ▸ (c_seq _ _).symm))
@[img] theorem img_sbeq64 : (imI64 p == imI64 q) = decide (p = q) := by
  rw [c_sbeq]; exact decide_eq_decide.mpr (Eq.to_iff (img_seq64 p q ▸ (c_seq _ _).symm))
@[img] theorem img_bne32 : (imU32 a != imU32 b) = !decide (a = b) := by
  rw [bne, img_beq32]
@[img] theorem img_sbne32 : (imI32 x != imI32 y) = !decide (x = y) := by
  rw [bne, img_sbeq32]
@[img] theorem img_sbne64 : (imI64 p != imI64 q) = !decide (p = q) := by
  rw [bne, img_sbeq64]

@[img] theorem img_toInt32 : SInt.toInt (imI32 x) = x.val := rfl
@[img] theorem img_toInt64 : SInt.toInt (imI64 p) = p.val := rfl
@[img] theorem img_utoInt32 : UInt.toInt (imU32 a) = (a.val : Int) := rfl
@[img] theorem img_utoNat32 : (imU32 a).toNat = a.val := rfl
@[img] theorem img_utoNat64 : (imU64 u).toNat = u.val := rfl

end

/-! ## Checked arithmetic -/

theorem img_checked32 (i : Int) (s : String) :
    (∃ e, SInt.checked 32 i s = .error e ∧ Undefined e) ∨
      ∃ c : Aeneas.Std.I32, Aeneas.Std.IScalar.tryMk .I32 i = .ok c ∧ c.val = i ∧
        SInt.checked 32 i s = .ok (imI32 c) := by
  unfold SInt.checked
  split
  · rename_i h
    refine .inr ⟨⟨BitVec.ofInt 32 i⟩, r_itryMk_ok (sty := .I32) i h, ?_, rfl⟩
    have h1 := h.1; have h2 := h.2
    change (BitVec.ofInt 32 i).toInt = i
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega
  · exact .inl ⟨_, rfl, trivial⟩

theorem img_checked64 (i : Int) (s : String) :
    (∃ e, SInt.checked 64 i s = .error e ∧ Undefined e) ∨
      ∃ c : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk .I64 i = .ok c ∧ c.val = i ∧
        SInt.checked 64 i s = .ok (imI64 c) := by
  unfold SInt.checked
  split
  · rename_i h
    refine .inr ⟨⟨BitVec.ofInt 64 i⟩, r_itryMk_ok (sty := .I64) i h, ?_, rfl⟩
    have h1 := h.1; have h2 := h.2
    change (BitVec.ofInt 64 i).toInt = i
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega
  · exact .inl ⟨_, rfl, trivial⟩

section
variable {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
  {r : Aeneas.Std.Result γ}

theorem Sim.of_checked32 {x : Except Err Achates.I32} {i : Int}
    {k : Nat → Achates.I32 → Achates.M α} {s : String} (hx : x = SInt.checked 32 i s)
    (hk : ∀ c : Aeneas.Std.I32, Aeneas.Std.IScalar.tryMk .I32 i = .ok c → c.val = i →
      Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM x : Achates.M Achates.I32) >>= k f) m r := by
  subst hx
  rcases img_checked32 i s with ⟨e, he, hu⟩ | ⟨c, h1, h2, h3⟩
  · exact Sim.lift (fun e' he' => by rw [he] at he'; cases he'; exact hu)
      (fun a ha => by rw [he] at ha; cases ha)
  · exact Sim.lift_ok h3 (hk c h1 h2)

theorem Sim.of_checked64 {x : Except Err Achates.I64} {i : Int}
    {k : Nat → Achates.I64 → Achates.M α} {s : String} (hx : x = SInt.checked 64 i s)
    (hk : ∀ c : Aeneas.Std.I64, Aeneas.Std.IScalar.tryMk .I64 i = .ok c → c.val = i →
      Sim P (fun f => k f (imI64 c)) m r) :
    Sim P (fun f => (liftM x : Achates.M Achates.I64) >>= k f) m r := by
  subst hx
  rcases img_checked64 i s with ⟨e, he, hu⟩ | ⟨c, h1, h2, h3⟩
  · exact Sim.lift (fun e' he' => by rw [he] at he'; cases he'; exact hu)
      (fun a ha => by rw [he] at ha; cases ha)
  · exact Sim.lift_ok h3 (hk c h1 h2)

variable {a b : Aeneas.Std.I32} {k : Nat → Achates.I32 → Achates.M α}
  {p q : Aeneas.Std.I64} {k' : Nat → Achates.I64 → Achates.M α}

/-- `a + b` in C is undefined, or the image of the port's sum `c`. -/
theorem Sim.add32 (hk : ∀ c, (a + b : Aeneas.Std.Result Aeneas.Std.I32) = .ok c →
      c.val = a.val + b.val → Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM (SInt.add (imI32 a) (imI32 b)) : Achates.M Achates.I32) >>= k f) m r :=
  Sim.of_checked32 (i := a.val + b.val) rfl hk

theorem Sim.sub32 (hk : ∀ c, (a - b : Aeneas.Std.Result Aeneas.Std.I32) = .ok c →
      c.val = a.val - b.val → Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM (SInt.sub (imI32 a) (imI32 b)) : Achates.M Achates.I32) >>= k f) m r :=
  Sim.of_checked32 (i := a.val - b.val) rfl hk

/-- The same difference again, where the port computes it once. -/
theorem Sim.sub32_again {c : Aeneas.Std.I32} (h : (a - b : Aeneas.Std.Result Aeneas.Std.I32) = .ok c)
    (hk : Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM (SInt.sub (imI32 a) (imI32 b)) : Achates.M Achates.I32) >>= k f) m r :=
  Sim.sub32 fun c' h' _ => by rw [h] at h'; rw [Aeneas.Std.Result.ok.injEq] at h'; exact h' ▸ hk

theorem Sim.mul32 (hk : ∀ c, (a * b : Aeneas.Std.Result Aeneas.Std.I32) = .ok c →
      c.val = a.val * b.val → Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM (SInt.mul (imI32 a) (imI32 b)) : Achates.M Achates.I32) >>= k f) m r :=
  Sim.of_checked32 (i := a.val * b.val) rfl hk

theorem Sim.add64 (hk : ∀ c, (p + q : Aeneas.Std.Result Aeneas.Std.I64) = .ok c →
      c.val = p.val + q.val → Sim P (fun f => k' f (imI64 c)) m r) :
    Sim P (fun f => (liftM (SInt.add (imI64 p) (imI64 q)) : Achates.M Achates.I64) >>= k' f) m r :=
  Sim.of_checked64 (i := p.val + q.val) rfl hk

theorem Sim.sub64 (hk : ∀ c, (p - q : Aeneas.Std.Result Aeneas.Std.I64) = .ok c →
      c.val = p.val - q.val → Sim P (fun f => k' f (imI64 c)) m r) :
    Sim P (fun f => (liftM (SInt.sub (imI64 p) (imI64 q)) : Achates.M Achates.I64) >>= k' f) m r :=
  Sim.of_checked64 (i := p.val - q.val) rfl hk

theorem tdiv2 (x : Int) : 2 * Int.tdiv x 2 = x ∨ (0 ≤ x ∧ 2 * Int.tdiv x 2 = x - 1) ∨
    (x < 0 ∧ 2 * Int.tdiv x 2 = x + 1) := by
  rw [Int.tdiv_eq_ediv]
  have hs : Int.sign 2 = 1 := rfl
  rw [hs]
  split <;> omega

/-- `a / 2`, which cannot overflow, is the image of the port's quotient. -/
theorem half_ok (a : Aeneas.Std.I32) :
    ∃ c : Aeneas.Std.I32, (a / 2#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok c ∧
      c.val = Int.tdiv a.val 2 ∧ SInt.div (imI32 a) (imI32 2#i32) = .ok (imI32 c) := by
  have hlo : -(2 ^ 31 : Int) ≤ a.val := by have := BitVec.le_toInt a.bv; simpa using this
  have hhi : a.val < 2 ^ 31 := by have := BitVec.toInt_lt (x := a.bv); simpa using this
  have h2 := tdiv2 a.val
  have hv : (2#i32 : Aeneas.Std.I32).val = 2 := by decide
  have hq : (BitVec.sdiv a.bv (2#i32 : Aeneas.Std.I32).bv).toInt = Int.tdiv a.val 2 := by
    rw [BitVec.toInt_sdiv]
    have h2b : ((2#i32 : Aeneas.Std.I32).bv).toInt = 2 := by decide
    rw [h2b]
    have hq : a.bv.toInt = a.val := rfl
    rw [hq, Int.bmod_def]
    omega
  refine ⟨⟨BitVec.sdiv a.bv (2#i32 : Aeneas.Std.I32).bv⟩, ?_, hq, ?_⟩
  · change Aeneas.Std.IScalar.div a 2#i32 = _
    unfold Aeneas.Std.IScalar.div
    have h1 : ((2#i32 : Aeneas.Std.I32).val != 0) = true := by decide
    have h3 : ((2#i32 : Aeneas.Std.I32).val = -1) = False := by rw [hv]; decide
    rw [if_pos h1, if_pos]
    simp only [h3, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  · unfold SInt.div
    rw [if_neg (by decide)]
    have h1 : (imI32 a).toInt = a.val := rfl
    have h3 : (imI32 2#i32).toInt = 2 := by decide
    rw [h1, h3]
    rcases img_checked32 (Int.tdiv a.val 2) "division" with ⟨e, he, -⟩ | ⟨c, -, hc, h4⟩
    · unfold SInt.checked at he
      rw [if_pos (by constructor <;> omega)] at he
      cases he
    · rw [h4]
      congr 1
      unfold imI32
      congr 1
      exact BitVec.eq_of_toInt_eq (hc.trans hq.symm)

theorem Sim.half32 (hk : ∀ c, (a / 2#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok c →
      c.val = Int.tdiv a.val 2 → Sim P (fun f => k f (imI32 c)) m r) :
    Sim P (fun f => (liftM (SInt.div (imI32 a) (imI32 2#i32)) : Achates.M Achates.I32) >>= k f) m r := by
  obtain ⟨c, h1, h2, h3⟩ := half_ok a
  exact Sim.lift_ok h3 (hk c h1 h2)

end

end Equiv
