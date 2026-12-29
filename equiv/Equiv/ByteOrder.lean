import Mathlib.Tactic.IntervalCases
import Equiv.LoopStore
import Equiv.Sim
import Equiv.Write

/-!
# Numbers stored from the highest byte down

C reads and writes such a number as the machine's own (the lowest byte
first) and swaps its bytes (`av_bswap64`, `AV_RB64`, `AV_WB64`); the port
goes through the bytes one by one. Both are the same bytes: `encode_swap`
for what C stores, `swap64_leNum` for what it reads.
-/

namespace Equiv
open Achates

/-- FFmpeg's `av_bswap32`, as its portable C computes it. -/
def bswap32 (x : U32) : M U32 := do
  let t1 : U32 ← UInt.shl x (SInt.toInt (8 : I32))
  let t2 : U32 ← UInt.shr x (SInt.toInt (8 : I32))
  let t3 : U32 ← UInt.shl (UInt.bor (UInt.band t1 (SInt.toU 32 (65280 : I32))) (UInt.band t2 (SInt.toU 32 (255 : I32)))) (SInt.toInt (16 : I32))
  let t4 : U32 ← UInt.shr x (SInt.toInt (16 : I32))
  let t5 : U32 ← UInt.shl t4 (SInt.toInt (8 : I32))
  let t6 : U32 ← UInt.shr x (SInt.toInt (16 : I32))
  let t7 : U32 ← UInt.shr t6 (SInt.toInt (8 : I32))
  return (UInt.bor t3 (UInt.bor (UInt.band t5 (SInt.toU 32 (65280 : I32))) (UInt.band t7 (SInt.toU 32 (255 : I32)))))

/-- FFmpeg's `av_bswap64` without its swap assembly, as C computes it. -/
def bswap64 (x : U64) : M U64 := do
  let t1 : U32 ← bswap32 (UInt.toU 32 x)
  let t2 : U64 ← UInt.shl (UInt.toU 64 t1) (SInt.toInt (32 : I32))
  let t3 : U64 ← UInt.shr x (SInt.toInt (32 : I32))
  let t4 : U32 ← bswap32 (UInt.toU 32 t3)
  return (UInt.bor t2 (UInt.toU 64 t4))

/-- The value of `bswap32`. -/
def swap32 (x : BitVec 32) : BitVec 32 :=
  ((x <<< 8 &&& 65280#32 ||| x >>> 8 &&& 255#32) <<< 16) |||
    (x >>> 16 <<< 8 &&& 65280#32 ||| x >>> 16 >>> 8 &&& 255#32)

/-- The value of `bswap64`. -/
def swap64 (x : BitVec 64) : BitVec 64 :=
  (swap32 (x.setWidth 32)).setWidth 64 <<< 32 ||| (swap32 ((x >>> 32).setWidth 32)).setWidth 64

theorem run_bswap32 (x : U32) (m : Mem) : (bswap32 x).run m = .ok (⟨swap32 x.bv⟩, m) := rfl
theorem run_bswap64 (x : U64) (m : Mem) : (bswap64 x).run m = .ok (⟨swap64 x.bv⟩, m) := rfl

theorem swap32_bit (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (swap32 x).getLsbD i = x.getLsbD (24 - 8 * (i / 8) + i % 8) := by
  unfold swap32
  interval_cases i <;> simp
theorem swap64_bit (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (swap64 x).getLsbD i = x.getLsbD (56 - 8 * (i / 8) + i % 8) := by
  unfold swap64
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  by_cases h : i < 32
  · have h2 : 24 - 8 * (i / 8) + i % 8 < 32 := by omega
    simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, swap32_bit _ _ h,
      BitVec.getLsbD_setWidth, h2, Bool.true_and, BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  · have h1 : i - 32 < 32 := by omega
    have h2 : 24 - 8 * ((i - 32) / 8) + (i - 32) % 8 < 32 := by omega
    have h3 : BitVec.getLsbD (swap32 (BitVec.setWidth 32 (x >>> 32))) i = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, swap32_bit _ _ h1, h3,
      BitVec.getLsbD_setWidth, h2, decide_true, Bool.or_false]
    rw [show 24 - 8 * ((i - 32) / 8) + (i - 32) % 8 = 56 - 8 * (i / 8) + i % 8 by omega,
      decide_eq_true (show i - 32 < 64 by omega), Bool.true_and]

/-- The number whose bytes, from the lowest up, are `l`. -/
def leNum : List Aeneas.Std.U8 → BitVec 64
  | [] => 0
  | b :: l => leNum l <<< 8 ||| b.bv.setWidth 64

/-- The number whose bytes, from the highest down, are `l`, after `v`. -/
def beNum (v : BitVec 64) (l : List Aeneas.Std.U8) : BitVec 64 :=
  l.foldl (fun v b => v <<< 8 ||| b.bv.setWidth 64) v

theorem swap64_leNum (b0 b1 b2 b3 b4 b5 b6 b7 : Aeneas.Std.U8) :
    swap64 (leNum [b0, b1, b2, b3, b4, b5, b6, b7]) = beNum 0 [b0, b1, b2, b3, b4, b5, b6, b7] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [swap64_bit _ _ hi]
  simp only [leNum, beNum, List.foldl]
  interval_cases i <;> simp

theorem ofNat_byte (a : Nat) (b : Aeneas.Std.U8) :
    BitVec.ofNat 64 (a * 256 + (toU8 b).toNat) = BitVec.ofNat 64 a <<< 8 ||| b.bv.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : (toU8 b).toNat = b.bv.toNat := rfl
  rw [hb, show a * 256 + b.bv.toNat = 2 ^ 8 * a + b.bv.toNat by ring]
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_setWidth, Nat.testBit_two_pow_mul_add _ b.bv.isLt]
  by_cases h : i < 8
  · simp [h, BitVec.getLsbD]
  · have : b.bv.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h, this, show i - 8 < 64 by omega]

theorem leNat_region (l : List Aeneas.Std.U8) :
    (do pure (UInt.ofNat 64 (← leNat (l.map byte).toArray)) : Except Err U64) = .ok ⟨leNum l⟩ := by
  have h : (l.map byte).toArray = ((l.map toU8).map MByte.byte).toArray := by
    rw [List.map_map]; rfl
  unfold leNat
  rw [h, ← Array.foldrM_toList]
  refine (congrArg (· >>= _) (Loop.leNat_bytes _)).trans ?_
  show Except.ok (UInt.ofNat 64 _) = _
  congr 1
  unfold UInt.ofNat
  congr 1
  induction l with
  | nil => rfl
  | cons b l ih => 
    rw [List.map_cons, List.foldr_cons, ofNat_byte, ih (by rw [List.map_map]; rfl)]
    rfl

theorem run_loadBytes_num {M : Mem} {b : Nat} {o : Int} {l : List Aeneas.Std.U8}
    (h : Region M (.obj b o) l) (hl : 8 ≤ l.length) :
    (Mem.loadBytes (.obj b o) 8 1 >>= fun bs => (monadLift (CVal.decode bs) : Achates.M U64)).run M =
      .ok (⟨leNum (l.take 8)⟩, M) := by
  have hb := bytesAt_region h 0 8 (by omega)
  obtain ⟨b', o', blk, he, hb', hlive, h0, hn, -⟩ := h
  cases he
  have hacc : AccessOk M b o 8 1 false := by
    unfold AccessOk; rw [hb']
    exact ⟨hlive, h0, by omega, by simp, .inl (le_refl _)⟩
  rw [run_bind_of_ok (by rw [run_loadBytes_if, if_pos hacc])]
  simp only [Nat.cast_zero, add_zero] at hb
  rw [hb, show List.slice 0 (0 + 8) l = l.take 8 by simp [List.slice]]
  have := leNat_region (l.take 8)
  show (monadLift (CVal.decode (α := U64) _) : Achates.M U64).run M = _
  rw [show CVal.decode (α := U64) ((l.take 8).map byte).toArray = _ from leNat_region (l.take 8)]
  rfl

/-- The bytes of `v` from the highest down. -/
def beBytes (v : BitVec 64) : List Aeneas.Std.U8 :=
  [⟨(v >>> 56).setWidth 8⟩, ⟨(v >>> 48).setWidth 8⟩, ⟨(v >>> 40).setWidth 8⟩, ⟨(v >>> 32).setWidth 8⟩,
   ⟨(v >>> 24).setWidth 8⟩, ⟨(v >>> 16).setWidth 8⟩, ⟨(v >>> 8).setWidth 8⟩, ⟨(v >>> 0).setWidth 8⟩]

theorem encode_swap (v : BitVec 64) :
    CVal.encode (⟨swap64 v⟩ : U64) = ((beBytes v).map byte).toArray := by
  have key : ∀ k, k < 8 → MByte.byte (UInt8.ofNat ((swap64 v).toNat >>> (8 * k))) =
      byte ⟨(v >>> (56 - 8 * k)).setWidth 8⟩ := by
    intro k hk
    unfold byte toU8
    congr 1
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : (swap64 v).getLsbD (8 * k + i) = v.getLsbD (56 - 8 * k + i) := by
      rw [swap64_bit _ _ (by omega)]
      congr 1
      omega
    simp only [BitVec.getLsbD] at this
    simp only [UInt8.toBitVec_ofNat', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, hi, decide_true,
      Bool.true_and, this]
    show _ = ((v >>> (56 - 8 * k)).setWidth 8).getLsbD i
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rfl
  show leBytes 8 (swap64 v).toNat = _
  unfold leBytes
  apply Array.ext
  · rfl
  · intro i h1 h2
    have hi : i < 8 := by simpa using h1
    rw [Array.getElem_ofFn, key i hi]
    interval_cases i <;> rfl
end Equiv
