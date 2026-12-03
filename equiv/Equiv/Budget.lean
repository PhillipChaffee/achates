import Equiv.Mem
import Equiv.Libc
import Equiv.Port
/-!
Tier 2: reading single bytes of a caller's region, on both sides.

The C side computes `p + i` on a region's pointer and loads the byte there,
in a memory that keeps the caller's blocks; the port indexes the slice. The
lemmas here give both as the same element of the region's bytes, and the
integer facts that turn the bounds and the comparisons of the bytes into
linear arithmetic over natural numbers.
-/
open Achates
namespace Equiv

/-- `p + i` on a region's pointer, in a memory that keeps the caller's
blocks, while it stays in the region or one past its end. The offset `k` in
bytes is a hypothesis, so that a rule can give it in its simplest form. -/
theorem s_add_frame {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8} {es : Nat} {i k : Int}
    (hp : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (hk : i * es = k) (h0 : 0 ≤ k) (hn : k ≤ bs.length) :
    (Ptr.add (.obj b o) es i).run m' = .ok (.obj b (o + k), m') := by
  subst hk
  obtain ⟨_, _, blk, he, hb, hl, ho, hsz, -⟩ := hp
  cases he
  have hb' := hf b (Array.getElem?_eq_some_iff.mp hb).1
  rw [hb] at hb'
  exact run_add hb' hl (by omega) (by omega)

/-- The bytes of a one-byte load at `o'` inside a region that starts at `o`. -/
theorem region_extract {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (hp : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o') (h1 : o' - o < bs.length) :
    (Mem.loadBytes (.obj b o') 1 1).run m' =
      .ok (#[byte (bs[(o' - o).toNat]'(by omega))], m') := by
  obtain ⟨_, _, blk, he, hb, hl, ho, hsz, hd⟩ := hp
  cases he
  have hb' := hf b (Array.getElem?_eq_some_iff.mp hb).1
  rw [hb] at hb'
  rw [run_loadBytes (al := 1) hb' hl (by omega) (by omega) (by simp)]
  congr 2
  have hk := hd (o' - o).toNat (by omega)
  have ht : o.toNat + (o' - o).toNat = o'.toNat := by omega
  rw [ht] at hk
  apply Array.ext
  · simp only [Array.size_extract, List.size_toArray, List.length_cons, List.length_nil]
    have := (Array.getElem?_eq_some_iff.mp hk).1
    omega
  · intro i h2 h3
    have hi : i = 0 := by simp at h3; omega
    subst hi
    have := (Array.getElem?_eq_some_iff.mp hk)
    simp only [Array.getElem_extract, Nat.add_zero, List.getElem_toArray, List.getElem_cons_zero]
    exact this.2

theorem leNat_byte (x : UInt8) : leNat #[.byte x] = .ok x.toNat := by
  simp [leNat, Array.foldrM, Array.foldrM.fold, pure, Except.pure, bind, Except.bind]

theorem toU8_toNat (x : Aeneas.Std.U8) : (toU8 x).toNat = x.bv.toNat := rfl

/-- A load of an `unsigned char` inside a region, in a memory that keeps
the caller's blocks: the region's byte there. -/
theorem s_load_u8_frame {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (hp : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o') (h1 : o' - o < bs.length) :
    (Mem.load U8 (.obj b o')).run m' = .ok (⟨Aeneas.Std.UScalar.bv (bs[(o' - o).toNat]'(by omega))⟩, m') := by
  unfold Mem.load
  simp only [StateT.run_bind]
  have := region_extract hp hf h0 h1
  simp only [CVal.size, CVal.align, Nat.reduceDiv] at this ⊢
  rw [this]
  simp only [Equiv.except_bind_ok, CVal.decode, byte, leNat_byte, toU8_toNat]
  simp only [StateT.run, liftM, monadLift, MonadLift.monadLift, bind, Except.bind, pure, Except.pure,
    StateT.lift, UInt.ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same for a `char`: the byte's bits as a signed value. -/
theorem s_load_i8_frame {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (hp : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o') (h1 : o' - o < bs.length) :
    (Mem.load I8 (.obj b o')).run m' = .ok (⟨Aeneas.Std.UScalar.bv (bs[(o' - o).toNat]'(by omega))⟩, m') := by
  unfold Mem.load
  simp only [StateT.run_bind]
  have := region_extract hp hf h0 h1
  simp only [CVal.size, CVal.align, Nat.reduceDiv] at this ⊢
  rw [this]
  simp only [Equiv.except_bind_ok, CVal.decode, byte, leNat_byte, toU8_toNat]
  simp only [StateT.run, liftM, monadLift, MonadLift.monadLift, bind, Except.bind, pure, Except.pure,
    StateT.lift, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Integer facts for the bounds and for comparisons of bytes -/

/-- The value of a Rust unsigned literal. -/
theorem r_ulit_toNat {ty : Aeneas.Std.UScalarTy} (n : Nat) (h : n ≤ Aeneas.Std.UScalar.cMax ty) :
    (Aeneas.Std.UScalar.ofNat (ty := ty) n h).bv.toNat = n := rfl

/-- A C unsigned value widened to a signed type that holds it, as a number. -/
theorem c_utoS_toNat {w : Nat} (v : Nat) (a : UInt w) (h : w ≤ v) :
    (UInt.toS v a).bv.toNat = a.bv.toNat := by
  simp only [Equiv.c_utoS, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.bv.isLt (Nat.pow_le_pow_right (by decide) h))

/-- After `equiv_unfold`, the C `int` made from a comparison and tested
against 0 is the comparison. -/
theorem c_truth_ne_zero (c : Bool) :
    (!decide ((if c = true then 1#32 else 0#32) = 0#32)) = c := by
  cases c <;> decide

theorem int_add_sub_cancel (a b : Int) : a + b - a = b := by omega

/-- The value of a Rust unsigned literal, as an index. -/
theorem r_ulit_val {ty : Aeneas.Std.UScalarTy} (n : Nat) (h : n ≤ Aeneas.Std.UScalar.cMax ty) :
    (Aeneas.Std.UScalar.ofNat (ty := ty) n h).val = n := rfl

attribute [equiv_nat] r_ulit_toNat c_utoS_toNat Equiv.c_stoU Equiv.c_stoInt
  BitVec.reduceSignExtend BitVec.reduceToNat BitVec.reduceToInt BitVec.reduceOfNat Nat.reduceLeDiff
  Nat.reduceMul Nat.cast_ofNat Int.reduceMul Int.reduceAdd Int.reduceSub Nat.cast_one Int.mul_one
  Int.zero_mul Int.add_zero int_add_sub_cancel Int.sub_self Int.reduceToNat Int.toNat_zero
  Nat.cast_zero Int.one_mul

end Equiv
