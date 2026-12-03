import Equiv.Libc
import Equiv.LoopStore
/-!
A pointer that walks a region of the caller's memory, as a loop over a
`bstr` does: `Ptr.add` from a place inside the region, a byte load there,
and the rest of a region as a region.
-/
open Achates
namespace Equiv.Loop

/-- A C byte, from the Rust byte it corresponds to. -/
def cU8 (x : Aeneas.Std.U8) : Achates.U8 := ⟨x.bv⟩

attribute [equiv_unfold] cU8

theorem region_blk {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    ∃ blk, m'.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ o ∧ o + bs.length ≤ blk.data.size ∧
      ∀ i (h : i < bs.length), blk.data[o.toNat + i]? = some (byte bs[i]) := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := hr
  cases hp
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨blk, by rw [hf b hlt, hb], hl, h0, hsz, hd⟩

/-- `Ptr.add` from offset `k` of a region to a place still in it, or one
past its end. -/
theorem rg_add {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (k : Int) (es : Nat) (i : Int) (h0 : 0 ≤ k + i * es) (h1 : k + i * es ≤ bs.length) :
    (Ptr.add (.obj b (o + k)) es i).run m' = .ok (.obj b (o + (k + i * es)), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk hr hf
  rw [run_add hb hl (by omega) (by omega), Int.add_assoc]

/-- The same from the region's start. -/
theorem rg_add0 {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (es : Nat) (i : Int) (h0 : 0 ≤ i * es) (h1 : i * es ≤ bs.length) :
    (Ptr.add (.obj b o) es i).run m' = .ok (.obj b (o + i * es), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk hr hf
  rw [run_add hb hl (by omega) (by omega)]

theorem leNat_one (x : UInt8) : leNat #[.byte x] = .ok x.toNat := by
  simp [leNat, Array.foldrM, Array.foldrM.fold, pure, Except.pure, bind, Except.bind]

/-- A byte load at offset `k` of a region. -/
theorem rg_load {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (k : Int) (h0 : 0 ≤ k) (h1 : k.toNat < bs.length) :
    (Mem.load Achates.U8 (.obj b (o + k))).run m' = .ok (cU8 (bs[k.toNat]'h1), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, hd⟩ := region_blk hr hf
  refine run_load hb hl (by omega) (by change o + k + (1 : Nat) ≤ _; omega) (Or.inl (by decide)) ?_
  have hx := hd k.toNat h1
  have ht : (o + k).toNat = o.toNat + k.toNat := by omega
  have he : blk.data.extract (o + k).toNat ((o + k).toNat + CVal.size Achates.U8) =
      #[byte (bs[k.toNat]'h1)] := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_extract]
    change (if j < min ((o + k).toNat + 1) blk.data.size - (o + k).toNat then _ else _) = _
    by_cases hj : j = 0
    · subst hj
      rw [if_pos (by omega), Nat.add_zero, ht, hx]; rfl
    · rw [if_neg (by omega), Array.getElem?_eq_none (by simp; omega)]
  rw [he]
  change (do pure (UInt.ofNat 8 (← leNat #[MByte.byte (toU8 (bs[k.toNat]'h1))])) : Except Err Achates.U8) = _
  rw [leNat_one]
  change Except.ok (UInt.ofNat 8 (toU8 (bs[k.toNat]'h1)).toNat) = _
  congr 1
  simp only [cU8, UInt.ofNat, toU8, UInt8.toNat_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same at the region's start. -/
theorem rg_load0 {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h1 : 0 < bs.length) :
    (Mem.load Achates.U8 (.obj b o)).run m' = .ok (cU8 (bs[0]'h1), m') := by
  have := rg_load hr hf 0 (Int.le_refl 0) h1
  simpa using this

/-- The rest of a region from offset `k`. -/
theorem region_drop {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (k : Nat) (hk : k ≤ bs.length) :
    Region m (.obj b (o + k)) (bs.drop k) := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := hr
  cases hp
  refine ⟨b, o + k, blk, rfl, hb, hl, by omega, by simp; omega, ?_⟩
  intro i hi
  simp only [List.length_drop] at hi
  have := hd (k + i) (by omega)
  rw [show (o + (k : Int)).toNat + i = o.toNat + (k + i) by omega, this]
  simp

/-- The start of a region, `k` bytes of it. -/
theorem region_take {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (k : Nat) :
    Region m (.obj b o) (bs.take k) := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := hr
  cases hp
  refine ⟨b, o, blk, rfl, hb, hl, h0, by simp; omega, ?_⟩
  intro i hi
  simp only [List.length_take] at hi
  have := hd i (by omega)
  rw [this]
  simp

end Equiv.Loop
