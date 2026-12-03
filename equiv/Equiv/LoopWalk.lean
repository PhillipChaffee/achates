import Equiv.Libc
import Equiv.Port
import Equiv.LoopRegion
/-!
The loop tier, walks over C strings: a pointer that advances over a region
ending in a NUL, read as `char`, against the port's `cstr_at` on the slice
the region holds. Both sides read `cat s i`: the byte at `i`, or the NUL
from the slice's end on.
-/
open Achates
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace Equiv.Loop

/-- A C `char`, from the Rust byte it corresponds to. -/
def cI8 (x : Aeneas.Std.U8) : Achates.I8 := ⟨x.bv⟩

theorem charU8_inj {a b : Achates.I8} : (Equiv.charU8 a = Equiv.charU8 b) = (a = b) := by
  apply propext
  constructor
  · intro h
    have : a.bv = b.bv := by
      have := congrArg Aeneas.Std.UScalar.bv h
      exact this
    cases a; cases b; simp_all
  · intro h; rw [h]

/-- The byte at `i` of the C string that holds `s`: 0 from its end on. -/
def cat (s : List Aeneas.Std.U8) (i : Nat) : Aeneas.Std.U8 := s.getD i 0#u8

theorem cat_ge {s : List Aeneas.Std.U8} {i : Nat} (h : s.length ≤ i) : cat s i = 0#u8 := by
  simp [cat, List.getD, List.getElem?_eq_none h]

theorem cat_lt_of_ne {s : List Aeneas.Std.U8} {i : Nat} (h : cat s i ≠ 0#u8) : i < s.length := by
  by_contra hn
  exact h (cat_ge (by omega))

theorem cat_get {s : List Aeneas.Std.U8} {i : Nat} (hi : i < (s ++ [(⟨0⟩ : Aeneas.Std.U8)]).length) :
    (s ++ [(⟨0⟩ : Aeneas.Std.U8)])[i] = cat s i := by
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h : i < s.length
  · simp [cat, List.getD, List.getElem_append_left h, List.getElem?_eq_getElem h]
  · have : i = s.length := by omega
    subst this
    simp [cat, List.getD]
    rfl

/-- The port's read of a C string. -/
theorem cstr_at_eq (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize) :
    rmpv_misc.clib.cstr_at s i = .ok (cat s.val i.val) := by
  unfold rmpv_misc.clib.cstr_at
  by_cases h : i.val < s.val.length
  · have hlt : i < Aeneas.Std.Slice.len s := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [Equiv.index_ok s i h]
    simp [cat, List.getD, List.getElem?_eq_getElem h]
  · have hlt : ¬ i < Aeneas.Std.Slice.len s := by scalar_tac
    simp only [hlt, ↓reduceIte]
    rw [cat_ge (by omega)]

section
variable {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}

/-- A `char` load `i` bytes into a C string. -/
theorem walk_load (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i : Nat) (hi : i ≤ s.length) :
    (Mem.load Achates.I8 (.obj b (o + (i : Int)))).run m' = .ok (cI8 (cat s i), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, hd⟩ := region_blk hr hf
  simp only [List.length_append, List.length_singleton] at hsz hd
  have h1 : i < s.length + 1 := by omega
  refine run_load hb hl (by omega) (by change o + i + (1 : Nat) ≤ _; omega) (Or.inl (by decide)) ?_
  have hx := hd i h1
  have ht : (o + (i : Int)).toNat = o.toNat + i := by omega
  have he : blk.data.extract (o + (i : Int)).toNat ((o + (i : Int)).toNat + CVal.size Achates.I8) =
      #[byte (cat s i)] := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_extract]
    change (if j < min ((o + (i : Int)).toNat + 1) blk.data.size - (o + (i : Int)).toNat then _ else _) = _
    by_cases hj : j = 0
    · subst hj
      rw [if_pos (by omega), Nat.add_zero, ht, hx, cat_get]; rfl
    · rw [if_neg (by omega), Array.getElem?_eq_none (by simp; omega)]
  rw [he]
  change (do pure (⟨BitVec.ofNat 8 (← leNat #[MByte.byte (toU8 (cat s i))])⟩ : Achates.I8) : Except Err Achates.I8) = _
  rw [leNat_one]
  change Except.ok (⟨BitVec.ofNat 8 (toU8 (cat s i)).toNat⟩ : Achates.I8) = _
  congr 1
  simp only [cI8, toU8, UInt8.toNat_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same at the string's start. -/
theorem walk_load0 (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Mem.load Achates.I8 (.obj b o)).run m' = .ok (cI8 (cat s 0), m') := by
  simpa using walk_load hr hf 0 (Nat.zero_le _)

/-- `p + 0`, as `p[0]` is written. -/
theorem walk_add0 (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i : Nat) (hi : i ≤ s.length) :
    (Ptr.add (.obj b (o + (i : Int))) 1 (SInt.toInt (0 : Achates.I32))).run m' =
      .ok (.obj b (o + (i : Int)), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk hr hf
  simp only [List.length_append, List.length_singleton] at hsz
  have h0 : SInt.toInt (0 : Achates.I32) = 0 := rfl
  rw [run_add hb hl (by rw [h0]; omega) (by rw [h0]; omega), h0]
  simp

/-- `p + 1` from a place before the NUL. -/
theorem walk_add1 (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i : Nat) (hi : i ≤ s.length) :
    (Ptr.add (.obj b (o + (i : Int))) 1 1).run m' = .ok (.obj b (o + ((i + 1 : Nat) : Int)), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk hr hf
  simp only [List.length_append, List.length_singleton] at hsz
  rw [run_add hb hl (by omega) (by omega)]
  congr 2
  simp only [Ptr.obj.injEq, true_and]
  omega

/-- `p - q` for two places of one string. -/
theorem walk_diff (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i j : Nat) :
    (Ptr.diff (.obj b (o + (i : Int))) (.obj b (o + (j : Int))) 1).run m' =
      .ok (SInt.ofInt 64 ((i : Int) - (j : Int)), m') := by
  obtain ⟨blk, hb, hl, -⟩ := region_blk hr hf
  unfold Ptr.diff
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o + j) hb hl]
  simp only [Equiv.except_bind_ok, ↓reduceIte, StateT.run_pure, Equiv.except_pure]
  rw [show o + (i : Int) - (o + (j : Int)) = (i : Int) - (j : Int) by omega]
  simp
  rfl

/-- `p < q` for two places of one string. -/
theorem walk_lt (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i j : Nat) :
    (Ptr.lt (.obj b (o + (i : Int))) (.obj b (o + (j : Int)))).run m' = .ok (decide (i < j), m') := by
  obtain ⟨blk, hb, hl, -⟩ := region_blk hr hf
  unfold Ptr.lt Ptr.cmp
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o + j) hb hl]
  simp only [Equiv.except_bind_ok, StateT.run_pure, Equiv.except_pure]
  simp
  rfl

end

/-- A fact about every place of a range, one place on. -/
theorem range_succ {P : Nat → Prop} {a i : Nat} (h : ∀ k, a ≤ k → k < i → P k) (hi : P i) :
    ∀ k, a ≤ k → k < i + 1 → P k := by
  intro k h1 h2
  by_cases hk : k < i
  · exact h k h1 hk
  · have : k = i := by omega
    subst this
    exact hi

/-- The empty range. -/
theorem range_nil {P : Nat → Prop} (a : Nat) : ∀ k, a ≤ k → k < a → P k := by
  intro k h1 h2
  omega

end Equiv.Loop
