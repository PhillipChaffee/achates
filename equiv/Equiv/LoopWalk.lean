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

/-- `p - q` for two places of one string: undefined where the difference
does not fit `ptrdiff_t`. -/
theorem walk_diff (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i j : Nat) :
    (Ptr.diff (.obj b (o + (i : Int))) (.obj b (o + (j : Int))) 1).run m' =
      if (i : Int) - (j : Int) < -9223372036854775808 ∨ (i : Int) - (j : Int) ≥ 9223372036854775808 then
        .error (.ub "pointer difference not representable in ptrdiff_t")
      else .ok (SInt.ofInt 64 ((i : Int) - (j : Int)), m') := by
  obtain ⟨blk, hb, hl, -⟩ := region_blk hr hf
  unfold Ptr.diff
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o + j) hb hl]
  simp only [Equiv.except_bind_ok, ↓reduceIte, StateT.run_pure, Equiv.except_pure]
  rw [show o + (i : Int) - (o + (j : Int)) = (i : Int) - (j : Int) by omega, Int.natCast_one,
    Int.ediv_one]
  by_cases h : (i : Int) - (j : Int) < -9223372036854775808 ∨ (i : Int) - (j : Int) ≥ 9223372036854775808
  · simp [h]
    rfl
  · simp [h]
    rfl

/-- `<` on two `ptrdiff_t` values that did not wrap. -/
theorem ofInt64_lt (x y : Int) (hx0 : -9223372036854775808 ≤ x) (hx1 : x < 9223372036854775808)
    (hy0 : -9223372036854775808 ≤ y) (hy1 : y < 9223372036854775808) :
    decide (SInt.ofInt 64 x < SInt.ofInt 64 y) = decide (x < y) := by
  have e : ∀ z : Int, -9223372036854775808 ≤ z → z < 9223372036854775808 → (SInt.ofInt 64 z).bv.toInt = z := by
    intro z h0 h1
    simp only [SInt.ofInt, BitVec.toInt_ofInt, Int.bmod]
    omega
  have h : (SInt.ofInt 64 x < SInt.ofInt 64 y) = (x < y) := by
    apply propext
    change (SInt.ofInt 64 x).bv.toInt < (SInt.ofInt 64 y).bv.toInt ↔ _
    rw [e x hx0 hx1, e y hy0 hy1]
  simp only [h]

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

theorem toS_cI8_eq (x : Aeneas.Std.U8) (n : Nat) (hn : n < 128) :
    (SInt.toS 32 (cI8 x) = SInt.ofInt 32 (n : Int)) = (x.val = n) := by
  apply propext
  have hx : x.bv.toNat < 256 := x.bv.isLt
  have h1 : (SInt.toS 32 (cI8 x)).bv.toInt = x.bv.toInt := by
    simp only [SInt.toS, SInt.ofInt, cI8, SInt.toInt, BitVec.toInt_ofInt]
    have := @BitVec.toInt_lt 8 x.bv
    have := @BitVec.le_toInt 8 x.bv
    simp only [Int.bmod]; omega
  have h2 : (SInt.ofInt 32 (n : Int)).bv.toInt = n := by
    simp only [SInt.ofInt, BitVec.toInt_ofInt, Int.bmod]; omega
  constructor
  · intro h
    rw [h, h2] at h1
    simp only [BitVec.toInt_eq_toNat_cond] at h1
    change x.bv.toNat = n
    split_ifs at h1 <;> omega
  · intro h
    have h3 : x.bv.toInt = n := by
      change x.bv.toNat = n at h
      simp only [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
    have : (SInt.toS 32 (cI8 x)).bv = (SInt.ofInt 32 (n : Int)).bv := BitVec.eq_of_toInt_eq (by rw [h1, h2, h3])
    cases hh : SInt.toS 32 (cI8 x); cases hh2 : SInt.ofInt 32 (n : Int); simp_all
theorem u8_eq_lit (x : Aeneas.Std.U8) (n : Nat) (hn : n < 256) :
    (x.bv = BitVec.ofNat 8 n) = (x.val = n) := by
  apply propext
  constructor
  · intro h; change x.bv.toNat = n; rw [h, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  · intro h; change x.bv.toNat = n at h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact h
@[equiv_loop] theorem toS_cI8_bne0 (x : Aeneas.Std.U8) : (SInt.toS 32 (cI8 x) != 0) = (x != 0#u8) := by
  have h := toS_cI8_eq x 0 (by decide)
  have e := u8_eq_lit x 0 (by decide)
  change (!decide (SInt.toS 32 (cI8 x) = SInt.ofInt 32 ((0:Nat):Int))) = !decide (x.bv = BitVec.ofNat 8 0)
  simp only [h, e]
theorem toS_cI8_beq (x : Aeneas.Std.U8) (n : Nat) (hn : n < 128) :
    (SInt.toS 32 (cI8 x) == SInt.ofInt 32 (n : Int)) = decide (x.val = n) := by
  change decide (SInt.toS 32 (cI8 x) = SInt.ofInt 32 (n:Int)) = _
  simp only [toS_cI8_eq x n hn]
@[equiv_loop] theorem cI8_bne0 (x : Aeneas.Std.U8) : (cI8 x != 0) = (x != 0#u8) := by
  have e := u8_eq_lit x 0 (by decide)
  have h : (cI8 x = 0) = (x.bv = BitVec.ofNat 8 0) := by
    apply propext
    constructor
    · intro h; exact congrArg SInt.bv h
    · intro h; cases x; simp only [cI8] at *; rw [h]; rfl
  change (!decide (cI8 x = 0)) = !decide (x.bv = BitVec.ofNat 8 0)
  simp only [h]
@[equiv_loop] theorem ofBool_bne0 (b : Bool) : (Equiv.ofBool b != 0) = b := by cases b <;> rfl
/-- C's `return b != 0` of an `int` made from a `bool` (`(x == 0) != 0`), as
the `bool` itself. Not in `equiv_unfold`, which unfolds `SInt.ofBool` first;
`loop_leaf` rewrites with it before it does. -/
theorem sofBool_bne0 (b : Bool) : (SInt.ofBool 32 b != 0) = b := by cases b <;> rfl

theorem toU8_bv (a : Achates.I8) : (SInt.toU 8 a).bv = a.bv := by
  simp only [SInt.toU, UInt.ofInt, SInt.toInt]
  exact BitVec.ofInt_toInt
@[equiv_loop] theorem toS_toU_lt (a b : Achates.I8) :
    decide (UInt.toS 32 (SInt.toU 8 a) < UInt.toS 32 (SInt.toU 8 b)) = decide (Equiv.charU8 a < Equiv.charU8 b) := by
  have h : (UInt.toS 32 (SInt.toU 8 a) < UInt.toS 32 (SInt.toU 8 b)) = (Equiv.charU8 a < Equiv.charU8 b) := by
    apply propext
    change (UInt.toS 32 (SInt.toU 8 a)).bv.toInt < (UInt.toS 32 (SInt.toU 8 b)).bv.toInt ↔ a.bv.toNat < b.bv.toNat
    simp only [UInt.toS, toU8_bv]
    have ha := a.bv.isLt
    have hb := b.bv.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    split_ifs <;> omega
  simp only [h]

/-- A byte that is not the NUL is before the string's end. -/
theorem cat_lt_of_bne {s : List Aeneas.Std.U8} {i : Nat} (h : (cat s i != 0#u8) = true) :
    i < s.length := by
  apply cat_lt_of_ne
  intro h0
  rw [h0] at h
  exact absurd h (by decide)

theorem toS_cI8_beq_lit (x : Aeneas.Std.U8) (n : Nat) (hn : n < 128) :
    (SInt.toS 32 (cI8 x) == (no_index (OfNat.ofNat n) : Achates.I32)) = decide (x.val = n) :=
  toS_cI8_beq x n hn
theorem u8_eq_ofNat (x : Aeneas.Std.U8) (n : Nat) (h) :
    (x = Aeneas.Std.UScalar.ofNat n h) = (x.val = n) := by
  apply propext
  constructor
  · intro e; rw [e]; rfl
  · intro e; apply Aeneas.Std.UScalar.eq_of_val_eq; rw [e]; rfl
theorem cat_lt_of_val {s : List Aeneas.Std.U8} {i n : Nat} (h : (cat s i).val = n) (hn : n ≠ 0) :
    i < s.length := by
  apply cat_lt_of_ne
  intro h0
  rw [h0] at h
  exact hn h.symm
theorem cat_lt_of_test {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} {s : List Aeneas.Std.U8} {i : Nat}
    (h0 : f 0#u8 = .ok false) (h : f (cat s i) = .ok true) : i < s.length := by
  apply cat_lt_of_ne
  intro hz
  rw [hz, h0] at h
  simp at h
theorem ne_of_test {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} {s : List Aeneas.Std.U8} {i e : Nat}
    (h1 : f (cat s i) = .ok true) (h2 : f (cat s e) = .ok false) : i ≠ e := by
  intro he
  rw [he, h2] at h1
  simp at h1
theorem ascii_of_range {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} {s : List Aeneas.Std.U8} {a e i : Nat}
    (hf : ∀ c, f c = .ok true → c.val < 128)
    (hr : ∀ k, a ≤ k → k < e → f (cat s k) = .ok true) (h1 : a ≤ i) (h2 : i < e) :
    (cat s i).val < 128 := hf _ (hr i h1 h2)
theorem toS_cI8_lt (a b : Aeneas.Std.U8) (ha : a.val < 128) (hb : b.val < 128) :
    decide (SInt.toS 32 (cI8 a) < SInt.toS 32 (cI8 b)) = decide (a < b) := by
  have h : (SInt.toS 32 (cI8 a) < SInt.toS 32 (cI8 b)) = (a < b) := by
    apply propext
    change (SInt.toS 32 (cI8 a)).bv.toInt < (SInt.toS 32 (cI8 b)).bv.toInt ↔ a.bv.toNat < b.bv.toNat
    have e : ∀ x : Aeneas.Std.U8, x.val < 128 → (SInt.toS 32 (cI8 x)).bv.toInt = x.bv.toNat := by
      intro x hx
      change x.bv.toNat < 128 at hx
      simp only [SInt.toS, SInt.ofInt, cI8, SInt.toInt, BitVec.toInt_ofInt]
      simp only [BitVec.toInt_eq_toNat_cond, Int.bmod]
      split_ifs <;> omega
    rw [e a ha, e b hb]
    omega
  simp only [h]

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
