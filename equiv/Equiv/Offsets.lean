import Equiv.Libc
import Equiv.Port
import Equiv.CStr
/-!
Tier 2: offsets into regions. Pointer arithmetic that stays inside a
region of the caller's memory, the part of a region from an offset on
(the C side of a Rust `&s[i..]`), what a write leaves in a block, and the
`struct bstr` value a function builds and returns.
-/
namespace Equiv
open Achates

/-- `p + i` for `p` inside (or at the end of) a region of a caller's memory,
in a memory that keeps the caller's blocks, while the result stays inside
the region or at its end. -/
theorem s_add_in {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8} {es : Nat} {i : Int}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o' + i * es) (hn : o' + i * es ≤ o + bs.length) :
    (Ptr.add (.obj b o') es i).run m' = .ok (.obj b (o' + i * es), m') := by
  obtain ⟨_, _, blk, he, hb, hl, h0', hsz, -⟩ := hr
  cases he
  have hb' := hf b (Array.getElem?_eq_some_iff.mp hb).1
  rw [hb] at hb'
  exact run_add hb' hl (by omega) (by omega)

theorem s_sub_in {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8} {es : Nat} {i : Int}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o' - i * es) (hn : o' - i * es ≤ o + bs.length) :
    (Ptr.sub (.obj b o') es i).run m' = .ok (.obj b (o' - i * es), m') := by
  have := s_add_in (o' := o') (i := -i) (es := es) hr hf (by rw [Int.neg_mul]; omega) (by rw [Int.neg_mul]; omega)
  rw [Int.neg_mul] at this
  exact this

/-- The part of a region from an offset inside it (or at its end) on. -/
theorem region_at {m : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (h0 : o ≤ o') (hn : o' ≤ o + bs.length) :
    Region m (.obj b o') (bs.drop (o' - o).toNat) := by
  obtain ⟨_, _, blk, he, hb, hl, h0', hsz, hd⟩ := h
  cases he
  refine ⟨b, o', blk, rfl, hb, hl, by omega, ?_, ?_⟩
  · rw [List.length_drop]; omega
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have := hd ((o' - o).toNat + i) (by omega)
    rw [← this]
    congr 1
    omega

theorem index_from (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize) :
    Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s { start := i } =
      if (Aeneas.Std.UScalar.bv i).toNat ≤ s.val.length then .ok (s.drop i) else .fail .undef := rfl

/-- `&s[i..]` with `i` in range. -/
theorem index_from_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (h : (Aeneas.Std.UScalar.bv i).toNat ≤ s.val.length) :
    Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s { start := i } =
      .ok (s.drop i) := by
  rw [index_from, if_pos h]

/-- A `usize` subtraction that does not wrap. -/
theorem usub_ok {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty) (h : y.bv.toNat ≤ x.bv.toNat) :
    (x - y : Aeneas.Std.Result (Aeneas.Std.UScalar ty)) = .ok ⟨x.bv - y.bv⟩ := by
  rw [r_usub, if_neg (by rw [BitVec.lt_def]; omega)]

theorem div_top {w : Nat} (x : BitVec (w + 1)) :
    x.toNat / 2 ^ w = if 2 ^ w ≤ x.toNat then 1 else 0 := by
  have h := x.isLt
  have h3 : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

/-- A signed value as a number, with no case split: its sign bit is a
quotient, which `omega` takes as it is. -/
theorem toInt_div {w : Nat} (x : BitVec (w + 1)) :
    x.toInt = (x.toNat : Int) - ((x.toNat / 2 ^ w : Nat) : Int) * ((2 ^ (w + 1) : Nat) : Int) := by
  have h3 : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [BitVec.toInt_eq_toNat_cond, div_top]
  split <;> rename_i h
  · rw [if_neg (by omega)]; simp
  · rw [if_pos (by omega)]; simp

/-- A sign extension as a number, with no case split. -/
theorem toNat_signExtend_div {w : Nat} (x : BitVec (w + 1)) (v : Nat) :
    (x.signExtend v).toNat = x.toNat % 2 ^ v + (x.toNat / 2 ^ w) * (2 ^ v - 2 ^ (w + 1)) := by
  have h3 : (2 : Nat) ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, div_top, BitVec.msb_eq_decide]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  split <;> simp

/-! The same at the widths the two sides use, with every constant written
out and no subtraction of naturals, on which `omega` would split. -/

theorem toInt_div8 (x : BitVec 8) :
    x.toInt = (x.toNat : Int) - ((x.toNat / 128 : Nat) : Int) * 256 := by
  simpa using toInt_div (w := 7) x
theorem toInt_div16 (x : BitVec 16) :
    x.toInt = (x.toNat : Int) - ((x.toNat / 32768 : Nat) : Int) * 65536 := by
  simpa using toInt_div (w := 15) x
theorem toInt_div32 (x : BitVec 32) :
    x.toInt = (x.toNat : Int) - ((x.toNat / 2147483648 : Nat) : Int) * 4294967296 := by
  simpa using toInt_div (w := 31) x
theorem toInt_div64 (x : BitVec 64) :
    x.toInt = (x.toNat : Int) - ((x.toNat / 9223372036854775808 : Nat) : Int) * 18446744073709551616 := by
  simpa using toInt_div (w := 63) x

theorem toNat_signExtend_le {w : Nat} (x : BitVec (w + 1)) (v : Nat) (h : w + 1 ≤ v) :
    (x.signExtend v).toNat = x.toNat + (x.toNat / 2 ^ w) * 2 ^ v - (x.toNat / 2 ^ w) * 2 ^ (w + 1) := by
  have hx := x.isLt
  have hle : 2 ^ (w + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) h
  rw [toNat_signExtend_div, Nat.mod_eq_of_lt (by omega), div_top]
  split
  · simp only [Nat.one_mul]; omega
  · simp

/-- An `int` as a `size_t`. -/
theorem toNat_signExtend_32_64 (x : BitVec 32) :
    (x.signExtend 64).toNat = x.toNat + (x.toNat / 2147483648) * 18446744069414584320 := by
  have h := toNat_signExtend_le (w := 31) x 64 (by decide)
  simp only [Nat.reduceAdd, Nat.reducePow] at h
  omega

/-- An `i32` as a `usize`. The difference of the two widths' powers is
written as a product: the kernel evaluates a closed `2 ^ numBits - c` one
step per unit of `c`. -/
theorem toNat_signExtend_32_usize (x : BitVec 32) :
    (x.signExtend System.Platform.numBits).toNat =
      x.toNat + (x.toNat / 2147483648) * ((2 ^ (System.Platform.numBits - 32) - 1) * 4294967296) := by
  rcases System.Platform.numBits_eq with h | h
  · have h' := toNat_signExtend_le (w := 31) x 32 (by decide)
    rw [h]
    simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at h' ⊢
    omega
  · have h' := toNat_signExtend_le (w := 31) x 64 (by decide)
    rw [h]
    simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at h' ⊢
    omega

/-- A slice's length fits a `usize`, at whichever width that has. -/
theorem length_lt_usize (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    s.val.length < 2 ^ System.Platform.numBits := by
  have h := s.property
  rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def] at h
  rcases System.Platform.numBits_eq with h' | h' <;>
    simp only [Aeneas.Std.UScalarTy.numBits, h'] at h ⊢ <;> omega

theorem drop_val (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize) :
    (s.drop i).val = s.val.drop (Aeneas.Std.UScalar.bv i).toNat := by
  simp [Aeneas.Std.Slice.drop]

/-- The same, with the offset inside the region named. -/
theorem region_at' {m : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (k : Nat) (h0 : o' = o + k) (hn : k ≤ bs.length) :
    Region m (.obj b o') (bs.drop k) := by
  have := region_at (o' := o') h (by omega) (by omega)
  rwa [show (o' - o).toNat = k by omega] at this

theorem write_fold_size (d : Array MByte) (off : Nat) (bs : Array MByte) (k : Nat) :
    ((List.range k).foldl (init := d)
      fun d i => d.setIfInBounds (off + i) (bs[i]?.getD .undef)).size = d.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append]; simpa using ih

/-- A write keeps the size of the block's data. -/
theorem size_write (d : Array MByte) (off : Nat) (bs : Array MByte) :
    (write d off bs).size = d.size := write_fold_size d off bs bs.size

theorem write_fold_get (d : Array MByte) (off : Nat) (bs : Array MByte) (k i : Nat) :
    ((List.range k).foldl (init := d)
      fun d i => d.setIfInBounds (off + i) (bs[i]?.getD .undef))[i]? =
      if off ≤ i ∧ i < off + k ∧ i < d.size then some (bs[i - off]?.getD .undef) else d[i]? := by
  induction k with
  | zero => rw [if_neg (by omega)]; rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Array.getElem?_setIfInBounds, write_fold_size, ih]
    by_cases h : off + k = i
    · subst h
      by_cases h' : off + k < d.size
      · simp [h']
      · simp [h']
    · simp only [h, if_false]
      by_cases h1 : off ≤ i ∧ i < off + k ∧ i < d.size
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

/-- The bytes of a block's data after a write. -/
theorem getElem?_write (d : Array MByte) (off : Nat) (bs : Array MByte) (i : Nat) :
    (write d off bs)[i]? =
      if off ≤ i ∧ i < off + bs.size ∧ i < d.size then some (bs[i - off]?.getD .undef) else d[i]? :=
  write_fold_get d off bs bs.size i

/-- Reading back exactly what a write stored. -/
theorem extract_write_same (d : Array MByte) (off : Nat) (bs : Array MByte) (n : Nat)
    (hn : bs.size = n) (h : off + n ≤ d.size) : (write d off bs).extract off (off + n) = bs := by
  subst hn
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, size_write]
  by_cases hi : i < bs.size
  · rw [if_pos (by omega), getElem?_write, if_pos (by omega)]
    simp [Array.getElem?_eq_getElem hi]
  · rw [if_neg (by omega)]
    simp at hi
    simp [hi]

/-- Reading beside a write. -/
theorem extract_write_other (d : Array MByte) (off : Nat) (bs : Array MByte) (a b : Nat)
    (h : b ≤ off ∨ off + bs.size ≤ a) : (write d off bs).extract a b = d.extract a b := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, Array.getElem?_extract, size_write]
  split
  · rw [getElem?_write, if_neg (by omega)]
  · rfl

open CStr (size_encode_ptr size_encode_uint size_encode_sint decode_encode_obj decode_encode_u64)

theorem store_ptr (p : Ptr) (v : Ptr) : Mem.store p v = Mem.storeBytes p (CVal.encode v) 8 := rfl
theorem store_uint {w : Nat} (p : Ptr) (v : UInt w) :
    Mem.store p v = Mem.storeBytes p (CVal.encode v) (w / 8) := rfl
theorem store_sint {w : Nat} (p : Ptr) (v : SInt w) :
    Mem.store p v = Mem.storeBytes p (CVal.encode v) (w / 8) := rfl

/-- The value a `(struct bstr){p, n}` leaves in its 16 bytes is a view of
the bytes at `p`, when `n` is their number. -/
theorem isBstr_lit {m : Mem} {d : Array MByte} {b : Nat} {o : Int} {x : U64}
    {ys : List Aeneas.Std.U8} (hd : d.size = 16) (hx : x = UInt.ofNat 64 ys.length)
    (hr : Region m (.obj b o) ys) :
    (write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)).size = 16 ∧
      ∃ p, Agg.get Ptr ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ 0 = .ok p ∧
        Agg.get U64 ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ 8 =
          .ok (UInt.ofNat 64 ys.length) ∧ Region m p ys := by
  refine ⟨by rw [size_write, size_write, hd], .obj b o, ?_, ?_, hr⟩
  · show CVal.decode (Array.extract _ 0 (0 + 8)) = _
    rw [extract_write_other _ _ _ _ _ (Or.inl (by omega)),
      extract_write_same _ _ _ 8 (size_encode_ptr _) (by omega), decode_encode_obj]
  · show CVal.decode (Array.extract _ 8 (8 + 8)) = _
    rw [extract_write_same _ _ _ 8 (size_encode_uint _) (by rw [size_write]; omega),
      decode_encode_u64, hx]

/-- The `bstr` a compound literal builds, once the simplifier has joined
its two member stores into one run of bytes: a pointer into a region and
a length that equals the number of bytes viewed. -/
theorem isBstr_app {m : Mem} {b : Nat} {o : Int} {x : U64}
    {ys : List Aeneas.Std.U8} (hx : x = UInt.ofNat 64 ys.length)
    (hr : Region m (.obj b o) ys) :
    (CVal.encode (Ptr.obj b o) ++ CVal.encode x).size = 16 ∧
      ∃ p, Agg.get Ptr ⟨CVal.encode (Ptr.obj b o) ++ CVal.encode x⟩ 0 = .ok p ∧
        Agg.get U64 ⟨CVal.encode (Ptr.obj b o) ++ CVal.encode x⟩ 8 =
          .ok (UInt.ofNat 64 ys.length) ∧ Region m p ys := by
  refine ⟨by simp [size_encode_ptr, size_encode_uint], .obj b o, ?_, ?_, hr⟩
  · show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj b o) ++ CVal.encode x).extract 0 (0 + 8)) = _
    rw [CStr.extract_append_left _ _ _ (size_encode_ptr _), decode_encode_obj]
  · show CVal.decode (α := U64) ((CVal.encode (Ptr.obj b o) ++ CVal.encode x).extract 8 (8 + 8)) = _
    rw [CStr.extract_append_right _ _ _ _ (size_encode_ptr _)
      (by rw [size_encode_ptr, size_encode_uint]), decode_encode_u64, hx]

/-- The `n` bytes of a region from an offset on, while they stay inside
it: the C side of a Rust `&s[k..k + n]`. -/
theorem region_sub {m : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (k n : Nat) (h0 : o' = o + k) (hn : k + n ≤ bs.length) :
    Region m (.obj b o') ((bs.drop k).take n) := by
  obtain ⟨_, _, blk, he, hb, hl, h0', hsz, hd⟩ := region_at' h k h0 (by omega)
  cases he
  rw [List.length_drop] at hsz
  refine ⟨b, o', blk, rfl, hb, hl, h0', ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · intro i hi
    rw [List.getElem_take]
    exact hd i (by rw [List.length_take] at hi; omega)

/-- The reason the undefined `p + i` gives when it leaves its object. -/
def addReason (m : Mem) (b : Nat) (o : Int) (es : Nat) (i : Int) : String :=
  match (Ptr.add (.obj b o) es i).run m with
  | .error (.ub s) => s
  | _ => ""

/-- The size of block `b` of `m`, 0 when there is none. -/
def blockSize (m : Mem) (b : Nat) : Nat := (m.blocks[b]?.map (·.data.size)).getD 0

/-- `p + i` for `p` into the block of a region of a caller's memory, with
nothing known about where the result lies: it is the moved pointer when
that is inside the block or at its end, and undefined otherwise. -/
theorem s_add_any {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8} {es : Nat} {i : Int}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Ptr.add (.obj b o') es i).run m' =
      if 0 ≤ o' + i * es ∧ o' + i * es ≤ blockSize m b then .ok (.obj b (o' + i * es), m')
      else .error (.ub (addReason m' b o' es i)) := by
  obtain ⟨_, _, blk, he, hb, hl, -, -, -⟩ := hr
  cases he
  have hb' := hf b (Array.getElem?_eq_some_iff.mp hb).1
  rw [hb] at hb'
  have hsz : blockSize m b = blk.data.size := by simp only [blockSize, hb, Option.map_some, Option.getD_some]
  rw [hsz]
  by_cases hin : 0 ≤ o' + i * es ∧ o' + i * es ≤ blk.data.size
  · rw [if_pos hin]
    exact run_add hb' hl hin.1 hin.2
  · rw [if_neg hin]
    have he : ∃ s, (Ptr.add (.obj b o') es i).run m' = .error (.ub s) := by
      unfold Ptr.add
      simp only [StateT.run, bind, StateT.bind]
      have := run_live (off := o') hb' hl
      simp only [StateT.run] at this
      rw [this]
      simp only [Except.bind]
      rw [if_pos (by omega)]
      exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := he
    rw [hs]
    simp only [addReason, hs]

/-- The empty region at a place inside a region or at its end. -/
theorem region_in {m : Mem} {b : Nat} {o o' : Int} {bs ys : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (h0 : o ≤ o') (hn : o' ≤ o + bs.length) (hy : ys.length = 0) :
    Region m (.obj b o') ys := by
  have := region_sub (o' := o') h (o' - o).toNat 0 (by omega) (by omega)
  rw [List.length_eq_zero_iff.mp hy]
  simpa using this

/-- A list with no elements is a region at any offset inside the block of a
region, or at the block's end. -/
theorem region_nil {m : Mem} {b : Nat} {o o' : Int} {bs ys : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (h0 : 0 ≤ o') (hn : o' ≤ blockSize m b) (hy : ys.length = 0) :
    Region m (.obj b o') ys := by
  obtain ⟨_, _, blk, he, hb, hl, -, -, -⟩ := h
  cases he
  have hsz : blockSize m b = blk.data.size := by simp only [blockSize, hb, Option.map_some, Option.getD_some]
  rw [hsz] at hn
  rw [List.length_eq_zero_iff.mp hy]
  exact ⟨b, o', blk, rfl, hb, hl, h0, by simpa using hn, by intro i hi; cases hi⟩

/-- `&s[i..j]`. -/
def subslice (s : Aeneas.Std.Slice Aeneas.Std.U8) (i j : Aeneas.Std.Usize) : Aeneas.Std.Slice Aeneas.Std.U8 :=
  .from (s.val.slice i.val j.val) (by
    have := s.property
    simp only [List.slice, List.length_take, List.length_drop]
    omega)

theorem subslice_val (s : Aeneas.Std.Slice Aeneas.Std.U8) (i j : Aeneas.Std.Usize) :
    (subslice s i j).val = (s.val.drop (Aeneas.Std.UScalar.bv i).toNat).take
      ((Aeneas.Std.UScalar.bv j).toNat - (Aeneas.Std.UScalar.bv i).toNat) := by
  simp only [subslice, Aeneas.Std.Slice.from_val, List.slice]
  rfl

/-- `&s[i..j]` with `i ≤ j` and `j` in range. -/
theorem index_range_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (i j : Aeneas.Std.Usize)
    (h1 : (Aeneas.Std.UScalar.bv i).toNat ≤ (Aeneas.Std.UScalar.bv j).toNat)
    (h2 : (Aeneas.Std.UScalar.bv j).toNat ≤ s.val.length) :
    Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) s { start := i, «end» := j } =
      .ok (subslice s i j) := by
  show (if i ≤ j ∧ j.val ≤ s.length then _ else _) = _
  rw [if_pos ⟨h1, h2⟩]
  rfl

/-- A step of the C side that reads no memory, run from `m`. -/
theorem s_lift {α : Type} (x : Except Err α) (m : Mem) :
    (liftM x : M α).run m = match x with
      | .ok a => .ok (a, m)
      | .error e => .error e := by
  cases x <;> rfl

/-- A signed subtraction: the wrapped difference when the difference fits,
undefined otherwise. The test is on the numbers, as `omega` reads it. -/
theorem s_ssub {w : Nat} (a b : SInt w) (m : Mem) :
    (liftM (SInt.sub a b) : M (SInt w)).run m =
      if -(2 ^ (w - 1) : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < (2 ^ (w - 1) : Int) then
        .ok (⟨a.bv - b.bv⟩, m)
      else .error (.ub s!"signed overflow in subtraction: {a.toInt - b.toInt} does not fit in {w} bits") := by
  rw [s_lift]
  unfold SInt.sub SInt.checked
  by_cases h : -(2 ^ (w - 1) : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < (2 ^ (w - 1) : Int)
  · rw [if_pos h, if_pos h]
    show Except.ok (SInt.ofInt w _, m) = _
    simp only [SInt.ofInt, SInt.toInt]
    congr 3
    simp only [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]
  · rw [if_neg h, if_neg h]
    rfl

/-- The same for an addition. -/
theorem s_sadd {w : Nat} (a b : SInt w) (m : Mem) :
    (liftM (SInt.add a b) : M (SInt w)).run m =
      if -(2 ^ (w - 1) : Int) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < (2 ^ (w - 1) : Int) then
        .ok (⟨a.bv + b.bv⟩, m)
      else .error (.ub s!"signed overflow in addition: {a.toInt + b.toInt} does not fit in {w} bits") := by
  rw [s_lift]
  unfold SInt.add SInt.checked
  by_cases h : -(2 ^ (w - 1) : Int) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < (2 ^ (w - 1) : Int)
  · rw [if_pos h, if_pos h]
    show Except.ok (SInt.ofInt w _, m) = _
    simp only [SInt.ofInt, SInt.toInt]
    congr 3
    simp only [BitVec.ofInt_add, BitVec.ofInt_toInt]
  · rw [if_neg h, if_neg h]
    rfl

/-! ## Truncation to 32 bits before the numbers are read

A sum that is computed at 64 bits (or at the width of `usize`) and then
truncated to 32 is the sum of the truncated operands. Rewriting it so
leaves `omega` one remainder where reading the bits as written leaves a
chain of them. -/

theorem trunc32_add {w : Nat} (h : 32 ≤ w) (x y : BitVec w) :
    BitVec.setWidth 32 (x + y) = BitVec.setWidth 32 x + BitVec.setWidth 32 y :=
  BitVec.setWidth_add x y h

theorem trunc32_sext {w : Nat} (h : 32 ≤ w) (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.signExtend w x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  have : i < w := by omega
  simp [hi, this]

theorem trunc32_ofNat {w : Nat} (h : 32 ≤ w) (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat w n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 h)

theorem trunc32_add_64 (x y : BitVec 64) :
    BitVec.setWidth 32 (x + y) = BitVec.setWidth 32 x + BitVec.setWidth 32 y := trunc32_add (by decide) x y
theorem trunc32_sext_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.signExtend 64 x) = x :=
  trunc32_sext (by decide) x
theorem trunc32_ofNat_64 (n : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  trunc32_ofNat (by decide) n

theorem le_numBits : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem trunc32_add_usize (x y : BitVec System.Platform.numBits) :
    BitVec.setWidth 32 (x + y) = BitVec.setWidth 32 x + BitVec.setWidth 32 y := trunc32_add le_numBits x y
theorem trunc32_sext_usize (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.signExtend System.Platform.numBits x) = x := trunc32_sext le_numBits x
theorem trunc32_ofNat_usize (n : Nat) :
    BitVec.setWidth 32 (BitVec.ofNat System.Platform.numBits n) = BitVec.ofNat 32 n := trunc32_ofNat le_numBits n

/-! ## A result that is a view of an argument -/

/-- The `bstr` value `r` points into the block that one of the `bstr`
values `args` points into: the result of a function that returns a part of
an argument. A caller needs this where it uses the result after its own
locals have died: the result's bytes are then known not to be in them. -/
def SameBlock (args : List Agg) (r : Agg) : Prop :=
  ∃ a ∈ args, ∃ b o o', Agg.get Ptr a 0 = .ok (.obj b o) ∧ Agg.get Ptr r 0 = .ok (.obj b o')

/-- The last of four facts apart from the first three. -/
theorem and_last {a b c d : Prop} (h : a ∧ b ∧ c) (hd : d) : a ∧ b ∧ c ∧ d :=
  ⟨h.1, h.2.1, h.2.2, hd⟩

theorem sameBlock_mk {args : List Agg} {a r : Agg} {b : Nat} {o o' : Int} (hm : a ∈ args)
    (ha : Agg.get Ptr a 0 = .ok (.obj b o)) (hr : Agg.get Ptr r 0 = .ok (.obj b o')) :
    SameBlock args r := ⟨a, hm, b, o, o', ha, hr⟩

/-- An argument returned as it came. -/
theorem sameBlock_same {args : List Agg} {a r : Agg} {p : Ptr} {m : Mem}
    {s : List Aeneas.Std.U8} (hm : a ∈ args) (ha : Agg.get Ptr a 0 = .ok p)
    (hreg : Region m p s) (hr : Agg.get Ptr r 0 = .ok p) : SameBlock args r := by
  obtain ⟨b, off, _, rfl, -⟩ := hreg
  exact ⟨a, hm, b, off, off, ha, hr⟩

theorem get_ptr_app (b : Nat) (o : Int) (x : U64) :
    Agg.get Ptr ⟨CVal.encode (Ptr.obj b o) ++ CVal.encode x⟩ 0 = .ok (.obj b o) := by
  show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj b o) ++ CVal.encode x).extract 0 (0 + 8)) = _
  rw [CStr.extract_append_left _ _ _ (size_encode_ptr _), decode_encode_obj]

theorem get_ptr_lit {d : Array MByte} (hd : d.size = 16) (b : Nat) (o : Int) (x : U64) :
    Agg.get Ptr ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ 0 =
      .ok (.obj b o) := by
  show CVal.decode (Array.extract _ 0 (0 + 8)) = _
  rw [extract_write_other _ _ _ _ _ (Or.inl (by omega)),
    extract_write_same _ _ _ 8 (size_encode_ptr _) (by omega), decode_encode_obj]

/-- A `bstr` a callee returned, in a later memory of the caller: the
callee's memory `m1` and the later one `m2` both keep the blocks of `m`,
in which the arguments' regions are. -/
theorem IsBstr.move {m m1 m2 : Mem} {args : List Agg} {r : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hs : SameBlock args r) (hr : IsBstr m1 r y)
    (hargs : ∀ a ∈ args, ∃ b o s, Agg.get Ptr a 0 = .ok (.obj b o) ∧ Region m (.obj b o) s)
    (f1 : ∀ i, i < m.blocks.size → m1.blocks[i]? = m.blocks[i]?)
    (f2 : ∀ i, i < m.blocks.size → m2.blocks[i]? = m.blocks[i]?) : IsBstr m2 r y := by
  obtain ⟨a, hm, b, o, o', ha, hrp⟩ := hs
  obtain ⟨b', o1, s, ha', hreg⟩ := hargs a hm
  have hb : b' = b := by
    have := ha'.symm.trans ha
    injection this with this
    injection this
  subst hb
  obtain ⟨_, _, blk0, he0, hb0, -⟩ := hreg
  cases he0
  have hlt : b' < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb0).1
  obtain ⟨hsz, p, hp, hl, hR⟩ := hr
  refine ⟨hsz, p, hp, hl, ?_⟩
  have hptr : p = .obj b' o' := by
    have := hp.symm.trans hrp
    injection this
  subst hptr
  obtain ⟨_, _, blk, he, hb1, rest⟩ := hR
  cases he
  exact ⟨b', o', blk, rfl, by rw [f2 b' hlt, ← f1 b' hlt, hb1], rest⟩

/-! ## Branches that only assign a variable -/

universe u v
/-- A join point of a `do` block: the code after an `if` that assigns a
variable, as a function of the variable. `have jp := v; k jp` written so
that the simplifier does not copy `v` into both branches. -/
def JP {α : Sort u} {β : Sort v} (v : α) (k : α → β) : β := k v

theorem except_ite_ok {ε α σ} (c : Prop) [Decidable c] (a b : α) (m : σ) :
    (if c then (Except.ok (a, m) : Except ε (α × σ)) else Except.ok (b, m)) =
      Except.ok (if c then a else b, m) := by split <;> rfl
theorem result_ite_ok {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then Aeneas.Std.Result.ok a else Aeneas.Std.Result.ok b) =
      Aeneas.Std.Result.ok (if c then a else b) := by split <;> rfl
theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp only [h, if_true]
theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp only [h, if_false]


end Equiv
