import Equiv.Libc
import Equiv.Port
import Equiv.LoopRegion
/-!
The loop tier, `memchr`: the C model's over a region and the port's loop
over the slice the region holds, both told by `midx`, the index of the
first byte that matches; and `p - q` on two pointers into one region.
-/
open Achates
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv.Loop

/-- The index of the first byte of `bs` equal to `c`. -/
def midx (bs : List Aeneas.Std.U8) (c : UInt8) : Option Nat := (bs.map toU8).findIdx? (· = c)

theorem midx_lt {bs : List Aeneas.Std.U8} {c : UInt8} {i : Nat} (h : midx bs c = some i) :
    i < bs.length := by
  have := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
  simpa using this

/-- What C's `memchr` returns over a region at block `b`, offset `o`. -/
def midxPtr (b : Nat) (o : Int) : Option Nat → Ptr
  | some i => .obj b (o + i)
  | none => .null

theorem midxPtr_some (b : Nat) (o : Int) (i : Nat) : midxPtr b o (some i) = .obj b (o + i) := rfl
theorem midxPtr_none (b : Nat) (o : Int) : midxPtr b o none = .null := rfl

theorem memchr_go {m : Mem} {b : Nat} {o : Int} {blk : Block} {bs : List Aeneas.Std.U8}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ o)
    (hsz : o + bs.length ≤ blk.data.size)
    (hd : ∀ i (h : i < bs.length), blk.data[o.toNat + i]? = some (byte bs[i])) (c : UInt8) :
    ∀ k i, i + k = bs.length →
      (Libc.memchr.go (.obj b o) c k i).run m =
        .ok (midxPtr b o ((((bs.drop i).map toU8).findIdx? (· = c)).map (i + ·)), m) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Libc.memchr.go, List.drop_eq_nil_of_le (by omega)]
    simp only [List.map_nil, List.findIdx?_nil, Option.map_none, midxPtr, StateT.run_pure, Equiv.except_pure]
  | succ k ih =>
    intro i hi
    have hlt : i < bs.length := by omega
    rw [Libc.memchr.go]
    simp only [StateT.run_bind]
    rw [run_add (off := o) (es := 1) (i := (i : Int)) hb hl (by push_cast; omega) (by push_cast; omega)]
    simp only [Equiv.except_bind_ok]
    have ht : (o + (i : Int) * ((1 : Nat) : Int)).toNat = o.toNat + i := by push_cast; omega
    rw [run_loadByte (off := o + (i : Int) * ((1 : Nat) : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega) (by rw [ht]; exact hd i hlt)]
    simp only [Equiv.except_bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.findIdx?_cons]
    by_cases he : toU8 bs[i] = c
    · simp only [he, decide_true, ↓reduceIte, Option.map_some, midxPtr, Nat.add_zero, Nat.cast_one,
        Int.mul_one]
      rfl
    · rw [if_neg he, ih (i + 1) (by omega)]
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      have hfun : (fun x => i + 1 + x) = ((fun x => i + x) ∘ fun i => i + 1) := by
        funext j; simp only [Function.comp]; omega
      rw [hfun]

/-- The C model's `memchr` over the whole of a region. -/
theorem run_memchr {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (c : Achates.I32) (n : Achates.U64) (hn : n.toNat = bs.length) :
    (Libc.memchr (.obj b o) c n).run m' =
      .ok (midxPtr b o (midx bs (UInt8.ofNat (SInt.toU 8 c).toNat)), m') := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := region_frame hr hf
  cases hp
  unfold Libc.memchr
  simp only [StateT.run_bind]
  have hne : ((Ptr.obj b o == Ptr.null) = true) = False :=
    eq_false (by rw [show (Ptr.obj b o == Ptr.null) = false from rfl]; exact Bool.false_ne_true)
  simp only [hne, ↓reduceIte, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  rw [hn, memchr_go hb hl h0 hsz hd _ _ 0 (by omega)]
  simp [midx]

/-- `p - q` where `p` is `i` bytes into the region `q` starts: undefined
where `i` does not fit `ptrdiff_t`. -/
theorem run_diff_rg {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (i : Nat) :
    (Ptr.diff (.obj b (o + i)) (.obj b o) 1).run m' =
      if (i : Int) ≥ 9223372036854775808 then
        .error (.ub "pointer difference not representable in ptrdiff_t")
      else .ok (SInt.ofInt 64 i, m') := by
  obtain ⟨blk, hb, hl, -⟩ := region_blk hr hf
  unfold Ptr.diff
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o) hb hl]
  simp only [Equiv.except_bind_ok, ↓reduceIte, StateT.run_pure, Equiv.except_pure]
  rw [show o + (i : Int) - o = (i : Int) by omega]
  by_cases h : (i : Int) ≥ 9223372036854775808
  · have h' : (i : Int) / ((1 : Nat) : Int) < -9223372036854775808 ∨
        (i : Int) / ((1 : Nat) : Int) ≥ 9223372036854775808 := by
      rw [Int.natCast_one, Int.ediv_one]; exact Or.inr h
    simp [h, h']
    rfl
  · have h' : ¬ ((i : Int) / ((1 : Nat) : Int) < -9223372036854775808 ∨
        (i : Int) / ((1 : Nat) : Int) ≥ 9223372036854775808) := by
      rw [Int.natCast_one, Int.ediv_one]; omega
    simp [h, h']
    rfl

/-- A `usize` from a number: the port's index for a C offset. -/
def uszOf (i : Nat) : Aeneas.Std.Usize := ⟨BitVec.ofNat _ i⟩

theorem uszOf_val (i : Aeneas.Std.Usize) : uszOf i.val = i := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  show (BitVec.ofNat _ i.val).toNat = i.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt i.hBounds

/-- The port's `memchr` loop from index `i`. -/
theorem memchr_loop_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) (n : Aeneas.Std.Usize)
    (hn : n.val = s.val.length) :
    ∀ k (i : Aeneas.Std.Usize), i.val + k = s.val.length →
      rmpv_misc.clib.memchr_loop s c n i =
        .ok ((((s.val.drop i.val).map toU8).findIdx? (· = toU8 c)).map (fun j => uszOf (i.val + j))) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [rmpv_misc.clib.memchr_loop.eq_1, if_neg (by simp [r_ult, BitVec.lt_def]; scalar_tac)]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [List.map_nil, List.findIdx?_nil, Option.map_none]
  | succ k ih =>
    intro i hi
    have hlt : i.val < s.val.length := by omega
    rw [rmpv_misc.clib.memchr_loop.eq_1, if_pos (by simpa [r_ult, BitVec.lt_def] using (by omega : i.val < n.val))]
    rw [index_ok s i hlt]
    simp only [result_bind_ok, Aeneas.Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.findIdx?_cons]
    by_cases he : s.val[i.val] = c
    · simp [he, uszOf_val]
    · have he' : ¬ toU8 s.val[i.val] = toU8 c := fun h => he (toU8_inj h)
      obtain ⟨j, hj, hjv⟩ := succ_ok i (by
        have := s.property; have := Aeneas.Std.Usize.max_def; scalar_tac)
      simp only [he, ↓reduceIte, hj, result_bind_ok, Aeneas.Std.bind_ok]
      rw [ih j (by omega), hjv]
      simp only [he', decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      have hfun : (fun j_1 => uszOf (i.val + 1 + j_1)) = ((fun j => uszOf (i.val + j)) ∘ fun i => i + 1) := by
        funext t; simp only [Function.comp]; congr 1; omega
      rw [hfun]

/-- The port's `memchr` over the whole slice. -/
theorem memchr_loop_zero (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    rmpv_misc.clib.memchr_loop s c (Aeneas.Std.Slice.len s) 0#usize =
      .ok ((midx s.val (toU8 c)).map uszOf) := by
  rw [memchr_loop_ok s c _ (by simp) s.val.length 0#usize (by simp)]
  simp [midx]

/-- The byte the port looks for is the byte C's `memchr` looks for. -/
theorem toU8_hcast (c : Achates.I32) :
    toU8 (Aeneas.Std.IScalar.hcast .U8 (Equiv.i32 c)) = UInt8.ofNat (SInt.toU 8 c).toNat := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [toU8, Aeneas.Std.IScalar.hcast, Equiv.i32, SInt.toU, UInt.ofInt, UInt.toNat, SInt.toInt]
  show BitVec.ofInt 8 c.bv.toInt = BitVec.ofNat 8 (BitVec.ofInt 8 c.bv.toInt).toNat
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow, Nat.cast_ofNat]
  omega

theorem ptr_obj_bne_null (b : Nat) (o : Int) : (Ptr.obj b o != Ptr.null) = true := rfl
theorem ptr_null_bne_null : (Ptr.null != Ptr.null) = false := rfl

/-- C's `(int)(p - q)` for an offset `i`, as the port's cast of the index. -/
theorem i32_toS_ofInt (i : Nat) :
    Equiv.i32 (SInt.toS 32 (SInt.ofInt 64 (i : Int))) = Aeneas.Std.UScalar.hcast .I32 (uszOf i) := by
  show (⟨BitVec.ofInt 32 (BitVec.ofInt 64 (i : Int)).toInt⟩ : Aeneas.Std.I32) =
    ⟨(BitVec.ofNat System.Platform.numBits i).setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toInt_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Int.bmod_def, Nat.reducePow, Nat.cast_ofNat]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> simp only [Nat.reducePow] <;> split <;> omega

end Equiv.Loop
