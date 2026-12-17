import Equiv.Views
import Equiv.NullBstr

open Achates
namespace Equiv

open Aeneas.Std in
/-- The port's count-down search (`memrchr_loop`) finds a position below
the count it starts from. -/
theorem memrchr_loop_lt (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    ∀ (i p : Aeneas.Std.Usize), rmpv_misc.clib.memrchr_loop s c i = .ok (some p) → p.val < i.val := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro p hp
    rw [rmpv_misc.clib.memrchr_loop.eq_1] at hp
    split at hp
    · obtain ⟨i1, hi1, hp⟩ := bind_eq_ok hp
      have hv : i1.val + 1 = i.val := by
        have h' := Aeneas.Std.UScalar.sub_equiv i 1#usize
        rw [hi1, Result.match.ok] at h'
        have : (1#usize : Usize).val = 1 := rfl
        omega
      obtain ⟨i2, -, hp⟩ := bind_eq_ok hp
      split at hp
      · simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at hp
        subst hp
        omega
      · have := ih i1.val (by scalar_tac) i1 rfl p hp
        omega
    · simp at hp

open Aeneas.Std in
/-- The port's `bstrrchr` returns less than the length it searched: `-1`,
or a position below it (its cast to `i32` can only make it smaller). -/
theorem bstrrchr_lt {s : Aeneas.Std.Slice Aeneas.Std.U8} {c p : Aeneas.Std.I32} (h : rmpv_misc.bstr.bstrrchr s c = .ok p) :
    p.val < s.val.length := by
  unfold rmpv_misc.bstr.bstrrchr at h
  simp only [Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Aeneas.Std.lift] at h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
    rw [this]
    omega
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
      rw [this]
      omega
    · rename_i pos
      simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have hlt := memrchr_loop_lt s _ _ _ ho
      simp only [Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.length] at hlt
      rw [UScalar.hcast_val_eq, Int.bmod_def]
      simp only [IScalarTy.numBits, Nat.reducePow, Nat.cast_ofNat]
      split <;> omega
/-- A view in the block of a view of `args` is in a block of `args`. -/
theorem SameBlock.trans {args : List Agg} {x r : Agg} (h1 : SameBlock [x] r)
    (h2 : SameBlock args x) : SameBlock args r := by
  obtain ⟨a, ha, b, o, o', h1a, h1r⟩ := h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  obtain ⟨c, hc, b2, o2, o2', h2c, h2x⟩ := h2
  rw [h2x] at h1a
  injection h1a with h
  injection h with hb ho
  subst hb
  exact ⟨c, hc, b2, o2, o', h2c, h1r⟩

/-- Two starts of one `bstr` value are one pointer. -/
theorem start_eq {v : Agg} {b b' : Nat} {o o' : Int} (h : Agg.get Ptr v 0 = .ok (.obj b o))
    (h' : Agg.get Ptr v 0 = .ok (.obj b' o')) : b = b' ∧ o = o' := by
  rw [h] at h'
  injection h' with h'
  injection h' with h1 h2
  exact ⟨h1, h2⟩

/-- `(int)1` as a mathematical integer. -/
theorem sint_toInt_one : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide

/-- `p - q` where `p` is in the region `q` starts, or one past its end
plus up to `2^63` bytes: the offset between them. -/
theorem run_diff_in {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o') (h1 : o' - o < 9223372036854775808) :
    (Ptr.diff (.obj b o') (.obj b o) 1).run m' = .ok (SInt.ofInt 64 (o' - o), m') := by
  have := Equiv.Loop.run_diff_rg hr hf (o' - o).toNat
  rw [show o + ((o' - o).toNat : Int) = o' by omega] at this
  rw [this]
  simp only [show ¬ (((o' - o).toNat : Int) ≥ 9223372036854775808) by omega, ↓reduceIte]
  congr 3
  omega

theorem i32_val_bv (a : Achates.I32) : (Equiv.i32 a).val = a.bv.toInt := rfl

/-- C's `i < 0`, negated, as the port's test of the same `int`. -/
theorem c_nonneg_test (a : Achates.I32) :
    ((!decide (a < 0)) = true) = ¬ (Equiv.i32 a < 0#i32) := by
  apply propext
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- The port's `i < 0` false: `i` as a mathematical integer is not
negative. -/
theorem nonneg_of_not_neg {x : Aeneas.Std.I32} (h : ¬ (x < 0#i32)) : 0 ≤ x.val := by
  simp only [Aeneas.Std.IScalar.lt_equiv] at h
  have : (0#i32 : Aeneas.Std.I32).val = 0 := rfl
  omega

/-- C's `(size_t)i == len - 1` as the port's `i as usize == len.wrapping_sub(1)`,
for an `int` that is not negative and a length below 2^31. -/
theorem c_len_sub_one_test (a : Achates.I32) (n : Nat) (y : Aeneas.Std.Slice Aeneas.Std.U8)
    (ha : ¬ (Equiv.i32 a < 0#i32)) (hn : n = y.val.length) (hy : y.val.length < 2 ^ 31) :
    ((Achates.SInt.toU 64 a == Achates.UInt.ofNat 64 n - Achates.SInt.toU 64 (1 : Achates.I32)) = true) =
      (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 a) =
        Aeneas.Std.core.num.Usize.wrapping_sub y.len 1#usize) := by
  subst hn
  apply propext
  have ht : 0 ≤ a.bv.toInt := by
    simp only [Aeneas.Std.IScalar.lt_equiv] at ha
    exact Int.not_lt.mp ha
  have ht2 : a.bv.toInt < 2 ^ 31 := a.bv.toInt_lt
  rw [Aeneas.Std.UScalar.eq_equiv]
  simp only [Aeneas.Std.IScalar.hcast_val_eq, Aeneas.Std.core.num.Usize.wrapping_sub_val_eq,
    Aeneas.Std.Slice.len_val, i32_val_bv, Aeneas.Std.UScalar.size, Aeneas.Std.Slice.length]
  simp only [beq_iff_eq, c_ueq, c_stoU, c_uofNat, c_usub, BitVec.toNat_eq, BitVec.signExtend,
    BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have h1 : (1 : Achates.I32).bv.toInt = 1 := by decide
  rw [h1]
  have h2 : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
  rw [h2]
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [Aeneas.Std.UScalarTy.Usize_numBits_eq, h] <;> omega

/-- The same, with the port's cast already in the form `hcast_usize` gives. -/
theorem c_len_sub_one_test' (a : Achates.I32) (n : Nat) (y : Aeneas.Std.Slice Aeneas.Std.U8)
    (ha : ¬ (Equiv.i32 a < 0#i32)) (hn : n = y.val.length) (hy : y.val.length < 2 ^ 31) :
    ((Achates.SInt.toU 64 a == Achates.UInt.ofNat 64 n - Achates.SInt.toU 64 (1 : Achates.I32)) = true) =
      ((Aeneas.Std.UScalar.ofNatCore (Equiv.i32 a).val.toNat (Equiv.Loop.i32_toNat_lt (Equiv.i32 a)) :
          Aeneas.Std.Usize) = Aeneas.Std.core.num.Usize.wrapping_sub y.len 1#usize) := by
  rw [c_len_sub_one_test a n y ha hn hy, Equiv.Loop.hcast_usize]
  simp only [Aeneas.Std.IScalar.lt_equiv] at ha
  exact Int.not_lt.mp ha

/-- A block of the caller's is none of the fifth to eighth locals (`old_block_facts`
has the first four). -/
theorem old_block_facts_more {b n : Nat} (h : b < n) :
    (b = n + 1 + 1 + 1 + 1) = False ∧ (b = n + 1 + 1 + 1 + 1 + 1) = False ∧
      (b = n + 1 + 1 + 1 + 1 + 1 + 1) = False ∧ (b = n + 1 + 1 + 1 + 1 + 1 + 1 + 1) = False ∧
      (n + 1 + 1 + 1 + 1 = b) = False ∧ (n + 1 + 1 + 1 + 1 + 1 = b) = False ∧
      (n + 1 + 1 + 1 + 1 + 1 + 1 = b) = False ∧ (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 = b) = False := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by omega)

/-- A block of the caller's is below the size of the memory with up to
eight locals pushed: a store into it moves below the pushes
(`modify_push_lt`), so that the normal form without its locals keeps it. -/
theorem old_block_lt {b n : Nat} (h : b < n) :
    b < n + 1 ∧ b < n + 1 + 1 ∧ b < n + 1 + 1 + 1 ∧ b < n + 1 + 1 + 1 + 1 ∧
      b < n + 1 + 1 + 1 + 1 + 1 ∧ b < n + 1 + 1 + 1 + 1 + 1 + 1 ∧
      b < n + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
  omega

/-- `(uint64_t)` of a `ptrdiff_t` that is a length below `2^63`: the length. -/
theorem toU_ofInt_nat {z : Int} {n : Nat} (h : z = n) (hn : n < 2 ^ 63) :
    SInt.toU 64 (SInt.ofInt 64 z) = UInt.ofNat 64 n := by
  subst h
  simp only [SInt.toU, SInt.ofInt, UInt.ofInt, UInt.ofNat, SInt.toInt]
  congr 1
  rw [BitVec.toInt_ofInt]
  have : ((n : Int).bmod (2 ^ 64)) = n := by
    rw [Int.bmod_def]
    split <;> omega
  rw [this, BitVec.ofInt_natCast]

/-- The compound literal `(bstr){p, q - p}` where `p` starts a region of
the bytes of `c` and `q - p` is their number: a view of `c`. -/
theorem isBstr_app_lit {m : Mem} {b : Nat} {o z : Int} {c : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Region m (.obj b o) c.val) (hz : z = c.val.length) (hn : c.val.length < 2 ^ 63) :
    IsBstr m ⟨CVal.encode (Ptr.obj b o) ++ CVal.encode (SInt.toU 64 (SInt.ofInt 64 z))⟩ c := by
  rw [toU_ofInt_nat hz hn]
  exact CStr.isBstr_mk h

/-- A compound literal whose `start` points into another block than `p`. -/
theorem otherView_lit {b b' : Nat} {o o' : Int} {x : Array MByte} (hne : b ≠ b') :
    OtherView (.obj b o) ⟨CVal.encode (Ptr.obj b' o') ++ x⟩ := by
  intro b1 o1 b2 o2 h1 h2
  injection h1 with e1 e2
  subst e1 e2
  have : Agg.get Ptr ⟨CVal.encode (Ptr.obj b' o') ++ x⟩ 0 = .ok (.obj b' o') := by
    show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj b' o') ++ x).extract 0 (0 + 8)) = _
    rw [CStr.extract_append_left _ _ _ (CStr.size_encode_ptr _), CStr.decode_encode_obj]
  rw [this] at h2
  injection h2 with h2
  injection h2 with h2
  subst h2
  exact hne

/-- `BstrIn` after a store of the compound literal `(bstr){p, q - p}`
into the 16 bytes (`split_ext`'s `*root`): `p` starts a region of the
bytes of `s` in another block, and `q - p` is their number. -/
theorem BstrIn.store_lit {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc : Nat}
    {b b' : Nat} {o o' z : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (ha : AccessOk ⟨X, va, vl, vc⟩ b o 16 8 true) (hr : Region ⟨X, va, vl, vc⟩ (.obj b' o') s.val)
    (hz : z = s.val.length) (hn : s.val.length < 2 ^ 63) (hne : b ≠ b') :
    BstrIn ⟨X.modify b fun blk => { blk with data := (write blk.data o.toNat
        (CVal.encode (Ptr.obj b' o') ++ CVal.encode (SInt.toU 64 (SInt.ofInt 64 z)))) }, va, vl, vc⟩
      (.obj b o) s :=
  BstrIn.store (v := ⟨_⟩) ha (isBstr_app_lit hr hz hn) (otherView_lit hne)

/-! ## `bstr_split_tok`: the port's casts as C's, and two slots stored

C keeps a position in an `int` and widens it to `size_t` for a sum or a
test; the port keeps it in an `i32` and casts it to `usize`. Each lemma
below rewrites the port's form into C's where both name the same `int`
(`measure_casts`). -/

/-- `(pos + len) as i32` in the port, `(int)(pos + len)` in C, `pos` an
`int` and `len` a slice's length: `pos` widened with its sign on both. -/
theorem hcast_add_len {α : Type} (a : Achates.I32) (y : Aeneas.Std.Slice α) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.Usize.wrapping_add
        (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 a)) (Aeneas.Std.Slice.len y)) =
      Equiv.i32 (UInt.toS 32 (SInt.toU 64 a + UInt.ofNat 64 y.val.length)) := by
  have hlen : (Aeneas.Std.Slice.len y).bv.toNat = y.val.length := by simp
  have hb := (Aeneas.Std.Slice.len y).bv.isLt
  have ha := a.bv.isLt
  show (⟨((a.bv.signExtend System.Platform.numBits) + (Aeneas.Std.Slice.len y).bv).setWidth 32⟩ :
      Aeneas.Std.I32) = ⟨((BitVec.ofInt 64 a.bv.toInt) + BitVec.ofNat 64 y.val.length).setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_ofInt,
    BitVec.toNat_ofNat, hlen, BitVec.toInt_eq_msb_cond]
  rw [hlen] at hb
  rcases System.Platform.numBits_eq with h | h <;> simp only [h] at hb ⊢ <;> split <;> omega

/-- As `hcast_add_len`, where the port made `pos` a `usize` from its
value, known not negative. -/
theorem hcast_add_len_nonneg {α : Type} (a : Achates.I32) (y : Aeneas.Std.Slice α) (h)
    (ha : ¬ a < 0) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.Usize.wrapping_add
        (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h) (Aeneas.Std.Slice.len y)) =
      Equiv.i32 (UInt.toS 32 (SInt.toU 64 a + UInt.ofNat 64 y.val.length)) := by
  have hlen : (Aeneas.Std.Slice.len y).bv.toNat = y.val.length := by simp
  have hb := (Aeneas.Std.Slice.len y).bv.isLt
  have hlt := a.bv.isLt
  have h0 : ¬ a.bv.toInt < 0 := ha
  have hx : (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h).bv.toNat =
      a.bv.toInt.toNat := rfl
  show (⟨(@HAdd.hAdd (BitVec System.Platform.numBits) (BitVec System.Platform.numBits) _ _
      (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h).bv
      (Aeneas.Std.Slice.len y).bv).setWidth 32⟩ : Aeneas.Std.I32) =
    ⟨((BitVec.ofInt 64 a.bv.toInt) + BitVec.ofNat 64 y.val.length).setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.toNat_ofNat, hlen, hx, BitVec.toInt_eq_msb_cond] at h0 ⊢
  rw [hlen] at hb
  rcases System.Platform.numBits_eq with h | h <;> simp only [h] at hb ⊢ <;> split at h0 <;>
    simp_all <;> omega

theorem uint_eq_iff {w : Nat} (x y : Achates.UInt w) : x = y ↔ x.bv.toNat = y.bv.toNat := by
  cases x; cases y; simp [BitVec.toNat_inj]

/-- `pos as usize != s.len()` in the port, `pos != s.len` in C, `pos` an
`int` known not negative. -/
theorem bne_nonneg_len {α : Type} (a : Achates.I32) (s : Aeneas.Std.Slice α) (h)
    (ha : ¬ a < 0) :
    (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h != Aeneas.Std.Slice.len s) =
      (SInt.toU 64 a != UInt.ofNat 64 s.val.length) := by
  have h0 : ¬ a.bv.toInt < 0 := ha
  have hb := (Aeneas.Std.Slice.len s).bv.isLt
  have hlen : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  have hx : (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h).bv.toNat =
      a.bv.toInt.toNat := rfl
  have hlt := a.bv.isLt
  have key : (Aeneas.Std.UScalar.ofNatCore (↑(Equiv.i32 a) : Int).toNat h =
      Aeneas.Std.Slice.len s) ↔ (SInt.toU 64 a = UInt.ofNat 64 s.val.length) := by
    rw [Aeneas.Std.UScalar.eq_equiv_bv_eq, uint_eq_iff, ← BitVec.toNat_inj, hx, hlen]
    show _ ↔ (BitVec.ofInt 64 a.bv.toInt).toNat = (BitVec.ofNat 64 s.val.length).toNat
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_msb_cond] at h0 ⊢
    rw [hlen] at hb
    rcases System.Platform.numBits_eq with hn | hn <;> simp only [hn] at hb <;>
      split at h0 <;> simp_all <;> omega
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  exact not_congr key

/-- `s.len() as i32 as usize`, of a slice shorter than 2^31: its length. -/
theorem hcast_hcast_len {α : Type} (s : Aeneas.Std.Slice α) (h : s.val.length < 2 ^ 31) :
    Aeneas.Std.IScalar.hcast .Usize (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s)) =
      Aeneas.Std.Slice.len s := by
  have hlen : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  rw [Aeneas.Std.UScalar.eq_equiv_bv_eq]
  show ((Aeneas.Std.Slice.len s).bv.setWidth 32).signExtend System.Platform.numBits = _
  apply BitVec.eq_of_toNat_eq
  have hm : ((Aeneas.Std.Slice.len s).bv.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth, hlen]; omega
  have hb := (Aeneas.Std.Slice.len s).bv.isLt
  rw [hlen] at hb
  simp only [BitVec.toNat_signExtend, hm, BitVec.toNat_setWidth, hlen, Bool.false_eq_true,
    ite_false, Nat.add_zero]
  rcases System.Platform.numBits_eq with hn | hn <;> simp only [hn] at hb ⊢ <;> omega

/-- `(size_t)(int)n`, `n` below 2^31: `n`. -/
theorem toU_toS_len (n : Nat) (h : n < 2 ^ 31) :
    SInt.toU 64 (UInt.toS 32 (UInt.ofNat 64 n)) = UInt.ofNat 64 n := by
  rw [uint_eq_iff]
  show (BitVec.ofInt 64 ((BitVec.ofNat 64 n).setWidth 32).toInt).toNat = (BitVec.ofNat 64 n).toNat
  have hm : ((BitVec.ofNat 64 n).setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [BitVec.toInt_eq_toNat_of_msb hm, BitVec.toNat_ofInt, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- As `hcast_add_len`, where `pos` is `(int)len` of another slice. -/
theorem hcast_add_len_len {α β : Type} (s : Aeneas.Std.Slice α) (y : Aeneas.Std.Slice β) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.Usize.wrapping_add
        (Aeneas.Std.IScalar.hcast .Usize (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s)))
        (Aeneas.Std.Slice.len y)) =
      Equiv.i32 (UInt.toS 32 (SInt.toU 64 (UInt.toS 32 (UInt.ofNat 64 s.val.length)) +
        UInt.ofNat 64 y.val.length)) := by
  rw [← Equiv.Loop.i32_toS_len]; exact hcast_add_len _ _

/-- A write beside `n` bytes leaves them: in another block, or apart in
the same one. -/
theorem bytesAt_wr_beside (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (o' : Int)
    (n : Nat) (h0' : 0 ≤ o') (hp : ApartAt (.obj b' o') n (.obj b o) bs.size) :
    bytesAt (wr m b o bs) b' o' n = bytesAt m b' o' n := by
  by_cases hb : b = b'
  · subst hb
    by_cases h0 : 0 ≤ o
    · simp only [ApartAt] at hp
      simp only [bytesAt, blockOf, wr_getElem?, h0, true_and, ite_true]
      cases hm : m.blocks[b]? with
      | none => simp
      | some blk =>
        simp only [Option.map_some, Option.getD_some]
        exact Loop.extract_write_other _ _ _ _ _ (by omega)
    · simp [wr, h0]
  · exact bytesAt_wr_apart m b o bs b' o' n hb

/-- A store of a whole `bstr` into 16 bytes, then a store of 16 bytes
apart from them (`bstr_split_tok`'s `*out_left`, then `*out_right`): the
first 16 bytes hold the `bstr`, whose slice is in a block neither store
writes. The memory is written with its fields, as the run's normal form
has it. -/
theorem BstrIn.store_first {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc : Nat}
    {b : Nat} {o : Int} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {b' : Nat} {o' : Int}
    {v' : Agg} (ha : AccessOk ⟨X, va, vl, vc⟩ b o 16 8 true) (hv : IsBstr ⟨X, va, vl, vc⟩ v s)
    (hov : OtherView (.obj b o) v) (hov' : OtherView (.obj b' o') v)
    (hp : ApartAt (.obj b o) 16 (.obj b' o') 16) (hsz : v'.bytes.size = 16) (h0' : 0 ≤ o') :
    BstrIn ⟨(X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }).modify b'
      fun blk => { blk with data := write blk.data o'.toNat v'.bytes }, va, vl, vc⟩ (.obj b o) s := by
  have h0 : 0 ≤ o := (accessOk_facts ha).1
  have hw : (⟨(X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }).modify b'
      fun blk => { blk with data := write blk.data o'.toNat v'.bytes }, va, vl, vc⟩ : Mem) =
      wr (wr ⟨X, va, vl, vc⟩ b o v.bytes) b' o' v'.bytes := by
    simp [wr, h0, h0']
  rw [hw]
  obtain ⟨hsz16, q, hq, hl, hr⟩ := hv
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  refine ⟨b, o, v, rfl, ?_, ?_, ⟨hsz16, _, hq, hl, region_wr_apart (region_wr_apart hr ?_) ?_⟩,
    hov⟩
  · simp only [accessOk_wr]; exact ha
  · rw [bytesAt_wr_beside _ _ _ _ _ _ _ h0 (by rw [hsz]; exact hp)]
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨-, -, hn, -, -⟩ := ha
      simp only [bytesAt, blockOf, wr_getElem?, h0, true_and, ite_true, hb, Option.map_some,
        Option.getD_some]
      exact Loop.extract_write_same _ _ _ _ (by omega) (by omega)
    · exact ha.elim
  · exact Or.inl (Ne.symm (hov b o qb qo rfl hq))
  · exact Or.inl (Ne.symm (hov' b' o' qb qo rfl hq))

/-- A store of 16 bytes, then a store of a whole `bstr` into other 16
bytes (`*out_right`): these hold the `bstr`, whose slice is in a block
neither store writes. -/
theorem BstrIn.store_second {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc : Nat}
    {b : Nat} {o : Int} {v : Agg} {b' : Nat} {o' : Int} {v' : Agg}
    {s' : Aeneas.Std.Slice Aeneas.Std.U8} (ha' : AccessOk ⟨X, va, vl, vc⟩ b' o' 16 8 true)
    (h0 : 0 ≤ o) (hv' : IsBstr ⟨X, va, vl, vc⟩ v' s') (hov' : OtherView (.obj b' o') v')
    (hov : OtherView (.obj b o) v') :
    BstrIn ⟨(X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }).modify b'
      fun blk => { blk with data := write blk.data o'.toNat v'.bytes }, va, vl, vc⟩ (.obj b' o')
      s' := by
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc⟩ : Mem) = wr ⟨X, va, vl, vc⟩ b o v.bytes := by
    simp [wr, h0]
  refine BstrIn.store (X := X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes })
    ?_ ?_ hov'
  · rw [hw, accessOk_wr]; exact ha'
  · rw [hw]
    obtain ⟨hsz, q, hq, hl, hr⟩ := hv'
    obtain ⟨qb, qo, rfl⟩ := region_obj hr
    exact ⟨hsz, _, hq, hl, region_wr_apart hr (Or.inl (Ne.symm (hov b o qb qo rfl hq)))⟩

end Equiv

open Lean Elab Tactic Meta in
/-- For each block of the caller's (`b < m.blocks.size`, as
`bstr_in_cases` and `slot_cases` give it), the facts that it is none of
the fifth to eighth locals and below the size with up to eight locals
pushed, once. -/
elab "more_block_facts" : tactic => withMainContext do
  let mut found := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, _, b, n) := ty.app4? ``LT.lt | continue
    unless b.isFVar && n.isAppOfArity ``Array.size 2 && (n.getArg! 1).isAppOfArity ``Achates.Mem.blocks 1 do
      continue
    let facts ← inferType (← mkAppM ``Equiv.old_block_facts_more #[d.toExpr])
    let some (first, _) := facts.and? | continue
    let mut known := false
    for d' in ← getLCtx do
      if (← instantiateMVars d'.type).consumeMData == first then known := true
    if known then continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts_more $h))
    evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, _, _⟩ := Equiv.old_block_lt $h))
    found := true
  unless found do throwError "more_block_facts: no block of the caller's without them"

open Lean Elab Tactic Meta in
/-- The start of the `bstr` value `v` as a hypothesis
`Agg.get Ptr v 0 = .ok (.obj b o)`, if there is one. -/
def Equiv.Measure.startOf (v : Expr) : TacticM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOfArity ``Achates.Agg.get 4 && rhs.isAppOfArity ``Except.ok 3 do continue
    unless (rhs.getArg! 2).isAppOfArity ``Achates.Ptr.obj 2 do continue
    unless (lhs.getArg! 0).isConstOf ``Achates.Ptr do continue
    if ← withNewMCtxDepth (isDefEq (lhs.getArg! 2) v) then return some d.toExpr
  return none

/-- A position in a view as the facts at hand bound it: the port's `i + 1`
where it does not overflow (`val_succ`), lengths as the lists'. -/
macro "pos_arith" : tactic => `(tactic| (
    try simp only [Equiv.Loop.i32_cI32, Aeneas.Std.Slice.length]
    try rw [Equiv.Loop.val_succ _ (by assumption)]
    omega))

open Lean Elab Tactic Meta in
/-- Opens a relation that says where a view lies, `TailFrom a s r y j`,
whose `s` the facts at hand show shorter than 2^31 bytes, and whose `a`
has a known start: `r`'s start, in that block and `k` bytes on (`htl_r`),
`y` as `s` without its first `k` bytes (`htl_y`, and its length,
`htl_len`), and `k = j` where `j` is a position in `s` (`htl_j`). Once for
each `r`; the relation stays, for the leaves. -/
elab "tail_open" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.TailFrom 5 do continue
    let a := ty.getArg! 0
    let r := ty.getArg! 2
    if (← Equiv.Measure.startOf r).isSome then continue
    let some ha ← Equiv.Measure.startOf a | continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      let ha ← Term.exprToSyntax ha
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        obtain ⟨b, o, k, htl_a, htl_r, htl_y, htl_j⟩ := $h (by
          simp only [Aeneas.Std.Slice.length] at *
          omega)
        obtain ⟨hb, ho⟩ := Equiv.start_eq htl_a $ha
        subst hb ho
        clear htl_a
        have htl_len := (congrArg List.length htl_y).symm
        simp only [List.length_drop] at htl_len
        try (have htl_k := htl_j (by pos_arith) (by pos_arith)
             try simp only [Equiv.Loop.i32_cI32] at htl_k
             try rw [Equiv.Loop.val_succ _ (by assumption)] at htl_k
             clear htl_j))))
      return
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  throwError "tail_open: no relation of a view to open"

open Lean Elab Tactic Meta in
/-- For a hypothesis `bstrrchr s c = .ok p` of the port's, the fact that
`p` is below `s`'s length (`bstrrchr_lt`), once. -/
elab "rrchr_fact" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, _) := ty.eq? | continue
    unless lhs.isAppOfArity ``rmpv_misc.bstr.bstrrchr 2 do continue
    let fact ← inferType (← mkAppM ``Equiv.bstrrchr_lt #[d.toExpr])
    let mut known := false
    for d' in ← getLCtx do
      if (← instantiateMVars d'.type).consumeMData == fact then known := true
    if known then continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| have hrrchr := Equiv.bstrrchr_lt $h))
    return
  throwError "rrchr_fact: no new result of `bstrrchr`"

macro_rules | `(tactic| call_facts) => `(tactic| rrchr_fact)
macro_rules | `(tactic| call_facts) => `(tactic| tail_open)

/-- A `bstr` a callee returned in the block of a view another callee
returned of an argument (`SameBlock.trans`), passed to a callee. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m))
        (Equiv.SameBlock.trans (by assumption) (by assumption)) ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hargs =>
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
      case f1 => loop_frame
      case f2 => loop_frame))

open Lean Elab Tactic Meta in
/-- A C test and the port's test of the same values, in their two forms
(`c_nonneg_test`, `c_len_sub_one_test`): the C test rewritten as the
port's, and split once for both. `joint_split` splits only a test the two
sides write alike. The equation is stated of the two tests as the goal
has them, so that its proof, not the rewrite, meets their instances and
literals. -/
elab "measure_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "measure_split: not an `Agree` goal"
  let test (e : Expr) : Option Expr :=
    if e.isAppOfArity ``ite 5 then some (e.getArg! 1).consumeMData else none
  let (some pc, some pr) := (test (Equiv.Slot.head (goal.getArg! 3)), test (Equiv.Slot.head (goal.getArg! 4)))
    | throwError "measure_split: no test on each side"
  if pc == pr then throwError "measure_split: the same test, `joint_split`'s"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty == pc || ty == mkNot pc || ty == pr || ty == mkNot pr then
      throwError "measure_split: a hypothesis decides the test, `joint_split`'s"
  let pcs ← Term.exprToSyntax pc
  let prs ← Term.exprToSyntax pr
  -- The same test but for the proofs in its literals (`1#i32`).
  if ← withReducible (isDefEq pc pr) then
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
      by_cases hsplit : $prs <;> simp only [hsplit, ↓reduceIte, not_true_eq_false, not_false_eq_true]))
    return
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| first
    | (have heq : $pcs = ¬ $prs := Equiv.c_nonneg_test _
       simp only [heq]
       clear heq)
    | (have heq : $pcs = $prs := Equiv.c_len_sub_one_test _ _ _ (by assumption) rfl (by omega)
       simp only [heq]
       clear heq)
    | (have heq : $pcs = $prs := Equiv.c_len_sub_one_test' _ _ _ (by assumption) rfl (by omega)
       simp only [heq]
       clear heq)))
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
    by_cases hsplit : $prs <;>
      simp only [hsplit, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;>
      try have hnn := Equiv.nonneg_of_not_neg hsplit))

macro_rules | `(tactic| joint_split) => `(tactic| measure_split)

open Lean Elab Tactic Meta in
/-- A path on which the C side is undefined: it agrees with the port's
whatever the port does (`agree_ub`). -/
elab "c_ub_leaf" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "c_ub_leaf: not an `Agree` goal"
  let c := (goal.getArg! 3).consumeMData
  unless c.isAppOfArity ``Except.error 3 do throwError "c_ub_leaf: the C side does not end in an error"
  evalTactic (← `(tactic| exact Equiv.agree_ub _ _ _))

/-- `p - 1` on a pointer into a view of the caller's region
(`s_sub_in`), and `p - q` where `q` starts the region (`run_diff_in`). -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| first
      | c_ub_leaf
      | (goal_has Achates.Ptr.sub
         try simp only [Equiv.sint_toInt_one]
         rw [Equiv.s_sub_in ?r ?f ?h0 ?hn]
         case r => assumption
         case f => loop_frame
         case h0 => omega
         case hn => omega)
      | (goal_has Achates.Ptr.diff
         rw [Equiv.run_diff_in ?r ?f ?h0 ?h1]
         case r => assumption
         case f => loop_frame
         case h0 => omega
         case h1 => omega)
      | fail "sym_step_loop: no step of a measure")

/-- `(bstr){0}`'s `len`, zeroed: a store of 8 zero bytes. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (
      goal_has Achates.Mem.zero
      simp only [Achates.Mem.zero, Achates.Mem.fill]))

/-- `ev_run`, with a store into the memory a callee left made under the
fuel bound (`store_under`), so that a callee with a loop after it fixes
the bound; and a test on a `Bool` before such a callee split under it
(`ev_split`). -/
syntax "ev_run_store" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| ev_run_store [$xs,*] $n) => `(tactic| focus (
      ev_intro [$xs,*]
      try more_block_facts
      repeat' (ev_steps; first | ev_call $n | ev_split | ((repeat call_facts); store_under) |
        fail "no step")
      all_goals try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))

open Lean Meta in
/-- Whether a hypothesis says where the `bstr` value `x` starts, at a
pointer that a `Region` hypothesis also gives. -/
def Equiv.Measure.startsInRegion (x : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOfArity ``Achates.Agg.get 4 && rhs.isAppOfArity ``Except.ok 3 do continue
    unless (lhs.getArg! 0).isConstOf ``Achates.Ptr do continue
    unless ← withNewMCtxDepth (isDefEq (lhs.getArg! 2) x) do continue
    let p := rhs.getArg! 2
    for d' in lctx do
      if d'.isImplementationDetail then continue
      let t := (← instantiateMVars d'.type).consumeMData
      if t.isAppOfArity ``Equiv.Region 3 && t.getArg! 1 == p then return true
  return false

open Lean Meta in
/-- A proof of `SameBlock [a] r` where `a` starts in a region a hypothesis
gives: a hypothesis `SameBlock [x] r`, or one chained back through at
most `n` more (`SameBlock.trans`), as a view of a view of an argument. -/
partial def Equiv.Measure.blockChain (r : Expr) (n : Nat) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.SameBlock 2 && ty.getArg! 1 == r do continue
    let args := ty.getArg! 0
    unless args.isAppOfArity ``List.cons 3 && (args.getArg! 2).isAppOfArity ``List.nil 1 do continue
    let x := args.getArg! 1
    if ← Equiv.Measure.startsInRegion x then return some d.toExpr
    if n == 0 then continue
    if let some q ← Equiv.Measure.blockChain x (n - 1) then
      return some (← mkAppM ``Equiv.SameBlock.trans #[d.toExpr, q])
  return none

open Lean Elab Tactic Meta in
/-- `IsBstr` of a view a callee returned of a view of an argument, in a
memory where the 16 bytes changed: `IsBstr.move_at` through the chain of
blocks back to the argument (`Equiv.Measure.blockChain`). -/
elab "view_isbstr" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Equiv.IsBstr 3 do throwError "view_isbstr: not an `IsBstr` goal"
  let some hs ← Equiv.Measure.blockChain (goal.getArg! 1) 4
    | throwError "view_isbstr: no chain of blocks back to an argument"
  let hs ← Term.exprToSyntax hs
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
    refine' Equiv.IsBstr.move_at (m := $(mkIdent `m)) $hs ?hr ?hargs
    case hr => assumption
    case hargs =>
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact ⟨_, _, _, by assumption, by assumption, fun _ => by block_frame,
        fun _ => by block_frame⟩)))

/-- A length the run measured, as the facts of where the views lie give
it. -/
macro "measure_len" : tactic => `(tactic| (
    simp only [Aeneas.Std.Slice.from_val, List.length_take, List.length_drop,
      Aeneas.Std.UScalar.ofNatCore_val_eq, Aeneas.Std.Slice.length] at *
    omega))

/-- `slot_written`, where a store is of a compound literal: its size. -/
macro "measure_written" : tactic => `(tactic| (
    repeat (refine Equiv.unchangedIn_write ?_ (by omega) (by
      simp only [Equiv.Covers, true_and, and_true, or_false, Equiv.Loop.size_encode_uint,
        Equiv.Loop.size_encode_ptr, Array.size_append, Nat.reduceDiv, *] <;> omega))
    exact Equiv.unchangedIn_refl _ _))

open Lean Elab Tactic Meta in
/-- A leaf of a function that returns a view or `(bstr){0}` and may store
a compound literal into the 16 bytes it was given (`split_ext`): as
`slot_store_leaf`, with `IsBstrOrNull` (`nullBstr_mk`, or the view by
`view_isbstr`) and `BstrIn` after the literal's store
(`BstrIn.store_lit`). -/
elab "measure_leaf" : tactic => do
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "measure_leaf: no `UnchangedIn` in the goal"
    unless (goal.find? (·.isAppOfArity ``Equiv.IsBstrOrNull 3)).isSome do
      throwError "measure_leaf: no `IsBstrOrNull` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "measure_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 4 do throwError "measure_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => measure_written
      case hrest =>
        intro hf
        repeat' (first
          | (target_is Equiv.BstrIn
             refine Equiv.BstrIn.frame ?_ hf
             first
               | assumption
               | (refine Equiv.BstrIn.store_lit ?ha ?hr ?hz ?hn ?hne
                  case ha => exact Equiv.BstrIn.access (by assumption)
                  case hr =>
                    simp only [Aeneas.Std.Slice.from_val]
                    exact Equiv.Loop.region_take (by assumption) _
                  case hz => measure_len
                  case hn => measure_len
                  case hne => assumption))
          | (target_is Equiv.IsBstrOrNull
             first
               | exact Or.inr (Equiv.nullBstr_mk (by
                   simp only [Aeneas.Std.Slice.from_val, List.take_zero]))
               | (refine Or.inl ?_
                  view_isbstr))
          | (target_is And
             refine And.intro ?_ ?_))
        done)))

macro_rules | `(tactic| slot_leaf) => `(tactic| measure_leaf)

open Lean Elab Tactic Meta in
/-- `store_under` where the 16 bytes stored into may share a block with
16 bytes the run stored into before (`bstr_split_tok`'s `*out_left`,
then `*out_right`): the access is proved on both sides of the test
whether they share it (`split_ifs`). Where the access is not proved, the
step fails; `store_under`'s own logs the error and goes on. -/
elab_rules : tactic
  | `(tactic| store_under) => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some st := goal.find? fun e =>
      e.isAppOfArity ``StateT.run 5 && (e.getArg! 3).isAppOfArity ``Achates.Mem.storeBytes 3 &&
      (e.getArg! 4).isFVar && ((e.getArg! 3).getArg! 0).isAppOfArity ``Achates.Ptr.obj 2
    | throwError "store_under: no store in a memory a callee left"
  let call := st.getArg! 3
  let mem := st.getArg! 4
  let ptr := call.getArg! 0
  let mut hyp : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    if (ty.getArg! 0).isFVar then continue
    if ty.getArg! 1 == mem then hyp := some d.toExpr
  let some hU := hyp | throwError "store_under: the memory is not known as `Unchanged`"
  let hU ← Term.exprToSyntax hU
  let b ← Term.exprToSyntax (ptr.getArg! 0)
  let off ← Term.exprToSyntax (ptr.getArg! 1)
  let bs ← Term.exprToSyntax (call.getArg! 1)
  let al ← Term.exprToSyntax (call.getArg! 2)
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
    obtain ⟨_, hrun, hU⟩ := Equiv.u_storeBytes (b := $b) (off := $off) (bs := $bs) (al := $al) $hU
      (by
        simp only [equiv_mem, equiv_loop, *]
        first
          | omega
          | (split_ifs <;> simp only [equiv_mem, equiv_loop, *] <;> omega))
    rw [hrun]
    clear hrun
    simp only [equiv_mem, equiv_loop, Array.size_push, *] at hU)))

open Lean Elab Tactic Meta in
/-- Rewrites the port's casts into C's where both name the same `int`
(`hcast_add_len` and the lemmas after it), and `x != x` to `false`, which
the rewrites leave once a load fills in `x` (C's `pos != str.len` after
`pos = (int)str.len`). The hypotheses a rewrite needs (`¬ pos < 0`, the
slice shorter than 2^31) are passed by name, so that no discharger
searches the context. Fails where nothing changes. -/
elab "measure_casts" : tactic => withMainContext do
  let before ← getMainTarget
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| simp only [Equiv.hcast_add_len, Equiv.hcast_add_len_len, bne_self_eq_false])]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let h ← Term.exprToSyntax (mkFVar d.fvarId)
    if let some p := ty.not? then
      if p.isAppOfArity ``LT.lt 4 then
        tacs := tacs.push (← `(tactic| simp only [Equiv.hcast_add_len_nonneg (ha := $h),
          Equiv.bne_nonneg_len (ha := $h)]))
    else if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 2).isAppOfArity ``List.length 2 then
      tacs := tacs.push (← `(tactic| simp only [Equiv.hcast_hcast_len _ $h, Equiv.toU_toS_len _ $h]))
  for t in tacs do
    try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic t
    catch _ => pure ()
  if (← getGoals).isEmpty then return
  if (← instantiateMVars (← getMainTarget)) == before then
    throwError "measure_casts: no cast to rewrite"

/-- The port's casts as C's (`measure_casts`), as a step of the run. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| measure_casts)

/-- `BstrIn` in a normal form with stores into two slots: the slot stored
first, kept by the second store apart from it (`BstrIn.store_first`), or
the slot stored second (`BstrIn.store_second`). `with_reducible` keeps
the unifier from unfolding `Array.modify`, so that both fail at once on a
normal form with one store; the `refine` of `BstrIn.store` there costs
1.5M heartbeats in `whnf` on a normal form with two. -/
macro_rules
  | `(tactic| slot_bstr) => `(tactic| (
      first
        | with_reducible
            refine Equiv.BstrIn.store_first ?ha ?hv ?hov ?hov' (by assumption)
              (by assumption) (by assumption)
        | with_reducible
            refine Equiv.BstrIn.store_second ?ha ?h0 ?hv ?hov ?hov'
      case ha =>
        first
          | exact Equiv.BstrIn.access (by assumption)
          | exact Equiv.BstrSlot.access (by assumption)
      case hv => slot_isbstr
      all_goals first
        | assumption
        | (refine Equiv.OtherView.same ?_ (by assumption)
           intro a ha
           simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
           subst ha
           assumption)))
