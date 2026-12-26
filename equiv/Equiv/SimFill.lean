import Equiv.SimGrow
import Equiv.SimUtf8
import Equiv.Utf8
import Equiv.Log2

/-!
# A copy that a function builds in a `struct bstr` of its own

`bstr_sanitize_utf8_latin1` goes through its argument one character at a
time. At a byte that is no UTF-8 it appends the bytes before it to a local
`struct bstr`, then the byte as a character of Latin-1, and goes on after
it. It returns the local where it replaced a byte, and its argument where
it did not.

The C side keeps two pointers into the argument's bytes, the port two
numbers. The decoder's theorem says where the view it leaves ends
(`SlotEnds`, `Equiv/SimOut.lean`), so the pointer of the rest is the
argument's, moved on by as many bytes as the rest is shorter
(`St.call_out_ends`).

The function's world is `Filling` (`Equiv/SimGrow.lean`). What it appends
is never more than twice the bytes it has read, so the buffer stays below
the bound each callee asks for (`TaRoom`), and the port's appends return
(`xappend_ok`, `putc_ok`).
-/

namespace Equiv
open Achates

/-! ## The port's appends return -/

/-- What a port's call returned, from two facts about it. -/
theorem ok_same {α : Type} {r : Aeneas.Std.Result α} {a b : α} (h1 : r = .ok a) (h2 : r = .ok b) :
    a = b := by
  rw [h1] at h2
  simp only [Aeneas.Std.Result.ok.injEq] at h2
  exact h2

open Aeneas Aeneas.Std Result in
/-- The port's `resize_append` returns for every length below `2^22`. -/
theorem resize_append_ok (i : Usize) (hi : i.val < 2 ^ 22) :
    rmpv_misc.bstr.resize_append i = .ok () := by
  unfold rmpv_misc.bstr.resize_append
  have hmax := Equiv.usize_max_ge
  rw [Equiv.r_udiv _ _ (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [Aeneas.Std.massert, ite_eq_left]
  simp only [equiv_nat] at *
  omega

open Aeneas Aeneas.Std Result in
/-- The port's `bstr_xappend` on a buffer below the bound: the bytes, then
those appended. -/
theorem xappend_ok (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length + 1 < 2 ^ 22) :
    ∃ y, rmpv_misc.bstr.bstr_xappend v s = .ok y ∧ y.val = v.val ++ s.val := by
  unfold rmpv_misc.bstr.bstr_xappend
  simp only [core.slice.Slice.is_empty, Aeneas.Std.bind_ok, decide_eq_true_eq]
  by_cases he : s.length = 0
  · rw [ite_eq_left he]
    refine ⟨v, rfl, ?_⟩
    have : s.val = [] := List.length_eq_zero_iff.mp he
    rw [this, List.append_nil]
  · rw [ite_eq_right he]
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hl : (Slice.len s).val = s.val.length := Loop.slice_len_val s
    obtain ⟨i1, hi1, hv1⟩ := usize_add (a := Slice.len s) (b := 1#usize) (by omega)
    rw [hi1]
    simp only [Aeneas.Std.bind_ok]
    rw [resize_append_ok i1 (by omega)]
    simp only [Aeneas.Std.bind_ok]
    rw [extend_from_slice_u8 v s (by omega)]
    exact ⟨_, rfl, by simp only [alloc.vec.Vec.from_val]⟩

open Aeneas Aeneas.Std Result in
/-- The port's `mp_log2` of a number that is not 0. -/
theorem log2_spec (v : Std.U32) (h : v.val ≠ 0) :
    rmpv_misc.common.mp_log2 v ⦃ r => r.val = Nat.log2 v.val ⦄ := by
  unfold rmpv_misc.common.mp_log2
  have hne : ¬ v = 0#u32 := fun e => h (by rw [e]; rfl)
  rw [ite_eq_right hne]
  have hlz : (core.num.U32.leading_zeros v).val = 31 - Nat.log2 v.val := by
    have := u32_leading_zeros_toNat v
    rw [ite_eq_right (show ¬ @BitVec.toNat 32 (UScalar.bv v) = 0 from h)] at this
    exact this
  have hL : Nat.log2 v.val < 32 := (Nat.log2_lt h).2 (by scalar_tac)
  step*

open Aeneas Aeneas.Std Result in
/-- `xappend_ok` for Aeneas's `step`. -/
theorem xappend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length + 1 < 2 ^ 22) :
    rmpv_misc.bstr.bstr_xappend v s ⦃ y => y.val = v.val ++ s.val ⦄ := by
  obtain ⟨y, hy, hv⟩ := xappend_ok v s h
  rw [hy]
  exact (WP.spec_ok _).mpr hv

open Aeneas Aeneas.Std Result in
/-- The loop of the port's `mp_append_utf8_bstr` for a character of two
bytes: one round, which writes the second. -/
theorem putc_loop_spec (c : Std.U32) (a : Std.Array Std.U8 8#usize) (n : Std.Usize)
    (shift : Std.U32) (hn : n.val = 1) (hs : shift.val = 6) :
    rmpv_misc.common.mp_append_utf8_bstr_loop c a n shift ⦃ r => r.2.val = 2 ⦄ := by
  rw [rmpv_misc.common.mp_append_utf8_bstr_loop.eq_1]
  step* 8
  rw [rmpv_misc.common.mp_append_utf8_bstr_loop.eq_1]
  step*

open Aeneas Aeneas.Std Result in
/-- The port's `mp_append_utf8_bstr` of a byte, as a character of Latin-1:
one byte or two after the buffer's. -/
theorem putc_ok (v : alloc.vec.Vec Std.U8) (x : Std.U8)
    (h : v.val.length + 3 < 2 ^ 22) :
    ∃ y, rmpv_misc.common.mp_append_utf8_bstr v (UScalar.cast .U32 x) = .ok y ∧
      ∃ t, y.val = v.val ++ t ∧ 1 ≤ t.length ∧ t.length ≤ 2 := by
  refine spec_exists ?_
  unfold rmpv_misc.common.mp_append_utf8_bstr
  step*
  · have hs : s.val.length = 1 := by scalar_tac
    step with xappend_spec as ⟨y, hy⟩
    exact ⟨s.val, hy, by omega, by omega⟩
  · have hc : 128 ≤ x.val := by scalar_tac
    have hi : i.val = x.val ||| 1 := by
      rw [i_post]
      simp
    have hl : Nat.log2 i.val = 7 := by
      rw [hi, log2_or_one _ (by omega), Nat.log2_eq_iff (by omega)]
      have := x.hBounds
      constructor <;> scalar_tac
    step with log2_spec as ⟨i1, hi1⟩
    step*
    step with putc_loop_spec as ⟨r, n1, hn1⟩
    step*
    have hs : s.val.length = 2 := by scalar_tac
    step with xappend_spec as ⟨y, hy⟩
    exact ⟨s.val, hy, by omega, by omega⟩

open Aeneas Aeneas.Std Result in
/-- What the port does at a byte that is no UTF-8: each step returns. `pos`
is where the byte is, `s1` the bytes before it that are not yet copied,
`t` the byte as a character of Latin-1. -/
theorem fill_port (s left : Slice Std.U8) (new : alloc.vec.Vec Std.U8) (first_ok : Usize)
    (hle : first_ok.val + left.val.length ≤ s.val.length) (hpos : 0 < left.val.length)
    (hnew : new.val.length ≤ 2 * first_ok.val) (hs : s.val.length < 2 ^ 20) :
    ∃ (pos : Usize) (s1 : Slice Std.U8) (new1 new2 : alloc.vec.Vec Std.U8)
      (left1 : Slice Std.U8) (first_ok1 : Usize) (t : List Std.U8),
      (Slice.len s - Slice.len left : Result Usize) = .ok pos ∧
      pos.val = s.val.length - left.val.length ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
        { start := first_ok, «end» := pos } = .ok s1 ∧
      s1.val = (s.val.drop first_ok.val).take (pos.val - first_ok.val) ∧
      rmpv_misc.bstr.bstr_xappend new s1 = .ok new1 ∧ new1.val = new.val ++ s1.val ∧
      Slice.index_usize left 0#usize = .ok (left.val[0]'hpos) ∧
      rmpv_misc.common.mp_append_utf8_bstr new1 (UScalar.cast .U32 (left.val[0]'hpos)) =
        .ok new2 ∧
      new2.val = new1.val ++ t ∧ 1 ≤ t.length ∧ t.length ≤ 2 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) left
        { start := 1#usize } = .ok left1 ∧
      left1.val = left.val.drop 1 ∧
      (pos + 1#usize : Result Usize) = .ok first_ok1 ∧ first_ok1.val = pos.val + 1 := by
  have hls : (Slice.len s).val = s.val.length := Loop.slice_len_val s
  have hll : (Slice.len left).val = left.val.length := Loop.slice_len_val left
  have h1 : (1#usize : Usize).val = 1 := rfl
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hsub := Loop.usize_sub (Slice.len s) (Slice.len left) (by omega)
  generalize hpd : UScalar.ofNatCore _ _ = pos at hsub
  have hpv : pos.val = s.val.length - left.val.length := by
    rw [← hpd, UScalar.ofNatCore_val_eq, hls, hll]
  have hr := index_range_ok s first_ok pos (show first_ok.val ≤ pos.val by omega)
    (show pos.val ≤ s.val.length by omega)
  have hrv : (subslice s first_ok pos).val = (s.val.drop first_ok.val).take
      (pos.val - first_ok.val) := subslice_val s first_ok pos
  generalize subslice s first_ok pos = s1 at hr hrv
  have hs1 : s1.val.length = pos.val - first_ok.val := by
    rw [hrv, List.length_take, List.length_drop]; omega
  obtain ⟨new1, hx1, hv1⟩ := xappend_ok new s1 (by omega)
  have hn1 : new1.val.length = new.val.length + s1.val.length := by
    rw [hv1, List.length_append]
  obtain ⟨new2, hx2, t, hv2, ht1, ht2⟩ := putc_ok new1 (left.val[0]'hpos) (by omega)
  have hl1 := index_from_ok left 1#usize (show (1#usize : Usize).val ≤ left.val.length by omega)
  have hlv : (left.drop 1#usize).val = left.val.drop 1 := drop_val left 1#usize
  generalize left.drop 1#usize = left1 at hl1 hlv
  obtain ⟨pnext, hf1, hfv⟩ := usize_add (a := pos) (b := 1#usize) (by omega)
  exact ⟨pos, s1, new1, new2, left1, pnext, t, hsub, hpv, hr, hrv, hx1, hv1,
    index_at h0 hpos, hx2, hv2, ht1, ht2, hl1, hlv, hf1, by rw [hfv, h1]⟩

/-- A byte C widens to `uint32_t`, as the port's cast. -/
theorem cast_byte (x : Aeneas.Std.U8) :
    Aeneas.Std.UScalar.cast .U32 x = u32 (UInt.toU 32 (Loop.cU8 x)) := by
  rfl

/-! ## Two pointers into the argument's bytes -/

section
variable {W : Mem → Prop} {m M M' : Mem} {k j : Nat} {fr : List Slot} [Quiet W m]

/-- The pointer of a view, as that of what is left of it at the start:
all of it. -/
theorem ptr_start {s : Agg} {b : Nat} {o : Int} (h : Agg.get Ptr s 0 = .ok (.obj b o)) (n : Nat) :
    Agg.get Ptr s 0 = .ok (.obj b (o + ((n - n : Nat) : Int))) := by
  rw [Nat.sub_self, Int.natCast_zero, Int.add_zero]
  exact h

/-- A pointer member, at an offset that is the same number. -/
theorem ptr_eq {v : Agg} {b : Nat} {o o' : Int} (h : Agg.get Ptr v 0 = .ok (.obj b o))
    (e : o = o') : Agg.get Ptr v 0 = .ok (.obj b o') := e ▸ h

/-- The pointer of a view, as the one to its byte 0. -/
theorem ptr_zero (b : Nat) (o : Int) :
    Ptr.obj b o = .obj b (o + (((0#usize : Aeneas.Std.Usize).val : Nat) : Int)) := by
  rw [show (0#usize : Aeneas.Std.Usize).val = 0 from rfl, Int.natCast_zero, Int.add_zero]

/-- `p - q` for two pointers into one view of the caller's. -/
theorem St.diff_in (hS : St W k fr M) {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) {i j : Nat} (hji : j ≤ i) (hi : i ≤ bs.length)
    (h63 : i < 2 ^ 63) :
    (Ptr.diff (.obj b (o + (i : Int))) (.obj b (o + (j : Int))) 1).run M =
      .ok (SInt.ofInt 64 ((i - j : Nat) : Int), M) := by
  have h := hS.diff_view (Loop.region_drop hr j (by omega)) (i := i - j) (by omega)
  rw [show o + (j : Int) + ((i - j : Nat) : Int) = o + (i : Int) by omega] at h
  exact h

-- The layout is a parameter of the C model, not an instance to declare.
set_option linter.concreteInstances false in
/-- `p != q` for two pointers into one view of the caller's: whether the
offsets differ. Both point into one block, so the layout has no say. -/
theorem St.ne_in [Adjacency] (hS : St W k fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) (i j : Int) :
    (Ptr.ne (.obj b (o + i)) (.obj b (o + j))).run M = .ok (!(o + i == o + j), M) := by
  obtain ⟨blk, hb, hl, -⟩ := Loop.region_blk hr hS.old
  unfold Ptr.ne Ptr.eq
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o + j) hb hl]
  simp only [Equiv.except_bind_ok, ↓reduceIte, StateT.run_pure, Equiv.except_pure]

/-- The test `p != q` gave, for two pointers into one view: whether they
are as many bytes in. -/
theorem off_ne_test (o : Int) (i j : Nat) :
    ((!(o + (i : Int) == o + (j : Int))) = true) ↔ i ≠ j := by
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor <;> intro h <;> omega

/-- The value C makes of a pointer into a view and a length, as a view of
the bytes from there. -/
theorem isBstr_mid {v : Agg} {b : Nat} {o : Int} {i j : Nat} {bs : List Aeneas.Std.U8}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hsz : v.bytes.size = 16)
    (hp : Agg.get Ptr v 0 = .ok (.obj b (o + (i : Int))))
    (hn : Agg.get U64 v 8 = .ok (UInt.ofNat 64 (j - i))) (hr : Region m (.obj b o) bs)
    (hij : i ≤ j) (hj : j ≤ bs.length) (hy : y.val = (bs.drop i).take (j - i)) : IsBstr m v y :=
  isBstr_prefix hsz hp hn (Loop.region_drop hr i (by omega))
    (by rw [List.length_drop]; omega) hy

/-- A local `struct bstr` known by its two members, as the value it
holds. -/
theorem St.whole {p : Ptr} {n : U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS (some p) (some n))) :
    ∃ v, St W k (fr.set j (aggS v)) M ∧ v.bytes.size = 16 ∧ Agg.get Ptr v 0 = .ok p ∧
      Agg.get U64 v 8 = .ok n := by
  obtain ⟨blk, hb, -, -, -, hsz, hp, hn⟩ := hS.slots _ _ hj
  refine ⟨⟨blk.data⟩, ?_, hsz, hp p rfl, hn n rfl⟩
  exact hS.retype hj fun blk' hb' ⟨hl, hro, hal, hsz', _⟩ => by
    rw [hb] at hb'
    cases hb'
    exact ⟨hl, hro, hal, hsz', rfl⟩

/-- `n - 1` on a `size_t` that is not 0, with C's `1` an `int`. -/
theorem count_pred {k : Nat} (h : 0 < k) :
    UInt.ofNat 64 k - SInt.toU 64 (1 : I32) = UInt.ofNat 64 (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : SInt.toU 64 (1 : I32) = UInt.ofNat 64 1 := by decide
  rw [h1]
  show (⟨BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 1⟩ : U64) = ⟨BitVec.ofNat 64 (j + 1 - 1)⟩
  congr 1
  rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- A view moved on by its first byte, as C does it: the pointer plus one,
the length less one. -/
theorem isBstr_tail {v : Agg} {b : Nat} {o : Int} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hsz : v.bytes.size = 16) (hp : Agg.get Ptr v 0 = .ok (.obj b (o + 1)))
    (hn : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.length - SInt.toU 64 (1 : I32)))
    (hr : Region m (.obj b o) s.val) (h0 : 0 < s.val.length) (hy : y.val = s.val.drop 1) :
    IsBstr m v y := by
  refine ⟨hsz, _, hp, ?_, ?_⟩
  · rw [hn, count_pred h0]
    congr 2
    show s.val.length - 1 = y.val.length
    rw [hy, List.length_drop]
  · rw [hy]
    exact Loop.region_drop hr 1 h0

/-- `St.call_out` where the callee's theorem also says where the view it
left ends (`SlotEnds`): the view's pointer is the argument's, moved on by
as many bytes as the view is shorter. -/
theorem St.call_out_ends {Q : Array MByte → Prop} {a : Agg}
    {s y : Aeneas.Std.Slice Aeneas.Std.U8} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 16 8 Q)) (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)])
    (hB : BstrIn M' (.obj (k + j) 0) y) (hV : SlotView M' (.obj (k + j) 0) [a])
    (hE : SlotEnds M' (.obj (k + j) 0) a) (ha : IsBstr m a s) {b : Nat} {o : Int}
    (hp : Agg.get Ptr a 0 = .ok (.obj b o)) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr m v y ∧
      Agg.get Ptr v 0 = .ok (.obj b (o + (s.val.length : Int) - (y.val.length : Int))) := by
  obtain ⟨v, hS', hv⟩ := hS.call_out hj hU hB hV ha
  refine ⟨v, hS', hv, ?_⟩
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk, hb, -, -, -, -, hd⟩ := hS'.slots j (aggS v) (List.getElem?_set_self hjn)
  have hd' : blk.data = v.bytes := hd
  obtain ⟨_, _, qb, qo, qo', n, n', he, hqa, hna, hq, hn', hsum⟩ := hE
  cases he
  rw [hp] at hqa
  cases hqa
  obtain ⟨-, -, -, hla, -⟩ := ha
  obtain ⟨-, -, -, hlv, -⟩ := hv
  rw [hna] at hla
  cases hla
  simp only [bytesAt, blockOf_eq hb, hd'] at hq hn'
  cases v with
  | mk d =>
    rw [agg_get] at hlv ⊢
    have h8 : (0 + 8 : Int).toNat = 8 := rfl
    rw [h8] at hn'
    rw [show (8 : Nat) + CVal.size U64 = 8 + 8 from rfl, hn'] at hlv
    cases hlv
    have e1 : (UInt.ofNat 64 s.length).bv.toNat = s.val.length := uint64_toNat (length_lt s)
    have e2 : (UInt.ofNat 64 y.length).bv.toNat = y.val.length := uint64_toNat (length_lt y)
    rw [e1, e2] at hsum
    simp only [Int.toNat_zero] at hq
    rw [show (0 : Nat) + CVal.size Ptr = 0 + 8 from rfl, hq]
    congr 2
    omega

end

/-! ## A call that grows the buffer -/

/-- `Sim.call_eq` with what the callee's run does to the parents of the
allocations (`Equal.kin`). -/
theorem Sim.call_kin {α β γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α} {m : Mem}
    {rc rc' : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (par : Option Nat) (kk : Nat)
    (h : Equal R c m rc) (hc : FuelMono c) (he : rc' = rc) (hkin : ∀ f, KeepsKin par kk (c f))
    (hpar : ∀ b, par = some b → b < kk) (hm : kk ≤ m.blocks.size)
    (hk : ∀ a m' y, rc = .ok y → R a m' y ∧ KinStep par kk m m' →
      Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc' rk) :=
  Sim.call_eq (Equal.kin h hkin hpar hm) hc he hk

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that returns its `struct bstr` argument `a` with each byte
that is no UTF-8 replaced, in a buffer of its own under the parent `c`, or
the argument where there is none. `h` is the argument's hypothesis, `s`
the port's slice, `hl` that it is short enough to copy, `hc` the parent's
hypothesis, `hp` that the parents of the caller's blocks are blocks
(`ParentsIn`), `hst` the statics', `m` the memory. `hd` is the theorem of
the callee that decodes a character, `hx` of the one that appends bytes,
`hu` of the one that appends a character. `r` is the port's function and
`rl` its loop. Where the statement also says that the buffer returned is a
block the caller's memory did not have (`FreshBstr`), the ends prove that
too.

The loop keeps: the buffer holds the port's vector, the local view is what
the port has left, the C side's `first_ok` points as many bytes into the
argument as the port's counts, the vector is at most twice that long, and
the buffer is there exactly where the port's flag is set. -/
macro "sim_fill " h:ident s:ident &" short " hl:ident &" parent " c:ident hc:ident
    &" parents " hp:ident &" statics " hst:ident &" mem " m:ident &" arg " a:ident
    &" decode " hd:ident &" append " hx:ident &" put " hu:ident &" port " r:ident
    &" loop " rl:ident : tactic => do
  let r1 := mkIdent (rl.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := $h
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj h_reg
    have hsmall : ($s).val.length < 2 ^ 20 := $hl
    sim_unfold
    sim_begin
    sim_lines
    replace hS := Equiv.St.filling hS rfl (Equiv.parentOf $c)
    sim_port [$r:ident]
    refine Equiv.Sim.loop_both
      (rf := fun st : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Bool ×
          Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize =>
        $rl ($s) st.1 st.2.1 st.2.2.1 st.2.2.2)
      (s := (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8, false, ($s), 0#usize))
      (fun endp M st => ∃ q w,
        Equiv.St (Equiv.Filling (Equiv.parentOf $c) ($m) 5 q st.1.val) ($m).blocks.size
          [Equiv.aggS $a, Equiv.bstrS (some q) (some (Achates.UInt.ofNat 64 st.1.val.length)),
            Equiv.aggS w, Equiv.rawS 16 8, Equiv.rawS 16 8] M ∧
        Equiv.IsBstr ($m) w st.2.2.1 ∧
        Achates.Agg.get Achates.Ptr w 0 =
          .ok (.obj b (o + ((($s).val.length - st.2.2.1.val.length : Nat) : Int))) ∧
        endp = Achates.Ptr.obj b (o + ((st.2.2.2.val : Nat) : Int)) ∧
        st.2.2.2.val + st.2.2.1.val.length ≤ ($s).val.length ∧
        st.1.val.length ≤ 2 * st.2.2.2.val ∧
        (st.2.1 = true → st.1.val ≠ []) ∧ (st.2.1 = false → q = Achates.Ptr.null))
      (fun st => st.2.2.1.val.length)
      (fun endp M y => ∃ q w,
        Equiv.St (Equiv.Filling (Equiv.parentOf $c) ($m) 5 q y.1.val) ($m).blocks.size
          [Equiv.aggS $a, Equiv.bstrS (some q) (some (Achates.UInt.ofNat 64 y.1.val.length)),
            Equiv.aggS w, Equiv.rawS 16 8, Equiv.rawS 16 8] M ∧
        Achates.Agg.get Achates.Ptr w 0 = .ok (.obj b (o + ((($s).val.length : Nat) : Int))) ∧
        endp = Achates.Ptr.obj b (o + ((y.2.2.val : Nat) : Int)) ∧
        y.2.2.val ≤ ($s).val.length ∧ y.1.val.length ≤ 2 * y.2.2.val ∧
        (y.2.1 = true → y.1.val ≠ []) ∧ (y.2.1 = false → q = Achates.Ptr.null))
      ⟨_, _, hS, hview, Equiv.ptr_start h_ptr _, Equiv.ptr_zero b o, Nat.le_of_eq (Nat.zero_add _),
        Nat.zero_le _, fun h => absurd h Bool.false_ne_true, fun _ => rfl⟩ ?_ ?_
    · rintro _ M ⟨new, replaced, left, first_ok⟩ ⟨q, w, hS, hw, hwp, rfl, hle, hnew, hrep, hnul⟩
      dsimp only at hS hw hwp hle hnew hrep hnul ⊢
      have hww := hw
      obtain ⟨hw_size, _, hw_p, hw_len, hw_reg⟩ := hw
      obtain rfl := Except.ok.inj (hw_p.symm.trans hwp)
      refine Equiv.Sim.port ($r1:ident ..) ?_
      sim_port []
      sim_lines
      sim_if (Equiv.len_zero_test (Equiv.length_lt _))
      · -- The end of the string.
        have h0 : left.val.length = 0 := hq
        rw [h0, Nat.sub_zero] at hwp
        sim_lines
        exact Equiv.Round.done ⟨_, rfl, q, w, hS, hwp, rfl, Nat.le_trans (Nat.le_add_right _ _) hle, hnew, hrep, hnul⟩
      have hpos : 0 < left.val.length := Nat.pos_of_ne_zero hq
      sim_lines
      sim_call $hd
      rintro c M' ⟨c', t'⟩ hdec ⟨hU, hcc, hok, hneg⟩
      dsimp only at hcc hok hneg
      obtain rfl : c' = Equiv.i32 c := hcc
      sim_port []
      sim_if (Equiv.i32_neg_test _)
      · -- A byte that is no UTF-8.
        obtain ⟨hU', ht⟩ := hneg (of_decide_eq_true hc)
        obtain rfl : left = t' := ht.symm
        replace hS := hS.call hU'
        have hlen_s : (Aeneas.Std.Slice.len ($s)).val = ($s).val.length := Equiv.Loop.slice_len_val ($s)
        have hlen_l : (Aeneas.Std.Slice.len left).val = left.val.length := Equiv.Loop.slice_len_val left
        sim_line
        sim_line
        sim_line
        refine Equiv.Sim.step (Equiv.St.diff_in hS h_reg (i := ($s).val.length - left.val.length)
          (j := first_ok.val) (by omega) (by omega) (by omega)) ?_
        sim_lines
        -- The port's steps return.
        obtain ⟨pos, s1, new1, new2, left1, first_ok1, t, hpos_eq, hpos_val, hs1_eq, hs1_val,
          hnew1_eq, hnew1_val, hi2_eq, hnew2_eq, hnew2_val, ht1, ht2, hleft1_eq, hleft1_val,
          hfo1_eq, hfo1_val⟩ := Equiv.fill_port ($s) left new first_ok hle hpos hnew hsmall
        have hs1_len : s1.val.length = pos.val - first_ok.val := by
          rw [hs1_val, List.length_take, List.length_drop]; omega
        have hnew1_len : new1.val.length = new.val.length + s1.val.length := by
          rw [hnew1_val, List.length_append]
        have hnew2_len : new2.val.length = new1.val.length + t.length := by
          rw [hnew2_val, List.length_append]
        sim_port [hpos_eq, hs1_eq]
        rw [Equiv.toU_diff] at hv_len
        have hvm : Equiv.IsBstr ($m) v s1 := Equiv.isBstr_mid hv_size hv_ptr hv_len h_reg (by omega)
          (by omega) (by rw [hs1_val, hpos_val])
        have hpar := Equiv.parentOf_lt $hc
        have hMsz := hS.world.world.size
        -- The bytes before it.
        refine Equiv.Sim.call_kin (Equiv.parentOf $c) (($m).blocks.size + 5)
          ($hx M (hS.statics $hst) $c (hS.tallocParent $hc) _ q new
            (hS.taBstr rfl rfl) v s1 (hS.bstr hvm) (hS.taApart hvm) hS.world.fits
            (show (new.val.length < 2 * 2 ^ 20) by omega) (show s1.val.length < 2 ^ 20 by omega)
            ⟨new1, hnew1_eq, show (new1.val.length < 2 * 2 ^ 20) by omega⟩
            (Equiv.notStatic_local $hst 1))
          (by sim_fuel_mono) rfl (fun f => by kin_run) (fun b hb => Nat.lt_add_right 5 (hpar b hb))
          hMsz ?_
        rintro _ M1 y hy ⟨⟨hG, q1, hB, hF, hQ⟩, hK⟩
        obtain rfl := Equiv.ok_same hnew1_eq hy
        replace hS := Equiv.St.grow hS rfl rfl (by loose) $hp hG hB hF hQ hK
        -- The byte, as a character of Latin-1.
        simp only [List.set_cons_succ, List.set_cons_zero] at hS
        sim_port [hi2_eq]
        sim_line
        refine Equiv.Sim.step (Equiv.St.add_view0 hS hw_reg) ?_
        refine Equiv.Sim.step (Equiv.St.load_byte0 hS hw_reg hpos) ?_
        have hMsz1 := hS.world.world.size
        have hlog := Equiv.KeepsKin.avLog2 (par := Equiv.parentOf $c)
          (k := ($m).blocks.size + 5) ‹Equiv.Contract.avLog2 _ _›
        rw [Equiv.cast_byte] at hnew2_eq ⊢
        refine Equiv.Sim.call_kin (Equiv.parentOf $c) (($m).blocks.size + 5)
          ($hu M1 (hS.statics $hst) $c
            (hS.tallocParent $hc) _ q1 new1 (hS.taBstr rfl rfl) _ hS.world.fits
            (show (new1.val.length < 2 * 2 ^ 20) by omega)
            ⟨new2, hnew2_eq, show (new2.val.length < 2 * 2 ^ 20) by omega⟩
            (Equiv.notStatic_local $hst 1) _ (by assumption))
          (by sim_fuel_mono) rfl (fun f => by kin_run) (fun b hb => Nat.lt_add_right 5 (hpar b hb))
          hMsz1 ?_
        rintro _ M2 y hy2 ⟨⟨hG2, q2, hB2, hF2, hQ2⟩, hK2⟩
        obtain rfl := Equiv.ok_same hnew2_eq hy2
        replace hS := Equiv.St.grow hS rfl rfl (by loose) $hp hG2 hB2 hF2 hQ2 hK2
        simp only [List.set_cons_succ, List.set_cons_zero] at hS
        sim_port [hleft1_eq, hfo1_eq]
        sim_line
        have h1 : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide
        refine Equiv.Sim.step (Equiv.St.add_view hS hw_reg
          (i := Achates.SInt.toInt (1 : Achates.I32)) (by rw [h1]; omega) (by rw [h1]; omega)) ?_
        rw [h1]
        sim_lines
        -- The next round's state.
        obtain ⟨w1, hS, hw1_size, hw1_ptr, hw1_len⟩ := Equiv.St.whole hS (j := 2) rfl
        replace hS := Equiv.St.forget hS (j := 3) rfl
        simp only [List.set_cons_succ, List.set_cons_zero] at hS
        have hleft1_len : left1.val.length = left.val.length - 1 := by
          rw [hleft1_val, List.length_drop]
        have hw1 := Equiv.isBstr_tail hw1_size hw1_ptr hw1_len hw_reg hpos hleft1_val
        refine Equiv.Round.yield (new2, true, left1, first_ok1) rfl ?_ ?_
        · dsimp only
          exact ⟨q2, w1, hS, hw1, Equiv.ptr_eq hw1_ptr (by omega), congrArg _ (by omega), by omega,
            by omega, fun _ h => by rw [h, List.length_nil] at hnew2_len; omega,
            fun h => Bool.noConfusion h⟩
        · dsimp only
          omega
      · -- A character: on with the rest.
        have hnonneg : ¬ Achates.SInt.toInt c < 0 := fun h => hc (decide_eq_true h)
        obtain ⟨hB, hV, hE⟩ := hok (by omega)
        obtain ⟨v', hS', hv', hvp⟩ := Equiv.St.call_out_ends hS rfl hU hB hV hE hww hwp
        have hlt := Equiv.decode_utf8_lt hdec (show 0 ≤ Achates.SInt.toInt c by omega)
        sim_lines
        refine Equiv.Round.yield (new, replaced, t', first_ok) rfl ?_ hlt
        dsimp only
        exact ⟨q, v', hS', hv', Equiv.ptr_eq hvp (by omega), rfl, by omega, hnew, hrep, hnul⟩
    · rintro endp M ⟨new, replaced, first_ok⟩ - ⟨q, w, hS, hwp, rfl, hle, hnew, hrep, hnul⟩
      dsimp only at hS hwp hle hnew hrep hnul ⊢
      sim_line
      cases replaced
      · -- No byte was replaced: the argument.
        obtain rfl := hnul rfl
        sim_port [Bool.false_eq_true, ite_false]
        refine Equiv.Sim.ite (fun _ => ?_) (fun hc => absurd rfl hc)
        sim_lines
        exact Equiv.St.left_filling hS rfl rfl rfl (fun M' hG _ => ⟨hG, rfl⟩)
      -- A byte was replaced: the buffer, after the bytes not yet copied.
      have hne := hrep rfl
      obtain ⟨bq, rfl⟩ := Equiv.TaBuf.obj hS.world.buf hne
      have hlen_s : (Aeneas.Std.Slice.len ($s)).val = ($s).val.length := Equiv.Loop.slice_len_val ($s)
      sim_port [ite_true]
      refine Equiv.Sim.ite (fun hc => Bool.noConfusion hc) (fun _ => ?_)
      sim_line
      refine Equiv.Sim.step (Equiv.St.ne_in hS h_reg _ _) ?_
      by_cases he : first_ok = Aeneas.Std.Slice.len ($s)
      · have hev : first_ok.val = ($s).val.length := by rw [he, hlen_s]
        sim_port [he, bne_self_eq_false, Bool.false_eq_true, ite_false]
        refine Equiv.Sim.ite (fun hc => absurd hev ((Equiv.off_ne_test o _ _).mp hc)) (fun _ => ?_)
        sim_lines
        refine Equiv.St.left_filling hS rfl rfl rfl (fun M' hG hB => ?_)
        first
          | exact ⟨hG, Equiv.TaBuf.isBstr hB hne hv_size hv_ptr hv_len rfl⟩
          | exact ⟨hG, Equiv.TaBuf.isBstr hB hne hv_size hv_ptr hv_len rfl,
              Equiv.St.fresh_buf hS hne hv_ptr⟩
      · have hev : first_ok.val ≠ ($s).val.length := fun h =>
          he (Aeneas.Std.UScalar.eq_of_val_eq (h.trans hlen_s.symm))
        sim_port [bne_iff_ne, ne_eq, he, not_false_eq_true, ite_true]
        refine Equiv.Sim.ite (fun _ => ?_) (fun hc => absurd ((Equiv.off_ne_test o _ _).mpr hev) hc)
        sim_line
        sim_line
        sim_line
        refine Equiv.Sim.step (Equiv.St.diff_in hS h_reg (i := ($s).val.length) (j := first_ok.val)
          hle (Nat.le_refl _) (by omega)) ?_
        sim_lines
        have hs1_eq := Equiv.index_from_ok ($s) first_ok hle
        have hs1_val : (($s).drop first_ok).val = ($s).val.drop first_ok.val :=
          Equiv.drop_val ($s) first_ok
        generalize ($s).drop first_ok = s1 at hs1_eq hs1_val
        have hs1_len : s1.val.length = ($s).val.length - first_ok.val := by
          rw [hs1_val, List.length_drop]
        obtain ⟨new1, hnew1_eq, hnew1_val⟩ := Equiv.xappend_ok new s1 (by omega)
        have hnew1_len : new1.val.length = new.val.length + s1.val.length := by
          rw [hnew1_val, List.length_append]
        sim_port [hs1_eq]
        rw [Equiv.toU_diff] at hv_len
        have hvm : Equiv.IsBstr ($m) v s1 := Equiv.isBstr_mid hv_size hv_ptr hv_len h_reg hle
          (Nat.le_refl _) (by rw [hs1_val, List.take_of_length_le (by rw [List.length_drop])])
        have hpar := Equiv.parentOf_lt $hc
        have hMsz := hS.world.world.size
        refine Equiv.Sim.call_kin (Equiv.parentOf $c) (($m).blocks.size + 5)
          ($hx M (hS.statics $hst) $c (hS.tallocParent $hc) _ _ new
            (hS.taBstr rfl rfl) v s1 (hS.bstr hvm) (hS.taApart hvm) hS.world.fits
            (show (new.val.length < 2 * 2 ^ 20) by omega) (show s1.val.length < 2 ^ 20 by omega)
            ⟨new1, hnew1_eq, show (new1.val.length < 2 * 2 ^ 20) by omega⟩
            (Equiv.notStatic_local $hst 1))
          (by sim_fuel_mono) rfl (fun f => by kin_run) (fun b hb => Nat.lt_add_right 5 (hpar b hb))
          hMsz ?_
        rintro _ M1 y hy ⟨⟨hG, q1, hB, hF, hQ⟩, hK⟩
        obtain rfl := Equiv.ok_same hnew1_eq hy
        replace hS := Equiv.St.grow hS rfl rfl (by loose) $hp hG hB hF hQ hK
        simp only [List.set_cons_succ, List.set_cons_zero] at hS
        have hne1 : new1.val ≠ [] := fun h => hne (by
          rw [h] at hnew1_val
          exact (List.append_eq_nil_iff.mp hnew1_val.symm).1)
        sim_port []
        sim_lines
        refine Equiv.St.left_filling hS rfl rfl rfl (fun M' hG hB => ?_)
        first
          | exact ⟨hG, Equiv.TaBuf.isBstr hB hne1 hv_size hv_ptr hv_len rfl⟩
          | exact ⟨hG, Equiv.TaBuf.isBstr hB hne1 hv_size hv_ptr hv_len rfl,
              Equiv.St.fresh_buf hS hne1 hv_ptr⟩))

end Equiv
