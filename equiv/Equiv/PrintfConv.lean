import Equiv.PrintfRun
import Equiv.CStrMoved

/-!
# The conversions `%c`, `%s`, `%ld`, `%04x` and `%f` of the port's `vsnprintf`

Each theorem says what the conversion puts after the text so far, in the
form `goes_conv` takes (`Equiv/PrintfRun.lean`).
-/

namespace Equiv.PrintfRun
open Aeneas Aeneas.Std rmpv_misc
open Equiv.Loop (cnt)
open Equiv.Moved (cnt_lt strlen_cnt)

variable {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {a a2 : cprintf.Args} {i i2 : Usize}
  {t t2 T : List U8}

theorem pad_none {o : cprintf.Out} {b : U8} {n : I64} (h : n.val ≤ 0) :
    cprintf.Out.pad o b n = .ok o := by
  unfold cprintf.Out.pad
  rw [ite_eq_right]
  show ¬ 0 < n.val
  omega

/-- A width as the 64-bit count the padding takes. -/
def wide (w : I32) : I64 := core.convert.num.FromI64I32.from w

theorem wide_val (w : I32) : (wide w).val = w.val := core.convert.num.FromI64I32.from_val_eq w

theorem into_wide (w : I32) :
    core.convert.IntoFrom.into core.convert.FromI64I32 w = .ok (wide w) := rfl

/-- A width that leaves no room for padding. -/
theorem pad_wide_none {o : cprintf.Out} {b : U8} {w : I32} (h : w.val ≤ 0) :
    cprintf.Out.pad o b (wide w) = .ok o :=
  pad_none (by rw [wide_val]; exact h)

theorem sub_val {w : I32} {n : I64} (h1 : -2 ^ 31 ≤ w.val - n.val) (h2 : w.val - n.val < 2 ^ 31) :
    ∃ z, cprintf.sub w n = .ok z ∧ z.val = w.val - n.val := by
  unfold cprintf.sub
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have e1 : (IScalar.cast .I64 w : I64).val = w.val := by
    rw [IScalar.cast_val_eq]
    have : min IScalarTy.I64.numBits IScalarTy.I32.numBits = 32 := rfl
    rw [this]
    have := w.hBounds
    exact Int.bmod_eq_of_le (by scalar_tac) (by scalar_tac)
  have e2 : (core.num.I64.wrapping_sub (IScalar.cast .I64 w) n).val = w.val - n.val := by
    rw [core.num.I64.wrapping_sub_val_eq, e1]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  rw [IScalar.cast_val_eq, e2]
  exact Int.bmod_eq_of_le (by show -(((2:Nat) ^ 32 : Nat) : Int) / 2 ≤ _; omega)
    (by show _ < ((((2:Nat) ^ 32 : Nat) : Int) + 1) / 2; omega)

/-- A length as the 64-bit count the port takes it for. -/
theorem len_i64 (v : alloc.vec.Vec U8) (h : v.val.length < 2 ^ 32) :
    (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len v) : I64).val = v.val.length := by
  rw [UScalar.hcast_val_eq]
  have e : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val v
  have : IScalarTy.I64.numBits = 64 := rfl
  rw [e, this]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem conv_c {s i3 : Usize} {x : I32} {o : cprintf.Out} (hf : Loop.cat fmt.val i.val = 99#u8)
    (hi : i3.val = i.val + 1) (ha : list.val[a.next.val]? = some (.Int x))
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t) (hl : t.length < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i3, a2, o2) ∧
      Text o2 (t ++ [UScalar.cast .U8 (IScalar.hcast .U32 x : U32)]) := by
  obtain ⟨o1, ho1, ht1⟩ := spec_exists (put_spec ho (UScalar.cast .U8 (IScalar.hcast .U32 x : U32))
      hl)
  refine ⟨o1, ?_, ht1⟩
  unfold cprintf.conversion
  rw [spec_plain hf (.inl rfl)]
  pf_step [length_none hf (.inl rfl) (by decide), hf, cprintf.admit]
  known_match
  pf_step [add_one hi, noLen, cprintf.Args.int, take_ok ha h2, cprintf.character, plain,
    sub_small (w := 0#i32) (n := 1#i64) (z := (-1)#i32) (by decide), Bool.false_eq_true,
    into_wide, pad_wide_none (w := (-1)#i32) (by decide), ho1]

/-- `%s` of a string with no NUL in it. -/
theorem conv_s {s i3 : Usize} {x : Slice U8} {o : cprintf.Out}
    (hf : Loop.cat fmt.val i.val = 115#u8)
    (hi : i3.val = i.val + 1) (ha : list.val[a.next.val]? = some (.Str (some x)))
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t) (hx : cnt x.val = x.val)
    (hl : t.length + x.val.length < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i3, a2, o2) ∧
      Text o2 (t ++ x.val) := by
  have hmax := Equiv.usize_max_ge
  have h31 : (Letter 115#u8) := .inr (.inr (.inl rfl))
  have hc : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) x
      { «end» := UScalar.ofNatCore (cnt x.val).length (cnt_lt x) } = .ok x := by
    have he : (UScalar.ofNatCore (cnt x.val).length (cnt_lt x) : Usize).val = x.val.length := by
      rw [UScalar.ofNatCore_val_eq, hx]
    unfold core.slice.index.Slice.index
    simp only [core.slice.index.SliceIndexRangeToUsizeSlice.index, he]
    rw [ite_eq_left (show x.val.length ≤ x.length from Nat.le_refl _)]
    congr 1
    rw [Slice.eq_iff, Slice.from_val]
    simp [List.slice]
  have hv : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new U8) x =
      .ok (alloc.vec.Vec.from x.val (by omega)) := by
    rw [extend_from_slice_u8 _ _ (by show 0 + _ ≤ _; omega)]
    rfl
  obtain ⟨o1, ho1, ht1⟩ := spec_exists (write_spec ho x hl)
  refine ⟨o1, ?_, ht1⟩
  unfold cprintf.conversion
  rw [spec_plain hf h31]
  pf_step [length_none hf h31 (by decide), hf, cprintf.admit]
  known_match
  pf_step [add_one hi, noLen, cprintf.Args.string, take_ok ha h2, cprintf.string, plain,
    strlen_cnt, hc, hv, Bool.false_eq_true]
  have hln : (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len (alloc.vec.Vec.from x.val
      (by omega : x.val.length ≤ Usize.max))) : I64).val = x.val.length := by
    exact len_i64 _ (by rw [alloc.vec.Vec.from_val]; omega) |>.trans
      (by rw [alloc.vec.Vec.from_val])
  obtain ⟨w, hw, hwv⟩ := sub_val (w := 0#i32) (by rw [hln]; show (_:Int) ≤ 0 - _; omega)
    (by rw [hln]; show 0 - _ < _; omega)
  rw [hw]
  have hd : (alloc.vec.Vec.from x.val (by omega : x.val.length ≤ Usize.max)).deref = x := by
    rw [Slice.eq_iff]
    rw [Tree.deref_val, alloc.vec.Vec.from_val]
  have hw0 : w.val ≤ 0 := by rw [hwv, hln]; show 0 - _ ≤ _; omega
  pf_step [hd, ho1, into_wide, pad_wide_none hw0, ite_self]

/-! ## Digits -/

/-- The digits of `n` in the base `b`, the last first; one 0 for 0. -/
def digs (b n : Nat) : List Nat :=
  n % b :: (if _h : 1 < b ∧ n / b ≠ 0 then digs b (n / b) else [])
termination_by n
decreasing_by
  refine Nat.div_lt_self (Nat.pos_of_ne_zero fun h0 => _h.2 ?_) _h.1
  rw [h0, Nat.zero_div]

theorem digs_step {b n : Nat} (hb : 1 < b) :
    digs b n = n % b :: (if n / b = 0 then [] else digs b (n / b)) := by
  rw [digs]
  by_cases h : n / b = 0
  · rw [ite_eq_left h, dite_eq_right (fun h' => h'.2 h)]
  · rw [ite_eq_right h, dite_eq_left ⟨hb, h⟩]

theorem digs_length_pos (b n : Nat) : 0 < (digs b n).length := by
  rw [digs]; exact Nat.succ_pos _

theorem digs_length_le {b : Nat} (hb : 1 < b) :
    ∀ (k n : Nat), n < b ^ (k + 1) → (digs b n).length ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro n h
    rw [digs_step hb, ite_eq_left (Nat.div_eq_of_lt (by simpa using h))]
    exact Nat.le_refl _
  | succ k ih =>
    intro n h
    rw [digs_step hb]
    split
    · simp
    · have := ih (n / b) (Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ, Nat.mul_comm] at h))
      rw [List.length_cons]
      omega

/-- A digit as its letter. -/
def digit (d : Nat) : U8 :=
  [48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 97#u8, 98#u8, 99#u8,
    100#u8, 101#u8, 102#u8].getD d 0#u8

/-- The table of the port's `itoa` for small letters. -/
def lower : Std.Array U8 16#usize := Array.make 16#usize [
  48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 97#u8, 98#u8, 99#u8,
  100#u8, 101#u8, 102#u8]

theorem itoa_loop_spec {base : U64} (hb : 1 < base.val) (hb2 : base.val ≤ 16) :
    ∀ (k : Nat) (v : U64) (rev : alloc.vec.Vec U8), (digs base.val v.val).length ≤ k →
      rev.val.length + k < 2 ^ 32 - 1 → cprintf.itoa_loop v base lower rev ⦃ r =>
        r.val = rev.val ++ (digs base.val v.val).map digit ⦄ := by
  have hmax := Equiv.usize_max_ge
  intro k
  induction k with
  | zero =>
    intro v rev h
    have := digs_length_pos base.val v.val
    omega
  | succ k ih =>
    intro v rev h hl
    rw [cprintf.itoa_loop.eq_1]
    rw [digs_step hb] at h ⊢
    refine WP.spec_bind (U64.rem_spec v (by omega)) fun i hi => ?_
    have hi' : i.val = v.val % base.val := hi
    have hlt : i.val < 16 := by rw [hi']; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hb2
    have hc : (UScalar.cast .Usize i : Usize).val = i.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        omega)
    simp only [lift, bind_ok]
    have hget : lower.index_usize (UScalar.cast .Usize i) = .ok (digit i.val) := by
      refine array_index_ok ?_
      rw [hc]
      show lower.val[i.val]? = _
      revert hlt
      generalize i.val = d
      intro hlt
      interval_cases d <;> rfl
    rw [hget]
    simp only [bind_ok]
    refine WP.spec_bind (alloc.vec.Vec.push_spec rev _ (by omega)) fun r1 h1 => ?_
    refine WP.spec_bind (U64.div_spec v (by omega)) fun v1 hv1 => ?_
    have hv1' : v1.val = v.val / base.val := hv1
    split
    · rename_i h0
      have : v.val / base.val = 0 := by rw [← hv1', h0]; rfl
      refine (WP.spec_ok _).mpr ?_
      rw [h1, this, ite_eq_left rfl, hi']
      rfl
    · rename_i h0
      have hne : v.val / base.val ≠ 0 := by rw [← hv1']; intro h; exact h0 (by scalar_tac)
      rw [ite_eq_right hne] at h ⊢
      rw [List.length_cons] at h
      refine WP.spec_mono (ih v1 r1 (by rw [hv1']; omega)
        (by rw [h1, List.length_append]; simp; omega)) fun r hr => ?_
      rw [hr, h1, hv1', hi', List.append_assoc]
      rfl

theorem itoa_ok {base v : U64} (hb : 1 < base.val) (hb2 : base.val ≤ 16) :
    ∃ r, cprintf.itoa v base false = .ok r ∧
      r.val = ((digs base.val v.val).map digit).reverse := by
  have h64 : (digs base.val v.val).length ≤ 64 :=
    digs_length_le hb 63 _ (Nat.lt_of_lt_of_le (show v.val < 2 ^ 64 by scalar_tac)
      (Nat.pow_le_pow_left hb 64))
  obtain ⟨r, h1, h2⟩ := spec_exists (itoa_loop_spec hb hb2 64 v (alloc.vec.Vec.new U8) h64
    (by show 0 + 64 < _; omega))
  unfold cprintf.itoa
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  rw [show (Array.make 16#usize _ : Std.Array U8 16#usize) = lower from rfl, h1]
  simp only [bind_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine ⟨_, rfl, ?_⟩
  have : (alloc.vec.Vec.mk (core.slice.Slice.reverse r.slice)).val = r.val.reverse := by
    show (core.slice.Slice.reverse r.slice).val = r.slice.val.reverse
    simp [core.slice.Slice.reverse]
  rw [this, h2]
  rfl

/-! ## The integer conversions -/

/-- The size of an `int64_t`, as the port's `abs_u64` takes it. -/
theorem abs_ok (v : I64) : ∃ w, cfloat.abs_u64 v = .ok w ∧ w.val = v.val.natAbs := by
  have hb := v.hBounds
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  rw [h64] at hb
  have hh : (IScalar.hcast .U64 v : U64).val = (v.val % 2 ^ 64).toNat := by
    rw [IScalar.hcast_val_eq]
    rfl
  unfold cfloat.abs_u64
  by_cases h : v < 0#i64
  · have h' : v.val < 0 := h
    rw [ite_eq_left h]
    simp only [lift, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [core.num.U64.wrapping_sub_val_eq, hh, show UScalar.size UScalarTy.U64 = 2 ^ 64 by
      rw [UScalar.size]; rfl, show (0#u64 : U64).val = 0 from rfl]
    omega
  · have h' : ¬ v.val < 0 := h
    rw [ite_eq_right h]
    refine ⟨_, rfl, ?_⟩
    rw [hh]
    omega

/-- The text of an `int64_t` in the base 10. -/
def intText (v : I64) : List U8 :=
  (if v < 0#i64 then [45#u8] else []) ++ ((digs 10 v.val.natAbs).map digit).reverse

theorem intText_length (v : I64) : (intText v).length ≤ 65 := by
  have hb := v.hBounds
  have h64 : IScalarTy.I64.numBits = 64 := rfl
  rw [h64] at hb
  have : (digs 10 v.val.natAbs).length ≤ 64 :=
    digs_length_le (by decide) 63 _ (Nat.lt_of_lt_of_le (show v.val.natAbs < 2 ^ 64 by omega)
      (by decide))
  unfold intText
  rw [List.length_append, List.length_reverse, List.length_map]
  split <;> simp <;> omega

theorem one_sub_len {n : I64} (h1 : 1 ≤ n.val) (h2 : n.val < 2 ^ 32) :
    ∃ k : I64, (1#i64 - n : Result I64) = .ok k ∧ core.cmp.impls.OrdI64.max k 0#i64 = 0#i64 := by
  obtain ⟨k, hk, hkv⟩ := spec_exists (I64.sub_spec (x := 1#i64) (y := n)
    (by show I64.min ≤ 1 - n.val; scalar_tac) (by show 1 - n.val ≤ I64.max; scalar_tac))
  refine ⟨k, hk, ?_⟩
  have hkv' : k.val = 1 - n.val := hkv
  unfold core.cmp.impls.OrdI64.max
  split
  · rename_i h
    have h' : (0:Int) < k.val := h
    omega
  · rfl

theorem add_zero_i64 (n : I64) : (n + 0#i64 : Result I64) = .ok n := by
  obtain ⟨k, hk, hkv⟩ := spec_exists (I64.add_spec (x := n) (y := 0#i64)
    (by show I64.min ≤ n.val + 0; scalar_tac) (by show n.val + 0 ≤ I64.max; scalar_tac))
  rw [hk]
  congr 1
  have : k.val = n.val + 0 := hkv
  scalar_tac

/-- An integer conversion with no width and no flag: the sign and the
digits. -/
theorem integer_plain {c : U8} (hc : c ≠ 88#u8) {base w : U64} {neg : Bool} {o : cprintf.Out}
    (hb : 1 < base.val) (hb2 : base.val ≤ 16) (ho : Text o t) (hl : t.length + 65 < 2 ^ 22) :
    ∃ o2, cprintf.integer o ⟨false, false, false, false, 32#u8, 0#i32, (-1)#i64, c⟩ base neg w =
        .ok o2 ∧
      Text o2 (t ++ ((if neg then [45#u8] else []) ++ ((digs base.val w.val).map digit).reverse)) :=
          by
  obtain ⟨d, hd, hdv⟩ := itoa_ok (base := base) (v := w) hb hb2
  have hdl : d.val.length = (digs base.val w.val).length := by rw [hdv]; simp
  have hd1 := digs_length_pos base.val w.val
  have hd2 : (digs base.val w.val).length ≤ 64 :=
    digs_length_le hb 63 _ (Nat.lt_of_lt_of_le (show w.val < 2 ^ 64 by scalar_tac)
      (Nat.pow_le_pow_left hb 64))
  have hln := len_i64 d (by omega)
  obtain ⟨k, hk, hk0⟩ := one_sub_len (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by omega) (by omega)
  have hc' : decide (c = 88#u8) = false := by simp [hc]
  have hsum : (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d) + 0#i64 : Result I64) =
      .ok (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d)) := add_zero_i64 _
  have hneg0 : (-. (0#i64) : Result I64) = .ok 0#i64 := rfl
  obtain ⟨w1, hw1, hwv1⟩ := sub_val (w := 0#i32)
    (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by rw [hln]; show (_:Int) ≤ 0 - _; omega) (by rw [hln]; show 0 - _ < _; omega)
  have hw1' : w1.val = 0 - (d.val.length : Int) := by rw [hwv1, hln]; rfl
  obtain ⟨w2, hw2, hwv2⟩ := sub_val (w := w1) (n := 1#i64)
    (by rw [hw1']; show (_:Int) ≤ _ - 1; omega) (by rw [hw1']; show _ - 1 < _; omega)
  have hw2' : w2.val = 0 - (d.val.length : Int) - 1 := by rw [hwv2, hw1']; rfl
  have h00 : cprintf.sub 0#i32 0#i64 = .ok 0#i32 := sub_small (by decide)
  unfold cprintf.integer cprintf.integer_right cprintf.sign_char
  cases neg with
  | true =>
    obtain ⟨o1, ho1, ht1⟩ := spec_exists (put_spec ho 45#u8 (by omega))
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ht1 (alloc.vec.Vec.deref d) (by
      rw [Tree.deref_val, List.length_append]; simp; omega))
    refine ⟨o2, ?_, ?_⟩
    · pf_step [Bool.false_eq_true, hc', hd, hk, hk0, hsum, hw1, hw2, hneg0, h00, ite_self,
        into_wide,
        core.option.Option.is_some, pad_wide_none (w := w2) (by omega),
        pad_wide_none (w := 0#i32) (by decide), ho1, ho2]
    · rw [Tree.deref_val, hdv] at ht2
      simpa using ht2
  | false =>
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ho (alloc.vec.Vec.deref d) (by
      rw [Tree.deref_val]; omega))
    refine ⟨o2, ?_, ?_⟩
    · pf_step [Bool.false_eq_true, hc', hd, hk, hk0, hsum, hw1, hw2, hneg0, h00, ite_self,
        into_wide,
        core.option.Option.is_some, pad_wide_none (w := w1) (by omega),
        pad_wide_none (w := 0#i32) (by decide), ho2]
    · rw [Tree.deref_val, hdv] at ht2
      simpa using ht2

/-- `%04x` of a number of at most four digits: zeros, then the digits. -/
theorem integer_zero4 {w : U64} {o : cprintf.Out}
    (h4 : (digs 16 w.val).length ≤ 4) (ho : Text o t) (hl : t.length + 4 < 2 ^ 22) :
    ∃ o2, cprintf.integer o ⟨false, false, false, false, 48#u8, 4#i32, (-1)#i64, 120#u8⟩ 16#u64
        false w = .ok o2 ∧
      Text o2 (t ++ (List.replicate (4 - (digs 16 w.val).length) 48#u8 ++
        ((digs 16 w.val).map digit).reverse)) := by
  obtain ⟨d, hd, hdv⟩ := itoa_ok (base := 16#u64) (v := w) (by decide) (by decide)
  have hdl : d.val.length = (digs 16 w.val).length := by rw [hdv]; simp
  have hd1 := digs_length_pos 16 w.val
  have hln := len_i64 d (by omega)
  obtain ⟨k, hk, hk0⟩ := one_sub_len (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by omega) (by omega)
  have hsum : (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d) + 0#i64 : Result I64) =
      .ok (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d)) := add_zero_i64 _
  have hneg0 : (-. (0#i64) : Result I64) = .ok 0#i64 := rfl
  obtain ⟨w1, hw1, hwv1⟩ := sub_val (w := 4#i32)
    (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by rw [hln]; show (_:Int) ≤ 4 - _; omega) (by rw [hln]; show 4 - _ < _; omega)
  have hw1' : w1.val = 4 - (d.val.length : Int) := by rw [hwv1, hln]; rfl
  obtain ⟨w2, hw2, hwv2⟩ := sub_val (w := w1) (n := 0#i64)
    (by rw [hw1']; show (_:Int) ≤ _ - 0; omega) (by rw [hw1']; show _ - 0 < _; omega)
  have hw2' : (wide w2).val.toNat = 4 - (digs 16 w.val).length := by
    have : w2.val = 4 - (d.val.length : Int) - 0 := by rw [hwv2, hw1']; rfl
    rw [wide_val]
    omega
  obtain ⟨o1, ho1, ht1⟩ := spec_exists (pad_spec ho 48#u8 (wide w2) (by omega))
  rw [hw2'] at ht1
  obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ht1 (alloc.vec.Vec.deref d) (by
    rw [Tree.deref_val, List.length_append, List.length_replicate]; omega))
  unfold cprintf.integer cprintf.integer_right cprintf.sign_char
  refine ⟨o2, ?_, ?_⟩
  · pf_step [Bool.false_eq_true, decide_false, hd, hk, hk0, hsum, hw1, hw2, hneg0, ite_self,
      into_wide,
      core.option.Option.is_some, ho1, ho2]
  · rw [Tree.deref_val, hdv] at ht2
    simpa using ht2

theorem conv_x4 {s i1 i3 i4 : Usize} {x : I32} {o : cprintf.Out}
    (h0 : Loop.cat fmt.val i.val = 48#u8) (h1 : Loop.cat fmt.val i1.val = 52#u8)
    (hf : Loop.cat fmt.val i3.val = 120#u8)
    (hi1 : i1.val = i.val + 1) (hi3 : i3.val = i1.val + 1) (hi4 : i4.val = i3.val + 1)
    (ha : list.val[a.next.val]? = some (.Int x)) (hx : 0 ≤ x.val) (hx2 : x.val < 256)
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t) (hl : t.length + 4 < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i4, a2, o2) ∧
      Text o2 (t ++ (List.replicate (4 - (digs 16 x.val.toNat).length) 48#u8 ++
        ((digs 16 x.val.toNat).map digit).reverse)) := by
  have h31 : (Letter 120#u8) := .inr (.inr (.inr (.inr rfl)))
  have hv1 : (IScalar.hcast .U32 x : U32).val = x.val.toNat := by
    rw [IScalar.hcast_val_eq]
    show (x.val % 4294967296).toNat = _
    omega
  have hv : (UScalar.cast .U64 (IScalar.hcast .U32 x : U32) : U64).val = x.val.toNat := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide), hv1]
  obtain ⟨o2, ho2, ht2⟩ := integer_zero4 (w := UScalar.cast .U64 (IScalar.hcast .U32 x : U32))
    (by rw [hv]; exact digs_length_le (by decide) 3 _ (by omega)) ho hl
  rw [hv] at ht2
  refine ⟨o2, ?_, ht2⟩
  unfold cprintf.conversion
  rw [spec_zero4 h0 h1 hf hi1 hi3]
  pf_step [length_none hf h31 (by decide), hf, cprintf.admit]
  known_match
  pf_step [add_one hi4, noLen, cprintf.Args.unsigned, cprintf.Args.int, take_ok ha h2, zero4,
    cprintf.base_of, Bool.false_eq_true]
  known_match
  pf_step [ho2]

theorem conv_ld {s i3 : Usize} {x : I64} {o : cprintf.Out}
    (hf : Loop.cat fmt.val i.val = 108#u8) (hf2 : Loop.cat fmt.val i2.val = 100#u8)
    (hi : i2.val = i.val + 1) (hi2 : i3.val = i2.val + 1)
    (ha : list.val[a.next.val]? = some (.Long x))
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t) (hl : t.length + 65 < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i3, a2, o2) ∧
      Text o2 (t ++ intText x) := by
  have h31 : (Letter 108#u8) := .inr (.inl rfl)
  obtain ⟨w, hw, hwv⟩ := abs_ok x
  have hx : (UScalar.hcast .I64 (IScalar.hcast .U64 x : U64) : I64) = x := by
    apply IScalar.eq_of_val_eq
    have hb := x.hBounds
    have h64 : IScalarTy.I64.numBits = 64 := rfl
    rw [h64] at hb
    have hh : (IScalar.hcast .U64 x : U64).val = (x.val % 2 ^ 64).toNat := by
      rw [IScalar.hcast_val_eq]
      rfl
    rw [UScalar.hcast_val_eq, hh, h64, Int.bmod_def]
    split <;> omega
  obtain ⟨o2, ho2, ht2⟩ := integer_plain (c := 100#u8) (base := 10#u64) (w := w)
    (neg := decide (x < 0#i64)) (by decide) (by decide) (by decide) ho hl
  refine ⟨o2, ?_, ?_⟩
  rotate_left
  · rw [hwv] at ht2
    simpa [intText] using ht2
  unfold cprintf.conversion
  rw [spec_plain hf h31]
  pf_step [length_l hf hf2 hi, hf2, cprintf.admit]
  known_match
  pf_step [add_one hi2, cprintf.Args.signed, cprintf.Args.long, take_ok ha h2, hw, plain,
    Bool.false_eq_true, hx, ho2]

/-! ## `%f` -/

/-- What `extend_from_slice` returned: the bytes one after the other. -/
theorem extend_u8_inv {v y : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok y) :
    y.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [list_clone_u8, result_bind_ok, Result.ok.injEq] at h
    rw [← h, alloc.vec.Vec.from_val]
  · exact absurd h (by simp)

/-- The sign `%f` writes. -/
def signText (neg : Bool) : List U8 := if neg then [45#u8] else []

/-- The specification `%f` gives the port's `float`. -/
def specF : cprintf.Spec := ⟨false, false, false, false, 32#u8, 0#i32, (-1)#i64, 102#u8⟩

theorem special_ok {o : cprintf.Out} (ho : Text o t) (neg : Bool) (word : Std.Array U8 3#usize)
    (hl : t.length + 4 < 2 ^ 22) :
    ∃ o2, cprintf.special o specF neg word = .ok o2 ∧ Text o2 (t ++ (signText neg ++ word.val)) :=
        by
  have hw : word.to_slice.val = word.val := by simp [Array.to_slice]
  have hwl : word.val.length = 3 := word.property
  have e1 : cprintf.sub 0#i32 1#i64 = .ok (-1)#i32 := sub_small (by decide)
  have e2 : cprintf.sub (-1)#i32 3#i64 = .ok (-4)#i32 := sub_small (by decide)
  have e3 : cprintf.sub 0#i32 3#i64 = .ok (-3)#i32 := sub_small (by decide)
  unfold cprintf.special cprintf.sign_char
  cases neg with
  | true =>
    obtain ⟨o1, ho1, ht1⟩ := spec_exists (put_spec ho 45#u8 (by omega))
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ht1 word.to_slice (by
      rw [hw, hwl, List.length_append]; simp; omega))
    refine ⟨o2, ?_, by rw [hw, List.append_assoc] at ht2; exact ht2⟩
    pf_step [specF, e1, e2, e3, Bool.false_eq_true, into_wide, core.option.Option.is_some,
      pad_wide_none (w := (-4)#i32) (by decide), ho1, ho2]
  | false =>
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ho word.to_slice (by rw [hw, hwl]; omega))
    refine ⟨o2, ?_, by rw [hw] at ht2; exact ht2⟩
    pf_step [specF, e1, e2, e3, Bool.false_eq_true, into_wide, core.option.Option.is_some,
      pad_wide_none (w := (-3)#i32) (by decide), ho2]

theorem float_write_ok {o : cprintf.Out} (ho : Text o t) (neg : Bool) (v : alloc.vec.Vec U8)
    (hl : t.length + 1 + v.val.length < 2 ^ 22) :
    ∃ o2, cprintf.float_write o specF neg ⟨v, 0#i64, alloc.vec.Vec.new U8⟩ = .ok o2 ∧
      Text o2 (t ++ (signText neg ++ v.val)) := by
  have hln := len_i64 v (by omega)
  have hl0 : UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len (alloc.vec.Vec.new U8)) = 0#i64 := by
    apply IScalar.eq_of_val_eq
    rw [len_i64 _ (by simp)]
    rfl
  have hsum := add_zero_i64 (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len v))
  have e1 : cprintf.sub 0#i32 1#i64 = .ok (-1)#i32 := sub_small (by decide)
  have hp0 : ∀ o, cprintf.Out.pad o 48#u8 0#i64 = .ok o := fun o => pad_none (by decide)
  have hd0 : (alloc.vec.Vec.new U8).deref.val = [] := by rw [Tree.deref_val]; rfl
  unfold cprintf.float_write cprintf.sign_char
  cases neg with
  | true =>
    obtain ⟨w, hw, hwv⟩ := sub_val (w := (-1)#i32) (n := UScalar.hcast IScalarTy.I64
        (alloc.vec.Vec.len v))
      (by rw [hln]; show (_:Int) ≤ -1 - _; omega) (by rw [hln]; show -1 - _ < _; omega)
    have hw0 : w.val ≤ 0 := by rw [hwv, hln]; show -1 - _ ≤ _; omega
    obtain ⟨o1, ho1, ht1⟩ := spec_exists (put_spec ho 45#u8 (by omega))
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ht1 v.deref (by
      rw [Tree.deref_val, List.length_append]; simp; omega))
    obtain ⟨o3, ho3, ht3⟩ := spec_exists (write_spec ht2 (alloc.vec.Vec.new U8).deref (by
      rw [hd0, Tree.deref_val, List.length_append, List.length_append]; simp; omega))
    refine ⟨o3, ?_, ?_⟩
    · pf_step [specF, e1, hsum, hl0, hw, Bool.false_eq_true, into_wide, core.option.Option.is_some,
        pad_wide_none hw0, ho1, ho2, hp0, ho3]
    · rw [hd0, Tree.deref_val] at ht3
      simpa [signText] using ht3
  | false =>
    obtain ⟨w, hw, hwv⟩ := sub_val (w := 0#i32) (n := UScalar.hcast IScalarTy.I64
        (alloc.vec.Vec.len v))
      (by rw [hln]; show (_:Int) ≤ 0 - _; omega) (by rw [hln]; show 0 - _ < _; omega)
    have hw0 : w.val ≤ 0 := by rw [hwv, hln]; show 0 - _ ≤ _; omega
    obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ho v.deref (by rw [Tree.deref_val]; omega))
    obtain ⟨o3, ho3, ht3⟩ := spec_exists (write_spec ht2 (alloc.vec.Vec.new U8).deref (by
      rw [hd0, Tree.deref_val, List.length_append]; simp; omega))
    refine ⟨o3, ?_, ?_⟩
    · pf_step [specF, e1, hsum, hl0, hw, Bool.false_eq_true, into_wide, core.option.Option.is_some,
        pad_wide_none hw0, ho2, hp0, ho3]
    · rw [hd0, Tree.deref_val] at ht3
      simpa [signText] using ht3

/-- The port's `%f` on its own, without a format. -/
theorem conv_f {s i3 : Usize} {x : U64} {o : cprintf.Out} {y : alloc.vec.Vec U8}
    (hf : Loop.cat fmt.val i.val = 102#u8) (hy : cfloat.format_f x = .ok y)
    (hi : i3.val = i.val + 1) (ha : list.val[a.next.val]? = some (.Double x))
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t)
    (hl : t.length + y.val.length + 4 < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i3, a2, o2) ∧
      Text o2 (t ++ y.val) := by
  have h31 : (Letter 102#u8) := .inr (.inr (.inr (.inl rfl)))
  have key : ∃ o2, cprintf.float o ⟨false, false, false, false, 32#u8, 0#i32, (-1)#i64, 102#u8⟩ x =
      .ok o2 ∧ Text o2 (t ++ y.val) := by
    obtain ⟨sb, hsb, hsv⟩ : ∃ sb, cprintf.SIGN_BIT = .ok sb ∧ cfloat.SIGN_BIT = .ok sb := by
      unfold cprintf.SIGN_BIT cfloat.SIGN_BIT
      exact ⟨_, rfl, rfl⟩
    unfold cfloat.format_f at hy
    unfold cprintf.float cprintf.special_word
    rw [hsv] at hy
    rw [hsb]
    simp only [bind_ok, lift] at hy ⊢
    generalize x &&& ~~~sb = m at hy ⊢
    generalize (x &&& sb != 0#u64) = neg at hy ⊢
    obtain ⟨out, hout, houtv⟩ : ∃ out, (if neg = true then (alloc.vec.Vec.new U8).push 45#u8
        else .ok (alloc.vec.Vec.new U8)) = .ok out ∧ out.val = signText neg := by
      cases neg with
      | false => exact ⟨_, rfl, rfl⟩
      | true =>
        have hmax := Equiv.usize_max_ge
        obtain ⟨z, hz, hzv⟩ := spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) 45#u8
          (by show 0 < _; omega))
        exact ⟨z, hz, hzv⟩
    rw [hout] at hy
    simp only [bind_ok] at hy
    have hE : cprintf.EXP_MASK = cfloat.INF_BITS := by unfold cprintf.EXP_MASK cfloat.INF_BITS; rfl
    pf_step [hE, Bool.false_eq_true]
    by_cases h1 : m > cfloat.INF_BITS
    · have hne : ¬ m = cfloat.INF_BITS := by scalar_tac
      rw [ite_eq_right hne, ite_eq_left h1] at hy
      have e := extend_u8_inv hy
      rw [houtv] at e
      pf_step [h1]
      rw [e] at hl ⊢
      exact special_ok ho neg _ (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : m = cfloat.INF_BITS
      · rw [ite_eq_left h2] at hy
        have e := extend_u8_inv hy
        rw [houtv] at e
        pf_step [h2]
        rw [e] at hl ⊢
        exact special_ok ho neg _ (by omega)
      · rw [ite_eq_right h2, ite_eq_right h1] at hy
        obtain ⟨v, hv, hy⟩ := bind_eq_ok hy
        have e := extend_u8_inv hy
        rw [houtv, Tree.deref_val] at e
        pf_step [h2]
        known_match
        pf_step [cprintf.float_fixed, cprintf.fixed_digits]
        have hm : core.cmp.impls.OrdI64.min 6#i64 cprintf.MAX_FRAC_DIGITS = 6#i64 := by
          unfold cprintf.MAX_FRAC_DIGITS; rfl
        have hz : (6#i64 - 6#i64 : Result I64) = .ok 0#i64 := rfl
        pf_step [hm, hz, hv]
        rw [e] at hl ⊢
        exact float_write_ok ho neg v (by rw [List.length_append] at hl; omega)
  obtain ⟨o2, ho2, ht2⟩ := key
  refine ⟨o2, ?_, ht2⟩
  unfold cprintf.conversion
  rw [spec_plain hf h31]
  pf_step [length_none hf h31 (by decide), hf, cprintf.admit]
  known_match
  pf_step [add_one hi, noLen, cprintf.Args.double, take_ok ha h2, plain, Bool.false_eq_true, ho2]

/-! ## The formats of the JSON writer -/

/-- An index into a format that is written out. -/
def at_ (n : Fin 64) : Usize :=
  UScalar.ofNatCore n.val (by
    have := Equiv.usize_max_ge
    have := n.isLt
    have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega)

theorem at_val (n : Fin 64) : (at_ n).val = n.val := UScalar.ofNatCore_val_eq _

/-- `"\\%c"`. -/
theorem text_c {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {x : I32}
    (hf : fmt.val = [92#u8, 37#u8, 99#u8]) (hl : list.val = [.Int x]) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧
      v.val = [92#u8, UScalar.cast .U8 (IScalar.hcast .U32 x : U32)] := by
  refine goes_vsnprintf ?_ (by simp)
  refine goes_char (i2 := at_ 1) (c := 92#u8) (by rw [hf]; rfl) (by decide) (by decide)
    (by decide) (at_val ..) ?_
  refine goes_conv (i1 := at_ 2) (i2 := at_ 3) (a2 := ⟨at_ 1⟩)
    (by rw [hf, at_val]; rfl) (at_val ..)
    (fun o ho => conv_c (x := x) (by rw [hf, at_val]; rfl) (at_val ..) (by rw [hl]; rfl) (at_val ..)
        ho
      (by decide)) ?_
  exact goes_end (by rw [hf, at_val]; rfl)

/-- `"\\u%04x"`. -/
theorem text_u {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {x : I32}
    (hf : fmt.val = [92#u8, 117#u8, 37#u8, 48#u8, 52#u8, 120#u8]) (hl : list.val = [.Int x])
    (hx : 0 ≤ x.val) (hx2 : x.val < 256) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧
      v.val = [92#u8, 117#u8] ++ (List.replicate (4 - (digs 16 x.val.toNat).length) 48#u8 ++
        ((digs 16 x.val.toNat).map digit).reverse) := by
  have h4 : (digs 16 x.val.toNat).length ≤ 4 := digs_length_le (by decide) 3 _ (by omega)
  refine goes_vsnprintf ?_ (by simp; omega)
  refine goes_char (i2 := at_ 1) (c := 92#u8) (by rw [hf]; rfl) (by decide) (by decide)
    (by decide) (at_val ..) ?_
  refine goes_char (i2 := at_ 2) (c := 117#u8) (by rw [hf, at_val]; rfl) (by decide)
    (by decide) (by decide) (at_val ..) ?_
  refine goes_conv (i1 := at_ 3) (i2 := at_ 6) (a2 := ⟨at_ 1⟩)
    (by rw [hf, at_val]; rfl) (at_val ..)
    (fun o ho => conv_x4 (x := x) (i1 := at_ 4) (i3 := at_ 5)
      (by rw [hf, at_val]; rfl) (by rw [hf, at_val]; rfl) (by rw [hf, at_val]; rfl) (at_val ..)
      (at_val ..) (at_val ..) (by rw [hl]; rfl) hx hx2 (at_val ..) ho (by decide)) ?_
  exact goes_end (by rw [hf, at_val]; rfl)

/-- `"%ld"`. -/
theorem text_ld {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {x : I64}
    (hf : fmt.val = [37#u8, 108#u8, 100#u8]) (hl : list.val = [.Long x]) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧ v.val = intText x := by
  have h65 := intText_length x
  refine goes_vsnprintf ?_ (by omega)
  refine goes_conv (i1 := at_ 1) (i2 := at_ 3) (a2 := ⟨at_ 1⟩)
    (by rw [hf]; rfl) (at_val ..)
    (fun o ho => conv_ld (x := x) (i2 := at_ 2)
      (by rw [hf, at_val]; rfl) (by rw [hf, at_val]; rfl) (at_val ..) (at_val ..) (by rw [hl]; rfl)
      (at_val ..) ho (by decide)) ?_
  exact goes_end (by rw [hf, at_val]; rfl)

/-- `"%s%f%s"`. -/
theorem text_sfs {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {p : Slice U8} {x : U64}
    {y : alloc.vec.Vec U8} (hf : fmt.val = [37#u8, 115#u8, 37#u8, 102#u8, 37#u8, 115#u8])
    (hl : list.val = [.Str (some p), .Double x, .Str (some p)]) (hp : cnt p.val = p.val)
    (hy : cfloat.format_f x = .ok y) (hs : 2 * p.val.length + y.val.length + 8 < 2 ^ 22) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧ v.val = p.val ++ y.val ++ p.val := by
  refine goes_vsnprintf ?_ (by simp only [List.length_append]; omega)
  refine goes_conv (i1 := at_ 1) (i2 := at_ 2) (a2 := ⟨at_ 1⟩)
    (by rw [hf]; rfl) (at_val ..)
    (fun o ho => conv_s (x := p) (by rw [hf, at_val]; rfl) (at_val ..) (by rw [hl]; rfl) (at_val ..)
        ho
      hp (by simp; omega)) ?_
  refine goes_conv (i1 := at_ 3) (i2 := at_ 4) (a2 := ⟨at_ 2⟩)
    (by rw [hf, at_val]; rfl) (at_val ..)
    (fun o ho => conv_f (x := x) (by rw [hf, at_val]; rfl) hy (at_val ..) (by rw [hl, at_val]; rfl)
      (by rw [at_val, at_val]; rfl) ho (by simp; omega)) ?_
  refine goes_conv (i1 := at_ 5) (i2 := at_ 6) (a2 := ⟨at_ 3⟩)
    (by rw [hf, at_val]; rfl) (at_val ..)
    (fun o ho => conv_s (x := p) (by rw [hf, at_val]; rfl) (at_val ..) (by rw [hl, at_val]; rfl)
      (by rw [at_val, at_val]; rfl) ho hp (by simp; omega)) ?_
  rw [List.nil_append]
  exact goes_end (by rw [hf, at_val]; rfl)

/-! ## `format_d` -/

theorem digit_add {i : U64} (h : i.val < 10) :
    (48#u8 + (UScalar.cast .U8 i : U8) : Result U8) = .ok (digit i.val) := by
  have hc : (UScalar.cast .U8 i : U8).val = i.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by show _ < 256; omega)
  obtain ⟨z, hz, hzv⟩ := spec_exists (U8.add_spec (x := 48#u8) (y := UScalar.cast .U8 i)
    (by rw [hc]; scalar_tac))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [show z.val = 48 + i.val by rw [← hc]; exact hzv]
  generalize i.val = d at h ⊢
  interval_cases d <;> rfl

theorem format_d_loop0_spec :
    ∀ (k : Nat) (v : U64) (rev : alloc.vec.Vec U8), (digs 10 v.val).length ≤ k →
      rev.val.length + k < 2 ^ 32 - 1 → cfloat.format_d_loop0 v rev false ⦃ r =>
        r.val = rev.val ++ (digs 10 v.val).map digit ⦄ := by
  have hmax := Equiv.usize_max_ge
  intro k
  induction k with
  | zero =>
    intro v rev h
    have := digs_length_pos 10 v.val
    omega
  | succ k ih =>
    intro v rev h hl
    rw [cfloat.format_d_loop0.eq_1]
    rw [digs_step (by decide)] at h ⊢
    simp only [Bool.false_eq_true, ite_false]
    refine WP.spec_bind (U64.rem_spec v (y := 10#u64) (by decide)) fun i hi => ?_
    have hi' : i.val = v.val % 10 := hi
    simp only [lift, bind_ok, digit_add (i := i) (by omega)]
    refine WP.spec_bind (alloc.vec.Vec.push_spec rev _ (by omega)) fun r1 h1 => ?_
    refine WP.spec_bind (U64.div_spec v (y := 10#u64) (by decide)) fun v1 hv1 => ?_
    have hv1' : v1.val = v.val / 10 := hv1
    by_cases h0 : v1 = 0#u64
    · have : v.val / 10 = 0 := by rw [← hv1', h0]; rfl
      rw [decide_eq_true h0, cfloat.format_d_loop0.eq_1, ite_eq_left rfl]
      refine (WP.spec_ok _).mpr ?_
      rw [h1, this, ite_eq_left rfl, hi']
      rfl
    · have hne : v.val / 10 ≠ 0 := by rw [← hv1']; intro h; exact h0 (by scalar_tac)
      rw [decide_eq_false h0]
      rw [ite_eq_right hne] at h ⊢
      rw [List.length_cons] at h
      refine WP.spec_mono (ih v1 r1 (by rw [hv1']; omega)
        (by rw [h1, List.length_append]; simp; omega)) fun r hr => ?_
      rw [hr, h1, hv1', hi', List.append_assoc]
      rfl

theorem format_d_loop1_spec (rev : alloc.vec.Vec U8) :
    ∀ (k : Nat) (out : alloc.vec.Vec U8) (n : Usize), n.val = k → k ≤ rev.val.length →
      out.val.length + k < 2 ^ 32 - 1 → cfloat.format_d_loop1 rev out n ⦃ r =>
        r.val = out.val ++ (rev.val.take k).reverse ⦄ := by
  have hmax := Equiv.usize_max_ge
  intro k
  induction k with
  | zero =>
    intro out n hn _ _
    rw [cfloat.format_d_loop1.eq_1, ite_eq_right (by scalar_tac)]
    exact (WP.spec_ok _).mpr (by simp)
  | succ k ih =>
    intro out n hn hk hl
    rw [cfloat.format_d_loop1.eq_1, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac)) fun n1 h1 => ?_
    have h1' : n1.val = k := by have : n1.val = n.val - 1 := h1.1; omega
    rw [Tree.vec_index_ok rev n1 (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (alloc.vec.Vec.push_spec out _ (by omega)) fun o1 h2 => ?_
    refine WP.spec_mono (ih o1 n1 h1' (by omega) (by rw [h2, List.length_append]; simp; omega))
      fun r hr => ?_
    have hlt : k < rev.val.length := by omega
    have e : rev.val.take (k + 1) = rev.val.take k ++ [rev.val[k]] := (List.take_append_getElem
        hlt).symm
    rw [hr, h2, e]
    simp only [h1', List.append_assoc, List.reverse_append, List.reverse_singleton]

/-- The port's `format_d`. -/
theorem format_d_ok (x : I64) : ∃ y, cfloat.format_d x = .ok y ∧ y.val = intText x := by
  have hmax := Equiv.usize_max_ge
  obtain ⟨w, hw, hwv⟩ := abs_ok x
  have h64 : (digs 10 w.val).length ≤ 64 :=
    digs_length_le (by decide) 63 _ (Nat.lt_of_lt_of_le (show w.val < 2 ^ 64 by scalar_tac)
      (by decide))
  obtain ⟨r, h1, h2⟩ := spec_exists (format_d_loop0_spec 64 w (alloc.vec.Vec.new U8) h64
    (by show 0 + 64 < _; omega))
  have h2' : r.val = (digs 10 w.val).map digit := h2
  have hrl : r.val.length = (digs 10 w.val).length := by rw [h2']; simp
  obtain ⟨n, hn, -⟩ := spec_exists (Usize.add_spec (x := alloc.vec.Vec.len r) (y := 1#usize)
    (by have := alloc.vec.Vec.len_val r
        show (alloc.vec.Vec.len r).val + 1 ≤ _
        rw [this]
        show r.val.length + 1 ≤ _
        omega))
  obtain ⟨out, h3, h4⟩ : ∃ out, (if x < 0#i64 then
      alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 n) 45#u8
      else .ok (alloc.vec.Vec.with_capacity U8 n)) = .ok out ∧
      out.val = if x < 0#i64 then [45#u8] else [] := by
    by_cases h : x < 0#i64
    · rw [ite_eq_left h, ite_eq_left h]
      exact spec_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.new U8) 45#u8
          (by show 0 < _; omega))
    · rw [ite_eq_right h, ite_eq_right h]
      exact ⟨_, rfl, rfl⟩
  have h4l : out.val.length ≤ 1 := by rw [h4]; split <;> simp
  obtain ⟨y, h5, h6⟩ := spec_exists (format_d_loop1_spec r r.val.length out (alloc.vec.Vec.len r)
    (alloc.vec.Vec.len_val r) (Nat.le_refl _) (by omega))
  refine ⟨y, ?_, ?_⟩
  · unfold cfloat.format_d
    rw [hw, bind_ok, h1]
    rw [bind_ok]
    dsimp only
    rw [hn]
    refine (bind_ok _ _).trans ?_
    rw [h3]
    exact (bind_ok _ _).trans h5
  · rw [h6, h4, List.take_length, h2', hwv]
    rfl

end Equiv.PrintfRun
