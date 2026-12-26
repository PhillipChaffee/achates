import Equiv.PrintfConv

/-!
# The conversion `%02X` of the port's `vsnprintf`

`mp_hash_to_bstr` prints each byte of a digest as two digits, the letters
capital, where the port writes the two digits itself (`text_X2`). The steps
are those of `%04x` (`Equiv/PrintfConv.lean`).
-/

namespace Equiv.PrintfRun
open Aeneas Aeneas.Std rmpv_misc

variable {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {a a2 : cprintf.Args} {i i2 : Usize}
  {t t2 T : List U8}

/-- `%02X`'s flags and width. -/
def zero2 : cprintf.Spec := ⟨false, false, false, false, 48#u8, 2#i32, (-1)#i64, 0#u8⟩

theorem spec_zero2 {s i1 : Usize} (h0 : Loop.cat fmt.val i.val = 48#u8)
    (h1 : Loop.cat fmt.val i1.val = 50#u8) (h2 : Loop.cat fmt.val i2.val = 88#u8)
    (hi1 : i1.val = i.val + 1) (hi2 : i2.val = i1.val + 1) :
    cprintf.parse_spec fmt s i list a = .ok (.Ok zero2, i2, a) := by
  unfold cprintf.parse_spec cprintf.parse_flags
  rw [cprintf.parse_flags_loop.eq_1]
  simp only [Loop.cstr_at_eq, h0, bind_ok]
  known_match
  simp only [add_one hi1, bind_ok, Bool.false_eq_true, ite_false]
  rw [cprintf.parse_flags_loop.eq_1]
  simp only [Loop.cstr_at_eq, h1, bind_ok]
  known_match
  have hw : cprintf.read_int fmt i1 = .ok (some 2#i64, i2) := by
    unfold cprintf.read_int
    rw [cprintf.read_int_loop.eq_1]
    simp only [Loop.cstr_at_eq, h1, bind_ok, ctype.mp_isdigit]
    have e1 : (50#u8 - 48#u8 : Result U8) = .ok 2#u8 := rfl
    have e2 : (0#i64 * 10#i64 : Result I64) = .ok 0#i64 := rfl
    have e3 : (0#i64 + UScalar.hcast IScalarTy.I64 2#u8 : Result I64) = .ok 2#i64 := rfl
    have e4 : 2#i64 ≤ UScalar.hcast IScalarTy.I64 (IScalar.hcast UScalarTy.U64 core.num.I32.MAX) :=
        by
      decide
    simp only [e1, e2, e3, e4, cprintf.INT_MAX, add_one hi2, lift, bind_ok, ite_true,
      show 50#u8 ≥ 48#u8 by decide, show decide (50#u8 ≤ 57#u8) = true by decide]
    rw [cprintf.read_int_loop.eq_1]
    simp [Loop.cstr_at_eq, h2, bind_ok, ctype.mp_isdigit]
  simp [cprintf.parse_width, hw, Loop.cstr_at_eq, h1, h2, ctype.mp_isdigit, cprintf.parse_precision,
      core.result.Result.Insts.CoreOpsTry.branch]
  pf_step [show (IScalar.cast .I32 2#i64 : I32) = 2#i32 by decide, zero2]

theorem length_upper {s : Usize} (h : Loop.cat fmt.val i.val = 88#u8) :
    cprintf.parse_length fmt s i = .ok (.Ok (noLen, 2#u8), i) := by
  unfold cprintf.parse_length
  rw [cprintf.parse_length_loop.eq_1]
  simp only [Loop.cstr_at_eq, h, bind_ok, ite_true, cprintf.length_step]
  known_match
  pf_step []
  rw [cprintf.parse_length_loop.eq_1]
  pf_step [noLen, Bool.false_eq_true]

/-- A digit as its letter, the letters capital. -/
def capital (d : Nat) : U8 :=
  [48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 65#u8, 66#u8, 67#u8,
    68#u8, 69#u8, 70#u8].getD d 0#u8

/-- The table of the port's `itoa` for capital letters. -/
def upper : Std.Array U8 16#usize := Array.make 16#usize [
  48#u8, 49#u8, 50#u8, 51#u8, 52#u8, 53#u8, 54#u8, 55#u8, 56#u8, 57#u8, 65#u8, 66#u8, 67#u8,
  68#u8, 69#u8, 70#u8]

theorem itoa_upper_spec {base : U64} (hb : 1 < base.val) (hb2 : base.val ≤ 16) :
    ∀ (k : Nat) (v : U64) (rev : alloc.vec.Vec U8), (digs base.val v.val).length ≤ k →
      rev.val.length + k < 2 ^ 32 - 1 → cprintf.itoa_loop v base upper rev ⦃ r =>
        r.val = rev.val ++ (digs base.val v.val).map capital ⦄ := by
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
    have hget : upper.index_usize (UScalar.cast .Usize i) = .ok (capital i.val) := by
      refine array_index_ok ?_
      rw [hc]
      show upper.val[i.val]? = _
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

theorem itoa_upper {base v : U64} (hb : 1 < base.val) (hb2 : base.val ≤ 16) :
    ∃ r, cprintf.itoa v base true = .ok r ∧
      r.val = ((digs base.val v.val).map capital).reverse := by
  have h64 : (digs base.val v.val).length ≤ 64 :=
    digs_length_le hb 63 _ (Nat.lt_of_lt_of_le (show v.val < 2 ^ 64 by scalar_tac)
      (Nat.pow_le_pow_left hb 64))
  obtain ⟨r, h1, h2⟩ := spec_exists (itoa_upper_spec hb hb2 64 v (alloc.vec.Vec.new U8) h64
    (by show 0 + 64 < _; omega))
  unfold cprintf.itoa
  simp only [ite_true, bind_ok]
  rw [show (Array.make 16#usize _ : Std.Array U8 16#usize) = upper from rfl, h1]
  simp only [bind_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine ⟨_, rfl, ?_⟩
  have : (alloc.vec.Vec.mk (core.slice.Slice.reverse r.slice)).val = r.val.reverse := by
    show (core.slice.Slice.reverse r.slice).val = r.slice.val.reverse
    simp [core.slice.Slice.reverse]
  rw [this, h2]
  rfl

/-- `%02X` of a number of at most two digits: zeros, then the digits. -/
theorem integer_zero2 {w : U64} {o : cprintf.Out}
    (h4 : (digs 16 w.val).length ≤ 2) (ho : Text o t) (hl : t.length + 2 < 2 ^ 22) :
    ∃ o2, cprintf.integer o ⟨false, false, false, false, 48#u8, 2#i32, (-1)#i64, 88#u8⟩ 16#u64
        false w = .ok o2 ∧
      Text o2 (t ++ (List.replicate (2 - (digs 16 w.val).length) 48#u8 ++
        ((digs 16 w.val).map capital).reverse)) := by
  obtain ⟨d, hd, hdv⟩ := itoa_upper (base := 16#u64) (v := w) (by decide) (by decide)
  have hdl : d.val.length = (digs 16 w.val).length := by rw [hdv]; simp
  have hd1 := digs_length_pos 16 w.val
  have hln := len_i64 d (by omega)
  obtain ⟨k, hk, hk0⟩ := one_sub_len (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by omega) (by omega)
  have hsum : (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d) + 0#i64 : Result I64) =
      .ok (UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d)) := add_zero_i64 _
  have hneg0 : (-. (0#i64) : Result I64) = .ok 0#i64 := rfl
  obtain ⟨w1, hw1, hwv1⟩ := sub_val (w := 2#i32)
    (n := UScalar.hcast IScalarTy.I64 (alloc.vec.Vec.len d))
    (by rw [hln]; show (_:Int) ≤ 2 - _; omega) (by rw [hln]; show 2 - _ < _; omega)
  have hw1' : w1.val = 2 - (d.val.length : Int) := by rw [hwv1, hln]; rfl
  obtain ⟨w2, hw2, hwv2⟩ := sub_val (w := w1) (n := 0#i64)
    (by rw [hw1']; show (_:Int) ≤ _ - 0; omega) (by rw [hw1']; show _ - 0 < _; omega)
  have hw2' : (wide w2).val.toNat = 2 - (digs 16 w.val).length := by
    have : w2.val = 2 - (d.val.length : Int) - 0 := by rw [hwv2, hw1']; rfl
    rw [wide_val]
    omega
  obtain ⟨o1, ho1, ht1⟩ := spec_exists (pad_spec ho 48#u8 (wide w2) (by omega))
  rw [hw2'] at ht1
  obtain ⟨o2, ho2, ht2⟩ := spec_exists (write_spec ht1 (alloc.vec.Vec.deref d) (by
    rw [Tree.deref_val, List.length_append, List.length_replicate]; omega))
  unfold cprintf.integer cprintf.integer_right cprintf.sign_char
  refine ⟨o2, ?_, ?_⟩
  · pf_step [Bool.false_eq_true, decide_true, hd, hk, hk0, hsum, hw1, hw2, hneg0, ite_self,
      into_wide,
      core.option.Option.is_some, ho1, ho2]
  · rw [Tree.deref_val, hdv] at ht2
    simpa using ht2

theorem conv_X2 {s i1 i3 i4 : Usize} {x : I32} {o : cprintf.Out}
    (h0 : Loop.cat fmt.val i.val = 48#u8) (h1 : Loop.cat fmt.val i1.val = 50#u8)
    (hf : Loop.cat fmt.val i3.val = 88#u8)
    (hi1 : i1.val = i.val + 1) (hi3 : i3.val = i1.val + 1) (hi4 : i4.val = i3.val + 1)
    (ha : list.val[a.next.val]? = some (.Int x)) (hx : 0 ≤ x.val) (hx2 : x.val < 256)
    (h2 : a2.next.val = a.next.val + 1) (ho : Text o t) (hl : t.length + 2 < 2 ^ 22) :
    ∃ o2, cprintf.conversion fmt s i list a o = .ok (.Ok (), i4, a2, o2) ∧
      Text o2 (t ++ (List.replicate (2 - (digs 16 x.val.toNat).length) 48#u8 ++
        ((digs 16 x.val.toNat).map capital).reverse)) := by
  have hv1 : (IScalar.hcast .U32 x : U32).val = x.val.toNat := by
    rw [IScalar.hcast_val_eq]
    show (x.val % 4294967296).toNat = _
    omega
  have hv : (UScalar.cast .U64 (IScalar.hcast .U32 x : U32) : U64).val = x.val.toNat := by
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide), hv1]
  obtain ⟨o2, ho2, ht2⟩ := integer_zero2 (w := UScalar.cast .U64 (IScalar.hcast .U32 x : U32))
    (by rw [hv]; exact digs_length_le (by decide) 1 _ (by omega)) ho hl
  rw [hv] at ht2
  refine ⟨o2, ?_, ht2⟩
  unfold cprintf.conversion
  rw [spec_zero2 h0 h1 hf hi1 hi3]
  pf_step [length_upper hf, hf, cprintf.admit]
  known_match
  pf_step [add_one hi4, noLen, cprintf.Args.unsigned, cprintf.Args.int, take_ok ha h2, zero2,
    cprintf.base_of, Bool.false_eq_true]
  known_match
  pf_step [ho2]

/-- `"%02X"` of a byte. -/
theorem text_X2 {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {x : I32}
    (hf : fmt.val = [37#u8, 48#u8, 50#u8, 88#u8]) (hl : list.val = [.Int x])
    (hx : 0 ≤ x.val) (hx2 : x.val < 256) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧
      v.val = [capital (x.val.toNat / 16), capital (x.val.toNat % 16)] := by
  have h2 : List.replicate (2 - (digs 16 x.val.toNat).length) 48#u8 ++
      ((digs 16 x.val.toNat).map capital).reverse =
      [capital (x.val.toNat / 16), capital (x.val.toNat % 16)] := by
    have hlt : x.val.toNat / 16 < 16 := by omega
    rw [digs_step (by decide)]
    split
    · rename_i h0
      rw [h0]
      rfl
    · rw [digs_step (by decide), Nat.div_eq_of_lt hlt, ite_eq_left rfl, Nat.mod_eq_of_lt hlt]
      rfl
  rw [← h2]
  have h3 : (digs 16 x.val.toNat).length ≤ 2 := digs_length_le (by decide) 1 _ (by omega)
  refine goes_vsnprintf ?_ (by simp; omega)
  refine goes_conv (i1 := at_ 1) (i2 := at_ 4) (a2 := ⟨at_ 1⟩)
    (by rw [hf]; rfl) (at_val ..)
    (fun o ho => conv_X2 (x := x) (i1 := at_ 2) (i3 := at_ 3)
      (by rw [hf, at_val]; rfl) (by rw [hf, at_val]; rfl) (by rw [hf, at_val]; rfl) (at_val ..)
      (at_val ..) (at_val ..) (by rw [hl]; rfl) hx hx2 (at_val ..) ho (by decide)) ?_
  exact goes_end (by rw [hf, at_val]; rfl)

/-- The port's own digit. -/
theorem upper_hex_ok {v : U8} (h : v.val < 16) : hash.upper_hex_digit v = .ok (capital v.val) := by
  have h10 : (10#u8 : U8).val = 10 := rfl
  have h48 : (48#u8 : U8).val = 48 := rfl
  have h65 : (65#u8 : U8).val = 65 := rfl
  unfold hash.upper_hex_digit
  by_cases hv : v.val < 10
  · rw [ite_eq_left (show v < 10#u8 from hv)]
    obtain ⟨z, hz, hzv⟩ := spec_exists (UScalar.add_spec (x := 48#u8) (y := v) (by scalar_tac))
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [show z.val = 48 + v.val from hzv]
    generalize v.val = n at hv
    interval_cases n <;> rfl
  · rw [ite_eq_right (show ¬ v < 10#u8 from hv)]
    obtain ⟨w, hw, hwv⟩ := spec_exists (UScalar.sub_spec (x := v) (y := 10#u8) (by scalar_tac))
    rw [hw, bind_ok]
    have hw' : w.val = v.val - 10 := hwv.1
    obtain ⟨z, hz, hzv⟩ := spec_exists (UScalar.add_spec (x := 65#u8) (y := w) (by scalar_tac))
    rw [hz]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [show z.val = 65 + w.val from hzv, hw']
    generalize v.val = n at hv h
    interval_cases n <;> rfl

end Equiv.PrintfRun
