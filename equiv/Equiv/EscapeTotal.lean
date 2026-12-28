import Equiv.SimFill
import Equiv.SplitPort
import Equiv.EscapePort

/-!
# The port's reader of escapes returns, and gives few bytes

`mp_append_escaped_string` of the port reads the escapes of a string that is
shorter than 1 MiB. It returns, whatever the string's bytes are, and what it
appends is at most twice as long as the string (`escapes_total`). A `\\uXXXX`
is the longest: at most 8 bytes, those of the port's local array, for 6.

So the readers of JSON (`Equiv/ReadStr.lean`) need no hypothesis about it.
-/

namespace Equiv.EscapeTotal
open Aeneas Aeneas.Std Result

/-! ## Views -/

theorem from_val (s : Slice U8) (i : Usize) (h : i.val ≤ s.val.length) :
    ∃ y, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := i } = .ok y ∧ y.val = s.val.drop i.val :=
  ⟨_, Equiv.index_from_ok s i h, Equiv.drop_val s i⟩

theorem slice_from_spec (s : Slice U8) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := i } ⦃ y => y.val.length + i.val = s.val.length ⦄ := by
  obtain ⟨y, hy, hv⟩ := from_val s i h
  rw [hy]
  refine (WP.spec_ok _).mpr ?_
  rw [hv, List.length_drop]
  omega

theorem slice_to_spec (s : Slice U8) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := i } ⦃ y => y.val.length = i.val ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · refine (WP.spec_ok _).mpr ?_
    simp [List.slice]
    omega
  · scalar_tac

/-- `bstr_cut` of a count within the bytes. -/
theorem cut_spec (s : Slice U8) (n : I32) (hs : s.val.length < 2 ^ 22) (h0 : 0 ≤ n.val)
    (hn : n.val ≤ s.val.length) :
    rmpv_misc.bstr.bstr_cut s n ⦃ y => y.val.length + n.val = s.val.length ⦄ := by
  unfold rmpv_misc.bstr.bstr_cut
  have hv := (hcast_usize_val n (by decide)).1 h0
  simp only [ite_eq_right (not_neg h0), ite_eq_right (not_past h0 hn), Aeneas.Std.lift,
    Aeneas.Std.bind_ok]
  refine WP.spec_mono (slice_from_spec s _ (by omega)) fun y hy => ?_
  omega

/-- `bstr_splice` from the start or from the second byte. -/
theorem splice_spec (s : Slice U8) (a b : I32) (hs : s.val.length < 2 ^ 22) (h0 : 0 ≤ a.val)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    rmpv_misc.bstr.bstr_splice s a b ⦃ y => y.val.length + a.val = b.val ⦄ := by
  unfold rmpv_misc.bstr.bstr_splice
  have hva := (hcast_usize_val a (by decide)).1 h0
  have hvb := (hcast_usize_val b (by decide)).1 (by omega)
  step as ⟨e, he⟩
  split
  · refine (WP.spec_ok _).mpr ?_
    have : s.val.length = 0 := by simp_all
    omega
  · have e1 : (if a > 0#i32 then ok a else ok 0#i32 : Result I32) = ok a := by
      split
      · rfl
      · exact congrArg _ (IScalar.eq_of_val_eq (by scalar_tac))
    have e2 : (if b > a then ok b else ok a : Result I32) = ok b := by
      split
      · rfl
      · exact congrArg _ (IScalar.eq_of_val_eq (by scalar_tac))
    simp only [ite_eq_right (not_neg h0), ite_eq_right (not_neg (show 0 ≤ b.val by omega)),
      ite_eq_right (not_past (show 0 ≤ b.val by omega) hb), Aeneas.Std.lift, Aeneas.Std.bind_ok,
      e1, e2, ite_eq_right (not_past h0 (show a.val ≤ s.val.length by omega))]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · refine (WP.spec_ok _).mpr ?_
      have hx := hva
      have hy := hvb
      simp only [Slice.from_val, List.slice, List.length_take, List.length_drop]
      omega
    · scalar_tac

/-- A count below `2^31` as an `i32`. -/
theorem hcast_i32_val (x : Usize) (h : x.val < 2 ^ 31) :
    (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## `strtoll` -/

theorem cstr_at_spec (s : Slice U8) (i : Usize) :
    rmpv_misc.clib.cstr_at s i ⦃ c => s.val.length ≤ i.val → c = 0#u8 ⦄ := by
  unfold rmpv_misc.clib.cstr_at
  step*

theorem digit_spec (c : U8) :
    rmpv_misc.clib.digit_value c ⦃ d => d.val ≤ 36 ∧ (c = 0#u8 → d.val = 36) ⦄ := by
  unfold rmpv_misc.clib.digit_value
  step*

theorem isspace_spec (c : U8) :
    rmpv_misc.clib.isspace c ⦃ b => c = 0#u8 → b = false ⦄ := by
  unfold rmpv_misc.clib.isspace
  step*

theorem tolower_spec (c : U8) :
    rmpv_misc.clib.tolower c ⦃ d => c = 0#u8 → d = 0#u8 ⦄ := by
  unfold rmpv_misc.clib.tolower
  step*

theorem mp_isspace_spec (c : U8) : rmpv_misc.ctype.mp_isspace c ⦃ _ => True ⦄ := by
  unfold rmpv_misc.ctype.mp_isspace
  step*

attribute [local step] slice_from_spec slice_to_spec cut_spec splice_spec cstr_at_spec digit_spec
  isspace_spec tolower_spec mp_isspace_spec Equiv.xappend_spec Equiv.log2_spec

theorem sign_loop_spec (s : Slice U8) (i : Usize) (hs : s.val.length < 2 ^ 22)
    (hi : i.val ≤ s.val.length) :
    rmpv_misc.clib.scan_sign_loop s i ⦃ r => r.val ≤ s.val.length ⦄ := by
  rw [rmpv_misc.clib.scan_sign_loop.eq_1]
  step as ⟨c, hc⟩
  step as ⟨b, hb⟩
  split
  · have hlt : i.val < s.val.length := by
      by_contra h
      have := hb (hc (by omega))
      simp_all
    step
    exact sign_loop_spec s _ hs (by omega)
  · step*
termination_by s.val.length - i.val
decreasing_by scalar_tac

attribute [local step] sign_loop_spec

theorem sign_spec (s : Slice U8) (hs : s.val.length < 2 ^ 22) :
    rmpv_misc.clib.scan_sign s ⦃ r => r.2.val ≤ s.val.length ⦄ := by
  unfold rmpv_misc.clib.scan_sign
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have key : c ≠ 0#u8 → (i + 1#usize : Result Usize) ⦃ j => j.val ≤ s.val.length ⦄ := by
    intro h
    have hlt : i.val < s.val.length := by
      by_contra h'
      exact h (hc (by omega))
    step*
  split
  · step with key (by decide) as ⟨j, hj⟩
    exact hj
  · step with key (by decide) as ⟨j, hj⟩
    exact hj
  · exact (WP.spec_ok _).mpr hi

theorem is_prefix_spec (c l : U8) (b p : I32) (hl : l ≠ 0#u8) :
    rmpv_misc.clib.is_prefix c l b p ⦃ r => r = true → c ≠ 0#u8 ∧ (b = 0#i32 ∨ b = p) ⦄ := by
  unfold rmpv_misc.clib.is_prefix
  step*

attribute [local step] sign_spec is_prefix_spec

theorem prefix_spec (s : Slice U8) (i : Usize) (bin : Bool) (hs : s.val.length < 2 ^ 22)
    (hi : i.val ≤ s.val.length) :
    rmpv_misc.clib.scan_base_prefix s i 16#i32 bin ⦃ r => r.1 = 16#i32 ∧
      r.2.1.val ≤ s.val.length ∧ (r.2.2 = true → 1 ≤ r.2.1.val) ⦄ := by
  unfold rmpv_misc.clib.scan_base_prefix
  step*

theorem digits_loop_spec (s : Slice U8) (cutoff cutlim acc : U64) (i : Usize) (ov : Bool)
    (hs : s.val.length < 2 ^ 22) (hi : i.val ≤ s.val.length)
    (hc : cutoff.val * 16 + cutlim.val = 2 ^ 64 - 1) :
    rmpv_misc.clib.scan_digits_loop s 16#u32 cutoff cutlim i acc ov
      ⦃ r => r.2.1.val ≤ s.val.length ⦄ := by
  rw [rmpv_misc.clib.scan_digits_loop.eq_1]
  step as ⟨c, hc0⟩
  step as ⟨d, hd, hd0⟩
  split
  · step*
  · rename_i hlt
    have hi1 : i.val < s.val.length := by
      by_contra h
      have := hd0 (hc0 (by omega))
      scalar_tac
    have key : ∀ (acc' : U64) (ov' : Bool), (do
        let i2 ← i + 1#usize
        rmpv_misc.clib.scan_digits_loop s 16#u32 cutoff cutlim i2 acc' ov')
        ⦃ r => r.2.1.val ≤ s.val.length ⦄ := by
      intro acc' ov'
      step
      exact digits_loop_spec s cutoff cutlim _ _ _ hs (by omega) hc
    refine WP.spec_bind (Pₘ := fun _ => True) ?_ (fun r _ => key r.1 r.2)
    split
    · step*
    · split
      · step*
      · step*
termination_by s.val.length - i.val
decreasing_by scalar_tac

theorem digits_spec (s : Slice U8) (k : Usize) (hs : s.val.length < 2 ^ 22)
    (hi : k.val ≤ s.val.length) :
    rmpv_misc.clib.scan_digits s k 16#u32 ⦃ r => r.2.1.val ≤ s.val.length ⦄ := by
  unfold rmpv_misc.clib.scan_digits
  step*
  exact digits_loop_spec s cutoff cutlim 0#u64 k false hs hi (by
    have h16 : i1.val = 16 := by rw [i1_post]; rfl
    have h16' : i.val = 16 := by rw [i_post]; rfl
    rw [cutoff_post, cutlim_post, h16, h16']
    decide)

attribute [local step] prefix_spec digits_spec

theorem integer_spec (s : Slice U8) (hs : s.val.length < 2 ^ 22) :
    rmpv_misc.clib.scan_integer s 16#i32 true ⦃ r => r.2.2.1.val ≤ s.val.length ⦄ := by
  unfold rmpv_misc.clib.scan_integer
  step*
  have e16 : i2 = 16#u32 := by rw [i2_post, base1_post]; rfl
  rw [e16]
  step*

attribute [local step] integer_spec

theorem strtoll_spec (s : Slice U8) (hs : s.val.length < 2 ^ 22) :
    rmpv_misc.clib.strtoll s 16#i32 ⦃ r => r.consumed.val ≤ s.val.length ⦄ := by
  unfold rmpv_misc.clib.strtoll
  step* 4
  refine WP.spec_bind (Pₘ := fun _ => True) (by step*) fun limit _ => ?_
  step*

theorem lstrip_loop_spec (s : Slice U8) (i : Usize) (hs : s.val.length < 2 ^ 22)
    (hi : i.val ≤ s.val.length) :
    rmpv_misc.bstr.bstr_lstrip_loop s i ⦃ r => r.val ≤ s.val.length ⦄ := by
  rw [rmpv_misc.bstr.bstr_lstrip_loop.eq_1]
  split
  · step
    step
    split
    · step with Usize.add_spec
      exact lstrip_loop_spec s _ hs (by scalar_tac)
    · step*
  · step*
termination_by s.val.length - i.val
decreasing_by scalar_tac

attribute [local step] strtoll_spec lstrip_loop_spec

theorem lstrip_spec (s : Slice U8) (hs : s.val.length < 2 ^ 22) :
    rmpv_misc.bstr.bstr_lstrip s ⦃ r => r.val.length ≤ s.val.length ⦄ := by
  unfold rmpv_misc.bstr.bstr_lstrip
  step*

attribute [local step] lstrip_spec

theorem bstrtoll_spec (s : Slice U8) (hs : s.val.length < 2 ^ 22) :
    rmpv_misc.bstr.bstrtoll s 16#i32 ⦃ _ => True ⦄ := by
  unfold rmpv_misc.bstr.bstrtoll
  step*
  · rw [i1_post, hcast_i32_val _ (by scalar_tac)]
    omega

/-! ## A character's bytes -/

theorem utf8_loop_spec (c : U32) (a : Array U8 8#usize) (n : Usize) (sh : U32)
    (h1 : 1 ≤ n.val) (h : n.val * 6 + sh.val ≤ 42) (h6 : sh.val % 6 = 0) :
    rmpv_misc.common.mp_append_utf8_bstr_loop c a n sh ⦃ r => r.2.val ≤ 7 ⦄ := by
  rw [rmpv_misc.common.mp_append_utf8_bstr_loop.eq_1]
  split
  · step as ⟨shift1, h2, h3⟩
    have h32 : shift1.val < 32 := by omega
    step*
  · step*
termination_by sh.val
decreasing_by scalar_tac

attribute [local step] utf8_loop_spec

theorem utf8_spec (v : alloc.vec.Vec U8) (c : U32) (hv : v.val.length < 2 ^ 21)
    (hc' : c.val < 2 ^ 21) :
    rmpv_misc.common.mp_append_utf8_bstr v c ⦃ w => w.val.length ≤ v.val.length + 7 ⦄ := by
  unfold rmpv_misc.common.mp_append_utf8_bstr
  dsimp only
  split
  · step*
  · rename_i hc
    step as ⟨i, hi, hib⟩
    have h128 : 2 ^ 7 ≤ c.val := by scalar_tac
    have hor : Nat.log2 i.val = Nat.log2 c.val := by
      rw [hi, UScalar.val_or]
      exact Equiv.log2_or_one _ (by omega)
    have hi0 : i.val ≠ 0 := by
      intro h
      rw [h] at hor
      have := (Nat.le_log2 (show c.val ≠ 0 by omega)).2 h128
      rw [← hor] at this
      exact absurd this (by decide)
    step as ⟨i1, h1⟩
    rw [hor] at h1
    have hlt : i1.val < 21 := by
      rw [h1]
      exact (Nat.log2_lt (by omega)).2 hc'
    have hLow : 7 ≤ i1.val := by
      rw [h1]
      exact (Nat.le_log2 (by omega)).2 h128
    step as ⟨i2, h2⟩
    step as ⟨bytes, h3⟩
    have hb1 : 2 ≤ bytes.val := by omega
    have hb2 : bytes.val ≤ 4 := by omega
    step as ⟨i3, h4⟩
    step as ⟨shift, h5⟩
    step as ⟨i4, h6⟩
    have h256 : i4.val ≤ 256 := by
      rw [h6]
      exact Nat.shiftRight_le _ _
    step*

/-! ## One escape -/

/-- What an escape gives: at most two bytes for each that it takes, and the
rest of the string. -/
def Within (v : alloc.vec.Vec U8) (s : Slice U8)
    (y : (Bool × Slice U8) × alloc.vec.Vec U8) : Prop :=
  y.2.val.length + 2 * y.1.2.val.length ≤ v.val.length + 2 * s.val.length ∧
    y.1.2.val.length ≤ s.val.length

attribute [local step] bstrtoll_spec utf8_spec

theorem hex_spec (v : alloc.vec.Vec U8) (s : Slice U8) (hv : v.val.length < 2 ^ 21)
    (hs : s.val.length < 2 ^ 20) (h : 3 ≤ s.val.length) :
    rmpv_misc.common.parse_hex_escape v s ⦃ Within v s ⦄ := by
  unfold rmpv_misc.common.parse_hex_escape Within
  step*
  all_goals first | omega | (simp_all; done) | (simp_all; omega)

theorem pair_spec (v : alloc.vec.Vec U8) (s : Slice U8) (c : U32) (hv : v.val.length < 2 ^ 21)
    (hs : s.val.length < 2 ^ 20) (h1 : 55296 ≤ c.val) (h2 : c.val ≤ 56319) :
    rmpv_misc.common.parse_surrogate_pair v s c ⦃ Within v s ⦄ := by
  unfold rmpv_misc.common.parse_surrogate_pair Within
  step*
  all_goals first | omega | (simp_all; done) | (simp_all; omega)

attribute [local step] hex_spec pair_spec

theorem unicode_spec (v : alloc.vec.Vec U8) (s : Slice U8) (hv : v.val.length < 2 ^ 21)
    (hs : s.val.length < 2 ^ 20) (h : 5 ≤ s.val.length) :
    rmpv_misc.common.parse_unicode_escape v s ⦃ Within v s ⦄ := by
  unfold rmpv_misc.common.parse_unicode_escape
  step*
  all_goals (try simp only [Within]) <;> omega

theorem simple_spec (c : U8) : rmpv_misc.common.simple_escape c ⦃ _ => True ⦄ := by
  unfold rmpv_misc.common.simple_escape
  split <;> exact (WP.spec_ok _).mpr trivial

attribute [local step] unicode_spec simple_spec

theorem escape_spec (v : alloc.vec.Vec U8) (s : Slice U8) (hv : v.val.length < 2 ^ 21)
    (hs : s.val.length < 2 ^ 20) :
    rmpv_misc.common.mp_parse_escape v s ⦃ Within v s ⦄ := by
  unfold rmpv_misc.common.mp_parse_escape
  step*
  all_goals (try simp only [Within]) <;> simp_all <;> omega

/-! ## All the escapes of a string -/

theorem escapes_loop_spec (v : alloc.vec.Vec U8) (t : Slice U8) (cur : Usize) (ok1 done1 : Bool)
    (n : Nat) (hn : n < 2 ^ 21) (hl : v.val.length + 2 * t.val.length ≤ n)
    (ht : t.val.length < 2 ^ 20) (hc : cur.val ≤ t.val.length) :
    rmpv_misc.common.mp_append_escaped_string_loop v t cur ok1 done1
      ⦃ r => r.1.val.length + 2 * r.2.1.val.length ≤ n ∧ r.2.2.1.val ≤ r.2.1.val.length ∧
        r.2.1.val.length ≤ t.val.length ⦄ := by
  rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1]
  have h21 : (2 : Nat) ^ 21 = 2097152 := rfl
  have h20 : (2 : Nat) ^ 20 = 1048576 := rfl
  cases done1 with
  | true =>
    rw [if_pos rfl]
    exact (WP.spec_ok _).mpr ⟨hl, hc, Nat.le_refl _⟩
  | false =>
  rw [if_neg Bool.false_ne_true]
  dsimp only
  split
  · exact escapes_loop_spec v t cur ok1 true n hn hl ht hc
  have hlt : cur.val < t.val.length := by scalar_tac
  step as ⟨b, hb⟩
  split
  · exact escapes_loop_spec v t cur ok1 true n hn hl ht hc
  split
  · step as ⟨i2, h2⟩
    have e2 : i2.val = cur.val := by rw [h2]; exact hcast_i32_val _ (by omega)
    step as ⟨s, hs⟩
    step as ⟨v1, hv1⟩
    have hl1 : v1.val.length = v.val.length + s.val.length := by rw [hv1, List.length_append]
    step as ⟨i3, h3⟩
    have e3 : i3.val = cur.val := by rw [h3]; exact hcast_i32_val _ (by omega)
    step as ⟨i4, h4⟩
    step as ⟨t1, ht1⟩
    refine WP.spec_bind (escape_spec v1 t1 (by omega) (by omega)) ?_
    rintro ⟨⟨good, rest⟩, v2⟩ hw
    obtain ⟨hw1, hw2⟩ := hw
    dsimp only at hw1 hw2
    have h0 : (0#usize : Usize).val = 0 := rfl
    have hd : 1 + rest.val.length - (0#usize : Usize).val < 1 + t.val.length - cur.val := by omega
    cases good with
    | true =>
      exact WP.spec_mono (escapes_loop_spec v2 rest 0#usize ok1 false n hn (by omega) (by omega)
        (by omega)) fun r hr => ⟨hr.1, hr.2.1, by omega⟩
    | false =>
      exact WP.spec_mono (escapes_loop_spec v2 rest 0#usize false true n hn (by omega) (by omega)
        (by omega)) fun r hr => ⟨hr.1, hr.2.1, by omega⟩
  · step as ⟨cur1, h1⟩
    have hd : 1 + t.val.length - cur1.val < 1 + t.val.length - cur.val := by omega
    exact escapes_loop_spec v t cur1 ok1 false n hn hl ht (by omega)
termination_by (if done1 then 0 else 1 + t.val.length - cur.val)
decreasing_by
  all_goals
    simp only [Bool.false_eq_true, if_true, if_false]
    first
      | assumption
      | omega

/-- The port's `mp_append_escaped_string` of a string shorter than 1 MiB
returns, and gives at most twice as many bytes. -/
theorem escapes_total (s : Slice U8) (hs : s.val.length < 2 ^ 20) :
    ∃ y, rmpv_misc.common.mp_append_escaped_string (alloc.vec.Vec.new U8) s = .ok y ∧
      y.2.val.length ≤ 2 * s.val.length := by
  have h : rmpv_misc.common.mp_append_escaped_string (alloc.vec.Vec.new U8) s
      ⦃ y => y.2.val.length ≤ 2 * s.val.length ⦄ := by
    unfold rmpv_misc.common.mp_append_escaped_string
    have h21 : (2 : Nat) ^ 21 = 2097152 := rfl
    have h20 : (2 : Nat) ^ 20 = 1048576 := rfl
    have hnil : (alloc.vec.Vec.new U8).val.length = 0 := rfl
    have hr := escapes_loop_spec (alloc.vec.Vec.new U8) s 0#usize true false (2 * s.val.length)
      (by omega) (by omega) hs (Nat.zero_le _)
    step with hr as ⟨v, t, cur, ok1, hr1, hr2, hr3⟩
    split
    · step as ⟨i, hi⟩
      have ei : i.val = cur.val := by rw [hi]; exact hcast_i32_val _ (by omega)
      step as ⟨rest, hrest⟩
      step as ⟨i1, hi1⟩
      have ei1 : i1.val = cur.val := by rw [hi1]; exact hcast_i32_val _ (by omega)
      step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      rw [hw, List.length_append]
      omega
    · refine (WP.spec_ok _).mpr ?_
      dsimp only
      omega
  exact Equiv.spec_exists h

end Equiv.EscapeTotal

/-- The port's reader of escapes gives fewer than 2 MiB for each string of at
most `n` bytes, where `n` is below the bound of a text. -/
theorem Equiv.EscapeTotal.room {n : Nat} (hn : n < Equiv.allocBound) :
    ∀ t : Aeneas.Std.Slice Aeneas.Std.U8, t.length ≤ n →
      ∃ y, rmpv_misc.common.mp_append_escaped_string
        (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) t = .ok y ∧ Equiv.TaRoom y.2.val := by
  intro t ht
  obtain ⟨y, hy, hl⟩ := Equiv.EscapeTotal.escapes_total t (Nat.lt_of_le_of_lt ht hn)
  refine ⟨y, hy, ?_⟩
  have h : t.val.length < Equiv.allocBound := Nat.lt_of_le_of_lt ht hn
  simp only [Equiv.TaRoom]
  omega
