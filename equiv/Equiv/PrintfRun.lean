import Equiv.SimFill
import Equiv.Tree

/-!
# The port's `vsnprintf` on a format the caller writes out

`write_json_str` and `json_append` append with `bstr_xappend_asprintf`,
whose theorem says what the port's `cprintf::vsnprintf` says. The port of
the two builds the same text without it. So their proofs need the text the
port's `vsnprintf` gives for a format that is known.

`Text o t` says that the output `o` holds the text `t`. `Goes` says that
the port's walk along the format puts out the rest of a text, with a rule
for the format's end, for a byte that stands for itself and for a
conversion. `spec_plain`, `spec_zero4`, `length_none` and `length_l` are
what the port makes of the part of a conversion before its letter.
`Equiv/PrintfConv.lean` has the conversions.
-/

namespace Equiv.PrintfRun
open Aeneas Aeneas.Std rmpv_misc

/-! ## The text an output holds -/

/-- The bytes of one run. -/
def runText : cprintf.Run → List U8
  | .Bytes v => v.val
  | .Fill b n => List.replicate n.val b

/-- The output `o` holds the text `t`: its runs and then its bytes. -/
structure Text (o : cprintf.Out) (t : List U8) : Prop where
  text : o.runs.val.flatMap runText ++ o.bytes.val = t
  count : o.count.val = t.length
  runs : o.runs.val.length ≤ 2 * t.length

theorem text_new : Text ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#u64⟩ [] := by
  refine ⟨by simp [alloc.vec.Vec.new], by simp, by simp [alloc.vec.Vec.new]⟩

theorem Text.bytes_le {o : cprintf.Out} {t : List U8} (h : Text o t) :
    o.bytes.val.length ≤ t.length := by
  rw [← h.text, List.length_append]
  omega

theorem put_spec {o : cprintf.Out} {t : List U8} (h : Text o t) (b : U8) (hl : t.length < 2 ^ 22) :
    cprintf.Out.put o b ⦃ o' => Text o' (t ++ [b]) ⦄ := by
  have hmax := Equiv.usize_max_ge
  have h1 := h.bytes_le
  have h2 := h.count
  have h3 := h.runs
  unfold cprintf.Out.put
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [hv, ← h.text, List.append_assoc]
  · simp only [hi, List.length_append, List.length_singleton]; omega
  · simp only [List.length_append, List.length_singleton]; omega

theorem write_spec {o : cprintf.Out} {t : List U8} (h : Text o t) (s : Slice U8)
    (hl : t.length + s.val.length < 2 ^ 22) :
    cprintf.Out.write o s ⦃ o' => Text o' (t ++ s.val) ⦄ := by
  have hmax := Equiv.usize_max_ge
  have h1 := h.bytes_le
  have h2 := h.count
  have h3 := h.runs
  unfold cprintf.Out.write
  rw [extend_from_slice_u8 _ s (by omega)]
  simp only [bind_ok, lift]
  step as ⟨i, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [alloc.vec.Vec.from_val, ← h.text, List.append_assoc]
  · simp only [hi, List.length_append]
    simp
    omega
  · simp only [List.length_append]; omega

theorem pad_spec {o : cprintf.Out} {t : List U8} (h : Text o t) (b : U8) (n : I64)
    (hl : t.length + n.val.toNat < 2 ^ 22) :
    cprintf.Out.pad o b n ⦃ o' => Text o' (t ++ List.replicate n.val.toNat b) ⦄ := by
  have hmax := Equiv.usize_max_ge
  have h1 := h.bytes_le
  have h2 := h.count
  have h3 := h.runs
  unfold cprintf.Out.pad
  split
  · rename_i hn
    have hn' : 0 < n.val := hn
    simp only [core.mem.replace, lift, bind_ok]
    step as ⟨v1, hv1⟩
    have l1 : v1.val.length = o.runs.val.length + 1 := by rw [hv1, List.length_append]; rfl
    refine WP.spec_bind (alloc.vec.Vec.push_spec v1 _ (by omega)) fun v2 hv2 => ?_
    have hc : (IScalar.hcast UScalarTy.U64 n : U64).val = n.val.toNat := by scalar_tac
    have ha : o.count.val + (IScalar.hcast UScalarTy.U64 n : U64).val ≤ U64.max := by
      rw [hc]; scalar_tac
    refine WP.spec_bind (U64.add_spec ha) fun i hi => ?_
    refine (WP.spec_ok _).mpr ⟨?_, ?_, ?_⟩
    · simp only [hv2, hv1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, runText, hc,
        List.append_nil, alloc.vec.Vec.new, ← h.text, List.append_assoc]
      simp
    · simp only [hi, hc, List.length_append, List.length_replicate]; omega
    · simp only [hv2, l1, List.length_append, List.length_replicate, List.length_singleton]; omega
  · rename_i hn
    have hn' : ¬ 0 < n.val := hn
    have : n.val.toNat = 0 := by omega
    rw [this]
    simpa using h

/-- The runs from the `k`th on, then the last bytes. -/
theorem done_loop_spec (v : alloc.vec.Vec cprintf.Run) :
    ∀ (j : Nat) (text : alloc.vec.Vec U8) (i : Usize), v.val.length - i.val = j →
      i.val ≤ v.val.length →
      text.val.length + ((v.val.drop i.val).flatMap runText).length < 2 ^ 31 →
      cprintf.Out.done_loop v text i ⦃ r =>
        r.val = text.val ++ (v.val.drop i.val).flatMap runText ⦄ := by
  have hmax := Equiv.usize_max_ge
  intro j
  induction j with
  | zero =>
    intro text i hj hi hl
    rw [cprintf.Out.done_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len v := by scalar_tac
    simp only [this, ite_false]
    refine (WP.spec_ok _).mpr ?_
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ j ih =>
    intro text i hj hi hl
    rw [cprintf.Out.done_loop.eq_1]
    have hlt : i.val < v.val.length := by omega
    have : i < alloc.vec.Vec.len v := by scalar_tac
    simp only [this, ite_true]
    obtain ⟨x, hx, hd⟩ : ∃ x, alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice cprintf.Run) v i = .ok x ∧
        v.val.drop i.val = x :: v.val.drop (i.val + 1) :=
      ⟨v.val[i.val], Tree.vec_index_ok v i hlt, List.drop_eq_getElem_cons hlt⟩
    rw [hd] at hl ⊢
    simp only [List.flatMap_cons, List.length_append] at hl
    rw [hx]
    simp only [bind_ok]
    have tail : ∀ t1 : alloc.vec.Vec U8, t1.val = text.val ++ runText x →
        (do let i2 ← i + 1#usize; cprintf.Out.done_loop v t1 i2) ⦃ r =>
          r.val = text.val ++ (runText x ++ (v.val.drop (i.val + 1)).flatMap runText) ⦄ := by
      intro t1 h2
      refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i2 hi2 => ?_
      have e2 : i2.val = i.val + 1 := hi2
      refine WP.spec_mono (ih t1 i2 (by omega) (by omega) ?_) fun r hr => ?_
      · rw [h2, e2, List.length_append]; omega
      · rw [hr, h2, e2, List.append_assoc]
    cases x with
    | Bytes v1 =>
      have hl' : text.val.length + v1.val.length < 2 ^ 31 := by
        have : (runText (.Bytes v1)).length = v1.val.length := rfl
        omega
      simp only [extend_from_slice_u8 text (alloc.vec.Vec.deref v1)
        (by rw [Tree.deref_val]; omega), bind_ok]
      exact tail _ (by simp only [alloc.vec.Vec.from_val, Tree.deref_val, runText])
    | Fill b n =>
      have hl' : text.val.length + n.val < 2 ^ 31 := by
        have : (runText (.Fill b n)).length = n.val := List.length_replicate ..
        omega
      have hc : (UScalar.cast .Usize n : Usize).val = n.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
          omega)
      simp only [lift, bind_ok]
      refine WP.spec_bind (WP.spec_bind (Usize.add_spec (by rw [hc]; scalar_tac)) fun i4 h4 =>
        ?_) tail
      refine WP.spec_mono (alloc.vec.Vec.resize_spec core.clone.CloneU8 text i4 b (by simp))
        fun r hr' => ?_
      have h5 : i4.val = text.val.length + n.val := by rw [h4, hc]; simp
      rw [hr', runText, h5, List.resize, ite_eq_left (Nat.zero_le _), Nat.add_sub_cancel_left,
        List.take_of_length_le (Nat.le_add_right ..)]

theorem spec_exists_ok {α β : Type} {r : Result (core.result.Result α β)} {p : α → Prop}
    (h : r ⦃ x => ∃ v, x = .Ok v ∧ p v ⦄) : ∃ v, r = .ok (.Ok v) ∧ p v := by
  obtain ⟨_, h1, v, rfl, h2⟩ := spec_exists h
  exact ⟨v, h1, h2⟩

/-- What the output gives back. -/
theorem done_ok {o : cprintf.Out} {t : List U8} (h : Text o t) (hl : t.length < 2 ^ 22) :
    ∃ v, cprintf.Out.done o = .ok (.Ok v) ∧ v.val = t := by
  have h1 := h.bytes_le
  have h2 := h.count
  have hr : (o.runs.val.flatMap runText).length + o.bytes.val.length = t.length := by
    rw [← h.text, List.length_append]
  refine spec_exists_ok ?_
  unfold cprintf.Out.done cprintf.INT_MAX
  simp only [bind_ok]
  have : ¬ o.count > IScalar.hcast UScalarTy.U64 core.num.I32.MAX := by
    have : (IScalar.hcast UScalarTy.U64 core.num.I32.MAX : U64).val = 2147483647 := by decide
    scalar_tac
  rw [ite_eq_right this]
  simp only [lift, bind_ok]
  refine WP.spec_bind (done_loop_spec o.runs _ _ 0#usize rfl (Nat.zero_le _) ?_)
    fun r hr1 => ?_
  · show 0 + (o.runs.val.flatMap runText).length < 2 ^ 31
    omega
  have e : r.val = o.runs.val.flatMap runText := hr1
  rw [extend_from_slice_u8 _ _ (by rw [Tree.deref_val, e]; omega)]
  simp only [bind_ok]
  refine (WP.spec_ok _).mpr ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val, Tree.deref_val, e]
  exact h.text

/-! ## A walk along the format -/

/-- With the text `t` put out already and the format read up to `i`, the
port's `format_from` goes on to put out what is missing to `T`. -/
def Goes (fmt : Slice U8) (list : Slice cprintf.PrintfArg) (a : cprintf.Args) (i : Usize)
    (t T : List U8) : Prop :=
  ∀ o, Text o t → ∃ a' o', cprintf.format_from fmt i list a o = .ok (.Ok (), a', o') ∧ Text o' T

variable {fmt : Slice U8} {list : Slice cprintf.PrintfArg} {a a2 : cprintf.Args} {i i2 : Usize}
  {t t2 T : List U8}

theorem goes_end (h : Loop.cat fmt.val i.val = 0#u8) : Goes fmt list a i t t := by
  intro o ho
  refine ⟨a, o, ?_, ho⟩
  rw [cprintf.format_from.eq_1, Loop.cstr_at_eq, h]
  simp only [bind_ok, ite_true]

theorem goes_char {c : U8} (h : Loop.cat fmt.val i.val = c) (h0 : c ≠ 0#u8) (h1 : c ≠ 37#u8)
    (hl : t.length < 2 ^ 22) (hi : i2.val = i.val + 1)
    (hn : Goes fmt list a i2 (t ++ [c]) T) : Goes fmt list a i t T := by
  intro o ho
  obtain ⟨o1, ho1, ht1⟩ := spec_exists (put_spec ho c hl)
  obtain ⟨a', o', hr, ht⟩ := hn o1 ht1
  refine ⟨a', o', ?_, ht⟩
  have hadd : (i + 1#usize : Result Usize) = .ok i2 := by
    obtain ⟨z, hz, hzv⟩ := spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hz]
    congr 1
    have : z.val = i.val + 1 := hzv
    scalar_tac
  rw [cprintf.format_from.eq_1, cprintf.format_step, Loop.cstr_at_eq, h]
  simp only [bind_ok, h0, ite_false, hadd, bne_iff_ne, ne_eq, h1, not_false_eq_true, ite_true, ho1,
    uncurry_apply_pair]
  exact hr

theorem goes_conv {i1 : Usize} (h : Loop.cat fmt.val i.val = 37#u8) (hi : i1.val = i.val + 1)
    (hc : ∀ o, Text o t → ∃ o2, cprintf.conversion fmt i i1 list a o = .ok (.Ok (), i2, a2, o2) ∧
      Text o2 t2)
    (hn : Goes fmt list a2 i2 t2 T) : Goes fmt list a i t T := by
  intro o ho
  obtain ⟨o1, ho1, ht1⟩ := hc o ho
  obtain ⟨a', o', hr, ht⟩ := hn o1 ht1
  refine ⟨a', o', ?_, ht⟩
  have hadd : (i + 1#usize : Result Usize) = .ok i1 := by
    obtain ⟨z, hz, hzv⟩ := spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hz]
    congr 1
    have : z.val = i.val + 1 := hzv
    scalar_tac
  rw [cprintf.format_from.eq_1, cprintf.format_step, Loop.cstr_at_eq, h]
  simp only [bind_ok, show ¬ (37#u8 = 0#u8) by decide, ite_false, hadd, bne_self_eq_false,
    Bool.false_eq_true, ho1, uncurry_apply_pair]
  exact hr

theorem goes_vsnprintf (h : Goes fmt list ⟨0#usize⟩ 0#usize [] T) (hl : T.length < 2 ^ 22) :
    ∃ v, cprintf.vsnprintf fmt list = .ok (.Ok v) ∧ v.val = T := by
  obtain ⟨a', o', h1, h2⟩ := h _ text_new
  obtain ⟨v, h3, h4⟩ := done_ok h2 hl
  refine ⟨v, ?_, h4⟩
  unfold cprintf.vsnprintf
  rw [h1]
  simp only [bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, h3]

/-! ## What stands before the letter of a conversion -/

open Lean Elab Tactic Meta in
/-- Each `match` of the goal whose values are known, by its branch. -/
elab "known_match" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← Meta.transform t (pre := fun e => do
    unless ← isMatcherApp e do return .continue
    match ← withTransparency .default (reduceMatcher? e) with
    | .reduced e' => return .visit e'
    | _ => return .continue)
  if t == t' then throwError "known_match: no `match` on a known value"
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- One stretch of the port's steps, up to its next `match` on a letter. -/
macro "pf_step" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (decide := true) only [bind_ok, uncurry_apply_pair, ite_true, ite_false, lift,
    core.result.Result.Insts.CoreOpsTry.branch, Loop.cstr_at_eq, $xs,*])

/-- The conversion of `%` and its letter alone. -/
def plain : cprintf.Spec := ⟨false, false, false, false, 32#u8, 0#i32, (-1)#i64, 0#u8⟩

/-- The conversion `%04`. -/
def zero4 : cprintf.Spec := ⟨false, false, false, false, 48#u8, 4#i32, (-1)#i64, 0#u8⟩

/-- A letter that ends the flags, the width and the precision. -/
def Letter (c : U8) : Prop := c = 99#u8 ∨ c = 108#u8 ∨ c = 115#u8 ∨ c = 102#u8 ∨ c = 120#u8

theorem spec_plain {s : Usize} {c : U8} (h : Loop.cat fmt.val i.val = c) (hc : Letter c) :
    cprintf.parse_spec fmt s i list a = .ok (.Ok plain, i, a) := by
  unfold cprintf.parse_spec cprintf.parse_flags
  rw [cprintf.parse_flags_loop.eq_1]
  simp only [cprintf.parse_width, cprintf.parse_precision, Loop.cstr_at_eq, h, bind_ok]
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> known_match <;>
    simp [h, ctype.mp_isdigit, plain,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem add_one (hi : i2.val = i.val + 1) : (i + 1#usize : Result Usize) = .ok i2 := by
  obtain ⟨z, hz, hzv⟩ := spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  rw [hz]
  congr 1
  have : z.val = i.val + 1 := hzv
  scalar_tac

theorem spec_zero4 {s i1 : Usize} (h0 : Loop.cat fmt.val i.val = 48#u8)
    (h1 : Loop.cat fmt.val i1.val = 52#u8) (h2 : Loop.cat fmt.val i2.val = 120#u8)
    (hi1 : i1.val = i.val + 1) (hi2 : i2.val = i1.val + 1) :
    cprintf.parse_spec fmt s i list a = .ok (.Ok zero4, i2, a) := by
  unfold cprintf.parse_spec cprintf.parse_flags
  rw [cprintf.parse_flags_loop.eq_1]
  simp only [Loop.cstr_at_eq, h0, bind_ok]
  known_match
  simp only [add_one hi1, bind_ok, Bool.false_eq_true, ite_false]
  rw [cprintf.parse_flags_loop.eq_1]
  simp only [Loop.cstr_at_eq, h1, bind_ok]
  known_match
  have hw : cprintf.read_int fmt i1 = .ok (some 4#i64, i2) := by
    unfold cprintf.read_int
    rw [cprintf.read_int_loop.eq_1]
    simp only [Loop.cstr_at_eq, h1, bind_ok, ctype.mp_isdigit]
    have e1 : (52#u8 - 48#u8 : Result U8) = .ok 4#u8 := rfl
    have e2 : (0#i64 * 10#i64 : Result I64) = .ok 0#i64 := rfl
    have e3 : (0#i64 + UScalar.hcast IScalarTy.I64 4#u8 : Result I64) = .ok 4#i64 := rfl
    have e4 : 4#i64 ≤ UScalar.hcast IScalarTy.I64 (IScalar.hcast UScalarTy.U64 core.num.I32.MAX) :=
        by
      decide
    simp only [e1, e2, e3, e4, cprintf.INT_MAX, add_one hi2, lift, bind_ok, ite_true,
      show 52#u8 ≥ 48#u8 by decide, show decide (52#u8 ≤ 57#u8) = true by decide]
    rw [cprintf.read_int_loop.eq_1]
    simp [Loop.cstr_at_eq, h2, bind_ok, ctype.mp_isdigit]
  simp [cprintf.parse_width, hw, Loop.cstr_at_eq, h1, h2, ctype.mp_isdigit, cprintf.parse_precision,
      core.result.Result.Insts.CoreOpsTry.branch]
  pf_step [show (IScalar.cast .I32 4#i64 : I32) = 4#i32 by decide, zero4]

/-- No length letter. -/
def noLen : cprintf.Length := ⟨false, false, false, false⟩

theorem length_none {s : Usize} {c : U8} (h : Loop.cat fmt.val i.val = c)
    (hc : Letter c) (hl : c ≠ 108#u8) :
    cprintf.parse_length fmt s i = .ok (.Ok (noLen, 2#u8), i) := by
  unfold cprintf.parse_length
  rw [cprintf.parse_length_loop.eq_1]
  simp only [Loop.cstr_at_eq, h, bind_ok, ite_true, cprintf.length_step]
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hl
    | (known_match
       pf_step []
       rw [cprintf.parse_length_loop.eq_1]
       pf_step [noLen, Bool.false_eq_true])

theorem length_l {s : Usize} (h : Loop.cat fmt.val i.val = 108#u8)
    (h1 : Loop.cat fmt.val i2.val = 100#u8) (hi : i2.val = i.val + 1) :
    cprintf.parse_length fmt s i = .ok (.Ok (⟨false, false, true, false⟩, 4#u8), i2) := by
  unfold cprintf.parse_length
  rw [cprintf.parse_length_loop.eq_1]
  simp only [Loop.cstr_at_eq, h, bind_ok, ite_true, cprintf.length_step]
  known_match
  simp only [add_one hi, bind_ok, uncurry_apply_pair, show ¬ (108#u8 = 119#u8) by decide,
    show ¬ (4#u8 = 0#u8) by decide, ite_false]
  rw [cprintf.parse_length_loop.eq_1]
  simp only [Loop.cstr_at_eq, h1, bind_ok, ite_true, cprintf.length_step,
    show ¬ (4#u8 = 2#u8) by decide, ite_false]
  known_match
  simp only [bind_ok, uncurry_apply_pair, ite_true]
  rw [cprintf.parse_length_loop.eq_1]
  simp only [Bool.false_eq_true, ite_false]

/-! ## The conversions -/

theorem take_ok {x : cprintf.PrintfArg} (h : list.val[a.next.val]? = some x)
    (h2 : a2.next.val = a.next.val + 1) :
    cprintf.Args.take a list = .ok (.Ok (a.next, x), a2) := by
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp h
  unfold cprintf.Args.take
  have : a.next < Slice.len list := by scalar_tac
  simp only [add_one h2, bind_ok, this, ite_true, index_ok list a.next hlt]
  rw [← hx]

theorem sub_small {w : I32} {n : I64} {z : I32}
    (h : IScalar.cast .I32 (core.num.I64.wrapping_sub (IScalar.cast .I64 w) n) = z) :
    cprintf.sub w n = .ok z := by
  unfold cprintf.sub
  simp only [lift, bind_ok, h]

end Equiv.PrintfRun
