import Equiv.EscapePort
import Equiv.SimJoin
import Equiv.SimOuts
import Equiv.SplitPort

/-!
# The proof of the language that a file's name ends in

The facts and the script of `mp_guess_lang_from_filename`. The function
reads the name backwards from its end: letters are a language or a suffix,
a `-` joins two of them, and a delimiter ends them. A suffix that names a
flag adds it to what `flags` points to, which is a local where `flags` is
NULL (`Equiv/SimOuts.lean`).
-/

namespace Equiv
open Achates

/-! ## The port's strings are no longer than the name -/

/-- `s[..d]` is no longer than `s`. -/
theorem index_to_le {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    {r : Aeneas.Std.core.ops.range.RangeTo Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s r = .ok y) :
    y.val.length ≤ s.val.length := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    rw [Aeneas.Std.Slice.from_val]
    simp [List.slice]
  · simp at h

/-- `s[d..]` is no longer than `s`. -/
theorem index_from_le {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    {r : Aeneas.Std.core.ops.range.RangeFrom Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s r = .ok y) :
    y.val.length ≤ s.val.length := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp [Aeneas.Std.Slice.drop]
  · simp at h

/-- What is before a file name's extension is no longer than the name. -/
theorem strip_ext_le {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.path_utils.mp_strip_ext s = .ok y) : y.val.length ≤ s.val.length := by
  unfold rmpv_misc.path_utils.mp_strip_ext at h
  obtain ⟨s0, h0, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨⟨ext, root⟩, h1, h⟩ := Equiv.bind_eq_ok h
  have hr : root.val.length ≤ s.val.length := by
    unfold rmpv_misc.path_utils.split_ext at h1
    have h0' := index_to_le h0
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
    split at h1
    · obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
      cases Aeneas.Std.Result.ok_injective h1
      exact h0'
    · obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
      obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
      split at h1
      · obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        cases Aeneas.Std.Result.ok_injective h1
        exact h0'
      · obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
        obtain ⟨_, h2, h1⟩ := Equiv.bind_eq_ok h1
        cases Aeneas.Std.Result.ok_injective h1
        exact index_to_le h2
  obtain ⟨b, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    exact le_refl _
  · cases Aeneas.Std.Result.ok_injective h
    exact hr

/-- A string without the white space around it is no longer than it. -/
theorem strip_le {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_strip s = .ok y) : y.val.length ≤ s.val.length := by
  unfold rmpv_misc.bstr.bstr_strip at h
  obtain ⟨s1, h1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  unfold rmpv_misc.bstr.bstr_lstrip at h1
  obtain ⟨_, -, h1⟩ := Equiv.bind_eq_ok h1
  exact Nat.le_trans (index_to_le h) (index_from_le h1)

/-! ## Positions in the name -/

/-- `name.len - 1`, the last position in a name that is not empty. -/
theorem last_index {s : Aeneas.Std.Slice Aeneas.Std.U8} (h0 : 0 < s.val.length)
    (h : s.val.length < 2 ^ 31) :
    ∃ n : I32, UInt.toS 32 (UInt.ofNat 64 s.length - SInt.toU 64 (1 : I32)) = n ∧
      SInt.toInt n = (s.val.length : Int) - 1 ∧
      (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s) - 1#i32 :
        Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 n) := by
  have hl : SInt.toInt (UInt.toS 32 (UInt.ofNat 64 s.length)) = s.val.length := by
    show ((BitVec.ofNat 64 s.length).setWidth 32).toInt = _
    rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.toInt_ofNat', Int.bmod]
    have : s.length = s.val.length := rfl
    omega
  have h1 : SInt.toInt (1 : I32) = 1 := rfl
  have hs : SInt.sub (UInt.toS 32 (UInt.ofNat 64 s.length)) (1 : I32) =
      .ok (SInt.ofInt 32 ((s.val.length : Int) - 1)) := by
    unfold SInt.sub SInt.checked
    rw [hl, h1, ite_eq_left ⟨by omega, by omega⟩]
    rfl
  have hi := (ssub_int hs).1
  rw [hl, h1] at hi
  refine ⟨_, ?_, hi, by rw [len_i32]; exact i32_sub hs⟩
  show (⟨(BitVec.ofNat 64 s.length - 1#64).setWidth 32⟩ : I32) = ⟨BitVec.ofInt 32 _⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  have : s.length = s.val.length := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- An `int` by its value. -/
theorem i32_of_int {z : Int} (h0 : -(2 ^ 31) ≤ z) (h1 : z < 2 ^ 31) : ∃ c : I32, SInt.toInt c = z := by
  refine ⟨SInt.ofInt 32 z, ?_⟩
  simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
  omega

theorem sint_ext {a b : I32} (h : SInt.toInt a = SInt.toInt b) : a = b := by
  cases a
  cases b
  exact congrArg SInt.mk (BitVec.eq_of_toInt_eq h)

/-- An `int` sum by its value. -/
theorem sadd_of_int {a b c : I32} (h : SInt.toInt c = SInt.toInt a + SInt.toInt b) :
    SInt.add a b = .ok c := by
  have hc := c.bv.toInt_lt
  have hc' := c.bv.le_toInt
  have hs : SInt.toInt c = c.bv.toInt := rfl
  unfold SInt.add SInt.checked
  rw [ite_eq_left ⟨by omega, by omega⟩]
  have := sint_ext (a := SInt.ofInt 32 (SInt.toInt a + SInt.toInt b)) (b := c) (by
    simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod] at *
    omega)
  rw [this]
  rfl

/-- A byte against a character constant. -/
theorem byte_eq_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    (UInt.toS 32 (Loop.cU8 x) == c) = true ↔ x = u := by
  rw [byte_test x u c h, decide_eq_true_iff]

set_option hygiene false in
/-- `name[i]`, for a position `i` with `h0 : 0 ≤ i` and `hl : i < name.len`:
the byte C loads, and the port's. `hr` is the name's bytes in the caller's
memory. -/
macro "sim_char " hr:ident h0:ident hl:ident : tactic => `(tactic| (
  refine Equiv.Sim.step (hS.add_view $hr $h0 (Int.le_of_lt (by omega))) ?_
  sim_norm
  refine Equiv.Sim.step (hS.load_byte $hr $h0 (by omega)) ?_
  rw [Equiv.index_at (Equiv.hcast_index $h0) (by omega)]
  sim_port_keep []))

/-- A byte that C passes on as a `char`. -/
theorem char_byte (x : Aeneas.Std.U8) : charU8 (UInt.toS 8 (Loop.cU8 x)) = x := by
  show (⟨x.bv.setWidth 8⟩ : Aeneas.Std.U8) = x
  rw [BitVec.setWidth_eq]

/-! ## The delimiter -/

/-- C keeps the delimiter as a `char`, the port as a byte: one of `.`, `(`
and `[`. -/
def DelimIs (d : I8) (e : Aeneas.Std.U8) : Prop :=
  d.bv = e.bv ∧ e.bv.toNat < 128 ∧ (e = 46#u8 ∨ e ≠ 46#u8 ∧ d.bv ≠ 46#8)

theorem DelimIs.test {d : I8} {e : Aeneas.Std.U8} (h : DelimIs d e) (x : Aeneas.Std.U8) :
    (UInt.toS 32 (Loop.cU8 x) == SInt.toS 32 d) = true ↔ x = e := by
  refine byte_eq_test x e _ ?_
  show d.bv.signExtend 32 = _
  rw [h.1]
  exact BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    exact Nat.not_le.mpr h.2.1)

theorem DelimIs.ne_test {d : I8} {e : Aeneas.Std.U8} (h : DelimIs d e) (x : Aeneas.Std.U8) :
    (UInt.toS 32 (Loop.cU8 x) != SInt.toS 32 d) = true ↔ x ≠ e := by
  rw [bne_iff_ne]
  exact not_congr (beq_iff_eq.symm.trans (h.test x))

/-! ## What the function holds of its caller's memory -/

/-- The caller's memory once both integers are stored: `lang` points to `a`
and `flags` to `x`, where they are not NULL, the name is where it was, and
the static objects are as they are at the start. -/
structure Outs (init : Achates.M Unit) (mb : Mem) (lang flags : Ptr) (v : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (a : I32) (x : U32) : Prop where
  text : IsBstr mb v s
  ready : StaticsReady init mb
  langIs : lang ≠ .null → CellIs mb lang a
  flagIs : flags ≠ .null → CellIs mb flags x

/-- `Outs` before the first store, and what holds at any time. -/
structure OutsApart (init : Achates.M Unit) (lang flags : Ptr) (v : Agg) : Prop where
  langText : OtherView lang v
  flagText : OtherView flags v
  both : ApartAt lang 4 flags 4
  langStatic : NotStatic init lang
  flagStatic : NotStatic init flags

theorem OtherView.same_one {p : Ptr} {a r : Agg} (h : OtherView p a) (hr : SameBlock [a] r) :
    OtherView p r :=
  OtherView.same (fun x hx => by
    obtain rfl : x = a := by simpa using hx
    exact h) hr

theorem NotStatic.ready {init : Achates.M Unit} {mb mb' : Mem} {p : Ptr} {c : Nat}
    (hn : NotStatic init p) (hP : Past mb mb' p c) (ho : ∃ b o, p = .obj b o)
    (h : StaticsReady init mb) : StaticsReady init mb' := by
  obtain ⟨b, o, rfl⟩ := ho
  exact staticsReady_write hP.size (fun i _ hi => hP.other b o rfl i hi) h hn

theorem CellIs.obj {α : Type} [CVal α] {mb : Mem} {p : Ptr} {x : α} (h : CellIs mb p x) :
    ∃ b o, p = .obj b o := let ⟨b, o, he, _⟩ := h; ⟨b, o, he⟩

/-- Another integer at `flags`. -/
theorem Outs.flag {init : Achates.M Unit} {mb mb' : Mem} {lang flags : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {a : I32} {x y : U32}
    (h : Outs init mb lang flags v s a x)
    (ha : OutsApart init lang flags v) (hy : flags ≠ .null → CellIs mb' flags y)
    (hP : mb' = mb ∨ flags ≠ .null ∧ Past mb mb' flags 4) : Outs init mb' lang flags v s a y := by
  rcases hP with rfl | ⟨h0, hP⟩
  · exact ⟨h.text, h.ready, h.langIs, hy⟩
  · have ho := (hy h0).obj
    exact ⟨h.text.past_store hP ha.flagText ho, ha.flagStatic.ready hP ho h.ready,
      fun hl => (h.langIs hl).past hP ha.both, hy⟩

/-- Another integer at `lang`. -/
theorem Outs.lang {init : Achates.M Unit} {mb mb' : Mem} {lang flags : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {a c : I32} {x : U32}
    (h : Outs init mb lang flags v s a x) (hA : OutsApart init lang flags v)
    (hc : CellIs mb' lang c) (hP : Past mb mb' lang 4) : Outs init mb' lang flags v s c x :=
  ⟨h.text.past_store hP hA.langText hc.obj, hA.langStatic.ready hP hc.obj h.ready, fun _ => hc,
    fun hf => (h.flagIs hf).past hP (by
      have := hA.both
      cases lang <;> cases flags <;> try trivial
      simp only [ApartAt] at this ⊢
      show _ ∨ _ + ((4 : Nat) : Int) ≤ _ ∨ _
      omega)⟩

/-- The end of the function: the result, and what the port returns for the
two integers. -/
theorem Outs.left {init : Achates.M Unit} {m mb M : Mem} {n : Nat} {fr : List Slot}
    {lang flags : Ptr} {v r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {a : I32} {x : U32}
    {ps : List Ptr} {pa : Aeneas.Std.I32} {px : Aeneas.Std.U32}
    (h : Outs init mb lang flags v s a x)
    (hS : St (Wrote m n [(lang, 4), (flags, 4)] mb) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : IsBstrOrNull mb r y) (ha : (⟨pa.bv⟩ : I32) = a)
    (hx : (⟨px.bv⟩ : U32) = x) :
    Left ps (fun r m' (y : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.U32) =>
      UnchangedIn m m' [(lang, 4), (flags, 4)] ∧ IsBstrOrNull m' r y.1 ∧
        IntOutIs m' lang I32 ⟨y.2.1.bv⟩ ∧ IntOutIs m' flags U32 ⟨y.2.2.bv⟩) r M
      (.ok (y, pa, px)) := by
  subst ha hx
  exact hS.left_wrote hps rfl fun M' hF hU => ⟨unchangedIn_unchanged hF hU,
    hr.frame (unchanged_frame hU), fun hl => (h.langIs hl).out hU (Loop.decode_encode_sint (by decide) _) (by decide),
    fun hf => (h.flagIs hf).out hU (Loop.decode_encode_uint (by decide) _) (by decide)⟩

/-- The function's memory at the head of its loop: its locals with the
name's view, and `x` at the pointer it stores flags through, which is
`flags` or a local that stands in for it. -/
def GuessMem (init : Achates.M Unit) (m : Mem) (lang flags : Ptr) (v : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : U32) (M : Mem) : Prop :=
  ∃ mb, St (Wrote m 7 [(lang, 4), (flags, 4)] mb) m.blocks.size [aggS v, rawS 16 8, rawS 16 8,
      cellS (flags = .null) U32 x, rawS 16 8, rawS 16 8, rawS 16 8] M ∧
    Outs init mb lang flags v s (SInt.ofInt 32 (-1)) x

theorem IsBstr.region_at {mb : Mem} {v : Agg} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr mb v s) (hp : Agg.get Ptr v 0 = .ok p) : Region mb p s.val := by
  obtain ⟨_, q, hq, _, hr⟩ := h
  rw [hp] at hq
  cases hq
  exact hr

/-! ## The scan -/

/-- C's length, position and suffixes in `x`, against the port's scan. -/
structure ScanIs (s : Aeneas.Std.Slice Aeneas.Std.U8) (len i suf : I32) (x : U32)
    (scan : rmpv_misc.language.LangScan) : Prop where
  eq : scan = ⟨i32 i, i32 len, i32 suf, ⟨x.bv⟩, false⟩
  low : 0 ≤ SInt.toInt len
  fit : SInt.toInt i + SInt.toInt len < s.val.length

/-- C's loop and the port's at the head of a round. -/
def ScanInv (G : U32 → Mem → Prop) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (x : Option Agg × I32 × I32 × I32) (M : Mem)
    (q : rmpv_misc.language.LangScan × Bool) : Prop :=
  q.2 = true ∧ x.1 = none ∧ ∃ fl, G fl M ∧ ScanIs s x.2.1 x.2.2.1 x.2.2.2 fl q.1

/-- After the loops: C returned `(bstr){0}` from its own and the port's says
that it failed, or neither did and both are at one place. -/
def ScanEnd (G : U32 → Mem → Prop) (s s0 : Aeneas.Std.Slice Aeneas.Std.U8)
    (x : Option Agg × I32 × I32 × I32) (M : Mem) (scan : rmpv_misc.language.LangScan) : Prop :=
  ∃ fl, G fl M ∧ ((∃ r, x.1 = some r ∧ NullBstr r s0 ∧ scan.failed = true ∧ scan.flags = ⟨fl.bv⟩) ∨
    x.1 = none ∧ ScanIs s x.2.1 x.2.2.1 x.2.2.2 fl scan)

/-- C's length and position after `c` letters were skipped. -/
def SkipIs (len i : I32) (x : I32 × I32) (q : Aeneas.Std.I32 × Aeneas.Std.I32) : Prop :=
  ∃ c : I32, q = (i32 x.2, i32 c) ∧ 0 ≤ SInt.toInt c ∧
    SInt.toInt x.1 = SInt.toInt len + SInt.toInt c ∧ SInt.toInt x.2 = SInt.toInt i - SInt.toInt c

theorem SkipIs.zero (len i : I32) : SkipIs len i (len, i) (i32 i, 0#i32) :=
  ⟨0, rfl, by decide, (Int.add_zero _).symm, (Int.sub_zero _).symm⟩

/-- One more letter. -/
theorem SkipIs.next {len i l1 i1 l2 i2 : I32} {q : Aeneas.Std.I32 × Aeneas.Std.I32}
    (h : SkipIs len i (l1, i1) q) (h0 : 0 ≤ SInt.toInt len) (hl : SInt.add l1 1 = .ok l2)
    (hi : SInt.sub i1 1 = .ok i2) :
    ∃ q', (q.2 + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok q'.2 ∧
      (q.1 - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok q'.1 ∧ q'.1 = i32 i2 ∧
      SkipIs len i (l2, i2) q' := by
  obtain ⟨c, rfl, hc, h1, h2⟩ := h
  dsimp only at h1 h2
  have e : SInt.toInt (1 : I32) = 1 := rfl
  obtain ⟨a1, a2, a3⟩ := sadd_int hl
  obtain ⟨b1, -, -⟩ := ssub_int hi
  rw [e] at a1 a3 b1
  obtain ⟨c2, hc2⟩ := i32_of_int (z := SInt.toInt c + 1) (by omega) (by omega)
  refine ⟨(i32 i2, i32 c2), i32_add (sadd_of_int (b := 1) hc2), i32_sub hi, rfl, c2, rfl,
    by omega, ?_, ?_⟩ <;> dsimp only <;> omega

/-- `i ≥ 0` for an `int`, in C and in the port. -/
theorem ge0_test (a : I32) : decide (a ≥ (0 : I32)) = true ↔ i32 a ≥ 0#i32 := by
  rw [decide_eq_true_iff]
  exact Iff.rfl

theorem ge0_int {a : I32} (h : i32 a ≥ 0#i32) : 0 ≤ SInt.toInt a := h

/-! ## The flags of a suffix -/

/-- One of C's rounds over the suffixes for the hearing impaired: `tag` is
`suffix`, or `next` tells. -/
def orTag (tag suffix : Aeneas.Std.Slice Aeneas.Std.U8) (next : Aeneas.Std.Result Bool) :
    Aeneas.Std.Result Bool :=
  Aeneas.Std.bind (rmpv_misc.bstr.bstrcasecmp0 tag suffix) fun i =>
    if i = 0#i32 then .ok true else next

/-- The suffixes for the hearing impaired, as the port has them. -/
def sdh : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [115#u8, 100#u8, 104#u8])
def hi : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [104#u8, 105#u8])
def cc : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.repeat 2#usize 99#u8)

/-- What is left of the port's test of `tag` after `n` rounds of C's loop
over those suffixes. -/
def hearingFrom (tag : Aeneas.Std.Slice Aeneas.Std.U8) : Nat → Aeneas.Std.Result Bool
  | 0 => orTag tag sdh (orTag tag hi (orTag tag cc (.ok false)))
  | 1 => orTag tag hi (orTag tag cc (.ok false))
  | 2 => orTag tag cc (.ok false)
  | _ => .ok false

theorem hearing (tag : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_misc.language.is_hearing_impaired_tag tag = hearingFrom tag 0 := by
  unfold rmpv_misc.language.is_hearing_impaired_tag hearingFrom orTag sdh hi cc
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have e : ∀ i : Aeneas.Std.I32, (.ok (decide (i = 0#i32)) : Aeneas.Std.Result Bool) =
      if i = 0#i32 then .ok true else .ok false := fun i => by split <;> simp [*]
  simp only [e]

/-- The flags that the tag at `scan.i` adds, the first part of the port's
step. -/
def flagsAt (nm : Aeneas.Std.Slice Aeneas.Std.U8) (d : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) : Aeneas.Std.Result Aeneas.Std.U32 := do
  if scan.i >= 0#i32
  then
    if scan.lang_length >= 2#i32
    then
      do
      let i ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize scan.i)
      let i1 ← Aeneas.Std.Slice.index_usize nm i
      if i1 = d
      then
        let i2 ← scan.i + 1#i32
        let i3 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i2)
        let i4 ← i2 + scan.lang_length
        let i5 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i4)
        let s ←
          Aeneas.Std.core.slice.index.Slice.index
            (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) nm
            { start := i3, «end» := i5 }
        rmpv_misc.language.suffix_flags s
      else .ok 0#u32
    else .ok 0#u32
  else .ok 0#u32

/-- The rest of the port's step, where the tag added `found`. -/
def scanOn (nm : Aeneas.Std.Slice Aeneas.Std.U8) (d : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) (found : Aeneas.Std.U32) :
    Aeneas.Std.Result (Bool × rmpv_misc.language.LangScan) := do
  let i ← Aeneas.Std.lift (scan.flags ||| found)
  if found != 0#u32
  then
    let i1 ← if d = 46#u8
               then .ok 1#i32
               else .ok 2#i32
    let i2 ← scan.i - i1
    .ok (true, { scan with i := i2, lang_length := 0#i32, flags := i })
  else
    let i1 ← scan.suffixes_length + 1#i32
    if scan.lang_length < i1
    then .ok (false, { scan with flags := i, failed := true })
    else
      let i2 ← scan.suffixes_length + 8#i32
      if scan.lang_length > i2
      then .ok (false, { scan with flags := i, failed := true })
      else
        if scan.i >= 0#i32
        then
          let i3 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize scan.i)
          let i4 ← Aeneas.Std.Slice.index_usize nm i3
          if i4 = 45#u8
          then
            let i5 ← scan.lang_length + 1#i32
            let i6 ← scan.i - 1#i32
            .ok (true,
              {
                scan
                  with
                  i := i6, lang_length := i5, suffixes_length := i5, flags := i
              })
          else .ok (false, { scan with flags := i })
        else .ok (false, { scan with flags := i })

theorem scan_step (nm : Aeneas.Std.Slice Aeneas.Std.U8) (d : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) : rmpv_misc.language.lang_scan_step nm d scan =
      Aeneas.Std.bind (flagsAt nm d scan) (scanOn nm d scan) := rfl

/-! ## The tag behind a delimiter -/

/-- Whether a tag of two letters or more ends at the delimiter at `i`. -/
def tagged (s : Aeneas.Std.Slice Aeneas.Std.U8) (e : Aeneas.Std.U8) (len i : I32) : Bool :=
  decide (0 ≤ SInt.toInt i ∧ 2 ≤ SInt.toInt len ∧ s.val[(SInt.toInt i).toNat]? = some e)

/-- The port's string of the `len` bytes behind position `i`. -/
theorem tag_slice {s : Aeneas.Std.Slice Aeneas.Std.U8} {len i : I32} (h0 : 0 ≤ SInt.toInt i)
    (hl : 0 ≤ SInt.toInt len) (hf : SInt.toInt i + SInt.toInt len < s.val.length)
    (hs : s.val.length < 2 ^ 31) :
    ∃ (i1 i2 : I32) (tag : Aeneas.Std.Slice Aeneas.Std.U8),
      (i32 i + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 i1) ∧
      (i32 i1 + i32 len : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 i2) ∧
      Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) s
        { start := Aeneas.Std.IScalar.hcast .Usize (i32 i1),
          «end» := Aeneas.Std.IScalar.hcast .Usize (i32 i2) } = .ok tag ∧
      tag.val = (s.val.drop ((SInt.toInt i).toNat + 1)).take (SInt.toInt len).toNat := by
  obtain ⟨i1, h1⟩ := i32_of_int (z := SInt.toInt i + 1) (by omega) (by omega)
  obtain ⟨i2, h2⟩ := i32_of_int (z := SInt.toInt i1 + SInt.toInt len) (by omega) (by omega)
  have e1 := hcast_index (n := i1) (by omega)
  have e2 := hcast_index (n := i2) (by omega)
  obtain ⟨tag, ht, hv⟩ := slice_range_ok s (Aeneas.Std.IScalar.hcast .Usize (i32 i1))
    (Aeneas.Std.IScalar.hcast .Usize (i32 i2)) (by omega) (by omega)
  refine ⟨i1, i2, tag, i32_add (sadd_of_int (b := 1) h1), i32_add (sadd_of_int h2), ht, ?_⟩
  rw [hv, e1, e2]
  congr 1
  · omega
  · congr 1
    omega

/-- The same bytes as C's view of them. -/
theorem tag_view {mb : Mem} {a v : Agg} {b : Nat} {o : Int}
    {s tag : Aeneas.Std.Slice Aeneas.Std.U8} {len i : I32} (ha : IsBstr mb a s)
    (hp : Agg.get Ptr a 0 = .ok (.obj b o)) (h0 : 0 ≤ SInt.toInt i) (hl : 0 ≤ SInt.toInt len)
    (hf : SInt.toInt i + SInt.toInt len < s.val.length)
    (ht : tag.val = (s.val.drop ((SInt.toInt i).toNat + 1)).take (SInt.toInt len).toNat)
    (hsz : v.bytes.size = 16) (hvp : Agg.get Ptr v 0 = .ok (.obj b (o + SInt.toInt i + 1)))
    (hvn : Agg.get U64 v 8 = .ok (SInt.toU 64 len)) : IsBstr mb v tag := by
  have hr := ha.region_at hp
  have hn : tag.length = (SInt.toInt len).toNat := by
    show tag.val.length = _
    rw [ht, List.length_take, List.length_drop]
    omega
  refine ⟨hsz, _, hvp, ?_, ?_⟩
  · rw [hvn, hn]
    exact congrArg _ (Loop.toU64_cI32 (i32 len) hl)
  · rw [ht]
    exact region_sub hr _ _ (by push_cast; omega) (by omega)

theorem flagsAt_eq {s : Aeneas.Std.Slice Aeneas.Std.U8} {e : Aeneas.Std.U8} {len i : I32}
    {suf : Aeneas.Std.I32} {fl : Aeneas.Std.U32} {f : Bool} (hl : 0 ≤ SInt.toInt len)
    (hf : SInt.toInt i + SInt.toInt len < s.val.length) (hs : s.val.length < 2 ^ 31) :
    (tagged s e len i = true ∧ ∃ tag : Aeneas.Std.Slice Aeneas.Std.U8,
      tag.val = (s.val.drop ((SInt.toInt i).toNat + 1)).take (SInt.toInt len).toNat ∧
      flagsAt s e ⟨i32 i, i32 len, suf, fl, f⟩ = rmpv_misc.language.suffix_flags tag) ∨
    (tagged s e len i = false ∧ flagsAt s e ⟨i32 i, i32 len, suf, fl, f⟩ = .ok 0#u32) := by
  unfold flagsAt tagged
  by_cases h0 : 0 ≤ SInt.toInt i
  · by_cases h2 : 2 ≤ SInt.toInt len
    · have hi : (SInt.toInt i).toNat < s.val.length := by omega
      have e0 : i32 i ≥ 0#i32 := h0
      have e2 : i32 len ≥ 2#i32 := h2
      simp only [e0, e2, ite_true, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        index_at (hcast_index h0) hi, h0, h2, true_and, List.getElem?_eq_getElem hi,
        Option.some.injEq]
      by_cases he : s.val[(SInt.toInt i).toNat] = e
      · obtain ⟨i1, i2, tag, h1, h3, h4, h5⟩ := tag_slice h0 hl hf hs
        refine .inl ⟨decide_eq_true he, tag, h5, ?_⟩
        simp only [he, ite_true, h1, h3, h4, Aeneas.Std.bind_ok]
      · refine .inr ⟨decide_eq_false he, ?_⟩
        simp only [he, ite_false]
    · have e2 : ¬ i32 len ≥ 2#i32 := h2
      refine .inr ⟨decide_eq_false fun h => h2 h.2.1, ?_⟩
      simp only [e2, ite_false, ite_self]
  · have e0 : ¬ i32 i ≥ 0#i32 := h0
    refine .inr ⟨decide_eq_false fun h => h0 h.1, ?_⟩
    simp only [e0, ite_false]

/-- C's test for it. -/
theorem tagged_byte {s : Aeneas.Std.Slice Aeneas.Std.U8} {d : I8} {e : Aeneas.Std.U8}
    {len i : I32} (hd : DelimIs d e) (h0 : 0 ≤ SInt.toInt i) (h2 : 2 ≤ SInt.toInt len)
    (hi : (SInt.toInt i).toNat < s.val.length) :
    (UInt.toS 32 (Loop.cU8 s.val[(SInt.toInt i).toNat]) == SInt.toS 32 d) = tagged s e len i := by
  unfold tagged
  rw [Bool.eq_iff_iff, hd.test, decide_eq_true_iff, List.getElem?_eq_getElem hi,
    Option.some.injEq]
  exact ⟨fun h => ⟨h0, h2, h⟩, fun h => h.2.2⟩

theorem tag_test {len i : I32} :
    (decide (i ≥ (0 : I32)) && decide (len ≥ (2 : I32))) = true ↔
      0 ≤ SInt.toInt i ∧ 2 ≤ SInt.toInt len := by
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact Iff.rfl

theorem not_tagged {s : Aeneas.Std.Slice Aeneas.Std.U8} {e : Aeneas.Std.U8} {len i : I32}
    (h : ¬ (0 ≤ SInt.toInt i ∧ 2 ≤ SInt.toInt len)) : tagged s e len i = false :=
  decide_eq_false fun h' => h ⟨h'.1, h'.2.1⟩

/-! ## The table of the suffixes -/

/-- Element `j` of an array at `t`, whose elements are pointers: C computes
its address and reads `p` there. -/
def ElemIs (M : Mem) (t : Ptr) (j : Nat) (p : Ptr) : Prop :=
  ∃ q, (Ptr.add t 8 (j : Int)).run M = .ok (q, M) ∧ (Mem.load Ptr q).run M = .ok (p, M)

theorem ElemIs.static {m0 m : Mem} {b j : Nat} {blk : Block} {p : Ptr}
    (h0 : m0.blocks[b]? = some blk) (hx : Extends m0 m) (hl : blk.live = true)
    (hsz : 8 * j + 8 ≤ blk.data.size) (hal : blk.align % 8 = 0)
    (hv : CVal.decode (blk.data.extract (8 * j) (8 * j + 8)) = .ok p) :
    ElemIs m (.obj b 0) j p := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp h0).1
  have hb : m.blocks[b]? = some blk := by
    rw [← h0, Array.getElem?_eq_getElem hlt]
    exact hx.2 b hlt
  have e : ((0 : Int) + (j : Int) * (8 : Nat)).toNat = 8 * j := by omega
  refine ⟨_, run_add hb hl (by omega) (by omega), run_load (α := Ptr) hb hl (by omega)
    (by show _ + ((8 : Nat) : Int) ≤ _; omega) (Or.inr ⟨by rw [e]; exact Nat.mul_mod_right 8 j, hal⟩) ?_⟩
  rw [e]
  exact hv

/-- C's table of the suffixes for the hearing impaired holds the port's. -/
def SufTable (M : Mem) (t : Ptr) : Prop :=
  (∃ p, ElemIs M t 0 p ∧ IsCStr M p sdh) ∧ (∃ p, ElemIs M t 1 p ∧ IsCStr M p hi) ∧
    ∃ p, ElemIs M t 2 p ∧ IsCStr M p cc

/-- One flag: added where `tag` is `suffix`. -/
def orFlag (tag suffix : Aeneas.Std.Slice Aeneas.Std.U8) (x f : Aeneas.Std.U32) :
    Aeneas.Std.Result Aeneas.Std.U32 :=
  Aeneas.Std.bind (rmpv_misc.bstr.bstrcasecmp0 tag suffix) fun i =>
    if i = 0#i32 then .ok (f ||| x) else .ok f

def forced : Aeneas.Std.Slice Aeneas.Std.U8 := Aeneas.Std.Array.to_slice
  (Aeneas.Std.Array.make 6#usize [102#u8, 111#u8, 114#u8, 99#u8, 101#u8, 100#u8])
def dflt : Aeneas.Std.Slice Aeneas.Std.U8 := Aeneas.Std.Array.to_slice
  (Aeneas.Std.Array.make 7#usize [100#u8, 101#u8, 102#u8, 97#u8, 117#u8, 108#u8, 116#u8])

theorem suffix_flags_eq (tag : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_misc.language.suffix_flags tag = Aeneas.Std.bind (hearingFrom tag 0) fun b =>
      Aeneas.Std.bind (orFlag tag forced 32#u32 (if b then 4#u32 else 0#u32)) fun f =>
        orFlag tag dflt 64#u32 f := by
  unfold rmpv_misc.language.suffix_flags orFlag forced dflt
  rw [hearing]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, rmpv_misc.language.TRACK_HEARING_IMPAIRED,
    rmpv_misc.language.TRACK_FORCED, rmpv_misc.language.TRACK_DEFAULT]
  congr 1
  funext b
  have h4 : (0#u32 ||| 4#u32 : Aeneas.Std.U32) = 4#u32 := rfl
  have s2 : (1#u32 <<< 2#i32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok 4#u32 := rfl
  have s5 : (1#u32 <<< 5#i32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok 32#u32 := rfl
  have s6 : (1#u32 <<< 6#i32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok 64#u32 := rfl
  cases b <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc,
      h4, s2, s5, s6]

end Equiv
