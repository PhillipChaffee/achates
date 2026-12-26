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

/-- The members of the tuples in the goal, with its `have`s as they are. -/
macro "sim_proj" : tactic =>
  `(tactic| dsimp (config := { zeta := false, zetaHave := false }) only)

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

/-- The elements `l` of a static array, by the array's bytes. -/
theorem ElemIs.table {m0 m : Mem} {b : Nat} {blk : Block} {l : List (Nat × Ptr)}
    (h0 : m0.blocks[b]? = some blk) (hx : Extends m0 m)
    (h : (blk.live = true ∧ blk.align % 8 = 0) ∧ ∀ x ∈ l, 8 * x.1 + 8 ≤ blk.data.size ∧
      CVal.decode (blk.data.extract (8 * x.1) (8 * x.1 + 8)) = .ok x.2) :
    ∀ j p, (j, p) ∈ l → ElemIs m (.obj b 0) j p := fun j p hj =>
  .static h0 hx h.1.1 (h.2 _ hj).1 h.1.2 (h.2 _ hj).2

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

/-- What the function reads of its static objects. -/
structure LangStatics (M : Mem) (t f d : Ptr) : Prop where
  table : SufTable M t
  forced : IsCStr M f forced
  dflt : IsCStr M d dflt

/-! ## The loop over the suffixes -/

/-- The function's memory where `tag` holds the tag at `p`. -/
def TagMem (init : Achates.M Unit) (m : Mem) (lang flags : Ptr) (v : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (p : Ptr) (len : U64) (x : U32) (M : Mem) : Prop :=
  ∃ mb, St (Wrote m 7 [(lang, 4), (flags, 4)] mb) m.blocks.size [aggS v, bstrS (some p) (some len),
      rawS 16 8, cellS (flags = .null) U32 x, rawS 16 8, rawS 16 8, rawS 16 8] M ∧
    Outs init mb lang flags v s (SInt.ofInt 32 (-1)) x

theorem TagMem.done {init : Achates.M Unit} {m M : Mem} {lang flags p : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {len : U64} {x : U32}
    (h : TagMem init m lang flags v s p len x M) : GuessMem init m lang flags v s x M := by
  obtain ⟨mb, hS, hO⟩ := h
  exact ⟨mb, hS.forget (j := 1) rfl, hO⟩

/-- The local `tag`, read whole and as its two members again. -/
theorem TagMem.load {init : Achates.M Unit} {m M : Mem} {lang flags p : Ptr} {a : Agg}
    {s tag : Aeneas.Std.Slice Aeneas.Std.U8} {len : U64} {x : U32}
    (h : TagMem init m lang flags a s p len x M)
    (ht : ∀ (mb : Mem) (v : Agg), IsBstr mb a s → v.bytes.size = 16 → Agg.get Ptr v 0 = .ok p →
      Agg.get U64 v 8 = .ok len → IsBstr mb v tag) :
    ∃ v M', (Mem.loadAgg (.obj (m.blocks.size + 1) 0) 16 8).run M = .ok (v, M') ∧
      TagMem init m lang flags a s p len x M' ∧ IsBstr M' v tag := by
  obtain ⟨mb, hS, hO⟩ := h
  obtain ⟨v, M', hr, hS', hsz, hp, hn⟩ := hS.loadAgg_bstr (j := 1) rfl
  refine ⟨v, M', hr, ⟨mb, ?_, hO⟩, hS'.bstr (ht mb v hO.text hsz hp hn)⟩
  exact hS'.retype (j := 1) rfl fun _ _ ⟨hl, hro, hal, hs, he⟩ => ⟨hl, hro, hal, hs,
    fun _ h => by cases h; rw [he]; exact hp, fun _ h => by cases h; rw [he]; exact hn⟩

theorem TagMem.call {init : Achates.M Unit} {m M M' : Mem} {lang flags p : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {len : U64} {x : U32}
    (h : TagMem init m lang flags v s p len x M) (hU : Unchanged M M') :
    TagMem init m lang flags v s p len x M' := by
  obtain ⟨mb, hS, hO⟩ := h
  exact ⟨mb, hS.call hU, hO⟩

theorem TagMem.ready {init : Achates.M Unit} {m M : Mem} {lang flags p : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {len : U64} {x : U32}
    (h : TagMem init m lang flags v s p len x M) : StaticsReady init M := by
  obtain ⟨mb, hS, hO⟩ := h
  exact hS.statics hO.ready

/-- `*f |= y`. -/
theorem TagMem.flag {init : Achates.M Unit} {m M : Mem} {lang flags p f : Ptr} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {len : U64} {x : U32}
    (h : TagMem init m lang flags v s p len x M) (hA : OutsApart init lang flags v)
    (hf : f = if flags = .null then .obj (m.blocks.size + 3) 0 else flags) :
    (Mem.load U32 f).run M = .ok (x, M) ∧ ∀ y : U32, ∃ M', (Mem.store f y).run M = .ok ((), M') ∧
      TagMem init m lang flags v s p len y M' := by
  obtain ⟨mb, hS, hO⟩ := h
  refine ⟨hS.load_cell (j := 3) rfl rfl hf hO.flagIs (Loop.decode_encode_uint (by decide) _),
    fun y => ?_⟩
  obtain ⟨M', mb', hr, hS', hc, hP⟩ := hS.store_cell (j := 3) y rfl rfl rfl hf hO.flagIs
    (fun _ => CStr.size_encode_uint _) (List.Mem.tail _ (List.Mem.head _))
    (Loop.decode_encode_uint (by decide) _) rfl
  exact ⟨M', hr, mb', hS', hO.flag hA hc hP⟩

/-- `matched` and the flags after some of the tests, against the port's
flags so far. -/
def FlagsIs (x : U32) (matched : Bool) (y : U32) (found : Aeneas.Std.U32) : Prop :=
  matched = (found != 0#u32) ∧ y = UInt.bor x ⟨found.bv⟩

/-- The byte after position `i` of a view. -/
theorem St.add_next {W : Mem → Prop} {m M : Mem} {k : Nat} {fr : List Slot} [Quiet W m]
    (hS : St W k fr M) {b : Nat} {o i : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (h0 : 0 ≤ i) (h1 : i < bs.length) :
    (Ptr.add (.obj b (o + i)) 1 (SInt.toInt (1 : I32))).run M = .ok (.obj b (o + i + 1), M) := by
  have hd := Loop.region_drop hr i.toNat (by omega)
  have e : o + (i.toNat : Int) = o + i := by omega
  rw [e] at hd
  exact hS.add_view hd (i := 1) (by decide) (by rw [List.length_drop]; omega)

/-- Round `j` of C's loop over the suffixes, against the port's test. -/
theorem SufTable.round {M : Mem} {t : Ptr} (h : SufTable M t)
    (tag : Aeneas.Std.Slice Aeneas.Std.U8) {j : Nat} (hj : j < 3) :
    ∃ p s, ElemIs M t j p ∧ IsCStr M p s ∧
      hearingFrom tag j = orTag tag s (hearingFrom tag (j + 1)) := by
  obtain ⟨⟨p0, h0, s0⟩, ⟨p1, h1, s1⟩, p2, h2, s2⟩ := h
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact ⟨p0, _, h0, s0, rfl⟩
  · exact ⟨p1, _, h1, s1, rfl⟩
  · exact ⟨p2, _, h2, s2, rfl⟩

theorem suf_test {n : I32} {j : Nat} (h : SInt.toInt n = j) :
    (!decide (SInt.toU 64 n < (3 : U64))) = true ↔ ¬ j < 3 := by
  have h1 : SInt.toU 64 n = UInt.ofNat 64 (SInt.toInt n).toNat :=
    Loop.toU64_cI32 (i32 n) (by show 0 ≤ SInt.toInt n; omega)
  have hb := (i32 n).hmax
  have h4 : (i32 n).val = SInt.toInt n := rfl
  simp only [Aeneas.Std.IScalarTy.numBits] at hb
  rw [Bool.not_eq_true', decide_eq_false_iff_not, h1]
  refine not_congr ?_
  show (UInt.ofNat 64 (SInt.toInt n).toNat).toNat < 3 ↔ _
  rw [uint64_toNat (by omega)]
  omega

theorem bor_zero (x : U32) : x = UInt.bor x ⟨(0#u32 : Aeneas.Std.U32).bv⟩ := by
  cases x with
  | mk x => exact congrArg UInt.mk (BitVec.or_zero (x := x)).symm

theorem FlagsIs.none (x : U32) : FlagsIs x false x 0#u32 := ⟨rfl, bor_zero x⟩

/-- C's loop over the suffixes at the head of round `j`. -/
def SufInv (G : U32 → Mem → Prop) (x : U32) (s : Bool × I32) (M : Mem) (j : Nat) : Prop :=
  j ≤ 3 ∧ s.1 = false ∧ SInt.toInt s.2 = j ∧ G x M

/-- After that loop, where the port's test gave `b`. -/
def SufEnd (G : U32 → Mem → Prop) (x : U32) (s : Bool × I32) (M : Mem) (b : Bool) : Prop :=
  ∃ y, FlagsIs x s.1 y (if b = true then 4#u32 else 0#u32) ∧ G y M

/-- `!(r != 0)`, the result of a comparison that is 0. -/
theorem same_test (r : I32) : (!(r != (0 : I32))) = true ↔ i32 r = 0#i32 := by
  rw [Bool.not_eq_true', bne_eq_false_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    cases r
    exact congrArg SInt.mk (congrArg Aeneas.Std.IScalar.bv h)

theorem same_test' (r : I32) : ¬ (!(r != (0 : I32))) = true ↔ ¬ i32 r = 0#i32 :=
  not_congr (same_test r)

/-- `*f |= y` against the port's flags. -/
theorem FlagsIs.add {x y : U32} {b : Bool} {found c : Aeneas.Std.U32} (h : FlagsIs x b y found)
    (hc : c.bv ≠ 0#32) : FlagsIs x true (UInt.bor y ⟨c.bv⟩) (found ||| c) := by
  obtain ⟨-, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · refine (bne_iff_ne.mpr fun h0 => hc ?_).symm
    have h1 : found.bv ||| c.bv = 0#32 := congrArg Aeneas.Std.UScalar.bv h0
    exact (BitVec.or_eq_zero_iff.mp h1).2
  · exact congrArg UInt.mk (BitVec.or_assoc _ _ _)

theorem FlagsIs.zero {x y : U32} {b : Bool} {found : Aeneas.Std.U32} (h : FlagsIs x b y found)
    (hb : b = false) : found = 0#u32 ∧ y = x := by
  obtain ⟨rfl, rfl⟩ := h
  obtain rfl : found = 0#u32 := by
    rw [bne_eq_false_iff_eq] at hb
    exact hb
  exact ⟨rfl, (bor_zero x).symm⟩

theorem DelimIs.dot_test {d : I8} {e : Aeneas.Std.U8} (h : DelimIs d e) :
    (SInt.toS 32 d != (46 : I32)) = true ↔ ¬ e = 46#u8 := by
  have h1 := h.ne_test 46#u8
  have h2 : (UInt.toS 32 (Loop.cU8 46#u8)) = (46 : I32) := rfl
  rw [h2] at h1
  rw [bne_comm, h1]
  exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- The port's step where the tag added a flag. -/
theorem scanOn_found {s : Aeneas.Std.Slice Aeneas.Std.U8} {d : I8} {e : Aeneas.Std.U8}
    {i i2 : I32} {len suf : Aeneas.Std.I32} {x y : U32} {found : Aeneas.Std.U32} {b f : Bool}
    (hd : DelimIs d e) (hF : FlagsIs x b y found) (hb : b = true)
    (hi : SInt.sub i (if (SInt.toS 32 d != (46 : I32)) = true then 2 else 1) = .ok i2) :
    scanOn s e ⟨i32 i, len, suf, ⟨x.bv⟩, f⟩ found =
      .ok (true, ⟨i32 i2, 0#i32, suf, ⟨y.bv⟩, f⟩) := by
  obtain ⟨rfl, rfl⟩ := hF
  unfold scanOn
  by_cases he : e = 46#u8
  · rw [ite_eq_right (fun h => hd.dot_test.mp h he)] at hi
    have h1 : (i32 i - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 i2) := i32_sub hi
    simp only [hb, he, ite_true, Aeneas.Std.lift, Aeneas.Std.bind_ok, h1]
    rfl
  · rw [ite_eq_left (hd.dot_test.mpr he)] at hi
    have h1 : (i32 i - 2#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 i2) := i32_sub hi
    simp only [hb, he, ite_true, ite_false, Aeneas.Std.lift, Aeneas.Std.bind_ok, h1]
    rfl

theorem sub_less {i i2 : I32} {p : Prop} [Decidable p]
    (h : SInt.sub i (if p then 2 else 1) = .ok i2) : SInt.toInt i2 < SInt.toInt i := by
  have h1 : SInt.toInt (1 : I32) = 1 := rfl
  have h2 : SInt.toInt (2 : I32) = 2 := rfl
  have h3 := (ssub_int h).1
  split at h3 <;> omega

/-! ## Behind a tag that is no flag -/

theorem not_lt_test (a b : I32) : (!decide (a < b)) = true ↔ ¬ i32 a < i32 b := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

theorem gt_test (a b : I32) : decide (a > b) = decide (i32 a > i32 b) := rfl

/-- The end of the port's step: at a `-` it goes round again. -/
def dashAt (nm : Aeneas.Std.Slice Aeneas.Std.U8) (scan : rmpv_misc.language.LangScan) :
    Aeneas.Std.Result (Bool × rmpv_misc.language.LangScan) := do
  if scan.i >= 0#i32
  then
    let i3 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize scan.i)
    let i4 ← Aeneas.Std.Slice.index_usize nm i3
    if i4 = 45#u8
    then
      let i5 ← scan.lang_length + 1#i32
      let i6 ← scan.i - 1#i32
      .ok (true, { scan with i := i6, lang_length := i5, suffixes_length := i5 })
    else .ok (false, scan)
  else .ok (false, scan)

theorem scanOn_zero (nm : Aeneas.Std.Slice Aeneas.Std.U8) (e : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) : scanOn nm e scan 0#u32 =
      Aeneas.Std.bind (scan.suffixes_length + 1#i32) fun i1 =>
        if scan.lang_length < i1 then .ok (false, { scan with failed := true })
        else Aeneas.Std.bind (scan.suffixes_length + 8#i32) fun i2 =>
          if scan.lang_length > i2 then .ok (false, { scan with failed := true })
          else dashAt nm scan := by
  have h0 : (scan.flags ||| 0#u32) = scan.flags := by
    apply Aeneas.Std.UScalar.eq_of_val_eq
    exact congrArg BitVec.toNat (BitVec.or_zero (x := scan.flags.bv))
  have h1 : (0#u32 != 0#u32) = false := rfl
  unfold scanOn dashAt
  simp only [h0, h1, Aeneas.Std.lift, Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false]

/-- Whether there is a `-` at position `i`. -/
def dashed (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : I32) : Bool :=
  decide (0 ≤ SInt.toInt i ∧ s.val[(SInt.toInt i).toNat]? = some 45#u8)

theorem dashed_byte {s : Aeneas.Std.Slice Aeneas.Std.U8} {i : I32} (h0 : 0 ≤ SInt.toInt i)
    (hi : (SInt.toInt i).toNat < s.val.length) :
    (UInt.toS 32 (Loop.cU8 s.val[(SInt.toInt i).toNat]) == (45 : I32)) = dashed s i := by
  unfold dashed
  rw [Bool.eq_iff_iff]
  refine (byte_eq_test _ 45#u8 45 rfl).trans ?_
  exact ⟨fun h => decide_eq_true ⟨h0, (List.getElem?_eq_getElem hi).trans (congrArg some h)⟩,
    fun h => Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (of_decide_eq_true h).2)⟩

theorem not_dashed {s : Aeneas.Std.Slice Aeneas.Std.U8} {i : I32} (h : ¬ i32 i ≥ 0#i32) :
    dashed s i = false := decide_eq_false fun h' => h h'.1

theorem dashAt_yes {s : Aeneas.Std.Slice Aeneas.Std.U8} {i i2 len l2 : I32}
    {suf : Aeneas.Std.I32} {x : Aeneas.Std.U32} {f : Bool} (h : dashed s i = true)
    (hi : (SInt.toInt i).toNat < s.val.length) (hl : SInt.add len 1 = .ok l2)
    (h2 : SInt.sub i 1 = .ok i2) :
    dashAt s ⟨i32 i, i32 len, suf, x, f⟩ = .ok (true, ⟨i32 i2, i32 l2, i32 l2, x, f⟩) := by
  obtain ⟨h0, hb⟩ := of_decide_eq_true h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hb
  have e0 : i32 i ≥ 0#i32 := h0
  have e1 : (i32 len + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 l2) := i32_add hl
  have e2 : (i32 i - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 i2) := i32_sub h2
  unfold dashAt
  simp only [e0, ite_true, Aeneas.Std.lift, Aeneas.Std.bind_ok, index_at (hcast_index h0) hi, hb,
    e1, e2]

theorem dashAt_no {s : Aeneas.Std.Slice Aeneas.Std.U8} {i : I32} {len suf : Aeneas.Std.I32}
    {x : Aeneas.Std.U32} {f : Bool} (h : dashed s i = false)
    (hi : SInt.toInt i < s.val.length) :
    dashAt s ⟨i32 i, len, suf, x, f⟩ = .ok (false, ⟨i32 i, len, suf, x, f⟩) := by
  unfold dashAt
  by_cases h0 : 0 ≤ SInt.toInt i
  · have hi' : (SInt.toInt i).toNat < s.val.length := by omega
    have hb : ¬ s.val[(SInt.toInt i).toNat] = 45#u8 := fun hb =>
      of_decide_eq_false h ⟨h0, by rw [List.getElem?_eq_getElem hi', hb]⟩
    have e0 : i32 i ≥ 0#i32 := h0
    simp only [e0, ite_true, Aeneas.Std.lift, Aeneas.Std.bind_ok, index_at (hcast_index h0) hi',
      hb, ite_false]
  · have e0 : ¬ i32 i ≥ 0#i32 := h0
    simp only [e0, ite_false]

theorem scan_stop (s : Aeneas.Std.Slice Aeneas.Std.U8) (e : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) :
    rmpv_misc.language.mp_guess_lang_from_filename_loop s e scan false = .ok scan := by
  rw [rmpv_misc.language.mp_guess_lang_from_filename_loop]
  simp only [Bool.false_eq_true, ite_false]

/-! ## The end of the name's scan -/

/-- What the port returns once it knows that there is a language. -/
def tagEnd (nm : Aeneas.Std.Slice Aeneas.Std.U8) (scan : rmpv_misc.language.LangScan) :
    Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.U32) := do
  let i9 ← scan.i + 1#i32
  let i11 ← i9 + scan.lang_length
  let s1 ← Aeneas.Std.core.slice.index.Slice.index
    (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) nm
    { start := Aeneas.Std.IScalar.hcast .Usize i9, «end» := Aeneas.Std.IScalar.hcast .Usize i11 }
  .ok (s1, scan.i, scan.flags)

/-- The port's test of the byte before the language. -/
def delimEnd (nm s0 : Aeneas.Std.Slice Aeneas.Std.U8) (e : Aeneas.Std.U8)
    (scan : rmpv_misc.language.LangScan) :
    Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.U32) := do
  if scan.i <= 0#i32 then .ok (s0, (-1)#i32, scan.flags)
  else
    let i8 ← Aeneas.Std.Slice.index_usize nm (Aeneas.Std.IScalar.hcast .Usize scan.i)
    if (i8 != e) = true then .ok (s0, (-1)#i32, scan.flags) else tagEnd nm scan

/-- Whether the name has no delimiter before position `i`'s tag. -/
def noDelim (s : Aeneas.Std.Slice Aeneas.Std.U8) (e : Aeneas.Std.U8) (i : I32) : Bool :=
  decide (¬ (0 < SInt.toInt i ∧ s.val[(SInt.toInt i).toNat]? = some e))

theorem noDelim_byte {s : Aeneas.Std.Slice Aeneas.Std.U8} {d : I8} {e : Aeneas.Std.U8}
    {i : I32} (hd : DelimIs d e) (h0 : 0 < SInt.toInt i)
    (hi : (SInt.toInt i).toNat < s.val.length) :
    (UInt.toS 32 (Loop.cU8 s.val[(SInt.toInt i).toNat]) != SInt.toS 32 d) = noDelim s e i := by
  unfold noDelim
  rw [Bool.eq_iff_iff, hd.ne_test, decide_eq_true_iff, List.getElem?_eq_getElem hi,
    Option.some.injEq]
  exact ⟨fun h h' => h h'.2, fun h h' => h ⟨h0, h'⟩⟩

theorem delimEnd_eq {s s0 : Aeneas.Std.Slice Aeneas.Std.U8} {e : Aeneas.Std.U8} {i : I32}
    {len suf : Aeneas.Std.I32} {x : Aeneas.Std.U32} {f : Bool}
    (hi : SInt.toInt i < s.val.length) : delimEnd s s0 e ⟨i32 i, len, suf, x, f⟩ =
      if noDelim s e i = true then .ok (s0, (-1)#i32, x) else tagEnd s ⟨i32 i, len, suf, x, f⟩ := by
  unfold delimEnd noDelim
  by_cases h0 : 0 < SInt.toInt i
  · have hi' : (SInt.toInt i).toNat < s.val.length := by omega
    have e0 : ¬ i32 i ≤ 0#i32 := Int.not_le.mpr h0
    simp only [e0, ite_false, index_at (hcast_index (Int.le_of_lt h0)) hi', Aeneas.Std.bind_ok,
      h0, true_and, List.getElem?_eq_getElem hi', Option.some.injEq, bne_iff_ne,
      decide_eq_true_eq]
  · have e0 : i32 i ≤ 0#i32 := Int.not_lt.mp h0
    simp only [e0, ite_true, h0, false_and, not_false_eq_true, decide_true]

theorem le0_test (a : I32) : decide (a ≤ (0 : I32)) = true ↔ ¬ 0 < SInt.toInt a := by
  rw [decide_eq_true_iff]
  exact Int.not_lt.symm

theorem CellIs.slot {mb : Mem} {p : Ptr} {x : I32} (h : CellIs mb p x) : IntSlot mb p 4 := by
  obtain ⟨b, o, rfl, ha, -⟩ := h
  exact .inr ⟨b, o, rfl, ha⟩

open Lean in
set_option hygiene false in
/-- `lang_statics h : t a b c f d from init`: what the function reads of its
static objects, in every memory they are ready in. `t` is the table of the
suffixes `a`, `b` and `c`, and `f` and `d` the two others. -/
macro "lang_statics " h:ident " : " t:ident a:ident b:ident c:ident f:ident d:ident
    &" from " i:ident : tactic =>
  `(tactic|
    have $h : ∀ M, Equiv.StaticsReady $i M → Equiv.LangStatics M $t $f $d := by
      clear * -
      as_aux_lemma =>
        intro M hst
        have he : ∀ j p, (j, p) ∈ [(0, $a), (1, $b), (2, $c)] → Equiv.ElemIs M $t j p := by
          clear * - hst
          obtain ⟨m0, h0, hx⟩ := id hst
          exact Equiv.ElemIs.table (Equiv.Eff.init (by eff_run) h0) hx (by decide +kernel)
        have h1 : Equiv.IsCStr M $a Equiv.sdh := by
          clear * - hst
          unfold Equiv.sdh
          static_region hst
        have h2 : Equiv.IsCStr M $b Equiv.hi := by
          clear * - hst
          unfold Equiv.hi
          static_region hst
        have h3 : Equiv.IsCStr M $c Equiv.cc := by
          clear * - hst
          unfold Equiv.cc
          static_region hst
        have h4 : Equiv.IsCStr M $f Equiv.forced := by
          clear * - hst
          unfold Equiv.forced
          static_region hst
        have h5 : Equiv.IsCStr M $d Equiv.dflt := by
          clear * - hst
          unfold Equiv.dflt
          static_region hst
        exact ⟨⟨⟨_, he 0 $a (List.Mem.head _), h1⟩,
          ⟨_, he 1 $b (List.Mem.tail _ (List.Mem.head _)), h2⟩,
          _, he 2 $c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), h3⟩, h4, h5⟩)

end Equiv
