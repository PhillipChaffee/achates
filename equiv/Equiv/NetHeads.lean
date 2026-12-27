import Equiv.NetPort
import Equiv.NetSetup
import Equiv.Printf

/-!
# The headers and the timeout of `mp_setup_av_network_options`

The function puts its headers together in one string, which each line
replaces with a longer one (`Heading`), reads the options it was given
(`OptsIn`), and has the timeout's digits in its local buffer.
-/

namespace Equiv
open Achates

section
variable {dicts : Ptr → Dict → Prop} {m M M' : Mem} {p r : Ptr} {d d' : Dict} {lo hi hi' b : Nat}
  {t : List Aeneas.Std.U8} {init : Achates.M Unit}

/-- The empty allocation of the call at `m`. -/
abbrev tmpOf (m : Mem) : Ptr := .obj (m.blocks.size + 1) 0

/-- The memory while the headers are put together: the text so far, `t`, is
all that block `b` holds. -/
structure Heading (dicts : Ptr → Dict → Prop) (m : Mem) (p : Ptr) (d : Dict) (b : Nat)
    (t : List Aeneas.Std.U8) (M : Mem) : Prop where
  setup : Setup dicts m p d M
  lo : m.blocks.size + 2 ≤ b
  text : M.blocks[b]? = some
    { data := (List.map byte (t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc, parent := some (m.blocks.size + 1) }
  leaf : ∀ (i : Nat) (x : Block), M.blocks[i]? = some x → x.live = true → x.parent ≠ some b
  nz : NulFree t

/-- `talloc_strdup (temp, "")`. -/
theorem Setup.heading (h : Setup dicts m p d M) (hm : ParentsIn m) {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hs : s.val = []) (hq : IsCStr M q s) : ∃ M',
    (Talloc.ta_xstrdup (tmpOf m) q).run M = .ok (.obj M.blocks.size 0, M') ∧ Heading dicts m p d M.blocks.size [] M' ∧
      ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨b, o, rfl, -⟩ : ∃ b o, q = .obj b o ∧ True := by
    obtain ⟨b, o, _, rfl, -⟩ := hq
    exact ⟨b, o, rfl, trivial⟩
  unfold IsCStr at hq
  rw [hs] at hq
  have hrun := Regrow.run_ta_xstrdup (c := []) h.parent hq (by simp) (by decide)
  generalize hM : ({ M with blocks := M.blocks.push _ } : Mem) = M' at hrun
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [← hM]
    exact (Array.getElem?_push ..).trans (if_neg (by omega))
  have hnew : M'.blocks[M.blocks.size]? = some
      { data := (List.map byte ([] ++ [⟨0⟩])).toArray, align := 16, kind := .talloc, parent := some (m.blocks.size + 1) } := by
    rw [← hM]
    exact (Array.getElem?_push ..).trans (if_pos rfl)
  have hsz : M'.blocks.size = M.blocks.size + 1 := by rw [← hM]; exact Array.size_push ..
  have hS : Setup dicts m p d M' := h.grow ⟨by omega, fun i hi => (hold i hi).trans (Array.getElem?_eq_getElem hi)⟩
    fun i blk h1 h2 hb hl => by
      obtain rfl : i = M.blocks.size := by omega
      cases hnew.symm.trans hb
      exact ⟨rfl, rfl, .inl rfl⟩
  refine ⟨M', hrun, ⟨hS, h.size, hnew, fun i x hb hl hp => ?_, fun x hx => by cases hx⟩, hold⟩
  by_cases e : i < M.blocks.size
  · have := Tags.parentsIn_iff.mp (h.parents hm) i x _ ((hold i e).symm.trans hb) hl hp
    omega
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    obtain rfl : i = M.blocks.size := by omega
    cases hnew.symm.trans hb
    have := h.size
    have := Option.some.inj hp
    omega

theorem Heading.lt (h : Heading dicts m p d b t M) : b < M.blocks.size := (Array.getElem?_eq_some_iff.mp h.text).1

theorem Heading.drop (h : Heading dicts m p d b t M) (hs : StaticsReady init m) (hp : NotStatic init p) :
    StaticsReady init (dropped M b) := by
  obtain ⟨m0, h0, hz, he⟩ := h.setup.statics hs hp
  obtain ⟨m0', h0', hz', -⟩ := hs
  cases h0.symm.trans h0'
  have := h.lo
  refine ⟨m0, h0, by unfold dropped; rw [Array.size_modify]; exact hz, fun i hi => ?_⟩
  rw [Cookies.dropped_get (by omega)]
  exact he i hi

/-- One more line. -/
theorem Heading.append (h : Heading dicts m p d b t M) (hm : ParentsIn m) {f : Ptr → Ptr → List VArg → Achates.M Ptr}
    (hf : Contract.taAppend f) {fmt : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg}
    {u : List Aeneas.Std.U8} (hfmt : IsCStr (dropped M b) fmt s) (hsp : Contract.Spelled (dropped M b) s.val args u)
    (hu : u ≠ []) (hz : NulFree u) (hl : (t ++ u).length + 1 < Mem.allocLimit) : ∃ M',
    (f (.obj b 0) fmt args).run M = .ok (.obj M.blocks.size 0, M') ∧ Heading dicts m p d M.blocks.size (t ++ u) M' ∧
      ∀ i, i ≠ b → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  have hrun := hf M b _ t fmt s args u h.text rfl rfl rfl rfl h.nz h.leaf hfmt hsp hu hl
  have hlo := h.lo
  have hlt := h.lt
  have hwz : (dropped M b).blocks.size = M.blocks.size := Array.size_modify
  generalize hM : ({ dropped M b with blocks := (dropped M b).blocks.push _ } : Mem) = M' at hrun
  have hget : ∀ i, i ≠ b → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i h1 h2 => by
    rw [← hM]
    exact (Array.getElem?_push ..).trans ((if_neg (by omega)).trans (Cookies.dropped_get h1))
  have hdead : ∀ x, M'.blocks[b]? = some x → x.live = false := fun x hx => by
    rw [← hM] at hx
    replace hx := ((Array.getElem?_push ..).trans (if_neg (by omega))).symm.trans hx
    unfold dropped at hx
    rw [Array.getElem?_modify, if_pos rfl, h.text] at hx
    cases hx
    rfl
  have hnew : M'.blocks[M.blocks.size]? = some
      { data := (List.map byte (t ++ u ++ [⟨0⟩])).toArray, align := 16, kind := .talloc, parent := some (m.blocks.size + 1) } := by
    rw [← hM, ← hwz]
    exact (Array.getElem?_push ..).trans (if_pos rfl)
  have hsz : M'.blocks.size = M.blocks.size + 1 := by rw [← hM, ← hwz]; exact Array.size_push ..
  obtain ⟨bp, o, hp, hb0⟩ := h.setup.here
  have hS := h.setup
  refine ⟨M', hrun, ⟨⟨by omega, fun i hi => ?_, hS.dict.same hp (hget bp (by omega) (by omega)), hS.here,
    hS.buf.imp fun _ h => ⟨(hget _ (by omega) (by omega)).trans h.1, h.2⟩,
    hS.tmp.imp fun _ h => ⟨(hget _ (by omega) (by omega)).trans h.1, h.2⟩, fun i blk h1 h2 hb hl => ?_⟩, by omega, hnew,
    fun i x hb hl hq => ?_, fun x hx => (List.mem_append.mp hx).elim (h.nz x) (hz x)⟩, hget⟩
  · rw [hget i (by omega) (by omega)]
    exact hS.old i hi
  · by_cases e : i = b
    · subst e
      rw [hdead blk hb] at hl
      cases hl
    by_cases e1 : i = M.blocks.size
    · subst e1
      cases hnew.symm.trans hb
      exact ⟨rfl, rfl, .inl rfl⟩
    · have hb' := (hget i e (by omega)).symm.trans hb
      obtain ⟨g1, g2, g3⟩ := hS.kids i blk h1 (by omega) hb' hl
      refine ⟨g1, g2, g3.imp id ?_⟩
      rintro ⟨j, x, e2, e3, e4, e5, e6⟩
      have hj : j ≠ b := fun h' => h.leaf i blk hb' hl (by rw [e2, h'])
      exact ⟨j, x, e2, e3, by omega, (hget j hj e4).trans e5, e6⟩
  · by_cases e : i = b
    · subst e
      rw [hdead x hb] at hl
      cases hl
    by_cases e1 : i = M.blocks.size
    · subst e1
      cases hnew.symm.trans hb
      have := Option.some.inj hq
      omega
    · have hlt' := (Array.getElem?_eq_some_iff.mp hb).1
      have := Tags.parentsIn_iff.mp (hS.parents hm) i x _ ((hget i e (by omega)).symm.trans hb) hl hq
      omega

/-- The text is the C string at the block's start. -/
theorem Heading.region (h : Heading dicts m p d b t M) : Region M (.obj b 0) (t ++ [⟨0⟩]) := by
  refine ⟨_, _, _, rfl, h.text, rfl, Int.le_refl _, ?_, fun i hi => ?_⟩
  · simp
  · show (List.map byte (t ++ [⟨0⟩])).toArray[Int.toNat 0 + i]? = _
    rw [show Int.toNat 0 + i = i by simp, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl

theorem Heading.cstr {v : NetPort.Text} (h : Heading dicts m p d b v.val M) : IsCStr M (.obj b 0) v.slice := h.region

/-- The text's length, as `strlen` has it. -/
theorem Heading.strlen (h : Heading dicts m p d b t M) :
    (Libc.strlen (.obj b 0)).run M = .ok (UInt.ofNat 64 t.length, M) := by
  refine run_strlen ⟨h.region, fun x hx => ?_⟩
  exact Loop.cnt_nz t x (by rw [NetPort.cnt_whole h.nz]; exact hx)

/-! ## The world of the call -/

/-- The memory of `mp_setup_av_network_options` once it has its options: `o`
at `q`, in blocks before `hi`. -/
structure Net (dicts : Ptr → Dict → Prop) (m : Mem) (p : Ptr) (hi : Nat) (q : Ptr)
    (o : rmpv_stream.network.MpNetworkOpts) (d : Dict) (M : Mem) : Prop where
  setup : Setup dicts m p d M
  opts : OptsIn (m.blocks.size + 2) hi M q o
  le : hi ≤ M.blocks.size

variable {q : Ptr} {o : rmpv_stream.network.MpNetworkOpts}

theorem Net.start (h : Setup dicts m p d M) (hU : Host.KeptBlocks M M') (hT : Host.NewTree M M' (tmpOf m) q)
    (ho : NetOptsAt (From M.blocks.size) M' q o) : Net dicts m p M'.blocks.size q o d M' :=
  ⟨h.tree hU hT, (OptsIn.made hT ho).keep h.size (Nat.le_refl _) fun _ _ _ _ => rfl, Nat.le_refl _⟩

/-- Another memory with the same blocks from the function's own on. -/
theorem Net.next (h : Net dicts m p hi q o d M) (hS : Setup dicts m p d' M') (hz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i, m.blocks.size + 2 ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) : Net dicts m p hi q o d' M' :=
  ⟨hS, h.opts.keep (Nat.le_refl _) (Nat.le_refl _) fun i h1 h2 _ => hs i h1 h2, Nat.le_trans h.le hz⟩

theorem Net.put (h : Net dicts m p hi q o d M) (hP : DictPut dicts M M' p d') : Net dicts m p hi q o d' M' := by
  obtain ⟨h1, h2⟩ := h.setup.put hP
  have := h.le
  exact h.next h1 hP.1.1 fun i h3 h4 => h2 i (by omega) (by omega)

theorem Net.kept (h : Net dicts m p hi q o d M) (hU : Host.KeptBlocks M M') (hS : Setup dicts m p d M') :
    Net dicts m p hi q o d M' := by
  have := h.le
  exact h.next hS hU.1 fun i _ h4 => (hU.2 i (by omega)).trans (Array.getElem?_eq_getElem (by omega)).symm

theorem Net.tree (h : Net dicts m p hi q o d M) (hU : Host.KeptBlocks M M') (hT : Host.NewTree M M' (tmpOf m) r) :
    Net dicts m p hi q o d M' := h.kept hU (h.setup.tree hU hT)

theorem Net.quiet (h : Net dicts m p hi q o d M) (hU : Unchanged M M') : Net dicts m p hi q o d M' :=
  h.kept ⟨hU.1, hU.2.1⟩ (h.setup.quiet hU)

theorem Net.grown (h : Net dicts m p hi q o d M) (hG : Grown M M' (tmpOf m))
    (hd : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → blk.dtor = none) :
    Net dicts m p hi q o d M' := h.kept ⟨hG.1, hG.2.1⟩ (h.setup.grown hG hd)

theorem Net.filled (h : Net dicts m p hi q o d M) (hU : UnchangedIn M M' [(.obj m.blocks.size 0, 80)]) :
    Net dicts m p hi q o d M' := by
  obtain ⟨h1, h2⟩ := h.setup.filled hU
  have := h.le
  exact h.next h1 hU.1 fun i h3 h4 => h2 i (by omega) (by omega)

/-- The buffer, before the digits are written there. -/
theorem Net.undefine (h : Net dicts m p hi q o d M) : ∃ M',
    (Mem.undefine (.obj m.blocks.size 0) 80).run M = .ok ((), M') ∧ Net dicts m p hi q o d M' ∧
      AccessOk M' m.blocks.size 0 80 1 true := by
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, h7⟩ := h.setup.buf
  have ha : AccessOk M m.blocks.size 0 (Array.replicate 80 MByte.undef).size 1 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨h1, Int.le_refl _, by simp [h5], fun _ => h3, .inl (Nat.le_refl _)⟩
  have hU : UnchangedIn M (wr M m.blocks.size 0 (Array.replicate 80 .undef)) [(.obj m.blocks.size 0, 80)] :=
    unchangedIn_wr_of (unchangedIn_refl M _) (by simp [Covers])
  have hw : (Mem.undefine (.obj m.blocks.size 0) 80).run M = .ok ((), wr M m.blocks.size 0 (Array.replicate 80 .undef)) := by
    unfold Mem.undefine Mem.fill
    exact s_storeBytes ha
  refine ⟨_, hw, h.filled hU, ?_⟩
  have := accessOk_past hU ha
  simpa using this

/-- A string of the options. -/
theorem opt_read {K : Nat → Prop} {c : Nat} {k : Int} {v : Option NetPort.Text}
    (h : ∃ q, FieldIs M (.obj c 0) k Ptr q ∧ OptStrIn K M q v) : ∃ q,
    (Ptr.add (.obj c 0) 1 k).run M = .ok (.obj c k, M) ∧
      (Mem.load Ptr (.obj c k)).run M = .ok (q, M) ∧
      ((v = none ∧ q = .null) ∨ ∃ s, v = some s ∧ q ≠ .null ∧ StrIn K M q s.slice) := by
  obtain ⟨q, h1, h2⟩ := h
  have := Tree.FieldIs.runs h1
  rw [Int.zero_add] at this
  refine ⟨q, this.1, this.2, ?_⟩
  cases v with
  | none => exact .inl ⟨rfl, h2⟩
  | some s =>
    obtain ⟨b, o, rfl, h3⟩ := h2
    exact .inr ⟨s, rfl, Ptr.noConfusion, _, _, rfl, h3⟩

theorem field_read {α : Type} [CVal α] {c : Nat} {k : Int} {v : α} (h : FieldIs M (.obj c 0) k α v) :
    (Ptr.add (.obj c 0) 1 k).run M = .ok (.obj c k, M) ∧
      (Mem.load α (.obj c k)).run M = .ok (v, M) := by
  have := Tree.FieldIs.runs h
  rwa [Int.zero_add] at this

/-! ## The lines -/

theorem spelled_plain {fmt args : List _} {t u : List Aeneas.Std.U8} (h : Contract.Spelled M fmt args t)
    (hu : ∀ x ∈ u, x ≠ 0#u8 ∧ x ≠ 37#u8) : Contract.Spelled M (u ++ fmt) args (u ++ t) := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    have := hu a (List.mem_cons_self ..)
    exact .plain this.1 this.2 (ih fun x hx => hu x (List.mem_cons_of_mem _ hx))

theorem spelled_text {ty : String} {s : NetPort.Text} (hs : IsCStr M q s.slice) (hz : NulFree s.val) :
    Contract.Spelled M NetPort.fLine.val [.ptr ty q] (s.val ++ [13#u8, 10#u8]) := by
  have h1 : Contract.Spelled M ([13#u8, 10#u8] ++ []) [] ([13#u8, 10#u8] ++ []) :=
    spelled_plain .nil (by decide)
  have h2 := Contract.Spelled.str (ty := ty) hs h1
  rw [PrintPort.cut_whole, show Loop.cnt s.slice.val = s.val from NetPort.cnt_whole hz] at h2
  rw [show NetPort.fLine.val = _ from Cookies.lit_val _ _]
  exact h2

theorem refLine_some (s : NetPort.Text) : NetPort.refLine (some s) =
    [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8] ++ (s.val ++ [13#u8, 10#u8]) := by
  show NetPort.kReferer.val ++ s.val ++ NetPort.kEnd.val = _
  rw [NetPort.kReferer_val, NetPort.kEnd_val, List.append_assoc]

theorem spelled_ref {ty : String} {s : NetPort.Text} (hs : IsCStr M q s.slice) (hz : NulFree s.val) :
    Contract.Spelled M NetPort.fReferer.val [.ptr ty q] (NetPort.refLine (some s)) := by
  have h1 := spelled_plain (u := [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8])
    (spelled_text (ty := ty) hs hz) (by decide)
  rw [show NetPort.fLine.val = _ from Cookies.lit_val _ _] at h1
  rw [show NetPort.fReferer.val = _ from Cookies.lit_val _ _, refLine_some]
  exact h1

theorem line_nz {s : NetPort.Text} (hz : NulFree s.val) : NulFree (s.val ++ [13#u8, 10#u8]) := fun x hx =>
  (List.mem_append.mp hx).elim (hz x) ((by decide : ∀ x ∈ [13#u8, 10#u8], x ≠ 0#u8) x)

theorem refLine_nz {s : NetPort.Text} (hz : NulFree s.val) : NulFree (NetPort.refLine (some s)) := by
  rw [refLine_some]
  exact fun x hx => (List.mem_append.mp hx).elim
    ((by decide : ∀ x ∈ [82#u8, 101#u8, 102#u8, 101#u8, 114#u8, 101#u8, 114#u8, 58#u8, 32#u8], x ≠ 0#u8) x) (line_nz hz x)

/-- The memory while the headers are put together. -/
structure Lines (dicts : Ptr → Dict → Prop) (m : Mem) (p : Ptr) (hi : Nat) (q : Ptr)
    (o : rmpv_stream.network.MpNetworkOpts) (d : Dict) (b : Nat) (t : List Aeneas.Std.U8) (M : Mem) : Prop where
  net : Net dicts m p hi q o d M
  head : Heading dicts m p d b t M
  apart : hi ≤ b

theorem Net.lines (h : Net dicts m p hi q o d M) (hm : ParentsIn m) {e : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hs : s.val = []) (hq : IsCStr M e s) : ∃ M',
    (Talloc.ta_xstrdup (tmpOf m) e).run M = .ok (.obj M.blocks.size 0, M') ∧
      Lines dicts m p hi q o d M.blocks.size [] M' := by
  obtain ⟨M', h1, h2, h3⟩ := h.setup.heading hm hs hq
  have := h.le
  have hz : M.blocks.size < M'.blocks.size := h2.lt
  exact ⟨M', h1, h.next h2.setup (by omega) fun i _ h4 => h3 i (by omega), h2, this⟩

/-- One more line: `ta_talloc_asprintf_append (headers, fmt, text)`. -/
theorem Lines.append (h : Lines dicts m p hi q o d b t M) (hm : ParentsIn m) {f : Ptr → Ptr → List VArg → Achates.M Ptr}
    (hf : Contract.taAppend f) {fmt e : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {ty : String} {v : NetPort.Text}
    {u : List Aeneas.Std.U8} (hfmt : IsCStr (dropped M b) fmt s) (he : StrIn (Mid (m.blocks.size + 2) hi) M e v.slice)
    (hsp : ∀ M, IsCStr M e v.slice → Contract.Spelled M s.val [.ptr ty e] u)
    (hu : u ≠ []) (hz : NulFree u) (hl : (t ++ u).length + 1 < Mem.allocLimit) : ∃ M',
    (f (.obj b 0) fmt [.ptr ty e]).run M = .ok (.obj M.blocks.size 0, M') ∧
      Lines dicts m p hi q o d M.blocks.size (t ++ u) M' ∧
      ∀ i, i < hi → M'.blocks[i]? = M.blocks[i]? := by
  have ha := h.apart
  have hle := h.net.le
  have he' : StrIn (fun _ => True) (dropped M b) e v.slice := he.keep (fun _ _ _ => trivial) fun i h1 _ =>
    Cookies.dropped_get (by have := h1.2; omega)
  obtain ⟨_, _, -, -, h3, -⟩ := he'
  obtain ⟨M', h1, h2, h4⟩ := h.head.append hm hf hfmt (hsp _ h3) hu hz hl
  have hz' : M.blocks.size < M'.blocks.size := h2.lt
  exact ⟨M', h1, ⟨h.net.next h2.setup (by omega) fun i _ h5 => h4 i (by omega) (by omega), h2, hle⟩,
    fun i h5 => h4 i (by omega) (by omega)⟩

theorem toS64_undef (x : F64) : ∀ e, F64.toS 64 x = .error e → Undefined e := by
  intro e h
  unfold F64.toS at h
  dsimp only at h
  rw [if_neg (by decide)] at h
  split at h
  · cases h
    trivial
  · cases h

theorem ofS32 (x : I32) : ∃ z, F64.ofS x = .ok z := by
  unfold F64.ofS
  rw [if_neg (by decide)]
  exact ⟨_, rfl⟩

end

end Equiv
