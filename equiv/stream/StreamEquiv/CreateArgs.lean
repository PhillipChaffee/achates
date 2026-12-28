import StreamEquiv.CreateEnd
import Equiv.MatchPort

/-!
# `stream_create_with_args`

`CreateSpec` is what it does, and the contract the backends that open a
stream themselves take it by. The loop over `stream_list` asks one backend
after the other: a call that made no stream leaves only memory of the
world's (`Created.grown`), and one after it leaves what it would leave alone
(`Created.after`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- What mpv puts into `special_arg`: nothing where it leaves the choice of
the backend to the URL, and else what the backend it names takes. -/
def SpecialOk (a : stream_h.StreamOpenArgs) : Prop :=
  (a.sinfo = none → a.special_arg = .Null) ∧
    ∀ si I, a.sinfo = some si → backend.stream_info si = .ok I → SpecialFits I.open2 a

/-- A stream that was made allows partial reads just where the flags of the
open ask for them (`STREAM_ALLOW_PARTIAL_READ`): no backend changes it. -/
def PartialAs (flags : Aeneas.Std.I32) (o : Option stream_h.Stream) : Prop :=
  ∀ v, o = some v → v.allow_partial_read = (flags &&& 128#i32 != 0#i32)

/-- `f` makes a stream, or none, as the port's `g` does. -/
def CreateSpec {H : Type} (init : M Unit) (wd : World) (f : Nat → Ptr → Ptr → M I32)
    (g : H → stream_h.StreamOpenArgs →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Option stream_h.Stream) × H × stream_h.StreamOpenArgs)) : Prop :=
  ∀ (K : Nat → Prop) (G : List Nat) (m : Mem) (h : H) (rb : Nat) (ro : Int) (ap : Ptr) (a : stream_h.StreamOpenArgs),
    KeptIn init K m → ParentsIn m → AccessOk m rb ro 8 8 true → ¬ K rb → ArgsAt wd K G m rb ap a →
    (∀ si, a.sinfo = some si → FieldIs m ap 32 Ptr (infoPtr si)) → a.url.val.length < allocBound → SpecialOk a →
    Equal (fun r m' y => y.1.1 = i32 r ∧ (r = 1 ↔ y.1.2.isSome) ∧ ArgsBack a y.2.2 ∧
        Created init wd K G m rb ro m' y.1.2 ∧ PartialAs a.flags y.1.2)
      (fun fuel => f fuel ap (.obj rb ro)) m (g h a)

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {rb : Nat} {ro : Int}

theorem _root_.Equiv.Host.WorldGrown.trans (h : Host.WorldGrown m M) (h' : Host.WorldGrown M M') : Host.WorldGrown m M' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have hs : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [g2 i hi, Array.getElem?_eq_getElem hi]
  refine ⟨Nat.le_trans h1 g1, fun i hi => by rw [hs i (by omega), h2 i hi], fun i blk hi hb hl => ?_⟩
  by_cases hM : i < M.blocks.size
  · exact h3 i blk hi ((hs i hM).symm.trans hb) hl
  · exact g3 i blk (by omega) hb hl

theorem _root_.Equiv.Host.WorldGrown.same (h : Host.WorldGrown m M) {i : Nat} (hi : i < m.blocks.size) :
    M.blocks[i]? = m.blocks[i]? := by rw [h.2.1 i hi, Array.getElem?_eq_getElem hi]

/-- Memory of the world's is all that is new. -/
theorem moved_grown (h : Host.WorldGrown m M) (A : List Nat) (W : Nat → Nat → Prop) : ∃ A', Moved m M A A' W := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨A ++ (List.range M.blocks.size).filter (m.blocks.size ≤ ·), h1, fun i hi _ => ⟨_, h2 i hi, rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => ?_, fun i hi hn => (hn (List.mem_append_left _ hi)).elim, fun i hi hs hn => ?_, fun i hi hl => ?_,
    fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  · refine (List.mem_append.mp hi).imp id fun h => ?_
    simpa using (List.mem_filter.mp h).2
  · exact (hn (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hs⟩))).elim
  · by_cases hm : i < m.blocks.size
    · have := h2 i hm
      rw [Array.getElem?_eq_getElem hi] at this
      have he := Option.some.inj this
      rw [he] at hl ⊢
      exact .inl ⟨hm, hl, rfl, rfl, rfl⟩
    · obtain ⟨⟨-, -, k1⟩, k2⟩ := h3 i _ (by omega) (Array.getElem?_eq_getElem hi) hl
      exact .inr ⟨by omega, k1, fun q hq => by rw [k2] at hq; cases hq⟩
  · have := h2 q hq
    rw [Array.getElem?_eq_getElem hq'] at this
    rw [Option.some.inj this, hl] at hd; cases hd

/-- Writing NULL where NULL is. -/
theorem wr_again {i : Nat} (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (p : Ptr) (hi : i < m.blocks.size) :
    (wr M rb ro (CVal.encode p)).blocks[i]? = (wr m rb ro (CVal.encode p)).blocks[i]? := by
  rw [wr_getElem?, h.same (by rw [wr_size]; exact hi), wr_getElem?, wr_getElem?]
  split
  · cases m.blocks[i]? with
    | none => rfl
    | some x => simp only [Option.map_some]; rw [write_again _ _ _ _ (by rw [CStr.size_encode_ptr, CStr.size_encode_ptr])]
  · rfl

/-- Where no stream was made, only memory of the world's is new. -/
theorem Created.grown (hr : rb < m.blocks.size) (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (h' : Created init wd K G M rb ro M' none) :
    Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M' ∧ ParentsIn M' := by
  obtain ⟨p, h1, h2, h3, rfl, h4⟩ := h'
  have hsz := h.1
  rw [wr_size] at hsz
  refine ⟨h.trans ⟨h2, fun i hi => ?_, fun i blk hi hb hl => (h4 i blk hi hb hl).resolve_right ?_⟩, h3⟩
  · rw [h1 i hi, ← Array.getElem?_eq_getElem hi]
    by_cases hm : i < m.blocks.size
    · rw [wr_again h _ hm, h.same (by rw [wr_size]; exact hm)]
    · rw [wr_getElem?]
      rw [if_neg (fun hc => by omega)]
  · rintro ⟨r, hr, -⟩
    cases hr

/-- The same, of one call. -/
theorem Created.none_grown (h : Created init wd K G m rb ro M' none) :
    Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M' ∧ ParentsIn M' := by
  obtain ⟨p, h1, h2, h3, rfl, h4⟩ := h
  refine ⟨⟨by rw [wr_size]; exact h2, fun i hi => ?_, fun i blk hi hb hl => (h4 i blk (by rwa [wr_size] at hi) hb hl).resolve_right ?_⟩, h3⟩
  · rw [h1 i (by rwa [wr_size] at hi), ← Array.getElem?_eq_getElem hi]
  · rintro ⟨r, hr, -⟩
    cases hr

/-- What is only read, and the arguments, once the caller's pointer is NULL
and the world has new memory. -/
theorem KeptIn.grown (h : KeptIn init K m) (hr : ¬ K rb) {x : Array MByte} (hg : Host.WorldGrown (wr m rb ro x) M) :
    KeptIn init K M := by
  obtain ⟨A', hA⟩ := moved_grown hg [rb] Nowhere
  exact (h.moved (moved_wr (A := [rb]) (by simp) ro x Nowhere) (by simpa using hr) (fun _ _ h => h.elim)).moved hA
    (by simpa using hr) (fun _ _ h => h.elim)

theorem ArgsAt.grown {ap : Ptr} {a : stream_h.StreamOpenArgs} (h : ArgsAt wd K G m rb ap a) (hK : KeptIn init K m)
    (hr : ¬ K rb) {x : Array MByte} (hg : Host.WorldGrown (wr m rb ro x) M) : ArgsAt wd K G M rb ap a := by
  obtain ⟨A', hA⟩ := moved_grown hg [rb] Nowhere
  have hne : ∀ i, K i → i ≠ rb := fun i hi he => hr (he ▸ hi)
  exact (h.moved (moved_wr (A := [rb]) (by simp) ro x Nowhere) (fun i hi => ⟨hK.1 i hi, hne i hi⟩) (fun _ h => h)
    (fun _ h => .inl h) (.inl rfl)).moved hA (fun i hi => ⟨by rw [wr_size]; exact hK.1 i hi, hne i hi⟩) (fun _ h => h)
    (fun _ h => .inl h) (.inl rfl)

theorem accessOk_grown {b n al : Nat} {o : Int} {w : Bool} (h : AccessOk m b o n al w) {x : Array MByte}
    (hg : Host.WorldGrown (wr m rb ro x) M) : AccessOk M b o n al w := by
  have h1 := (accessOk_wr m rb ro x b o n al w).2 h
  have h2 := hg.same (accessOk_lt h1)
  unfold AccessOk at h1 ⊢
  rwa [h2]

theorem fieldIs_grown {α : Type} [CVal α] {b : Nat} {o : Int} {y : α} (h : FieldIs m (.obj b 0) o α y) (hb : b ≠ rb)
    {x : Array MByte} (hg : Host.WorldGrown (wr m rb ro x) M) : FieldIs M (.obj b 0) o α y := by
  have hlt := fieldIs_lt h
  refine fieldIs_of_block ?_ h
  rw [hg.same (by rw [wr_size]; exact hlt), wr_getElem?, if_neg (fun hc => hb hc.2.symm)]

/-- The pointer that was stored for the caller. -/
theorem Created.load {o : Option stream_h.Stream} (h : Created init wd K G m rb ro M o) (hr : AccessOk m rb ro 8 8 true) :
    ∃ p, (Mem.load Ptr (.obj rb ro)).run M = .ok (p, M) ∧ (p = .null ↔ o = none) := by
  obtain ⟨p, h1, -, -, h4⟩ := h
  have hlt := accessOk_lt hr
  have hp : CVal.decode (CVal.encode p) = .ok p := by
    cases o with
    | none => rw [h4.1]; rfl
    | some v => obtain ⟨_, _, _, _, _, _, h5, -⟩ := h4; obtain ⟨⟨b, _, _, _, rfl, -⟩, -⟩ := h5; exact CStr.decode_encode_obj _ _
  refine ⟨p, ?_, ?_⟩
  · rw [run_load_local (h1 rb hlt), run_load_wr_same m rb ro (CVal.encode p) p (by rw [CStr.size_encode_ptr]; exact hr)
      (CStr.size_encode_ptr p) hp]
    rfl
  · cases o with
    | none => simpa using h4.1
    | some v => obtain ⟨_, _, _, _, _, _, h5, -⟩ := h4; obtain ⟨⟨b, _, _, _, rfl, -⟩, -⟩ := h5; simp

/-- What the last call of several leaves. -/
theorem Created.after (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (hr : rb < m.blocks.size) {o : Option stream_h.Stream}
    (h' : Created init wd K G M rb ro M' o) : Created init wd K G m rb ro M' o := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h'
  have hsz := h.1
  rw [wr_size] at hsz
  have hothers : ∀ N, OthersAre N M.blocks.size M' → OthersAre N m.blocks.size M' := fun N hN i blk hi hb hl => by
    by_cases hM : i < M.blocks.size
    · rw [h1 i hM, wr_getElem?, if_neg (fun hc => by omega)] at hb
      exact .inl (h.2.2 i blk (by rw [wr_size]; exact hi) hb hl)
    · exact hN i blk (by omega) hb hl
  refine ⟨p, fun i hi => (h1 i (by omega)).trans (wr_again h p hi), by omega, h3, ?_⟩
  cases o with
  | none => exact ⟨h4.1, hothers _ h4.2⟩
  | some v =>
    obtain ⟨d, K', N, k1, k2, k3, k4, k5, k6⟩ := h4
    exact ⟨d, K', N, k1, k2, fun i hi => (k3 i hi).imp_right (by omega), k4, fun i hi => (k5 i hi).imp_left (by omega),
      hothers _ k6⟩

end

/-! ### The list of backends -/

/-- `stream_list`. -/
def streamList : List backend.StreamInfoRef :=
  [.Mpv, .Avdevice, .Memory, .Null, .Mf, .Edl, .File, .Slicing, .AesCtr, .Fd, .Cb, .Ffmpeg, .FfmpegUnsafe, .Env]

theorem list_port : ∃ L, backend.stream_list = .ok L ∧ L.val = streamList := by
  unfold backend.stream_list
  port_rows
  simp only [*]
  rfl

set_option maxHeartbeats 1000000 in
/-- The static array holds the address of each. -/
theorem list_static {m : Mem} (h_statics : StaticsReady Stream.Statics.init m) :
    ∀ (j : Nat) (hj : j < streamList.length), FieldIs m Stream.Statics.g_Stream_Stream_c_stream_list (8 * j : Nat) Ptr (infoPtr streamList[j]) := by
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  intro j hj
  refine static_field (n := 13) (Walk.init h_walk h0 _ (by block_of)) hx (by decide +kernel) ?_ (Nat.le_of_lt_succ hj)
    (Words.get (n := 112) (w := [(0, streamList.map infoPtr)]) ?_ _ _ ?_ ?_)
  rotate_left
  · words_run
  · change wordLook _ j = some (infoPtr (streamList[j]))
    clear h_walk h0 hx h_statics
    revert j
    decide +kernel
  · revert j
    decide +kernel
  · decide +kernel

/-- The state of the loop: the last status and stream, the place in the list, and whether it is over. -/
abbrev ProbeSt (H : Type) := H × Aeneas.Std.I32 × Option stream_h.Stream × Aeneas.Std.Usize × Bool

/-- The port's loop from there. -/
abbrev probe {H : Type} (inst : host.Host H) (a : stream_h.StreamOpenArgs) (L : Aeneas.Std.alloc.vec.Vec backend.StreamInfoRef)
    (s : ProbeSt H) : Aeneas.Std.Result (H × stream_h.StreamOpenArgs × Aeneas.Std.I32 × Option stream_h.Stream) :=
  stream.create_autoprobe_loop inst s.1 a L s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

theorem probe_over {H : Type} {inst : host.Host H} {a : stream_h.StreamOpenArgs} {L : Aeneas.Std.alloc.vec.Vec backend.StreamInfoRef}
    {h : H} {r : Aeneas.Std.I32} {o : Option stream_h.Stream} {i : Aeneas.Std.Usize} :
    probe inst a L (h, r, o, i, true) = .ok (h, a, r, o) := by
  unfold probe
  rw [stream.create_autoprobe_loop]
  rfl

theorem probe_end {H : Type} {inst : host.Host H} {a : stream_h.StreamOpenArgs} {L : Aeneas.Std.alloc.vec.Vec backend.StreamInfoRef}
    {h : H} {r : Aeneas.Std.I32} {o : Option stream_h.Stream} {i : Aeneas.Std.Usize} (hi : L.val.length ≤ i.val) :
    probe inst a L (h, r, o, i, false) = .ok (h, a, r, o) := by
  unfold probe
  rw [stream.create_autoprobe_loop]
  have : ¬ i < L.len := by simp only [Aeneas.Std.UScalar.lt_equiv, Aeneas.Std.alloc.vec.Vec.len_val]; exact Nat.not_lt.mpr hi
  simp only [Bool.false_eq_true, ite_false, this]

/-- One backend: the loop is over unless the status is one that says to ask the next. -/
theorem probe_next {H : Type} {inst : host.Host H} {a : stream_h.StreamOpenArgs} {L : Aeneas.Std.alloc.vec.Vec backend.StreamInfoRef}
    {h : H} {r : Aeneas.Std.I32} {o : Option stream_h.Stream} {i i2 : Aeneas.Std.Usize} (hi : i.val < L.val.length)
    (h2 : (i + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok i2) :
    probe inst a L (h, r, o, i, false) = Aeneas.Std.bind (stream.stream_create_instance inst h L.val[i.val] a)
      fun y => stream.create_autoprobe_loop inst y.2.1 y.2.2 L y.1.1 y.1.2 i2
        (decide (y.1.1 ≠ stream_h.STREAM_NO_MATCH ∧ y.1.1 ≠ stream_h.STREAM_UNSUPPORTED ∧ y.1.1 ≠ stream_h.STREAM_UNSAFE)) := by
  unfold probe
  conv => lhs; rw [stream.create_autoprobe_loop]
  simp only [Bool.false_eq_true, ite_false]
  refine (if_pos (usize_lt_len.2 hi)).trans ?_
  rw [show Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice backend.StreamInfoRef) L i = .ok L.val[i.val] from list_index L i hi, h2]
  simp only [Aeneas.Std.bind_ok]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨⟨r1, o1⟩, h1, a1⟩ := y
  dsimp only
  by_cases e1 : r1 = stream_h.STREAM_NO_MATCH
  · simp [e1]
  by_cases e2 : r1 = stream_h.STREAM_UNSUPPORTED
  · simp [e2]
  by_cases e3 : r1 = stream_h.STREAM_UNSAFE
  · simp [e3]
  simp only [ne_eq, e1, e2, e3, not_false_eq_true, and_self, decide_true]
  show Aeneas.Std.bind (if (r1 != stream_h.STREAM_NO_MATCH) = true then
      if (r1 != stream_h.STREAM_UNSUPPORTED) = true then
        Aeneas.Std.bind (if (r1 != stream_h.STREAM_UNSAFE) = true then .ok true else .ok false) fun b => .ok (h1, a1, b)
      else .ok (h1, a1, false)
    else .ok (h1, a1, false)) (fun y => stream.create_autoprobe_loop inst y.1 y.2.1 L r1 o1 i2 y.2.2) = _
  rw [if_pos (by simp [e1]), if_pos (by simp [e2]), if_pos (by simp [e3]), Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]

/-- The statuses that say to ask the next backend. -/
theorem status_next (r : I32) :
    decide (i32 r ≠ stream_h.STREAM_NO_MATCH ∧ i32 r ≠ stream_h.STREAM_UNSUPPORTED ∧ i32 r ≠ stream_h.STREAM_UNSAFE) =
      !((r == SInt.ofInt 32 (-2) || r == SInt.ofInt 32 (-1)) || r == SInt.ofInt 32 (-3)) := by
  have hi : ∀ r' : I32, (i32 r = i32 r') = (r = r') := fun r' => propext (i32_eq_iff r r')
  rw [no_match, unsafe_is, open_unsupported]
  simp only [ne_eq, hi]
  by_cases e1 : r = SInt.ofInt 32 (-2) <;> by_cases e2 : r = SInt.ofInt 32 (-1) <;> by_cases e3 : r = SInt.ofInt 32 (-3) <;>
    simp [e1, e2, e3]

/-- A place of the list, reached from an `int`. -/
theorem list_place {m : Mem} (h_statics : StaticsReady Stream.Statics.init m) {q : I32} {j : Nat} (hq : SInt.toInt q = (j : Int))
    (hj : j < streamList.length) :
    ∃ p, (Ptr.add Stream.Statics.g_Stream_Stream_c_stream_list 8 (SInt.toInt q)).run m = .ok (p, m) ∧
      (Mem.load Ptr p).run m = .ok (infoPtr streamList[j], m) := by
  obtain ⟨p, h1, h2⟩ := list_static h_statics j hj
  refine ⟨p, ?_, h2⟩
  rw [← h1, hq]
  simp only [Ptr.add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, mul_comm (8 : Int) (j : Int)]

/-- A backend that is tried in turn has no argument of its own. -/
theorem special_null {a : stream_h.StreamOpenArgs} (h1 : a.sinfo = none) (h2 : a.special_arg = .Null) (f : backend.Open2Fn) :
    SpecialFits f a := by
  unfold SpecialFits
  rw [h1, h2]
  simp

/-- An `int` in the list's range, compared as C does with the list's length. -/
theorem list_lt {q : I32} {n : Nat} (hq : SInt.toInt q = (n : Int)) (hn : n ≤ 14) :
    (!decide (SInt.toU 64 q < (14 : U64))) = true ↔ ¬ n < 14 := by
  have : SInt.toU 64 q = (⟨BitVec.ofNat 64 n⟩ : U64) := by
    unfold SInt.toU
    rw [hq]
    rfl
  rw [this]
  interval_cases n <;> decide

/-! ## The log of the messages, made and freed again -/

/-- One talloc root `nb` was made after `M`, and no other block that is still live. -/
structure OneRoot (M : Mem) (nb : Nat) (M' : Mem) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  same : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?
  at_new : M.blocks.size ≤ nb
  holds : ∃ blk, M'.blocks[nb]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = none
  dead : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → i ≠ nb → M'.blocks[i]? = some blk → blk.live = false

theorem oneRoot_of {M M1 : Mem} {r : Ptr} (h : OneUnder 0 [] .null M M1 r) : ∃ nb, r = .obj nb 0 ∧ OneRoot M nb M1 := by
  obtain ⟨nb, n, rfl, -, h1, h2, -, h4, ⟨blk, h5, h6⟩, h7⟩ := h
  exact ⟨nb, rfl, h1, fun i hi => h2 i hi not_false, h4, ⟨blk, h5, h6.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1⟩, h7⟩

theorem OneRoot.unchanged {M M1 M2 : Mem} {nb : Nat} (h : OneRoot M nb M1) (hU : Unchanged M1 M2) : OneRoot M nb M2 := by
  obtain ⟨blk, h1, h2⟩ := h.holds
  have hlt := (Array.getElem?_eq_some_iff.mp h1).1
  have hs : ∀ i, i < M1.blocks.size → M2.blocks[i]? = M1.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  refine ⟨Nat.le_trans h.size hU.1, fun i hi => (hs i (Nat.lt_of_lt_of_le hi h.size)).trans (h.same i hi), h.at_new,
    ⟨blk, (hs nb hlt).trans h1, h2⟩, fun i b hi hn hb => ?_⟩
  by_cases h3 : i < M1.blocks.size
  · exact h.dead i b hi hn ((hs i h3).symm.trans hb)
  · obtain ⟨h4, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i h4 (Nat.le_of_not_lt h3)

theorem OneRoot.kept {init : Achates.M Unit} {K : Nat → Prop} {M M1 : Mem} {nb : Nat} (h : OneRoot M nb M1) (hK : KeptIn init K M) : KeptIn init K M1 := by
  obtain ⟨h1, m0, h2, h3, h4⟩ := hK
  exact ⟨fun i hi => Nat.lt_of_lt_of_le (h1 i hi) h.size, m0, h2, ⟨Nat.le_trans h3.1 h.size, fun i hi =>
    (h.same i (Nat.lt_of_lt_of_le hi h3.1)).trans (h3.2 i hi)⟩, h4⟩

/-- `ta_free` of it: what is left is the world's. -/
theorem OneRoot.free {M M1 : Mem} {nb : Nat} (h : OneRoot M nb M1) (hp : ParentsIn M) :
    ∃ M2, (Talloc.ta_free (.obj nb 0)).run M1 = .ok ((), M2) ∧ Host.WorldGrown M M2 ∧ ParentsIn M2 := by
  obtain ⟨blk, h1, h2, h3, h4, h5⟩ := h.holds
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp h1
  have hb : blockOf M1 nb = blk := by rw [blockOf, h1, Option.getD_some]
  have hold : ∀ i (hi : i < M1.blocks.size), i ≠ nb → M1.blocks[i].live = true → ∃ h' : i < M.blocks.size, M1.blocks[i] = M.blocks[i] := by
    intro i hi hn hl
    by_cases h' : i < M.blocks.size
    · exact ⟨h', by have := h.same i h'; rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem h'] at this; exact Option.some.inj this⟩
    · rw [h.dead i _ (Nat.le_of_not_lt h') hn (Array.getElem?_eq_getElem hi)] at hl; cases hl
  have hpar : ∀ i (hi : i < M1.blocks.size), M1.blocks[i].live = true → ∀ q, M1.blocks[i].parent = some q → q < M.blocks.size := by
    intro i hi hl q hq
    by_cases hn : i = nb
    · subst hn; rw [he, h5] at hq; cases hq
    · obtain ⟨h', e⟩ := hold i hi hn hl
      exact hp i h' (e ▸ hl) q (e ▸ hq)
  have hleaf : TaLeaf M1 nb := ⟨by rw [hb]; exact h3, by rw [hb]; exact h4, fun i hi hl _ q hq =>
    ⟨Nat.lt_of_lt_of_le (hpar i hi hl q hq) h.size, by have := hpar i hi hl q hq; have := h.at_new; omega⟩⟩
  have hget : ∀ i, (M1.blocks.modify nb kill)[i]? = if nb = i then M1.blocks[i]?.map kill else M1.blocks[i]? :=
    fun i => Array.getElem?_modify
  refine ⟨_, run_ta_free_leaf hleaf hlt (by rw [he]; exact h2), ⟨by simpa using h.size, fun i hi => ?_, fun i b hi hb hl => ?_⟩, fun i hi hl q hq => ?_⟩
  · have := h.at_new
    rw [hget, if_neg (by omega), h.same i hi, Array.getElem?_eq_getElem hi]
  · rw [hget] at hb
    split at hb
    · rename_i hn
      subst hn
      rw [h1] at hb
      cases hb
      cases hl
    · rename_i hn
      rw [h.dead i b hi (fun e => hn e.symm) hb] at hl
      cases hl
  · simp only [Array.size_modify] at hi ⊢
    rw [Array.getElem_modify] at hl hq
    split at hl
    · cases hl
    · rename_i hn
      rw [if_neg hn] at hq
      exact Nat.lt_of_lt_of_le (hpar i hi hl q hq) h.size

/-- C's `!(a & b)`. -/
theorem flag_off (a b : Aeneas.Std.I32) :
    (!(SInt.band (⟨a.bv⟩ : I32) ⟨b.bv⟩ != (0 : I32))) = true ↔ a &&& b = 0#i32 := by
  rw [flag_test]
  simp

end Equiv.StreamGen
