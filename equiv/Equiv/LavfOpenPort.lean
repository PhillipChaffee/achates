import Equiv.LavfPort
import Equiv.CStrMoved
import Equiv.CtrPort
import Equiv.NetPort
import Equiv.CookiePort

/-!
# The port of `stream_lavf.c`'s `open_f`, a step at a time

`open_f` strips two prefixes from the stream's URL, leaves the ones that
libavformat has a demuxer for to the demuxer, gives four schemes other names,
and opens the URL. `open_port` has the whole of it in one line for each
step, with the stream the port returns written as `earlyV`, `failedV` or
`openedV`.
-/

set_option maxRecDepth 8192

namespace Equiv.LavfOpen
open Aeneas.Std
open rmpv_stream rmpv_stream.stream_lavf
open Equiv.LavfPort (step_congr lifted returned)

/-! ## The texts -/

/-- `"lavf://"` -/
abbrev pLavf : Slice U8 := Array.to_slice (Array.make 7#usize [
  108#u8, 97#u8, 118#u8, 102#u8, 58#u8, 47#u8, 47#u8])
/-- `"ffmpeg://"` -/
abbrev pFfmpeg : Slice U8 := Array.to_slice (Array.make 9#usize [
  102#u8, 102#u8, 109#u8, 112#u8, 101#u8, 103#u8, 58#u8, 47#u8, 47#u8])
/-- `"rtsp:"` -/
abbrev pRtsp : Slice U8 := Array.to_slice (Array.make 5#usize [114#u8, 116#u8, 115#u8, 112#u8, 58#u8])
/-- `"rtsps:"` -/
abbrev pRtsps : Slice U8 :=
  Array.to_slice (Array.make 6#usize [114#u8, 116#u8, 115#u8, 112#u8, 115#u8, 58#u8])
/-- `"rtp:"` -/
abbrev pRtp : Slice U8 := Array.to_slice (Array.make 4#usize [114#u8, 116#u8, 112#u8, 58#u8])
/-- `"rtsp"` -/
abbrev dRtsp : Slice U8 := Array.to_slice (Array.make 4#usize [114#u8, 116#u8, 115#u8, 112#u8])
/-- `"rtp"` -/
abbrev dRtp : Slice U8 := Array.to_slice (Array.make 3#usize [114#u8, 116#u8, 112#u8])
/-- `"lavf"` -/
abbrev dLavf : Slice U8 := Array.to_slice (Array.make 4#usize [108#u8, 97#u8, 118#u8, 102#u8])
/-- `"flv"` -/
abbrev dFlv : Slice U8 := Array.to_slice (Array.make 3#usize [102#u8, 108#u8, 118#u8])
/-- `"mms://"` -/
abbrev sMms : Slice U8 :=
  Array.to_slice (Array.make 6#usize [109#u8, 109#u8, 115#u8, 58#u8, 47#u8, 47#u8])
/-- `"mmshttp://"` -/
abbrev sMmshttp : Slice U8 := Array.to_slice (Array.make 10#usize [
  109#u8, 109#u8, 115#u8, 104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8])
/-- `"mmsh://"` -/
abbrev sMmsh : Slice U8 :=
  Array.to_slice (Array.make 7#usize [109#u8, 109#u8, 115#u8, 104#u8, 58#u8, 47#u8, 47#u8])
/-- `"dav://"` -/
abbrev sDav : Slice U8 :=
  Array.to_slice (Array.make 6#usize [100#u8, 97#u8, 118#u8, 58#u8, 47#u8, 47#u8])
/-- `"webdav://"` -/
abbrev sWebdav : Slice U8 := Array.to_slice (Array.make 9#usize [
  119#u8, 101#u8, 98#u8, 100#u8, 97#u8, 118#u8, 58#u8, 47#u8, 47#u8])
/-- `"http://"` -/
abbrev sHttp : Slice U8 :=
  Array.to_slice (Array.make 7#usize [104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8])
/-- `"davs://"` -/
abbrev sDavs : Slice U8 :=
  Array.to_slice (Array.make 7#usize [100#u8, 97#u8, 118#u8, 115#u8, 58#u8, 47#u8, 47#u8])
/-- `"webdavs://"` -/
abbrev sWebdavs : Slice U8 := Array.to_slice (Array.make 10#usize [
  119#u8, 101#u8, 98#u8, 100#u8, 97#u8, 118#u8, 115#u8, 58#u8, 47#u8, 47#u8])
/-- `"https://"` -/
abbrev sHttps : Slice U8 := Array.to_slice (Array.make 8#usize [
  104#u8, 116#u8, 116#u8, 112#u8, 115#u8, 58#u8, 47#u8, 47#u8])
/-- `"reconnect"` -/
abbrev kRe : Slice U8 := Array.to_slice (Array.make 9#usize [
  114#u8, 101#u8, 99#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8])
/-- `"reconnect_delay_max"` -/
abbrev kDelay : Slice U8 := Array.to_slice (Array.make 19#usize [
  114#u8, 101#u8, 99#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 95#u8, 100#u8, 101#u8,
  108#u8, 97#u8, 121#u8, 95#u8, 109#u8, 97#u8, 120#u8])
/-- `"1"` -/
abbrev kOne : Slice U8 := Array.to_slice (Array.make 1#usize [49#u8])
/-- `"7"` -/
abbrev kSeven : Slice U8 := Array.to_slice (Array.make 1#usize [55#u8])
/-- `"0"` -/
abbrev kZero : Slice U8 := Array.to_slice (Array.make 1#usize [48#u8])
/-- `"timeout"` -/
abbrev kTimeout : Slice U8 :=
  Array.to_slice (Array.make 7#usize [116#u8, 105#u8, 109#u8, 101#u8, 111#u8, 117#u8, 116#u8])
/-- `"rtmp"` -/
abbrev pRtmp : Slice U8 := Array.to_slice (Array.make 4#usize [114#u8, 116#u8, 109#u8, 112#u8])
/-- `"mime_type"` -/
abbrev kMime : Slice U8 := Array.to_slice (Array.make 9#usize [
  109#u8, 105#u8, 109#u8, 101#u8, 95#u8, 116#u8, 121#u8, 112#u8, 101#u8])
/-- `"location"` -/
abbrev kLocation : Slice U8 := Array.to_slice (Array.make 8#usize [
  108#u8, 111#u8, 99#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8])
/-- `"Protocol not found. Make sure FFmpeg is compiled with networking support.\n"` -/
abbrev mProtocol : Slice U8 := Array.to_slice (Array.make 74#usize [
  80#u8, 114#u8, 111#u8, 116#u8, 111#u8, 99#u8, 111#u8, 108#u8, 32#u8, 110#u8, 111#u8, 116#u8,
  32#u8, 102#u8, 111#u8, 117#u8, 110#u8, 100#u8, 46#u8, 32#u8, 77#u8, 97#u8, 107#u8, 101#u8, 32#u8,
  115#u8, 117#u8, 114#u8, 101#u8, 32#u8, 70#u8, 70#u8, 109#u8, 112#u8, 101#u8, 103#u8, 32#u8,
  105#u8, 115#u8, 32#u8, 99#u8, 111#u8, 109#u8, 112#u8, 105#u8, 108#u8, 101#u8, 100#u8, 32#u8,
  119#u8, 105#u8, 116#u8, 104#u8, 32#u8, 110#u8, 101#u8, 116#u8, 119#u8, 111#u8, 114#u8, 107#u8,
  105#u8, 110#u8, 103#u8, 32#u8, 115#u8, 117#u8, 112#u8, 112#u8, 111#u8, 114#u8, 116#u8, 46#u8,
  10#u8])

/-- `"mmsh://%.*s"` -/
abbrev fMmsh : Slice U8 := Array.to_slice (Array.make 11#usize [
  109#u8, 109#u8, 115#u8, 104#u8, 58#u8, 47#u8, 47#u8, 37#u8, 46#u8, 42#u8, 115#u8])
/-- `"http://%.*s"` -/
abbrev fHttp : Slice U8 := Array.to_slice (Array.make 11#usize [
  104#u8, 116#u8, 116#u8, 112#u8, 58#u8, 47#u8, 47#u8, 37#u8, 46#u8, 42#u8, 115#u8])
/-- `"https://%.*s"` -/
abbrev fHttps : Slice U8 := Array.to_slice (Array.make 12#usize [
  104#u8, 116#u8, 116#u8, 112#u8, 115#u8, 58#u8, 47#u8, 47#u8, 37#u8, 46#u8, 42#u8, 115#u8])

/-- A literal as the vector the port copies it to. -/
def vecOf (s : Slice U8) : alloc.vec.Vec U8 := ⟨s⟩

theorem to_vec_eq (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok (vecOf s) := by
  rw [to_vec_u8, vecOf]

/-! ## The streams -/

/-- `v` with no `seek`, and with other texts where the open sets them. -/
def failedV (v : stream_h.Stream) (e t d l : Option (alloc.vec.Vec U8)) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer .Null v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url v.path e t v.server_filename d l v.streaming false v.fast_skip
    v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read
    v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- `v` for a demuxer that opens the URL itself. -/
def earlyV (v : stream_h.Stream) (d l : Option (alloc.vec.Vec U8)) (net : Bool) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer .Null v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename d l true false
    v.fast_skip net v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read
    v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- `v` with the context `pb` open. -/
def openedV (v : stream_h.Stream) (e t d l : Option (alloc.vec.Vec U8)) (pb : avio.AvioContext)
    (seek net : Bool) : stream_h.Stream :=
  .mk v.info .LavfFillBuffer .LavfWriteBuffer (if seek then .LavfSeek else .Null) .LavfGetSize
    .LavfControl .LavfCloseF v.pos v.eof v.mode v.stream_origin (.Lavf pb) v.url v.path e t
    v.server_filename d l true seek v.fast_skip net v.is_local_fs v.is_directory v.is_regular
    v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur
    v.buf_end v.buffer_mask v.buffer

/-- A flag that is set where the stream's origin is the network. -/
def netOf (si : backend.StreamInfo) (f : Bool) : Bool := if si.stream_origin = 12#i32 then true else f

theorem net_origin : stream_h.STREAM_ORIGIN_NET = .ok 12#i32 := by
  unfold stream_h.STREAM_ORIGIN_NET
  rfl

theorem write_mode : stream_h.STREAM_WRITE = .ok 1#i32 := by
  unfold stream_h.STREAM_WRITE
  rfl

/-- The flags of `avio_open2`. -/
def flagsOf (v : stream_h.Stream) : I32 := if v.mode = 1#i32 then 2#i32 else 1#i32

variable {H : Type} (inst : host.Host H)

/-- `open_finish` once the texts are known. -/
def finished (v : stream_h.Stream) (si : backend.StreamInfo) (d l : Option (alloc.vec.Vec U8))
    (pb : avio.AvioContext) (h : H) (e t : Option (alloc.vec.Vec U8)) :
    Result (I32 × H × stream_h.Stream) :=
  Aeneas.Std.bind (inst.avio_seekable h pb) fun x =>
    .ok (1#i32, x.2, openedV v e t d l pb (x.1 &&& 1#i32 != 0#i32) (netOf si v.is_network))

/-- The URL the text of the option `location` gives. -/
def urlOf (e o : Option (alloc.vec.Vec U8)) : Option (alloc.vec.Vec U8) :=
  match o with
  | none => e
  | some w => if Loop.cat w.val 0 != 0#u8 then some w else e

/-- `open_finish`: what follows the open. -/
def opened (v : stream_h.Stream) (si : backend.StreamInfo) (d l : Option (alloc.vec.Vec U8))
    (pb : avio.AvioContext) (h : H) : Result (I32 × H × stream_h.Stream) :=
  Aeneas.Std.bind (inst.avio_has_av_class h pb) fun x =>
  if x.1 then
    Aeneas.Std.bind (inst.av_opt_get x.2 pb kMime) fun y =>
    Aeneas.Std.bind (inst.av_opt_get y.2 pb kLocation) fun z =>
    finished inst v si d l pb z.2 (urlOf v.effective_url z.1) (match y.1 with | none => v.mime_type | some w => some w)
  else finished inst v si d l pb x.2 v.effective_url v.mime_type

theorem net_eq {v : stream_h.Stream} {si : backend.StreamInfo} (h_si : backend.stream_info v.info = .ok si) :
    origin_is_net v = .ok (decide (si.stream_origin = 12#i32)) := by
  unfold origin_is_net
  show Aeneas.Std.bind _ _ = _
  rw [h_si, Aeneas.Std.bind_ok]
  show Aeneas.Std.bind _ _ = _
  rw [net_origin, Aeneas.Std.bind_ok]

/-- The end of `open_finish`, for the stream as it is then. -/
macro "finish_rest " h_si:ident si:ident : tactic => `(tactic| (
  unfold finished
  refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun x => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted ?_)
  generalize x.1 &&& 1#i32 = i1
  by_cases hs : (i1 != 0#i32) = true
  all_goals
    simp only [hs, if_true, Bool.false_eq_true, if_false]
    refine (Aeneas.Std.bind_assoc _ _ _).trans (returned ?_)
    refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
    refine (congrArg (Aeneas.Std.bind · _) (net_eq (si := $si) $h_si)).trans (returned ?_)
    unfold netOf
    by_cases ho : ($si).stream_origin = 12#i32
    · simp only [ho, decide_true, if_true]
      exact returned rfl
    · simp only [ho, decide_false, Bool.false_eq_true, if_false]
      exact returned rfl))

set_option maxHeartbeats 2000000 in
theorem opened_eq (v : stream_h.Stream) (si : backend.StreamInfo) (h_si : backend.stream_info v.info = .ok si)
    (d l : Option (alloc.vec.Vec U8)) (pb : avio.AvioContext) (h : H) :
    (Aeneas.Std.bind (open_finish inst h (failedV v v.effective_url v.mime_type d l) pb) fun x =>
      .ok (stream_h.STREAM_OK, x.1, x.2)) = opened inst v si d l pb h := by
  have h_ok : stream_h.STREAM_OK = 1#i32 := by
    unfold stream_h.STREAM_OK
    rfl
  have h_flag : avio.AVIO_SEEKABLE_NORMAL = 1#i32 := by
    unfold avio.AVIO_SEEKABLE_NORMAL
    rfl
  rw [h_ok]
  unfold opened open_finish
  rw [h_flag]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39⟩ := v
  refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun ⟨b, h1⟩ => ?_)
  unfold failedV
  refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
  cases b
  · refine (congrArg (Aeneas.Std.bind · _) (if_neg Bool.false_ne_true)).trans (returned ?_)
    refine Eq.trans ?_ (if_neg Bool.false_ne_true).symm
    finish_rest h_si si
  · refine (congrArg (Aeneas.Std.bind · _) (if_pos rfl)).trans ?_
    refine Eq.trans ?_ (if_pos rfl).symm
    refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted ?_)
    refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun ⟨o, h2⟩ => ?_)
    refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
    cases o <;>
    · refine returned ?_
      refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted ?_)
      refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun ⟨o1, h3⟩ => ?_)
      cases o1 with
      | none => exact returned (by finish_rest h_si si)
      | some w =>
        refine (Aeneas.Std.bind_assoc _ _ _).trans ?_
        rw [Cookies.cstr_at_eq]
        refine returned ?_
        unfold urlOf
        rw [show (alloc.vec.Vec.deref w).val = w.val from Tree.deref_val w,
          show (0#usize : Usize).val = 0 from rfl]
        by_cases hc : (Loop.cat w.val 0 != 0#u8) = true
        · simp only [if_pos hc]
          refine (Aeneas.Std.bind_assoc _ _ _).trans (returned (returned ?_))
          finish_rest h_si si
        · simp only [if_neg hc]
          refine (Aeneas.Std.bind_assoc _ _ _).trans (returned (returned ?_))
          finish_rest h_si si

/-! ## Before the open -/

theorem ncmp_eq (s t : Slice U8) (n : Usize) :
    rmpv_stream.rmpv_misc.clib.strncmp s t n = .ok (Moved.ncmpI s.val t.val n.val) := by
  rw [show @rmpv_stream.rmpv_misc.clib.strncmp = @rmpv_misc.clib.strncmp by with_unfolding_all rfl]
  exact Moved.strncmp_loop_val s t n

/-- Where `strncmp` returns 0 the bytes up to a NUL are the same. -/
theorem ncmp_same (s t : List U8) : ∀ k i, Moved.ncmp s t k i = 0 →
    (∀ j, i ≤ j → j < i + k → Loop.cat t j ≠ 0#u8) → ∀ j, i ≤ j → j < i + k → Loop.cat s j = Loop.cat t j := by
  intro k
  induction k with
  | zero => intro i _ _ j h1 h2; omega
  | succ k ih =>
    intro i h ht j h1 h2
    simp only [Moved.ncmp] at h
    by_cases hd : Loop.cat s i = Loop.cat t i
    · rw [ite_eq_left hd] at h
      have h0 : Loop.cat s i ≠ 0#u8 := hd ▸ ht i (Nat.le_refl _) (by omega)
      rw [ite_eq_right h0] at h
      by_cases hj : j = i
      · subst hj; exact hd
      · exact ih (i + 1) h (fun j' a b => ht j' (by omega) (by omega)) j (by omega) (by omega)
    · rw [ite_eq_right hd] at h
      exfalso; apply hd
      apply UScalar.eq_of_val_eq
      omega

/-- `skip_prefix`: what is left is the end of the text. -/
theorem skip_ok (s p : Slice U8) (hp : ∀ j < p.val.length, Loop.cat p.val j ≠ 0#u8) : ∃ y,
    skip_prefix s p = .ok y ∧
      (Moved.ncmpI s.val p.val p.val.length = 0#i32 ∧ y.val = s.val.drop p.val.length ∧ p.val.length ≤ s.val.length ∨
        Moved.ncmpI s.val p.val p.val.length ≠ 0#i32 ∧ y = s) := by
  unfold skip_prefix
  simp only [ncmp_eq, bind_ok, result_bind_ok, Slice.len_val]
  by_cases h : Moved.ncmpI s.val p.val p.val.length = 0#i32
  · rw [ite_eq_left h]
    have hl : p.val.length ≤ s.val.length := by
      have h0 := Moved.ncmpI_val s.val p.val p.val.length
      rw [h] at h0
      have h1 := ncmp_same _ _ _ _ h0.symm (fun j _ hj => hp j (by omega))
      by_contra hc
      have h2 := h1 s.val.length (Nat.zero_le _) (by omega)
      exact hp s.val.length (by omega) (h2 ▸ Loop.cat_ge (Nat.le_refl _))
    refine ⟨s.drop (Slice.len p), ?_, .inl ⟨h, ?_, hl⟩⟩
    · refine index_from_ok s _ ?_
      simpa using hl
    · simp
  · rw [ite_eq_right h]
    exact ⟨s, rfl, .inr ⟨h, rfl⟩⟩

/-- The name of the demuxer that opens the URL `f` itself. -/
def demuxOf (f : Slice U8) : Option (Slice U8) :=
  if Moved.ncmpI f.val pRtsp.val 5 = 0#i32 then some dRtsp
  else if Moved.ncmpI f.val pRtsps.val 6 = 0#i32 then some dRtsp
  else if Moved.ncmpI f.val pRtp.val 4 = 0#i32 then some dRtp else none

theorem demuxer_eq (f : Slice U8) : lavf_demuxer_of f = .ok ((demuxOf f).map vecOf) := by
  unfold lavf_demuxer_of demuxOf
  simp only [ncmp_eq, to_vec_eq, bind_ok, result_bind_ok, lift]
  rw [show (5#usize : Usize).val = 5 from rfl, show (6#usize : Usize).val = 6 from rfl,
    show (4#usize : Usize).val = 4 from rfl]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- The port's empty list of options. -/
def noOpts : Dict := { elems := alloc.vec.Vec.new av_common.AvDictionaryEntry }

theorem with_scheme_ok (a r : Slice U8) (h : a.val.length + r.val.length ≤ 4294967295) : ∃ y,
    with_scheme a r = .ok y ∧ y.val = a.val ++ r.val := by
  have h1 : with_scheme a r = Aeneas.Std.bind (alloc.slice.Slice.to_vec core.clone.CloneU8 a) fun out =>
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out r := rfl
  rw [to_vec_eq, bind_ok, extend_from_slice_u8 (vecOf a) r h] at h1
  exact ⟨_, h1, alloc.vec.Vec.from_val _ _⟩

/-- `rewrite_scheme`, one pair of schemes in a line. -/
def schemes (f : Slice U8) : Result (alloc.vec.Vec U8) :=
  Aeneas.Std.bind (eatstart_either f sMms sMmshttp) fun x =>
  if x.1 then with_scheme sMmsh x.2 else
  Aeneas.Std.bind (eatstart_either f sDav sWebdav) fun x =>
  if x.1 then with_scheme sHttp x.2 else
  Aeneas.Std.bind (eatstart_either f sDavs sWebdavs) fun x =>
  if x.1 then with_scheme sHttps x.2 else .ok (vecOf f)

theorem schemes_eq (f : Slice U8) : rewrite_scheme f = schemes f := by
  unfold rewrite_scheme schemes
  refine lifted (lifted (step_congr _ fun ⟨b, r⟩ => ?_))
  cases b
  · refine lifted (lifted (step_congr _ fun ⟨b, r⟩ => ?_))
    cases b
    · refine lifted (lifted (step_congr _ fun ⟨b, r⟩ => ?_))
      cases b
      · exact to_vec_eq f
      · exact lifted rfl
    · exact lifted rfl
  · exact lifted rfl

theorem either_eq (f a b : Slice U8) : eatstart_either f a b =
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 f a) fun x =>
      if x.1 then .ok (true, x.2) else rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 f b := by
  unfold eatstart_either
  exact step_congr _ fun ⟨_, _⟩ => rfl

/-- `bstr_eatstart0` that finds no prefix leaves the text. -/
theorem eat_none {f a y : Slice U8} (h : rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 f a = .ok (false, y)) :
    y = f := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 at h
  obtain ⟨a1, -, h⟩ := r_bind_ok h
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart at h
  obtain ⟨c, -, h⟩ := r_bind_ok h
  cases c with
  | true =>
    simp only [if_true] at h
    obtain ⟨_, -, h⟩ := r_bind_ok h
    obtain ⟨_, -, h⟩ := r_bind_ok h
    cases Result.ok_injective h
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    cases Result.ok_injective h
    rfl

/-- What the port makes of `avio_open2`'s answer. -/
def openGot (v : stream_h.Stream) (si : backend.StreamInfo) (d l : Option (alloc.vec.Vec U8))
    (y : (I32 × Option avio.AvioContext) × H × Dict) : Result (I32 × H × stream_h.Stream) :=
  match y.1.2 with
  | none =>
    if y.1.1 = avio.AVERROR_PROTOCOL_NOT_FOUND then
      Aeneas.Std.bind (inst.mp_msg y.2.1 v.log msg.MSGL_ERR mProtocol
        (Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h3 =>
      .ok (stream_h.STREAM_ERROR, h3, failedV v v.effective_url v.mime_type d l)
    else .ok (stream_h.STREAM_ERROR, y.2.1, failedV v v.effective_url v.mime_type d l)
  | some pb =>
    Aeneas.Std.bind (av_common.mp_avdict_print_unset inst y.2.1 v.log msg.MSGL_V y.2.2) fun h3 =>
    opened inst v si d l pb h3

/-- The open of the URL `f` with the options `d`. -/
def openAt (v : stream_h.Stream) (si : backend.StreamInfo) (h : H) (d : Dict) (f : Slice U8) :
    Result (I32 × H × stream_h.Stream) :=
  Aeneas.Std.bind (if Moved.ncmpI f.val pRtmp.val 4 = 0#i32 then
      Aeneas.Std.bind (av_common.av_dict_set d kTimeout kZero) fun d' =>
        .ok (some (vecOf dLavf), some (vecOf dFlv), d')
    else .ok (v.demuxer, v.lavf_type, d)) fun w =>
  Aeneas.Std.bind (inst.avio_open2 h f (flagsOf v) v.cancel w.2.2) (openGot inst v si w.1 w.2.1)

/-- `open_f` for the URL `f` that no demuxer opens itself. -/
def openUrl (v : stream_h.Stream) (si : backend.StreamInfo) (h : H) (f : Slice U8) :
    Result (I32 × H × stream_h.Stream) :=
  Aeneas.Std.bind (av_common.av_dict_set noOpts kRe kOne) fun d1 =>
  Aeneas.Std.bind (av_common.av_dict_set d1 kDelay kSeven) fun d2 =>
  Aeneas.Std.bind (mp_setup_av_network_options inst h d2 none v.global v.log) fun x =>
  Aeneas.Std.bind (normalize_url f) fun f2 => openAt inst v si x.1 x.2 (alloc.vec.Vec.deref f2)

/-- `open_f` once the prefixes are gone. -/
def openNamed (v : stream_h.Stream) (si : backend.StreamInfo) (h : H) (f : Slice U8) :
    Result (I32 × H × stream_h.Stream) :=
  match demuxOf f with
  | some d => .ok (stream_h.STREAM_OK, h, earlyV v (some (vecOf dLavf)) (some (vecOf d)) (netOf si v.is_network))
  | none => Aeneas.Std.bind (rewrite_scheme f) fun f1 => openUrl inst v si h (alloc.vec.Vec.deref f1)

theorem open_port (h : H) (v : stream_h.Stream) (si : backend.StreamInfo)
    (h_si : backend.stream_info v.info = .ok si) :
    open_f inst h v =
      Aeneas.Std.bind (skip_prefix (alloc.vec.Vec.deref v.url) pLavf) fun s1 =>
      Aeneas.Std.bind (skip_prefix s1 pFfmpeg) (openNamed inst v si h) := by
  rw [open_f.eq_def]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39⟩ := v
  show Aeneas.Std.bind _ _ = _
  rw [write_mode, bind_ok]
  have hmode : (if a9 = 1#i32 then .ok avio.AVIO_FLAG_WRITE else .ok avio.AVIO_FLAG_READ) = Result.ok (if a9 = 1#i32 then 2#i32 else 1#i32) := by
    unfold avio.AVIO_FLAG_WRITE avio.AVIO_FLAG_READ
    split <;> rfl
  refine (congrArg (Aeneas.Std.bind · _) hmode).trans (returned ?_)
  refine (congrArg (Aeneas.Std.bind · _) (CtrPort.clone_bytes a12)).trans (returned ?_)
  unfold strip_prefixes
  refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun s1 => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted (step_congr _ fun f => ?_))
  refine (congrArg (Aeneas.Std.bind · _) (demuxer_eq f)).trans (returned ?_)
  unfold openNamed
  cases demuxOf f with
  | some d =>
    dsimp only [Option.map]
    refine lifted ?_
    refine (congrArg (Aeneas.Std.bind · _) (to_vec_eq _)).trans (returned ?_)
    refine (congrArg (Aeneas.Std.bind · _) (net_eq (si := si) h_si)).trans (returned ?_)
    unfold netOf
    by_cases ho : si.stream_origin = 12#i32
    · simp only [ho, decide_true, if_true]
      rfl
    · simp only [ho, decide_false, Bool.false_eq_true, if_false]
      rfl
  | none =>
    dsimp only [Option.map]
    refine step_congr _ fun f1 => ?_
    unfold openUrl
    refine returned (lifted (lifted (step_congr _ fun d1 => lifted (lifted (step_congr _ fun d2 => ?_)))))
    refine step_congr _ fun ⟨h1, d3⟩ => step_congr _ fun f2 => ?_
    unfold openAt
    refine lifted ?_
    refine (congrArg (Aeneas.Std.bind · _) (ncmp_eq _ _ _)).trans (returned ?_)
    rw [show (4#usize : Usize).val = 4 from rfl]
    have hw : ∀ {x y : Result (Option (alloc.vec.Vec U8) × Option (alloc.vec.Vec U8) × Dict)}
        {k k' : Option (alloc.vec.Vec U8) × Option (alloc.vec.Vec U8) × Dict → Result (I32 × H × stream_h.Stream)},
        x = y → (∀ a, k a = k' a) → Aeneas.Std.bind x k = Aeneas.Std.bind y k' := by
      rintro x _ k k' rfl h
      exact step_congr _ h
    refine hw ?_ ?_
    · by_cases hz : Moved.ncmpI (alloc.vec.Vec.deref f2).val pRtmp.val 4 = 0#i32
      · rw [ite_eq_left hz, ite_eq_left hz]
        refine lifted ?_
        refine (congrArg (Aeneas.Std.bind · _) (to_vec_eq _)).trans (returned (lifted ?_))
        refine (congrArg (Aeneas.Std.bind · _) (to_vec_eq _)).trans (returned (lifted (lifted ?_)))
        rfl
      · rw [ite_eq_right hz, ite_eq_right hz]
    · rintro ⟨d, l, d4⟩
      refine step_congr _ fun ⟨⟨err, pb⟩, h2, d5⟩ => ?_
      cases pb with
      | none =>
        unfold openGot
        dsimp only
        by_cases he : err = avio.AVERROR_PROTOCOL_NOT_FOUND
        · refine (ite_eq_left he).trans (Eq.trans ?_ (ite_eq_left he).symm)
          refine lifted (lifted ?_)
          rfl
        · refine (ite_eq_right he).trans (Eq.trans ?_ (ite_eq_right he).symm)
          rfl
      | some pb =>
        unfold openGot
        dsimp only
        refine step_congr _ fun h3 => ?_
        exact opened_eq inst _ si h_si d l pb h3

end Equiv.LavfOpen
