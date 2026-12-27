import Equiv.LavfPort
import StreamEquiv.OpenPort

/-!
# The port's `open_cb`, in one line for each step

`stream_cb.c`'s `open_cb` as the port has it, with what follows each call of
the world named.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

/-- `"unknown error from user callback\n"` -/
abbrev cbWarn : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 33#usize [
    117#u8, 110#u8, 107#u8, 110#u8, 111#u8, 119#u8, 110#u8, 32#u8, 101#u8, 114#u8, 114#u8, 111#u8,
    114#u8, 32#u8, 102#u8, 114#u8, 111#u8, 109#u8, 32#u8, 117#u8, 115#u8, 101#u8, 114#u8, 32#u8,
    99#u8, 97#u8, 108#u8, 108#u8, 98#u8, 97#u8, 99#u8, 107#u8, 10#u8])

/-- `"required read_fn or close_fn callbacks not set.\n"` -/
abbrev cbMiss : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 48#usize [
    114#u8, 101#u8, 113#u8, 117#u8, 105#u8, 114#u8, 101#u8, 100#u8, 32#u8, 114#u8, 101#u8, 97#u8,
    100#u8, 95#u8, 102#u8, 110#u8, 32#u8, 111#u8, 114#u8, 32#u8, 99#u8, 108#u8, 111#u8, 115#u8,
    101#u8, 95#u8, 102#u8, 110#u8, 32#u8, 99#u8, 97#u8, 108#u8, 108#u8, 98#u8, 97#u8, 99#u8, 107#u8,
    115#u8, 32#u8, 110#u8, 111#u8, 116#u8, 32#u8, 115#u8, 101#u8, 116#u8, 46#u8, 10#u8])

/-- `MSGL_WARN`, as C passes it. -/
theorem lev_warn : msg.MSGL_WARN = i32 (2 : Achates.I32) := by
  first | rfl | decide | (unfold msg.MSGL_WARN; rfl)

/-- `v` as `open_cb` leaves it, with the client's callbacks `info` and its
own cancel object `c`; `s` where the client can seek. -/
def cbV (v : stream_h.Stream) (s : Bool) (info : client.StreamCbInfo) (c : cancel.Cancel) : stream_h.Stream :=
  .mk v.info .CbFillBuffer v.write_buffer (if s then .CbSeek else v.seek) .CbGetSize v.control .CbClose
    v.pos v.eof v.mode v.stream_origin (.Cb { info, cancel := c }) v.url v.path v.effective_url
    v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming (if s then true else v.seekable) true
    v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read
    v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

section
variable {H : Type} (inst : host.Host H) (v : stream_h.Stream)

/-- `open_cb` once the seek has been tried. -/
def cbEnd (info : client.StreamCbInfo) (z : Bool × H) : Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream) :=
  if info.cancel_fn = true ∧ v.cancel.ptr.isSome = true then
    Aeneas.Std.bind (inst.mp_cancel_new_child z.2 v.cancel info) fun y =>
      .ok (stream_h.STREAM_OK, y.2, cbV v z.1 info y.1)
  else .ok (stream_h.STREAM_OK, z.2, cbV v z.1 info { ptr := none })

/-- Whether the client can seek. -/
def cbProbe (h : H) (info : client.StreamCbInfo) : Aeneas.Std.Result (Bool × H) :=
  if info.seek_fn = true then
    Aeneas.Std.bind (inst.seek_fn h info 0#i64) fun y => .ok (decide (y.1 ≥ 0#i64), y.2)
  else .ok (false, h)

/-- `open_cb` once the client's open function has answered. -/
def cbOpened (y : (Aeneas.Std.I32 × client.StreamCbInfo) × H) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream) :=
  if y.1.1 < 0#i32 then
    if y.1.1 ≠ client.MPV_ERROR_LOADING_FAILED then
      Aeneas.Std.bind (inst.mp_msg y.2 v.log msg.MSGL_WARN cbWarn
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h =>
          .ok (stream_h.STREAM_ERROR, h, v)
    else .ok (stream_h.STREAM_ERROR, y.2, v)
  else if y.1.2.read_fn = true ∧ y.1.2.close_fn = true then
    Aeneas.Std.bind (cbProbe inst y.2 y.1.2) (cbEnd inst v y.1.2)
  else Aeneas.Std.bind (inst.mp_msg y.2 v.log msg.MSGL_FATAL cbMiss
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h =>
        .ok (stream_h.STREAM_ERROR, h, v)

/-- `open_cb` once the protocol has been looked up. -/
def cbFound (y : Option client.OpenRo × H) : Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream) :=
  match y.1 with
  | none => .ok (stream_h.STREAM_UNSUPPORTED, y.2, v)
  | some ro => Aeneas.Std.bind (inst.open_ro_fn y.2 ro (Aeneas.Std.alloc.vec.Vec.deref v.url)) (cbOpened inst v)

theorem cb_port (h : H) : stream_cb.open_cb inst h v =
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v.url)) fun u =>
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.path_utils.mp_split_proto u u) fun y =>
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 y.1) fun w =>
    Aeneas.Std.bind (inst.mp_streamcb_lookup h v.global (Aeneas.Std.alloc.vec.Vec.deref w)) (cbFound inst v) := by
  unfold stream_cb.open_cb stream_cb.url_proto
  refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun u => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun y => ?_)
  refine step_congr _ fun w => step_congr _ fun ⟨o, h1⟩ => ?_
  cases o with
  | none => rfl
  | some ro =>
    refine step_congr _ fun ⟨⟨r, info⟩, h2⟩ => ?_
    unfold cbOpened
    dsimp only
    by_cases h0 : r < 0#i32
    · refine (ite_eq_left h0).trans (Eq.trans ?_ (ite_eq_left h0).symm)
      by_cases h1 : r = client.MPV_ERROR_LOADING_FAILED
      · rw [ite_eq_right (fun h => bne_iff_ne.mp h h1), ite_eq_right (fun h => h h1)]
      · rw [ite_eq_left (bne_iff_ne.mpr h1), ite_eq_left h1]
        exact lifted (lifted rfl)
    · refine (ite_eq_right h0).trans (Eq.trans ?_ (ite_eq_right h0).symm)
      refine returned ?_
      cases hr : info.read_fn
      · rw [if_neg Bool.false_ne_true, if_neg fun h => Bool.false_ne_true h.1]
        exact lifted (lifted rfl)
      · rw [if_pos rfl]
        refine returned ?_
        cases hc : info.close_fn
        · rw [if_neg Bool.false_ne_true, if_neg fun h => Bool.false_ne_true h.2]
          exact lifted (lifted rfl)
        · rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
          have hp : stream_cb.probe_seek inst h2 info = cbProbe inst h2 info := by
            unfold stream_cb.probe_seek cbProbe
            exact returned rfl
          rw [hp]
          refine step_congr _ fun ⟨s, h3⟩ => ?_
          unfold cbEnd
          refine returned ?_
          cases s <;>
          · refine returned (returned ?_)
            cases hk : info.cancel_fn
            · rfl
            · refine returned ?_
              cases ho : v.cancel.ptr with
              | none => simp [cbV]
              | some x => (simp [cbV]) <;> rfl

end

end Equiv.StreamGen
