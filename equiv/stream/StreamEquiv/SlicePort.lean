import StreamEquiv.RangePort
import StreamEquiv.OpenSteps
import Equiv.CtrPort

/-!
# The port's `open2` of `stream_slice.rs`, in one line for each step

And that the path it hands to the stream it wraps is no longer than the URL
it was cut from.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice Result)
open Aeneas.Std.alloc.vec (Vec)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

/-- `Inner stream '%s' is a directory\n` -/
abbrev innerDir : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 33#usize [73#u8, 110#u8, 110#u8, 101#u8, 114#u8, 32#u8, 115#u8,
    116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 32#u8, 105#u8, 115#u8, 32#u8, 97#u8,
    32#u8, 100#u8, 105#u8, 114#u8, 101#u8, 99#u8, 116#u8, 111#u8, 114#u8, 121#u8, 10#u8])

/-- `Non-seekable stream '%s' can't be used with 'slice://'\n` -/
abbrev innerFixed : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 55#usize [78#u8, 111#u8, 110#u8, 45#u8, 115#u8, 101#u8, 101#u8,
    107#u8, 97#u8, 98#u8, 108#u8, 101#u8, 32#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 32#u8, 39#u8, 37#u8,
    115#u8, 39#u8, 32#u8, 99#u8, 97#u8, 110#u8, 39#u8, 116#u8, 32#u8, 98#u8, 101#u8, 32#u8, 117#u8, 115#u8, 101#u8,
    100#u8, 32#u8, 119#u8, 105#u8, 116#u8, 104#u8, 32#u8, 39#u8, 115#u8, 108#u8, 105#u8, 99#u8, 101#u8, 58#u8, 47#u8,
    47#u8, 39#u8, 10#u8])

/-- The one argument of a message: a text of the port's. -/
abbrev textArg (u : Vec Aeneas.Std.U8) : Slice rmpv_misc.cprintf.CArg :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref u))])

/-- `v` with the functions of `stream_slice.c`. -/
def sliceV (v : stream_h.Stream) : stream_h.Stream :=
  .mk v.info .SliceFillBuffer v.write_buffer .SliceSeek .SliceGetSize v.control .SliceClose v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- And opened over the stream `iv`, from `s` to `e`. -/
def sliceDone (v : stream_h.Stream) (o : Aeneas.Std.I32) (iv : stream_h.Stream) (s e : Aeneas.Std.I64) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    o (.Slicing (stream_slice.Priv.mk s e (some iv))) v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type v.streaming true v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

section
variable {H : Type} (inst : host.Host H)

/-- What an open returns. -/
abbrev Opened2 (H : Type) : Type := Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs

/-- The stream it made is of no use: a message, and it is freed. -/
def innerFail (t : Slice Aeneas.Std.U8) (h : H) (v iv : stream_h.Stream) (a : stream_h.StreamOpenArgs) : Result (Opened2 H) :=
  Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_FATAL t (textArg iv.url)) fun h1 =>
    Aeneas.Std.bind (stream.free_stream inst h1 (some iv)) fun h2 => .ok (stream_h.STREAM_ERROR, h2, v, a)

/-- The end of the open: the stream wrapped is at the start of the slice. -/
def sliceStartAt (h : H) (v iv : stream_h.Stream) (s e : Aeneas.Std.I64) (a : stream_h.StreamOpenArgs) : Result (Opened2 H) :=
  if s ≠ 0#i64 then
    Aeneas.Std.bind (stream_slice.seek inst h (sliceDone v iv.stream_origin iv s e) 0#i64) fun y => .ok (stream_h.STREAM_OK, y.2.1, y.2.2, a)
  else .ok (stream_h.STREAM_OK, h, sliceDone v iv.stream_origin iv s e, a)

/-- What is done with the stream made. -/
def sliceRest (v : stream_h.Stream) (s e : Aeneas.Std.I64) (u : Vec Aeneas.Std.U8)
    (z : (Aeneas.Std.I32 × Option stream_h.Stream) × H × stream_h.StreamOpenArgs) : Result (Opened2 H) :=
  match z.1.2 with
  | none => .ok (z.1.1, z.2.1, v, { z.2.2 with url := u })
  | some iv =>
    if iv.is_directory = true then innerFail inst innerDir z.2.1 v iv { z.2.2 with url := u }
    else if iv.seekable = true then sliceStartAt inst z.2.1 v iv s e { z.2.2 with url := u }
    else innerFail inst innerFixed z.2.1 v iv { z.2.2 with url := u }

theorem inner_port (h : H) (v iv : stream_h.Stream) : stream_slice.check_inner inst h v iv =
    if iv.is_directory = true then Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_FATAL innerDir (textArg iv.url)) fun h1 => .ok (stream_h.STREAM_ERROR, h1)
    else if iv.seekable = true then .ok (stream_h.STREAM_OK, h)
    else Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_FATAL innerFixed (textArg iv.url)) fun h1 => .ok (stream_h.STREAM_ERROR, h1) := by
  unfold stream_slice.check_inner
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

theorem slice_port (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) : stream_slice.open2 inst h v a =
    Aeneas.Std.bind (stream_slice.parse_slice_range inst h (sliceV v)) fun y =>
      if y.1.1 ≠ stream_h.STREAM_OK then .ok (y.1.1, y.2.1, y.2.2, a)
      else Aeneas.Std.bind (stream.stream_create_with_args inst y.2.1 { a with url := y.2.2.path }) (sliceRest inst y.2.2 y.1.2.1 y.1.2.2 a.url) := by
  have he : ∀ x, x ≠ stream_h.STREAM_OK ↔ (x != stream_h.STREAM_OK) = true := fun x => by simp
  have ho : (stream_h.STREAM_OK != stream_h.STREAM_OK) = false := by simp
  have hn : (stream_h.STREAM_ERROR != stream_h.STREAM_OK) = true := by unfold stream_h.STREAM_ERROR stream_h.STREAM_OK; decide
  rw [stream_slice.open2]
  refine step_congr _ fun ⟨⟨r, s, e⟩, h1, v1⟩ => ?_
  show (if (r != stream_h.STREAM_OK) = true then _ else _) = _
  by_cases hr : (r != stream_h.STREAM_OK) = true
  · rw [ite_eq_left hr, ite_eq_left ((he r).mpr hr)]
  rw [ite_eq_right hr, ite_eq_right (fun h => hr ((he r).mp h))]
  refine (congrArg (Aeneas.Std.bind · _) (CtrPort.clone_bytes _)).trans ((Aeneas.Std.bind_ok _ _).trans ?_)
  refine step_congr _ fun ⟨⟨r2, o⟩, h2, a2⟩ => ?_
  cases o with
  | none => rfl
  | some iv =>
    dsimp only [sliceRest]
    show Aeneas.Std.bind (stream_slice.check_inner inst h2 v1 iv) _ = _
    rw [inner_port]
    have fail : ∀ t (k : Aeneas.Std.I32 × H → Result (Opened2 H)), (∀ x, k (stream_h.STREAM_ERROR, x) =
          Aeneas.Std.bind (stream.free_stream inst x (some iv)) fun h2 => .ok (stream_h.STREAM_ERROR, h2, v1, { a2 with url := a.url })) →
        Aeneas.Std.bind (Aeneas.Std.bind (inst.mp_msg h2 v1.log msg.MSGL_FATAL t (textArg iv.url)) fun h1 => .ok (stream_h.STREAM_ERROR, h1)) k =
        innerFail inst t h2 v1 iv { a2 with url := a.url } := fun t k hk =>
      (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun x => (Aeneas.Std.bind_ok _ _).trans (hk x))
    by_cases hd : iv.is_directory = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      refine fail _ _ fun x => ?_
      show (if (stream_h.STREAM_ERROR != stream_h.STREAM_OK) = true then _ else _) = _
      rw [ite_eq_left hn]
    · rw [ite_eq_right hd, ite_eq_right hd]
      by_cases hs : iv.seekable = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        refine (Aeneas.Std.bind_ok _ _).trans ?_
        show (if (stream_h.STREAM_OK != stream_h.STREAM_OK) = true then _ else _) = _
        rw [ite_eq_right (by rw [ho]; decide)]
        show (if (s != 0#i64) = true then _ else _) = _
        unfold sliceStartAt
        by_cases h0 : s = 0#i64
        · rw [ite_eq_right fun h => bne_iff_ne.mp h h0, ite_eq_right fun h => h h0]; rfl
        · rw [ite_eq_left (bne_iff_ne.mpr h0), ite_eq_left h0]; rfl
      · rw [ite_eq_right hs, ite_eq_right hs]
        refine fail _ _ fun x => ?_
        show (if (stream_h.STREAM_ERROR != stream_h.STREAM_OK) = true then _ else _) = _
        rw [ite_eq_left hn]

/-- The seek to the start of the slice. -/
theorem start_port (h : H) (v iv : stream_h.Stream) (o : Aeneas.Std.I32) (s e : Aeneas.Std.I64) :
    stream_slice.seek inst h (sliceDone v o iv s e) 0#i64 =
      Aeneas.Std.bind (Aeneas.Std.core.num.I64.MAX - s : Result Aeneas.Std.I64) fun i =>
        if 0#i64 > i then .ok (0#i32, h, sliceDone v o iv s e)
        else Aeneas.Std.bind (0#i64 + s : Result Aeneas.Std.I64) fun i1 =>
          Aeneas.Std.bind (stream.stream_seek inst h iv i1) fun y => .ok (if y.1 = true then 1#i32 else 0#i32, y.2.1, sliceDone v o y.2.2 s e) := by
  rw [stream_slice.seek]
  refine step_congr _ fun i => ?_
  split
  · rfl
  · refine step_congr _ fun i1 => step_congr _ fun ⟨b, h1, iv1⟩ => ?_
    cases b <;> rfl

/-! ## How long the path is -/

theorem port_split_len {s t : Slice Aeneas.Std.U8} {y} (h : rmpv_stream.rmpv_misc.bstr.bstr_split_tok s t = .ok y) :
    y.2.2.val.length ≤ s.val.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_split_tok at h
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨w, hw, h⟩ := r_bind_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact port_cut_len hw

theorem port_strto0_len {s : Slice Aeneas.Std.U8} {w : Vec Aeneas.Std.U8} (h : rmpv_stream.rmpv_misc.bstr.bstrto0 s = .ok w) :
    w.val.length ≤ s.val.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstrto0 rmpv_stream.rmpv_misc.bstr.bstrdup0 rmpv_stream.rmpv_misc.clib.strndup at h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨t, ht, h⟩ := r_bind_ok h
  rw [to_vec_u8] at h
  cases Aeneas.Std.Result.ok_injective h
  simp only [Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index] at ht
  split at ht
  · cases Aeneas.Std.Result.ok_injective ht
    rw [← Tree.deref_val, deref_mk]
    simp
  · simp at ht

theorem range_fail_same {v : stream_h.Stream} {t : Slice Aeneas.Std.U8} {h : H} {y} (e : rangeFail inst v t h = .ok y) : y.2.2 = v := by
  obtain ⟨_, _, e⟩ := r_bind_ok e
  cases Aeneas.Std.Result.ok_injective e; rfl

theorem range_ends_same {v : stream_h.Stream} {s x : Aeneas.Std.I64} {h : H} {y} (e : rangeEnds inst v s x h = .ok y) : y.2.2 = v := by
  unfold rangeEnds at e
  split at e
  · split at e
    · obtain ⟨_, _, e⟩ := r_bind_ok e
      cases Aeneas.Std.Result.ok_injective e; rfl
    · cases Aeneas.Std.Result.ok_injective e; rfl
  · cases Aeneas.Std.Result.ok_injective e; rfl

theorem range_sum_same {v : stream_h.Stream} {s x : Aeneas.Std.I64} {f : Bool} {h : H} {y} (e : rangeSum inst v s f x h = .ok y) : y.2.2 = v := by
  unfold rangeSum at e
  split at e
  · obtain ⟨_, _, e⟩ := r_bind_ok e
    split at e
    · exact range_fail_same inst e
    · obtain ⟨_, _, e⟩ := r_bind_ok e
      exact range_ends_same inst e
  · exact range_ends_same inst e

theorem range_cut_same {v : stream_h.Stream} {f : Bool} {a x : Slice Aeneas.Std.U8} {h : H} {y} (e : rangeCut inst v h f a x = .ok y) : y.2.2 = v := by
  unfold rangeCut at e
  split at e
  · exact range_fail_same inst e
  · split at e
    · exact range_fail_same inst e
    · obtain ⟨_, _, e⟩ := r_bind_ok e
      unfold rangeMax at e
      split at e
      · cases Aeneas.Std.Result.ok_injective e; rfl
      · obtain ⟨_, _, e⟩ := r_bind_ok e
        split at e
        · obtain ⟨_, _, e⟩ := r_bind_ok e
          split at e
          · cases Aeneas.Std.Result.ok_injective e; rfl
          · exact range_sum_same inst e
        · exact range_sum_same inst e

/-- The path that `parse_slice_range` sets is a part of the URL. -/
theorem range_path {v : stream_h.Stream} {h : H} {y} {n : Nat} (e : stream_slice.parse_slice_range inst h v = .ok y)
    (hu : v.url.val.length < n) (hp : v.path.val.length < n) : y.2.2.path.val.length < n := by
  rw [range_port] at e
  obtain ⟨b, hb, e⟩ := r_bind_ok e
  obtain ⟨t, ht, e⟩ := r_bind_ok e
  have h1 := port_bstr0_len hb
  rw [Tree.deref_val] at h1
  have h2 := port_split_len ht
  split at e
  · split at e
    · rw [range_fail_same inst e]; exact hp
    · obtain ⟨w, hw, e⟩ := r_bind_ok e
      obtain ⟨_, _, e⟩ := r_bind_ok e
      obtain ⟨_, _, e⟩ := r_bind_ok e
      have h3 := port_strto0_len hw
      rw [range_cut_same inst e]
      show w.val.length < n
      omega
  · rw [range_fail_same inst e]; exact hp

end

end Equiv.StreamGen
