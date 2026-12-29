import StreamEquiv.CbPort
import StreamEquiv.FilePort
import StreamEquiv.CreateSteps

/-!
# The port's `stream_create_instance`, in one line for each step

`instance_new` cuts the URL at its NUL and at the path before it fills the
stream; both cuts are in range where `match_proto` gave the path
(`match_proto_le`), so the port is a run of calls of the world and then the
stream `newV`.
-/

set_option maxRecDepth 8192

deriving instance DecidableEq for rmpv_stream.backend.GetProtocolsFn

namespace Equiv.StreamGen
open Aeneas.Std (Slice)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

theorem silent_flag : stream_h.STREAM_SILENT = .ok 2#i32 := by unfold stream_h.STREAM_SILENT; rfl
theorem partial_flag : stream_h.STREAM_ALLOW_PARTIAL_READ = .ok 128#i32 := by unfold stream_h.STREAM_ALLOW_PARTIAL_READ; rfl
theorem noise_flag : stream_h.STREAM_LESS_NOISE = .ok 64#i32 := by unfold stream_h.STREAM_LESS_NOISE; rfl
theorem direct_flag : stream_h.STREAM_ORIGIN_DIRECT = .ok 4#i32 := by unfold stream_h.STREAM_ORIGIN_DIRECT; rfl
theorem origin_flags : stream_h.STREAM_ORIGIN_MASK = .ok 28#i32 := by unfold stream_h.STREAM_ORIGIN_MASK; rfl
theorem read_flag : stream_h.STREAM_READ = 0#i32 := by unfold stream_h.STREAM_READ; rfl

/-- The names a backend without a function for them is tried for. -/
theorem info_null {H : Type} (inst : host.Host H) (h : H) (I : backend.StreamInfo) (hg : I.get_protocols = .Null) :
    backend.info_protocols inst h I = .ok (I.protocols, h) := by
  have hc : backend.clone_protocols I.protocols = .ok I.protocols := by
    unfold backend.clone_protocols
    cases I.protocols with
    | none => rfl
    | some L =>
      dsimp only
      exact (congrArg (fun x => Aeneas.Std.bind x fun y => .ok (some y)) (copy_names
        (g := fun w n => backend.clone_protocols_loop L w n) L fun w n => backend.clone_protocols_loop.eq_1 L w n)).trans
          (Aeneas.Std.bind_ok _ _)
  unfold backend.info_protocols backend.has_get_protocols
  rw [hg]
  simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false]
  exact (congrArg (fun x => Aeneas.Std.bind x fun y => .ok (y, h)) hc).trans (Aeneas.Std.bind_ok _ _)

/-- And one with. -/
theorem info_get {H : Type} (inst : host.Host H) (h : H) (I : backend.StreamInfo) (hg : I.get_protocols ≠ .Null) :
    backend.info_protocols inst h I = Aeneas.Std.bind (if I.get_protocols = .LavfGetSafeProtocols then
      stream_lavf.get_safe_protocols inst h else stream_lavf.get_unsafe_protocols inst h) fun y => .ok (some y.1, y.2) := by
  unfold backend.info_protocols backend.has_get_protocols
  cases hI : I.get_protocols with
  | Null => exact absurd hI hg
  | LavfGetSafeProtocols =>
    rw [if_pos rfl]
    unfold backend.call_get_protocols
    simp only [Aeneas.Std.bind_ok, ite_true, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry]
  | LavfGetUnsafeProtocols =>
    rw [if_neg nofun]
    unfold backend.call_get_protocols
    simp only [Aeneas.Std.bind_ok, ite_true, Aeneas.Std.bind_assoc, Aeneas.Std.uncurry]

/-- The part of the URL that the backend is tried for. -/
theorem path_port_of {H : Type} (inst : host.Host H) (h : H) (I : backend.StreamInfo) (u : Slice Aeneas.Std.U8)
    (flags : Aeneas.Std.I32) :
    stream.instance_path inst h I u flags =
      if (flags &&& 32#i32 != 0#i32) = true then .ok (if I.local_fs = true then some 0#usize else none, h)
      else Aeneas.Std.bind (backend.info_protocols inst h I) fun y =>
        match y.1 with
        | none => .ok (some 0#usize, y.2)
        | some L => Aeneas.Std.bind (stream.instance_path_loop u (some 0#usize) L 0#usize false) fun p => .ok (p, y.2) := by
  unfold stream.instance_path
  rw [local_flag]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  split
  · split <;> rfl
  · rfl

/-- The stream that `stream_create_instance` fills for a backend. -/
def newV (ref : backend.StreamInfoRef) (u p : FText) (a : stream_h.StreamOpenArgs) (lg : msg.MpLog)
    (org ask : Aeneas.Std.I32) (refs : Bool) : stream_h.Stream :=
  .mk ref .Null .Null .Null .Null .Null .Null 0#i64 0#i32 (a.flags &&& 1#i32) org .Null u p none none none none none
    false false false false false false false refs (a.flags &&& 128#i32 != 0#i32) a.sinfo.isNone lg a.global a.cancel
    0#u64 0#u64 ask 0#u32 0#u32 0#u32 0#u32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8)

/-- The log a stream gets: the null log where the caller wants none. -/
def newLog {H : Type} (inst : host.Host H) (h : H) (I : backend.StreamInfo) (a : stream_h.StreamOpenArgs) :
    Aeneas.Std.Result (H × msg.MpLog) :=
  if (a.flags &&& 2#i32 != 0#i32) = true then
    Aeneas.Std.bind (inst.mp_null_log h) fun y => .ok (y.2, y.1)
  else Aeneas.Std.bind (inst.global_log h a.global) fun y =>
    Aeneas.Std.bind (inst.mp_log_new y.2 y.1 (Aeneas.Std.alloc.vec.Vec.deref I.name)) fun z => .ok (z.2, z.1)

theorem cstr_cnt (s : Slice Aeneas.Std.U8) :
    ∃ c : Slice Aeneas.Std.U8, rmpv_stream.rmpv_misc.clib.cstr s = .ok c ∧ c.val = Loop.cnt s.val := by
  rw [show @rmpv_stream.rmpv_misc.clib.cstr = @rmpv_misc.clib.cstr by with_unfolding_all rfl]
  unfold rmpv_misc.clib.cstr
  rw [Moved.strlen_cnt, Aeneas.Std.bind_ok]
  simp only [Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have hle := Loop.cnt_length_le s.val
  have hlt : (Aeneas.Std.UScalar.ofNatCore (Loop.cnt s.val).length (Loop.cnt_lt s) : Aeneas.Std.Usize).val ≤ s.length := by
    rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; exact hle
  split
  rotate_left
  · exact absurd hlt (by assumption)
  refine ⟨_, rfl, ?_⟩
  have h : s.val.take (Loop.cnt s.val).length = Loop.cnt s.val := by
    conv => lhs; arg 2; rw [Loop.cnt_split s.val]
    exact List.take_left
  simpa [List.slice] using h

/-- `instance_new`, for a path in the URL: the texts of the stream, then what it asks of the world. -/
theorem new_port {H : Type} (inst : host.Host H) (ref : backend.StreamInfoRef) (I : backend.StreamInfo)
    (a : stream_h.StreamOpenArgs) (k : Aeneas.Std.Usize) (hk : k.val ≤ (Loop.cnt a.url.val).length) :
    ∃ u p : FText, u.val = Loop.cnt a.url.val ∧ p.val = (Loop.cnt a.url.val).drop k.val ∧ ∀ h opts,
      stream.instance_new inst h ref I a k opts =
        Aeneas.Std.bind (newLog inst h I a) fun y =>
          Aeneas.Std.bind (if (a.flags &&& 64#i32 != 0#i32) = true then inst.mp_msg_set_max_level y.1 y.2 msg.MSGL_WARN
              else .ok y) fun z =>
            Aeneas.Std.bind (inst.get_access_references z.1 a.global) fun w =>
              .ok (newV ref u p a z.2 0#i32 (Aeneas.Std.IScalar.cast .I32 opts.buffer_size) w.1, w.2) := by
  obtain ⟨c, h1, h2⟩ := cstr_cnt (Aeneas.Std.alloc.vec.Vec.deref a.url)
  rw [Tree.deref_val] at h2
  have h3 : k.val ≤ c.val.length := by rw [h2]; exact hk
  obtain ⟨d, h4⟩ : ∃ d, Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) c { start := k } = .ok d := by
    simp only [Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · exact ⟨_, rfl⟩
    · rename_i h; exact absurd (by scalar_tac) h
  refine ⟨⟨c⟩, ⟨d⟩, h2, by rw [show (⟨d⟩ : FText).val = d.val from rfl, slice_from_val h4, h2], fun h opts => ?_⟩
  have hr : ∀ r, backend.stream_info_ref_copy r = .ok r := fun r => by cases r <;> rfl
  unfold stream.instance_new
  simp only [h1, silent_flag, partial_flag, noise_flag, write_flag, read_flag, Aeneas.Std.lift, Aeneas.Std.bind_ok, hr, to_vec_u8, h4,
    global.global_share, cancel.cancel_share, stream_h.stream_zeroed]
  unfold newLog
  by_cases f1 : (a.flags &&& 2#i32 != 0#i32) = true <;> by_cases f2 : (a.flags &&& 64#i32 != 0#i32) = true <;>
  · simp only [f1, f2, ite_true, Bool.false_eq_true, ite_false, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
    port_ends

theorem lev_v : msg.MSGL_V = Equiv.i32 5 := by
  unfold msg.MSGL_V
  rfl

/-- `"Opening %s\n"` -/
abbrev newOpening : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 11#usize [
    79#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8, 32#u8, 37#u8, 115#u8, 10#u8])

/-- `"No write access implemented.\n"` -/
abbrev newReadOnly : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 29#usize [
    78#u8, 111#u8, 32#u8, 119#u8, 114#u8, 105#u8, 116#u8, 101#u8, 32#u8, 97#u8, 99#u8, 99#u8, 101#u8, 115#u8,
    115#u8, 32#u8, 105#u8, 109#u8, 112#u8, 108#u8, 101#u8, 109#u8, 101#u8, 110#u8, 116#u8, 101#u8, 100#u8,
    46#u8, 10#u8])

/-- `instance_path_loop`, once a name of the list fits. -/
theorem path_loop_found (u : Slice Aeneas.Std.U8) (k : Option Aeneas.Std.Usize)
    (L : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (n : Aeneas.Std.Usize) :
    stream.instance_path_loop u k L n true = .ok k := by
  rw [stream.instance_path_loop]
  rfl

/-- `instance_path_loop`, at the end of the list. -/
theorem path_loop_end (u : Slice Aeneas.Std.U8) (k : Option Aeneas.Std.Usize)
    (L : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) {n : Aeneas.Std.Usize}
    (h : ¬ n.val < L.val.length) : stream.instance_path_loop u k L n false = .ok k := by
  rw [stream.instance_path_loop]
  simp only [Bool.false_eq_true, ite_false]
  exact if_neg fun h1 => h (usize_lt_len.1 h1)

/-- `instance_path_loop`, at a name of the list. -/
theorem path_loop_next (u : Slice Aeneas.Std.U8) (k : Option Aeneas.Std.Usize)
    (L : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) {n n1 : Aeneas.Std.Usize}
    (h : n.val < L.val.length) (h1 : (n + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok n1) :
    stream.instance_path_loop u k L n false =
      Aeneas.Std.bind (stream.match_proto u (Aeneas.Std.alloc.vec.Vec.deref L.val[n.val])) fun p =>
        stream.instance_path_loop u p L n1 p.isSome := by
  conv => lhs; rw [stream.instance_path_loop]
  simp only [Bool.false_eq_true, ite_false]
  refine (if_pos (usize_lt_len.2 h)).trans ?_
  rw [list_index L n h, h1]
  simp only [Aeneas.Std.bind_ok]
  refine step_congr _ fun p => ?_
  cases p <;> exact Aeneas.Std.bind_ok _ _

/-- The origin a stream gets from its caller's flags and its backend. -/
def newOrigin (I : backend.StreamInfo) (flags : Aeneas.Std.I32) (free : Bool) : Aeneas.Std.Result Aeneas.Std.I32 :=
  if free = true then .ok 4#i32
  else if (I.stream_origin != 0#i32) = true then stream.check_origin (flags &&& 28#i32) I.stream_origin
  else .ok (flags &&& 28#i32)

/-- `v` with the origin `o`. -/
def originV (v : stream_h.Stream) (o : Aeneas.Std.I32) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode o v.priv_ v.url
    v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming v.seekable v.fast_skip
    v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read v.autoprobed
    v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start
    v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- `instance_check`, for a URL that is not too long to be copied. -/
theorem check_port {H : Type} (inst : host.Host H) (h : H) (v : stream_h.Stream) (I : backend.StreamInfo)
    (flags : Aeneas.Std.I32) (opts : stream_h.StreamOpts) (hu : v.url.val.length < allocBound) :
    stream.instance_check inst h v I flags opts =
      Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_V newOpening
        (Aeneas.Std.Array.make 1#usize [.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]).to_slice) fun h1 =>
        if ((v.mode &&& 1#i32 != 0#i32) && !I.can_write) = true then
          Aeneas.Std.bind (inst.mp_msg h1 v.log msg.MSGL_DEBUG newReadOnly
            (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice) fun h2 => .ok (stream_h.STREAM_NO_MATCH, h2, v)
        else Aeneas.Std.bind (newOrigin I flags opts.load_unsafe_playlists) fun o =>
          .ok (if o = 0#i32 then stream_h.STREAM_UNSAFE else stream_h.STREAM_OK, h1, originV v o) := by
  unfold allocBound at hu
  unfold stream.instance_check
  obtain ⟨z, hz, hzv⟩ : ∃ z, (Aeneas.Std.core.num.I32.MAX / 8#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok z ∧ z.val = 268435455 := by
    obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.I32.div_spec (x := Aeneas.Std.core.num.I32.MAX) (y := 8#i32) (by decide)
      (fun h => absurd h.2 (by decide)))
    have h8 : (8#i32 : Aeneas.Std.I32).val = 8 := by decide
    have hm : (Aeneas.Std.core.num.I32.MAX : Aeneas.Std.I32).val = 2147483647 := by decide
    exact ⟨z, hz, hv.trans (by rw [h8, hm]; rfl)⟩
  rw [hz]
  simp only [write_flag, direct_flag, origin_flags, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine step_congr _ fun h1 => ?_
  rw [if_neg (by
    have h2 := Moved.hcast_val z (by omega)
    have h3 := Aeneas.Std.alloc.vec.Vec.len_val v.url
    intro h4
    have h5 : (Aeneas.Std.IScalar.hcast .Usize z : Aeneas.Std.Usize).val < (Aeneas.Std.alloc.vec.Vec.len v.url).val := h4
    rw [h2, h3, hzv] at h5
    have h6 : v.url.length = v.url.val.length := rfl
    omega)]
  have hend : ∀ o : Aeneas.Std.I32, (if o = 0#i32 then
        Aeneas.Std.Result.ok (stream_h.STREAM_UNSAFE, h1, originV v o) else .ok (stream_h.STREAM_OK, h1, originV v o)) =
      .ok (if o = 0#i32 then stream_h.STREAM_UNSAFE else stream_h.STREAM_OK, h1, originV v o) := fun o => by
    split <;> rfl
  unfold newOrigin
  cases hm : (v.mode &&& 1#i32 != 0#i32) <;> cases I.can_write <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  all_goals exact step_congr _ fun o => hend o

end Equiv.StreamGen
