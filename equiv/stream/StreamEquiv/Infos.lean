import Equiv.StaticMembers
import Equiv.StaticWalk
import StreamEquiv.Structs
import Stream

/-!
# The backends' `stream_info`s

Each backend of mpv is a static `struct stream_info_st`, and the port names it
by a value of `StreamInfoRef`, from which `stream_info` builds the same
record. `info_is` says so of all fifteen: the C object `infoPtr si` holds the
members of the port's `stream_info si`, as `Statics.init` leaves them.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The C object the port's name of a backend stands for. -/
def infoPtr : backend.StreamInfoRef → Ptr
  | .Memory => Stream.Statics.g_stream_info_memory
  | .Null => Stream.Statics.g_stream_info_null
  | .Slicing => Stream.Statics.g_stream_info_slice
  | .Cb => Stream.Statics.g_stream_info_cb
  | .Concat => Stream.Statics.g_Stream_Stream_concat_c_stream_info_concat
  | .Mpv => Stream.Statics.g_stream_info_mpv
  | .Avdevice => Stream.Statics.g_stream_info_avdevice
  | .Mf => Stream.Statics.g_stream_info_mf
  | .Edl => Stream.Statics.g_stream_info_edl
  | .File => Stream.Statics.g_stream_info_file
  | .AesCtr => Stream.Statics.g_stream_info_aes_ctr
  | .Fd => Stream.Statics.g_stream_info_fd
  | .Ffmpeg => Stream.Statics.g_stream_info_ffmpeg
  | .FfmpegUnsafe => Stream.Statics.g_stream_info_ffmpeg_unsafe
  | .Env => Stream.Statics.g_stream_info_env

/-- The C function the port's name of an `open` stands for. -/
def openPtr : backend.OpenFn → Ptr
  | .Null => .null
  | .NullOpenS => .fn "Stream.Stream_null_c.open_s"
  | .CbOpenCb => .fn "Stream.Stream_cb_c.open_cb"
  | .MpvOpenMpv => .fn "Stream.Stream_mpv_c.open_mpv"
  | .AvdeviceOpenF => .fn "Stream.Stream_avdevice_c.open_f"
  | .MfStreamOpen => .fn "Stream.Stream_mf_c.mf_stream_open"
  | .EdlSOpen => .fn "Stream.Stream_edl_c.s_open"
  | .LavfOpenF => .fn "Stream.Stream_lavf_c.open_f"

/-- As `openPtr`, for an `open2`. -/
def open2Ptr : backend.Open2Fn → Ptr
  | .Null => .null
  | .MemoryOpen2 => .fn "Stream.Stream_memory_c.open2"
  | .ConcatOpen2 => .fn "Stream.Stream_concat_c.open2"
  | .SliceOpen2 => .fn "Stream.Stream_slice_c.open2"
  | .FileOpenF => .fn "Stream.Stream_file_c.open_f"
  | .AesCtrOpen2 => .fn "Stream.Stream_aes_ctr_c.open2"
  | .EnvOpen2 => .fn "Stream.Stream_env_c.open2"

/-- As `openPtr`, for a `get_protocols`. -/
def getPtr : backend.GetProtocolsFn → Ptr
  | .Null => .null
  | .LavfGetSafeProtocols => .fn "Stream.Stream_lavf_c.get_safe_protocols"
  | .LavfGetUnsafeProtocols => .fn "Stream.Stream_lavf_c.get_unsafe_protocols"

/-- The `struct stream_info_st` at `p` is the port's `I`. -/
structure InfoIs (m : Mem) (p : Ptr) (I : backend.StreamInfo) : Prop where
  title : ∃ np, FieldIs m p (0 : Nat) Ptr np ∧ IsCStr m np (Aeneas.Std.alloc.vec.Vec.deref I.name)
  opens : FieldIs m p (8 : Nat) Ptr (openPtr I.«open»)
  opens2 : FieldIs m p (16 : Nat) Ptr (open2Ptr I.open2)
  names : InfoAt m p (32 : Nat) (24 : Nat) (fun f g => f = getPtr g) I.get_protocols I.protocols
  can_write : FieldIs m p (40 : Nat) Bool I.can_write
  local_fs : FieldIs m p (41 : Nat) Bool I.local_fs
  origin : FieldIs m p (44 : Nat) I32 (Tree.cI32 I.stream_origin)

/-- `InfoIs` of a static object and the port's record of it. -/
macro "info_static " hw:ident h0:ident hx:ident : tactic => `(tactic| (
  port_rows
  constructor
  · refine Equiv.FieldIs.ptr_of_wrote (o := 0) (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx
      (by wrote_run) (by decide +kernel) ?_
    wrote_ptr
    unfold Equiv.IsCStr
    simp only [Equiv.Tree.deref_val, *]
    static_text $hw $h0 $hx
  · dsimp only; static_member $hw $h0 $hx 8
  · dsimp only; static_member $hw $h0 $hx 16
  · dsimp only; static_info $hw $h0 $hx 32 24 => exact rfl
  · dsimp only; static_member $hw $h0 $hx 40
  · dsimp only; static_member $hw $h0 $hx 41
  · dsimp only; static_member $hw $h0 $hx 44))

set_option maxHeartbeats 4000000 in
/-- Each static `struct stream_info_st` is the port's record of the same backend. -/
theorem info_is {m : Mem} (h_statics : StaticsReady Stream.Statics.init m) (si : backend.StreamInfoRef) :
    ∃ I, backend.stream_info si = .ok I ∧ InfoIs m (infoPtr si) I := by
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  cases si
  · change ∃ I, stream_memory.stream_info_memory = .ok I ∧ InfoIs m (.obj 33 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_null.stream_info_null = .ok I ∧ InfoIs m (.obj 34 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_slice.stream_info_slice = .ok I ∧ InfoIs m (.obj 38 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_cb.stream_info_cb = .ok I ∧ InfoIs m (.obj 41 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_concat.stream_info_concat = .ok I ∧ InfoIs m (.obj 52 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_mpv.stream_info_mpv = .ok I ∧ InfoIs m (.obj 31 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_avdevice.stream_info_avdevice = .ok I ∧ InfoIs m (.obj 32 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_mf.stream_info_mf = .ok I ∧ InfoIs m (.obj 35 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_edl.stream_info_edl = .ok I ∧ InfoIs m (.obj 36 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_file.stream_info_file = .ok I ∧ InfoIs m (.obj 37 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_aes_ctr.stream_info_aes_ctr = .ok I ∧ InfoIs m (.obj 39 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_file.stream_info_fd = .ok I ∧ InfoIs m (.obj 40 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_lavf.stream_info_ffmpeg = .ok I ∧ InfoIs m (.obj 42 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_lavf.stream_info_ffmpeg_unsafe = .ok I ∧ InfoIs m (.obj 43 0) I
    info_static h_walk h0 hx
  · change ∃ I, stream_env.stream_info_env = .ok I ∧ InfoIs m (.obj 44 0) I
    info_static h_walk h0 hx

theorem infoPtr_obj (si : backend.StreamInfoRef) : ∃ i, infoPtr si = .obj i 0 := by
  cases si <;> exact ⟨_, rfl⟩

/-- The static variable `mp_null_log`. -/
theorem null_log_is {m : Mem} (h_statics : StaticsReady Stream.Statics.init m) :
    FieldIs m Stream.Statics.g_mp_null_log 0 Ptr Stream.Statics.g_Common_Msg_c_null_log := by
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  static_member h_walk h0 hx 0

end Equiv.StreamGen
