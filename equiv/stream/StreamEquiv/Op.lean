import StreamEquiv.Io
import StreamEquiv.CloseFuel

/-!
# mpv's own opens behind the static `stream_info`s

A backend's open may open another stream: a slice and an encrypted stream the one they wrap, `stream_lavf.c` the file of the
cookies. `op n` is all of them with fuel for `n` such opens, one inside the other: at 0 none is left, and at `n + 1` each is the
emitted function with `n` fuel, whose calls through a `stream_info` lead to `op n`. The streams that an open makes are read by
`x n` and closed by `k n`, which are `io n` and `closeFns` where the theorems use it. `op_le` says that more fuel changes no run.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A C function for each `open` of the port's enums. -/
structure OpFns where
  opens : backend.OpenFn → Ptr → M I32
  opens2 : backend.Open2Fn → Ptr → Ptr → M I32

/-- Each runs as the other's does, or runs out of fuel. -/
structure OpLe (c c' : OpFns) : Prop where
  opens : ∀ f s, FuelLe (c.opens f s) (c'.opens f s)
  opens2 : ∀ f s a, FuelLe (c.opens2 f s a) (c'.opens2 f s a)

/-- A C function for each `close`. -/
abbrev Closes := backend.CloseFn → Ptr → M Unit

/-! The instances by which the emitted functions call through a pointer. -/

section
variable (c : OpFns) (k : Closes) (n : Nat)
abbrev OpFns.null : Stream.Ext.Stream_Stream_null_c_open_s := ⟨c.opens .NullOpenS⟩
abbrev OpFns.cb : Stream.Ext.Stream_Stream_cb_c_open_cb := ⟨c.opens .CbOpenCb⟩
abbrev OpFns.mpv : Stream.Ext.Stream_Stream_mpv_c_open_mpv := ⟨c.opens .MpvOpenMpv⟩
abbrev OpFns.avdevice : Stream.Ext.Stream_Stream_avdevice_c_open_f := ⟨c.opens .AvdeviceOpenF⟩
abbrev OpFns.mf : Stream.Ext.Stream_Stream_mf_c_mf_stream_open := ⟨c.opens .MfStreamOpen⟩
abbrev OpFns.edl : Stream.Ext.Stream_Stream_edl_c_s_open := ⟨c.opens .EdlSOpen⟩
abbrev OpFns.lavf : Stream.Ext.Stream_Stream_lavf_c_open_f := ⟨c.opens .LavfOpenF⟩
abbrev OpFns.memory : Stream.Ext.Stream_Stream_memory_c_open2 := ⟨c.opens2 .MemoryOpen2⟩
abbrev OpFns.concat : Stream.Ext.Stream_Stream_concat_c_open2 := ⟨c.opens2 .ConcatOpen2⟩
abbrev OpFns.slice : Stream.Ext.Stream_Stream_slice_c_open2 := ⟨c.opens2 .SliceOpen2⟩
abbrev OpFns.file : Stream.Ext.Stream_Stream_file_c_open_f := ⟨c.opens2 .FileOpenF⟩
abbrev OpFns.aesCtr : Stream.Ext.Stream_Stream_aes_ctr_c_open2 := ⟨c.opens2 .AesCtrOpen2⟩
abbrev OpFns.env : Stream.Ext.Stream_Stream_env_c_open2 := ⟨c.opens2 .EnvOpen2⟩
abbrev Closes.ofAesCtr : Stream.Ext.Stream_Stream_aes_ctr_c_s_close := ⟨k .AesCtrClose⟩
abbrev Closes.ofCb : Stream.Ext.Stream_Stream_cb_c_s_close := ⟨k .CbClose⟩
abbrev Closes.ofConcat : Stream.Ext.Stream_Stream_concat_c_s_close := ⟨k .ConcatClose⟩
abbrev Closes.ofFile : Stream.Ext.Stream_Stream_file_c_s_close := ⟨k .FileClose⟩
abbrev Closes.ofLavf : Stream.Ext.Stream_Stream_lavf_c_close_f := ⟨k .LavfCloseF⟩
abbrev Closes.ofSlice : Stream.Ext.Stream_Stream_slice_c_s_close := ⟨k .SliceClose⟩
end

section
variable [Adjacency] [Stream.Ext.«__errno_location»] [Stream.Ext.av_aes_alloc] [Stream.Ext.av_aes_init] [Stream.Ext.av_dict_free]
  [Stream.Ext.av_dict_get] [Stream.Ext.av_dict_set] [Stream.Ext.av_free] [Stream.Ext.av_opt_get] [Stream.Ext.avio_open2]
  [Stream.Ext.«char**(*)(void)»] [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.«int(*)(struct_stream*,long)»]
  [Stream.Ext.«long(*)(struct_stream*)»] [Stream.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«void(*)(struct_stream*)»] [Stream.Ext.fcntl]
  [Stream.Ext.fstat] [Stream.Ext.fstatfs] [Stream.Ext.getenv] [Stream.Ext.lseek] [Stream.Ext.m_option_parse]
  [Stream.Ext.mp_cancel_new] [Stream.Ext.mp_cancel_set_cb] [Stream.Ext.mp_cancel_set_parent] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_get_config_group]
  [Stream.Ext.mp_get_user_path] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg]
  [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.mp_strerror_buf] [Stream.Ext.mp_streamcb_lookup] [Stream.Ext.«open»] [Stream.Ext.snprintf]
  [Stream.Ext.strncasecmp] [Stream.Ext.strstr] [Stream.Ext.strtol] [Stream.Ext.ta_asprintf] [Stream.Ext.ta_talloc_asprintf_append]
  [Stream.Ext.ta_talloc_asprintf_append_buffer]
  [Misc.Ext.strncasecmp] [Stream.Ext.write] [Stream.Ext.avio_write] [Stream.Ext.avio_flush]

/-- The emitted functions, with `n` fuel and `c`, `x` and `k` behind the
pointers they call through. -/
def opOver (n : Nat) (x : IoFns) (k : Closes) (c : OpFns) : OpFns :=
  letI := c.null
  letI := c.cb
  letI := c.mpv
  letI := c.avdevice
  letI := c.mf
  letI := c.edl
  letI := c.lavf
  letI := c.memory
  letI := c.concat
  letI := c.slice
  letI := c.file
  letI := c.aesCtr
  letI := c.env
  letI := Closes.ofAesCtr k
  letI := Closes.ofCb k
  letI := Closes.ofConcat k
  letI := Closes.ofFile k
  letI := Closes.ofLavf k
  letI := Closes.ofSlice k
  letI := x.fillAesCtr
  letI := x.fillBs
  letI := x.fillCb
  letI := x.fillConcat
  letI := x.fillFile
  letI := x.fillLavf
  letI := x.fillSlice
  letI := x.seekAesCtr
  letI := x.seekBs
  letI := x.seekCb
  letI := x.seekConcat
  letI := x.seekFile
  letI := x.seekLavf
  letI := x.seekSlice
  letI := x.sizeAesCtr
  letI := x.sizeBs
  letI := x.sizeCb
  letI := x.sizeConcat
  letI := x.sizeFile
  letI := x.sizeLavf
  letI := x.sizeSlice
  letI := fileWrite
  letI := lavfWrite
  letI : Stream.Ext.Stream_Stream_aes_ctr_c_priv_destructor := ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩
  letI : Stream.Ext.Stream_Stream_lavf_c_get_safe_protocols := ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols n⟩
  letI : Stream.Ext.Stream_Stream_lavf_c_get_unsafe_protocols := ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols n⟩
  letI : Stream.Ext.bstr_split_tok := ⟨Misc.Misc.Bstr_c.bstr_split_tok n⟩
  letI : Stream.Ext.bstr_eatstart := ⟨Misc.Misc.Bstr_c.bstr_eatstart n⟩
  letI : Stream.Ext.bstrcmp := ⟨Misc.Misc.Bstr_c.bstrcmp n⟩
  letI : Stream.Ext.bstrcasecmp := ⟨Misc.Misc.Bstr_c.bstrcasecmp n⟩
  letI : Stream.Ext.mp_round_next_power_of_2 := ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩
  { opens := fun
      | .Null => fun _ => Achates.ub "call through a null pointer"
      | .NullOpenS => fun s => Stream.Stream.Stream_null_c.open_s n s
      | .CbOpenCb => fun s => Stream.Stream.Stream_cb_c.open_cb n s
      | .MpvOpenMpv => fun s => Stream.Stream.Stream_mpv_c.open_mpv n s
      | .AvdeviceOpenF => fun s => Stream.Stream.Stream_avdevice_c.open_f n s
      | .MfStreamOpen => fun s => Stream.Stream.Stream_mf_c.mf_stream_open n s
      | .EdlSOpen => fun s => Stream.Stream.Stream_edl_c.s_open n s
      | .LavfOpenF => fun s => Stream.Stream.Stream_lavf_c.open_f n s
    opens2 := fun
      | .Null => fun _ _ => Achates.ub "call through a null pointer"
      | .MemoryOpen2 => fun s a => Stream.Stream.Stream_memory_c.open2 n s a
      | .ConcatOpen2 => fun s a => Stream.Stream.Stream_concat_c.open2 n s a
      | .SliceOpen2 => fun s a => Stream.Stream.Stream_slice_c.open2 n s a
      | .FileOpenF => fun s a => Stream.Stream.Stream_file_c.open_f n s a
      | .AesCtrOpen2 => fun s a => Stream.Stream.Stream_aes_ctr_c.open2 n s a
      | .EnvOpen2 => fun s a => Stream.Stream.Stream_env_c.open2 n s a }

/-- No function has fuel left. -/
def opNone : OpFns := ⟨fun _ _ => throw .outOfFuel, fun _ _ _ => throw .outOfFuel⟩

/-- mpv's opens, with fuel for `n` of them inside one another. -/
def op (x : Nat → IoFns) (k : Nat → Closes) : Nat → OpFns
  | 0 => opNone
  | n + 1 => opOver n (x n) (k n) (op x k n)

/-! ## More fuel changes no run -/

section
variable (n : Nat) {x x' : IoFns} {k k' : Closes} {c c' : OpFns} (hf : ∀ f s b l, FuelLe (x.fill f s b l) (x'.fill f s b l))
  (hs : ∀ f s p, FuelLe (x.seek f s p) (x'.seek f s p)) (hz : ∀ f s, FuelLe (x.size f s) (x'.size f s))
  (hk : ∀ f s, FuelLe (k f s) (k' f s)) (h1 : ∀ f s, FuelLe (c.opens f s) (c'.opens f s))
  (h2 : ∀ f s a, FuelLe (c.opens2 f s a) (c'.opens2 f s a))
include hf hs hz hk h1 h2

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem null_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .NullOpenS s) ((opOver (n + 1) x' k' c').opens .NullOpenS s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem cb_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .CbOpenCb s) ((opOver (n + 1) x' k' c').opens .CbOpenCb s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem mpv_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .MpvOpenMpv s) ((opOver (n + 1) x' k' c').opens .MpvOpenMpv s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem avdevice_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .AvdeviceOpenF s) ((opOver (n + 1) x' k' c').opens .AvdeviceOpenF s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem mf_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .MfStreamOpen s) ((opOver (n + 1) x' k' c').opens .MfStreamOpen s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem edl_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .EdlSOpen s) ((opOver (n + 1) x' k' c').opens .EdlSOpen s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem lavf_open_le (s : Ptr) : FuelLe ((opOver n x k c).opens .LavfOpenF s) ((opOver (n + 1) x' k' c').opens .LavfOpenF s) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem memory_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .MemoryOpen2 s a) ((opOver (n + 1) x' k' c').opens2 .MemoryOpen2 s a) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem concat_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .ConcatOpen2 s a) ((opOver (n + 1) x' k' c').opens2 .ConcatOpen2 s a) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem slice_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .SliceOpen2 s a) ((opOver (n + 1) x' k' c').opens2 .SliceOpen2 s a) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem file_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .FileOpenF s a) ((opOver (n + 1) x' k' c').opens2 .FileOpenF s a) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem aesCtr_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .AesCtrOpen2 s a) ((opOver (n + 1) x' k' c').opens2 .AesCtrOpen2 s a) := by
  dsimp only [opOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem env_open_le (s a : Ptr) : FuelLe ((opOver n x k c).opens2 .EnvOpen2 s a) ((opOver (n + 1) x' k' c').opens2 .EnvOpen2 s a) := by
  dsimp only [opOver]
  tree_fuel

theorem opOver_le : OpLe (opOver n x k c) (opOver (n + 1) x' k' c') where
  opens := fun
    | .Null, _ => FuelLe.refl _
    | .NullOpenS, s => null_open_le n hf hs hz hk h1 h2 s
    | .CbOpenCb, s => cb_open_le n hf hs hz hk h1 h2 s
    | .MpvOpenMpv, s => mpv_open_le n hf hs hz hk h1 h2 s
    | .AvdeviceOpenF, s => avdevice_open_le n hf hs hz hk h1 h2 s
    | .MfStreamOpen, s => mf_open_le n hf hs hz hk h1 h2 s
    | .EdlSOpen, s => edl_open_le n hf hs hz hk h1 h2 s
    | .LavfOpenF, s => lavf_open_le n hf hs hz hk h1 h2 s
  opens2 := fun
    | .Null, _, _ => FuelLe.refl _
    | .MemoryOpen2, s, a => memory_open_le n hf hs hz hk h1 h2 s a
    | .ConcatOpen2, s, a => concat_open_le n hf hs hz hk h1 h2 s a
    | .SliceOpen2, s, a => slice_open_le n hf hs hz hk h1 h2 s a
    | .FileOpenF, s, a => file_open_le n hf hs hz hk h1 h2 s a
    | .AesCtrOpen2, s, a => aesCtr_open_le n hf hs hz hk h1 h2 s a
    | .EnvOpen2, s, a => env_open_le n hf hs hz hk h1 h2 s a

end

theorem op_le {x : Nat → IoFns} {k : Nat → Closes} (hx : ∀ n, IoLe (x n) (x (n + 1))) (hk : ∀ n f s, FuelLe (k n f s) (k (n + 1) f s)) :
    ∀ n, OpLe (op x k n) (op x k (n + 1))
  | 0 => ⟨fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl⟩
  | n + 1 => opOver_le n (hx n).fill (hx n).seek (hx n).size (hk n) (op_le hx hk n).opens (op_le hx hk n).opens2

end

end Equiv.StreamGen
