import StreamEquiv.TreeFuel
import StreamEquiv.TreeSeek
import Misc
import Stream

/-!
# mpv's own functions behind a stream's pointers

`fill_buffer`, `seek` and `get_size` of mpv's backends call one another: a slice reads the stream it wraps through that stream's
pointer. `io n` is all of them with fuel for `n` such calls, one inside the
other: at 0 none is left, and at `n + 1` each is the emitted function, whose
pointers lead to `io n`. `io_le` says that more fuel changes no run.

A `write_buffer` has the C type of a `fill_buffer`, so the emitted functions
take the two there are as well, at the place of a call through `fill_buffer`.
Both run without a loop and take no notice of their fuel
(`fileWrite_eq`, `lavfWrite_eq`).
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A C function for each value of the port's enums. -/
structure IoFns where
  fill : backend.FillBufferFn → Ptr → Ptr → I32 → M I32
  seek : backend.SeekFn → Ptr → I64 → M I32
  size : backend.GetSizeFn → Ptr → M I64

/-- Each runs as the other's does, or runs out of fuel. -/
structure IoLe (c c' : IoFns) : Prop where
  fill : ∀ f s b l, FuelLe (c.fill f s b l) (c'.fill f s b l)
  seek : ∀ f s p, FuelLe (c.seek f s p) (c'.seek f s p)
  size : ∀ f s, FuelLe (c.size f s) (c'.size f s)

/-! The instances by which the emitted functions call through a pointer. -/

section
variable (c : IoFns) (n : Nat)
abbrev IoFns.fillAesCtr : Stream.Ext.Stream_Stream_aes_ctr_c_fill_buffer := ⟨c.fill .AesCtrFillBuffer⟩
abbrev IoFns.fillBs : Stream.Ext.Stream_Stream_bstr_c_bs_fill_buffer := ⟨c.fill .BsFillBuffer⟩
abbrev IoFns.fillCb : Stream.Ext.Stream_Stream_cb_c_fill_buffer := ⟨c.fill .CbFillBuffer⟩
abbrev IoFns.fillConcat : Stream.Ext.Stream_Stream_concat_c_fill_buffer := ⟨c.fill .ConcatFillBuffer⟩
abbrev IoFns.fillFile : Stream.Ext.Stream_Stream_file_c_fill_buffer := ⟨c.fill .FileFillBuffer⟩
abbrev IoFns.fillLavf : Stream.Ext.Stream_Stream_lavf_c_fill_buffer := ⟨c.fill .LavfFillBuffer⟩
abbrev IoFns.fillSlice : Stream.Ext.Stream_Stream_slice_c_fill_buffer := ⟨c.fill .SliceFillBuffer⟩
abbrev IoFns.seekAesCtr : Stream.Ext.Stream_Stream_aes_ctr_c_seek := ⟨c.seek .AesCtrSeek⟩
abbrev IoFns.seekBs : Stream.Ext.Stream_Stream_bstr_c_bs_seek := ⟨c.seek .BsSeek⟩
abbrev IoFns.seekCb : Stream.Ext.Stream_Stream_cb_c_seek := ⟨c.seek .CbSeek⟩
abbrev IoFns.seekConcat : Stream.Ext.Stream_Stream_concat_c_seek := ⟨c.seek .ConcatSeek⟩
abbrev IoFns.seekFile : Stream.Ext.Stream_Stream_file_c_seek := ⟨c.seek .FileSeek⟩
abbrev IoFns.seekLavf : Stream.Ext.Stream_Stream_lavf_c_seek := ⟨c.seek .LavfSeek⟩
abbrev IoFns.seekSlice : Stream.Ext.Stream_Stream_slice_c_seek := ⟨c.seek .SliceSeek⟩
abbrev IoFns.sizeAesCtr : Stream.Ext.Stream_Stream_aes_ctr_c_get_size := ⟨c.size .AesCtrGetSize⟩
abbrev IoFns.sizeBs : Stream.Ext.Stream_Stream_bstr_c_bs_get_size := ⟨c.size .BsGetSize⟩
abbrev IoFns.sizeCb : Stream.Ext.Stream_Stream_cb_c_get_size := ⟨c.size .CbGetSize⟩
abbrev IoFns.sizeConcat : Stream.Ext.Stream_Stream_concat_c_get_size := ⟨c.size .ConcatGetSize⟩
abbrev IoFns.sizeFile : Stream.Ext.Stream_Stream_file_c_get_size := ⟨c.size .FileGetSize⟩
abbrev IoFns.sizeLavf : Stream.Ext.Stream_Stream_lavf_c_get_size := ⟨c.size .LavfGetSize⟩
abbrev IoFns.sizeSlice : Stream.Ext.Stream_Stream_slice_c_get_size := ⟨c.size .SliceGetSize⟩
abbrev IoFns.pow2 : Stream.Ext.mp_round_next_power_of_2 := ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩
end

section
variable [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
  [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«long(*)(struct_stream*)»]

abbrev fileWrite : Stream.Ext.Stream_Stream_file_c_write_buffer := ⟨Stream.Stream.Stream_file_c.write_buffer 0⟩
abbrev lavfWrite : Stream.Ext.Stream_Stream_lavf_c_write_buffer := ⟨Stream.Stream.Stream_lavf_c.write_buffer 0⟩

omit [Stream.Ext.avio_write] [Stream.Ext.avio_flush] in
theorem fileWrite_eq (n : Nat) : fileWrite = ⟨Stream.Stream.Stream_file_c.write_buffer n⟩ := rfl
theorem lavfWrite_eq (n : Nat) : lavfWrite = ⟨Stream.Stream.Stream_lavf_c.write_buffer n⟩ := rfl

/-- The emitted functions, with `n` fuel and `c` behind the pointers they
call through. -/
def ioOver (n : Nat) (c : IoFns) : IoFns :=
  letI := c.fillAesCtr
  letI := c.fillBs
  letI := c.fillCb
  letI := c.fillConcat
  letI := c.fillFile
  letI := c.fillLavf
  letI := c.fillSlice
  letI := c.seekAesCtr
  letI := c.seekBs
  letI := c.seekCb
  letI := c.seekConcat
  letI := c.seekFile
  letI := c.seekLavf
  letI := c.seekSlice
  letI := c.sizeAesCtr
  letI := c.sizeBs
  letI := c.sizeCb
  letI := c.sizeConcat
  letI := c.sizeFile
  letI := c.sizeLavf
  letI := c.sizeSlice
  letI := fileWrite
  letI := lavfWrite
  letI := IoFns.pow2 n
  { fill := fun
      | .Null => fun _ _ _ => Achates.ub "call through a null pointer"
      | .AesCtrFillBuffer => fun s b l => Stream.Stream.Stream_aes_ctr_c.fill_buffer n s b l
      | .BsFillBuffer => fun s b l => Stream.Stream.Stream_bstr_c.bs_fill_buffer n s b l
      | .CbFillBuffer => fun s b l => Stream.Stream.Stream_cb_c.fill_buffer n s b l
      | .ConcatFillBuffer => fun s b l => Stream.Stream.Stream_concat_c.fill_buffer n s b l
      | .FileFillBuffer => fun s b l => Stream.Stream.Stream_file_c.fill_buffer n s b l
      | .LavfFillBuffer => fun s b l => Stream.Stream.Stream_lavf_c.fill_buffer n s b l
      | .SliceFillBuffer => fun s b l => Stream.Stream.Stream_slice_c.fill_buffer n s b l
    seek := fun
      | .Null => fun _ _ => Achates.ub "call through a null pointer"
      | .AesCtrSeek => fun s p => Stream.Stream.Stream_aes_ctr_c.seek n s p
      | .BsSeek => fun s p => Stream.Stream.Stream_bstr_c.bs_seek n s p
      | .CbSeek => fun s p => Stream.Stream.Stream_cb_c.seek n s p
      | .ConcatSeek => fun s p => Stream.Stream.Stream_concat_c.seek n s p
      | .FileSeek => fun s p => Stream.Stream.Stream_file_c.seek n s p
      | .LavfSeek => fun s p => Stream.Stream.Stream_lavf_c.seek n s p
      | .SliceSeek => fun s p => Stream.Stream.Stream_slice_c.seek n s p
    size := fun
      | .Null => fun _ => Achates.ub "call through a null pointer"
      | .AesCtrGetSize => fun s => Stream.Stream.Stream_aes_ctr_c.get_size n s
      | .BsGetSize => fun s => Stream.Stream.Stream_bstr_c.bs_get_size n s
      | .CbGetSize => fun s => Stream.Stream.Stream_cb_c.get_size n s
      | .ConcatGetSize => fun s => Stream.Stream.Stream_concat_c.get_size n s
      | .FileGetSize => fun s => Stream.Stream.Stream_file_c.get_size n s
      | .LavfGetSize => fun s => Stream.Stream.Stream_lavf_c.get_size n s
      | .SliceGetSize => fun s => Stream.Stream.Stream_slice_c.get_size n s }

/-- No function has fuel left. -/
def ioNone : IoFns :=
  ⟨fun _ _ _ _ => throw .outOfFuel, fun _ _ _ => throw .outOfFuel, fun _ _ => throw .outOfFuel⟩

/-- mpv's functions, with fuel for `n` calls inside one another. -/
def io : Nat → IoFns
  | 0 => ioNone
  | n + 1 => ioOver n (io n)

/-! ## More fuel changes no run -/

section
variable (n : Nat) {c c' : IoFns} (hf : ∀ f s b l, FuelLe (c.fill f s b l) (c'.fill f s b l))
  (hs : ∀ f s p, FuelLe (c.seek f s p) (c'.seek f s p)) (hz : ∀ f s, FuelLe (c.size f s) (c'.size f s))
include hf hs hz

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem aes_ctr_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .AesCtrFillBuffer s b l) ((ioOver (n + 1) c').fill .AesCtrFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem bstr_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .BsFillBuffer s b l) ((ioOver (n + 1) c').fill .BsFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem cb_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .CbFillBuffer s b l) ((ioOver (n + 1) c').fill .CbFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem concat_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .ConcatFillBuffer s b l) ((ioOver (n + 1) c').fill .ConcatFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem file_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .FileFillBuffer s b l) ((ioOver (n + 1) c').fill .FileFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem lavf_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .LavfFillBuffer s b l) ((ioOver (n + 1) c').fill .LavfFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem slice_fill_le (s b : Ptr) (l : I32) : FuelLe ((ioOver n c).fill .SliceFillBuffer s b l) ((ioOver (n + 1) c').fill .SliceFillBuffer s b l) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem aes_ctr_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .AesCtrSeek s p) ((ioOver (n + 1) c').seek .AesCtrSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem bstr_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .BsSeek s p) ((ioOver (n + 1) c').seek .BsSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem cb_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .CbSeek s p) ((ioOver (n + 1) c').seek .CbSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem concat_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .ConcatSeek s p) ((ioOver (n + 1) c').seek .ConcatSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem file_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .FileSeek s p) ((ioOver (n + 1) c').seek .FileSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem lavf_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .LavfSeek s p) ((ioOver (n + 1) c').seek .LavfSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem slice_seek_le (s : Ptr) (p : I64) : FuelLe ((ioOver n c).seek .SliceSeek s p) ((ioOver (n + 1) c').seek .SliceSeek s p) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem aes_ctr_size_le (s : Ptr) : FuelLe ((ioOver n c).size .AesCtrGetSize s) ((ioOver (n + 1) c').size .AesCtrGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem bstr_size_le (s : Ptr) : FuelLe ((ioOver n c).size .BsGetSize s) ((ioOver (n + 1) c').size .BsGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem cb_size_le (s : Ptr) : FuelLe ((ioOver n c).size .CbGetSize s) ((ioOver (n + 1) c').size .CbGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem concat_size_le (s : Ptr) : FuelLe ((ioOver n c).size .ConcatGetSize s) ((ioOver (n + 1) c').size .ConcatGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem file_size_le (s : Ptr) : FuelLe ((ioOver n c).size .FileGetSize s) ((ioOver (n + 1) c').size .FileGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem lavf_size_le (s : Ptr) : FuelLe ((ioOver n c).size .LavfGetSize s) ((ioOver (n + 1) c').size .LavfGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem slice_size_le (s : Ptr) : FuelLe ((ioOver n c).size .SliceGetSize s) ((ioOver (n + 1) c').size .SliceGetSize s) := by
  dsimp only [ioOver]
  tree_fuel

end

theorem ioOver_le (n : Nat) {c c' : IoFns} (h : IoLe c c') : IoLe (ioOver n c) (ioOver (n + 1) c') where
  fill f s b l := match f with
    | .Null => FuelLe.refl _
    | .AesCtrFillBuffer => aes_ctr_fill_le n h.fill h.seek h.size s b l
    | .BsFillBuffer => bstr_fill_le n h.fill h.seek h.size s b l
    | .CbFillBuffer => cb_fill_le n h.fill h.seek h.size s b l
    | .ConcatFillBuffer => concat_fill_le n h.fill h.seek h.size s b l
    | .FileFillBuffer => file_fill_le n h.fill h.seek h.size s b l
    | .LavfFillBuffer => lavf_fill_le n h.fill h.seek h.size s b l
    | .SliceFillBuffer => slice_fill_le n h.fill h.seek h.size s b l
  seek f s p := match f with
    | .Null => FuelLe.refl _
    | .AesCtrSeek => aes_ctr_seek_le n h.fill h.seek h.size s p
    | .BsSeek => bstr_seek_le n h.fill h.seek h.size s p
    | .CbSeek => cb_seek_le n h.fill h.seek h.size s p
    | .ConcatSeek => concat_seek_le n h.fill h.seek h.size s p
    | .FileSeek => file_seek_le n h.fill h.seek h.size s p
    | .LavfSeek => lavf_seek_le n h.fill h.seek h.size s p
    | .SliceSeek => slice_seek_le n h.fill h.seek h.size s p
  size f s := match f with
    | .Null => FuelLe.refl _
    | .AesCtrGetSize => aes_ctr_size_le n h.fill h.seek h.size s
    | .BsGetSize => bstr_size_le n h.fill h.seek h.size s
    | .CbGetSize => cb_size_le n h.fill h.seek h.size s
    | .ConcatGetSize => concat_size_le n h.fill h.seek h.size s
    | .FileGetSize => file_size_le n h.fill h.seek h.size s
    | .LavfGetSize => lavf_size_le n h.fill h.seek h.size s
    | .SliceGetSize => slice_size_le n h.fill h.seek h.size s

theorem io_le : ∀ n, IoLe (io n) (io (n + 1))
  | 0 => ⟨fun _ _ _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl, fun _ _ _ => .inl rfl⟩
  | n + 1 => ioOver_le n (io_le n)

/-! ## In the form the theorems ask for -/

/-- `fill_buffer` of each backend. -/
def ioFill : FillFns where
  bs := fun n => (io n).fill .BsFillBuffer
  cb := fun n => (io n).fill .CbFillBuffer
  file := fun n => (io n).fill .FileFillBuffer
  lavf := fun n => (io n).fill .LavfFillBuffer
  concat := fun n => (io n).fill .ConcatFillBuffer
  slice := fun n => (io n).fill .SliceFillBuffer
  aesCtr := fun n => (io n).fill .AesCtrFillBuffer
/-- `seek` of each backend. -/
def ioSeek : SeekFns := fun f n => (io n).seek f
/-- `get_size` of each backend. -/
def ioSize : SizeFns := fun f n => (io n).size f
/-- `write_buffer` of each backend, none of which calls through a pointer. -/
def ioWrite : WriteFns
  | .Null => fun _ _ _ _ => Achates.ub "call through a null pointer"
  | .FileWriteBuffer => Stream.Stream.Stream_file_c.write_buffer
  | .LavfWriteBuffer => Stream.Stream.Stream_lavf_c.write_buffer

theorem ioWrite_mono : ∀ f s b l, FuelMono fun n => ioWrite f n s b l
  | .Null, _, _, _ => fun _ => FuelLe.refl _
  | .FileWriteBuffer, _, _, _ => by dsimp only [ioWrite]; tree_mono
  | .LavfWriteBuffer, _, _, _ => by dsimp only [ioWrite]; tree_mono

end

end Equiv.StreamGen
