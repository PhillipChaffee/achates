import StreamEquiv.BstrFill
import StreamEquiv.Io
import StreamEquiv.TreeStill
import StreamEquiv.Proved.stream_cb_fill_buffer
import StreamEquiv.Proved.stream_file_fill_buffer
import StreamEquiv.Proved.stream_lavf_fill_buffer
import StreamEquiv.Proved.stream_slice_fill_buffer
import StreamEquiv.Proved.stream_aes_ctr_fill_buffer
import StreamEquiv.Proved.stream_concat_fill_buffer
import StreamEquiv.Proved.stream_slice_seek
import StreamEquiv.Proved.stream_aes_ctr_seek
import StreamEquiv.Proved.stream_concat_seek

/-!
# mpv's own functions behind a stream's pointers do what the port's do

The theorems of the functions that call through a stream's pointers take
what lies behind the pointers as a hypothesis (`AllFill`, `AllSeek`,
`AllSize`, `AllWrite`). `io_all` proves it of mpv's own (`Io.lean`), by the
depth to which streams wrap others: a backend that wraps none has its
theorem as it stands, and one that does has it from those of the streams
one level down. What is left are contracts of libc, FFmpeg and mpv's
functions outside `misc/` and `stream/` (`IoHost`).
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A run whose fuel is counted from 1. -/
theorem _root_.Equiv.Equal.shift {α β : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem} {r : Aeneas.Std.Result β}
    (h : Equal R (fun n => c (n + 1)) m r) : Equal R c m r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  exact h k (by omega)

/-- What the backends' functions call outside `misc/` and `stream/` does what
the port's world does. -/
structure IoHost {H : Type} (wd : World) (inst : host.Host H)
  [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] : Prop where
  read_fn : Equiv.Host.readFn wd.cbs Stream.Ext.«long(*)(void*,char*,unsigned_long)».call inst.read_fn
  seek_fn : Equiv.Host.seekFn wd.cbs Stream.Ext.«long(*)(void*,long)».call inst.seek_fn
  size_fn : Equiv.Host.sizeFn wd.cbs Stream.Ext.«long(*)(void*)».call inst.size_fn
  fstat : Equiv.Host.fstat Stream.Ext.fstat.call inst.fstat
  mp_cancel_get_fd : Equiv.Host.cancelGetFd wd.names Stream.Ext.mp_cancel_get_fd.call inst.mp_cancel_get_fd
  mp_cancel_wait : Equiv.Host.cancelWait wd.names Stream.Ext.mp_cancel_wait.call inst.mp_cancel_wait
  mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test
  mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg
  poll : Equiv.Host.poll Stream.Ext.poll.call inst.poll_in
  read : Equiv.Host.read Stream.Ext.read.call inst.read
  lseek : Equiv.Host.lseekSet Stream.Ext.lseek.call inst.lseek_set
  write : Equiv.Host.write Stream.Ext.write.call inst.write
  avio_read_partial : Equiv.Host.avioReadPartial wd.names Stream.Ext.avio_read_partial.call inst.avio_read_partial
  avio_seek : Equiv.Host.avioSeek wd.names Stream.Ext.avio_seek.call inst.avio_seek
  avio_size : Equiv.Host.avioSize wd.names Stream.Ext.avio_size.call inst.avio_size
  avio_write : Equiv.Host.avioWrite wd.names Stream.Ext.avio_write.call inst.avio_write
  avio_flush : Equiv.Host.avioFlush inst.avio_error wd.names Stream.Ext.avio_flush.call inst.avio_flush
  av_aes_crypt : Equiv.Host.aesCrypt (fun a k => wd.keys a (some k)) Stream.Ext.av_aes_crypt.call rmpv_stream.aes.av_aes_crypt
  /-- No C key is one the port has not made. -/
  keyed : ∀ a, ¬ wd.keys a none

variable {H : Type} (inst : host.Host H) {wd : World}

/-- A stream that wraps none has none of the backends that wrap one. -/
theorem Backing.flat {wd : World} {K : Nat → Prop} {m : Mem} {pp : Ptr} {f : backend.FillBufferFn} {s : backend.SeekFn}
    {g : backend.GetSizeFn} {pv : backend.Priv} {P : List Nat} (h : Backing wd K m 0 pp f s g pv P) :
    (f ≠ .SliceFillBuffer ∧ f ≠ .AesCtrFillBuffer ∧ f ≠ .ConcatFillBuffer) ∧
      (s ≠ .SliceSeek ∧ s ≠ .AesCtrSeek ∧ s ≠ .ConcatSeek) ∧ g ≠ .SliceGetSize ∧ g ≠ .AesCtrGetSize := by
  rcases h with ⟨rfl, rfl, rfl, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
    ⟨_, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩
  · simp
  all_goals
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp

theorem Bare.flat {K : Nat → Prop} {m : Mem} {p q : Ptr} {v : stream_h.Stream} {N : List Nat} (h : Bare wd K 0 m p q v N) :
    v.fill_buffer ≠ .SliceFillBuffer ∧ v.fill_buffer ≠ .AesCtrFillBuffer ∧ v.fill_buffer ≠ .ConcatFillBuffer := by
  obtain ⟨⟨_, _, _, -, -, -, h⟩, -, -⟩ := h
  exact h.flat.1

theorem Tree.flat {K : Nat → Prop} {m : Mem} {p : Ptr} {v : stream_h.Stream} {N : List Nat} (h : Tree wd K 0 m p v N) :
    (v.seek ≠ .SliceSeek ∧ v.seek ≠ .AesCtrSeek ∧ v.seek ≠ .ConcatSeek) ∧ v.get_size ≠ .SliceGetSize ∧ v.get_size ≠ .AesCtrGetSize := by
  obtain ⟨⟨_, _, _, _, -, -, -, -, h⟩, -, -⟩ := h
  exact h.flat.2

section
variable [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
  [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«long(*)(struct_stream*)»]

/-- What the four families of functions do with a stream that wraps others
at most `d` deep. -/
structure IoAll (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H) : Prop where
  fill : AllFill Stream.Statics.init wd K d inst ioFill
  seek : AllSeek Stream.Statics.init wd K d inst ioSeek
  size : AllStays Stream.Statics.init wd K d inst ioSize
  write : AllWrite Stream.Statics.init wd K d inst ioWrite

/-- The contract one level down, where there is one. -/
def Below (P : Nat → Prop) (d : Nat) : Prop := ∀ e, d = e + 1 → P e

theorem port_bstr_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .BsSeek) :
    backend.call_seek inst h v p = Aeneas.Std.bind (stream_bstr.bs_seek v p) fun (i, s1) => .ok (i, h, s1) := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_cb_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .CbSeek) :
    backend.call_seek inst h v p = stream_cb.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_file_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .FileSeek) :
    backend.call_seek inst h v p = stream_file.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_lavf_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .LavfSeek) :
    backend.call_seek inst h v p = stream_lavf.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_concat_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .ConcatSeek) :
    backend.call_seek inst h v p = stream_concat.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_slice_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .SliceSeek) :
    backend.call_seek inst h v p = stream_slice.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_aes_ctr_seek (h : H) (v : stream_h.Stream) (p : Aeneas.Std.I64) (hv : v.seek = .AesCtrSeek) :
    backend.call_seek inst h v p = stream_aes_ctr.seek inst h v p := by
  cases v; cases hv
  rw [backend.call_seek]
  rfl

theorem port_bstr_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .BsGetSize) :
    backend.call_get_size inst h v = Aeneas.Std.bind (stream_bstr.bs_get_size v ) fun (i, s1) => .ok (i, h, s1) := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_cb_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .CbGetSize) :
    backend.call_get_size inst h v = stream_cb.get_size inst h v := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_file_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .FileGetSize) :
    backend.call_get_size inst h v = stream_file.get_size inst h v := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_lavf_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .LavfGetSize) :
    backend.call_get_size inst h v = stream_lavf.get_size inst h v := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_concat_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .ConcatGetSize) :
    backend.call_get_size inst h v = Aeneas.Std.bind (stream_concat.get_size v ) fun (i, s1) => .ok (i, h, s1) := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_slice_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .SliceGetSize) :
    backend.call_get_size inst h v = stream_slice.get_size inst h v := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_aes_ctr_get_size (h : H) (v : stream_h.Stream) (hv : v.get_size = .AesCtrGetSize) :
    backend.call_get_size inst h v = stream_aes_ctr.get_size inst h v := by
  cases v; cases hv
  rw [backend.call_get_size]
  rfl

theorem port_file_write_buffer (h : H) (v : stream_h.Stream) (t : Aeneas.Std.Slice Aeneas.Std.U8) (l : Aeneas.Std.I32) (hv : v.write_buffer = .FileWriteBuffer) :
    backend.call_write_buffer inst h v t l = stream_file.write_buffer inst h v t l := by
  cases v; cases hv
  rw [backend.call_write_buffer]
  rfl

theorem port_lavf_write_buffer (h : H) (v : stream_h.Stream) (t : Aeneas.Std.Slice Aeneas.Std.U8) (l : Aeneas.Std.I32) (hv : v.write_buffer = .LavfWriteBuffer) :
    backend.call_write_buffer inst h v t l = stream_lavf.write_buffer inst h v t l := by
  cases v; cases hv
  rw [backend.call_write_buffer]
  rfl

theorem Equal.wrap {α β γ : Type} {R : α → Mem → β → Prop} {R' : α → Mem → γ → Prop} {c : Nat → M α} {m : Mem} {x : Aeneas.Std.Result β}
    {f : β → Aeneas.Std.Result γ} (h : Equal R c m x) (hf : ∀ a m' y, R a m' y → ∃ z, f y = .ok z ∧ R' a m' z) :
    Equal R' c m (Aeneas.Std.bind x f) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun fuel hn => ?_⟩
  rcases h fuel hn with ⟨a, m', h1, y, rfl, h2⟩ | h1 | ⟨e, h1, h2, f', rfl⟩
  · obtain ⟨z, h3, h4⟩ := hf a m' y h2
    exact .inl ⟨a, m', h1, z, (Aeneas.Std.bind_ok _ _).trans h3, h4⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨e, h1, h2, f', Aeneas.Std.bind_fail _ _⟩)

variable (hc : IoHost wd inst) (K : Nat → Prop) (d : Nat)
include hc

attribute [local instance] fileWrite lavfWrite

theorem io_fill (ih : Below (fun e => IoAll wd K e inst) d) : AllFill Stream.Statics.init wd K d inst ioFill := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s b l => ⟨fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l,
      fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l,
      fun n => (io_le n).fill _ s b l⟩⟩
    all_goals
      intro m h s q v N buf t len hk hs hv hw ho h0 hl
      refine Equal.shift ?_
      dsimp only [ioFill, io, ioOver]
    · exact Equal.wrap (bs_fills m s q v N buf t len hk hs hv hw ho h0 hl) fun a m' y hy => ⟨_, rfl, hy⟩
    · exact stream_cb_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.read_fn
    · exact stream_file_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.fstat hc.mp_cancel_get_fd hc.mp_cancel_wait hc.mp_msg hc.poll hc.read
    · exact stream_lavf_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.avio_read_partial
    · cases d with
      | zero => exact absurd hv hs.flat.2.2
      | succ d =>
        have ih := ih d rfl
        exact stream_concat_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size inst)
    · cases d with
      | zero => exact absurd hv hs.flat.1
      | succ d => exact stream_slice_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.mp_cancel_test hc.mp_msg ioFill (ih d rfl).fill
    · cases d with
      | zero => exact absurd hv hs.flat.2.1
      | succ d => exact stream_aes_ctr_fill_buffer H inst h m wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.av_aes_crypt hc.keyed hc.mp_cancel_test hc.mp_msg ioFill (ih d rfl).fill

theorem io_seek (ih : Below (fun e => IoAll wd K e inst) d) : AllSeek Stream.Statics.init wd K d inst ioSeek := by
    refine ⟨fun f hf => ?_, fun f s p n => (io_le n).seek f s p⟩
    intro m h s v N pos hk hs hv
    refine Equal.shift ?_
    dsimp only [ioSeek, io, ioOver]
    cases f with
    | Null => exact absurd rfl hf
    | BsSeek =>
      rw [port_bstr_seek inst h v _ hv]
      exact Equal.wrap (bs_seeks m s v N pos hs) fun a m' y hy => ⟨_, rfl, hy⟩
    | CbSeek => rw [port_cb_seek inst h v _ hv]; exact cb_seeks inst hc.seek_fn m h s v N pos hk hs hv
    | FileSeek => rw [port_file_seek inst h v _ hv]; exact file_seeks inst hc.lseek m h s v N pos hk hs hv
    | LavfSeek => rw [port_lavf_seek inst h v _ hv]; exact lavf_seeks inst hc.avio_seek m h s v N pos hk hs hv
    | SliceSeek =>
      rw [port_slice_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.1
      | succ d => have ih := ih d rfl; exact stream_slice_seek H inst h m wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size inst)
    | AesCtrSeek =>
      rw [port_aes_ctr_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.2.1
      | succ d => have ih := ih d rfl; exact stream_aes_ctr_seek H inst h m wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size inst)
    | ConcatSeek =>
      rw [port_concat_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.2.2
      | succ d => have ih := ih d rfl; exact stream_concat_seek H inst h m wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size inst)

theorem io_size (ih : Below (fun e => IoAll wd K e inst) d) : AllStays Stream.Statics.init wd K d inst ioSize := by
    refine ⟨fun f hf => ?_, fun f s n => (io_le n).size f s⟩
    intro m h s v N hk hs hv
    refine Equal.shift ?_
    dsimp only [ioSize, io, ioOver]
    cases f with
    | Null => exact absurd rfl hf
    | BsGetSize =>
      rw [port_bstr_get_size inst h v hv]
      exact Equal.wrap (bs_stays m s v N hs hv) fun a m' y hy => ⟨_, rfl, hy⟩
    | CbGetSize => rw [port_cb_get_size inst h v hv]; exact cb_stays inst hc.size_fn m h s v N hk hs hv
    | FileGetSize => rw [port_file_get_size inst h v hv]; exact file_stays inst hc.fstat m h s v N hk hs hv
    | LavfGetSize => rw [port_lavf_get_size inst h v hv]; exact lavf_stays inst hc.avio_size m h s v N hk hs hv
    | ConcatGetSize =>
      rw [port_concat_get_size inst h v hv]
      exact Equal.wrap (concat_stays m s v N hs hv) fun a m' y hy => ⟨_, rfl, hy⟩
    | SliceGetSize =>
      rw [port_slice_get_size inst h v hv]
      cases d with
      | zero => exact absurd hv hs.flat.2.1
      | succ d => exact slice_stays inst (ih d rfl).size m h s v N hk hs hv
    | AesCtrGetSize =>
      rw [port_aes_ctr_get_size inst h v hv]
      cases d with
      | zero => exact absurd hv hs.flat.2.2
      | succ d => exact aes_stays inst (ih d rfl).size m h s v N hk hs hv

theorem io_write : AllWrite Stream.Statics.init wd K d inst ioWrite := by
    refine ⟨fun f hf => ?_, ioWrite_mono⟩
    intro m h s v N buf t len hk hs hv hb ho h0 hl
    cases f with
    | Null => exact absurd rfl hf
    | FileWriteBuffer => rw [port_file_write_buffer inst h v _ _ hv]; exact file_writes inst hc.write m h s v N buf t len hk hs hv hb h0 hl
    | LavfWriteBuffer => rw [port_lavf_write_buffer inst h v _ _ hv]; exact lavf_writes inst hc.avio_write hc.avio_flush m h s v N buf t len hk hs hv hb h0 hl

/-- A hypothesis of an open theorem from `e`, the field that says it of
every object: `e` as it stands, its first half, or `e` of the hypothesis's
own objects, with room to spare or not. -/
macro "host_fact " e:term : tactic =>
  `(tactic| first
    | exact $e
    | exact ($e).1
    | (intros; apply $e <;> assumption)
    | (intros; exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) (by apply $e <;> assumption)))

omit hc in
/-- mpv's own functions do what the port's do, however deep the stream wraps
others. -/
theorem io_all (hc : IoHost wd inst) (K : Nat → Prop) : ∀ d, IoAll wd K d inst
  | 0 => ⟨io_fill inst hc K 0 nofun, io_seek inst hc K 0 nofun, io_size inst hc K 0 nofun, io_write inst hc K 0⟩
  | d + 1 =>
    have ih : Below (fun e => IoAll wd K e inst) (d + 1) := fun _ he => Nat.succ.inj he ▸ io_all hc K d
    ⟨io_fill inst hc K _ ih, io_seek inst hc K _ ih, io_size inst hc K _ ih, io_write inst hc K _⟩

end

end Equiv.StreamGen
