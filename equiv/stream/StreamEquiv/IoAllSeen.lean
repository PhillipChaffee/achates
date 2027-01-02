import Equiv.InwardMisc
import StreamEquiv.IoAll
import StreamEquiv.StillSeen
import StreamEquiv.Proved.stream_cb_fill_buffer_seen
import StreamEquiv.Proved.stream_file_fill_buffer_seen
import StreamEquiv.Proved.stream_lavf_fill_buffer_seen
import StreamEquiv.Proved.stream_slice_fill_buffer_seen
import StreamEquiv.Proved.stream_aes_ctr_fill_buffer_seen
import StreamEquiv.Proved.stream_concat_fill_buffer_seen
import StreamEquiv.Proved.stream_slice_seek_seen
import StreamEquiv.Proved.stream_aes_ctr_seek_seen
import StreamEquiv.Proved.stream_concat_seek_seen

/-!
# mpv's own functions behind a stream's pointers, in a world that goes on

`StreamEquiv/IoAll.lean` with the contracts of `Equiv/HostSeen.lean`
(`IoHostSeen`): each call outside may be answered in its own way, and what the
number of the world is seen as is the port's state after every call
(`io_all_seen`). `IoHostSeen.still` is the world that answers by its arguments
alone.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- What the backends' functions call outside `misc/` and `stream/` does what
the port's world does, in a world that goes on between calls. -/
structure IoHostSeen {H : Type} (sees : Nat → H → Prop) (wd : World) (inst : host.Host H)
  [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] : Prop where
  read_fn : Equiv.Host.Seen.readFn sees wd.cbs Stream.Ext.«long(*)(void*,char*,unsigned_long)».call inst.read_fn
  seek_fn : Equiv.Host.Seen.seekFn sees wd.cbs Stream.Ext.«long(*)(void*,long)».call inst.seek_fn
  size_fn : Equiv.Host.Seen.sizeFn sees wd.cbs Stream.Ext.«long(*)(void*)».call inst.size_fn
  fstat : Equiv.Host.Seen.fstat sees Stream.Ext.fstat.call inst.fstat
  mp_cancel_get_fd : Equiv.Host.Seen.cancelGetFd sees wd.names Stream.Ext.mp_cancel_get_fd.call inst.mp_cancel_get_fd
  mp_cancel_wait : Equiv.Host.Seen.cancelWait sees wd.names Stream.Ext.mp_cancel_wait.call inst.mp_cancel_wait
  mp_cancel_test : Equiv.Host.Seen.cancelTest sees wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test
  mp_msg : Equiv.Host.Seen.mpMsg sees Stream.Ext.mp_msg.call inst.mp_msg
  poll : Equiv.Host.Seen.poll sees Stream.Ext.poll.call inst.poll_in
  read : Equiv.Host.Seen.read sees Stream.Ext.read.call inst.read
  lseek : Equiv.Host.Seen.lseekSet sees Stream.Ext.lseek.call inst.lseek_set
  write : Equiv.Host.Seen.write sees Stream.Ext.write.call inst.write
  avio_read_partial : Equiv.Host.Seen.avioReadPartial sees wd.names Stream.Ext.avio_read_partial.call inst.avio_read_partial
  avio_seek : Equiv.Host.Seen.avioSeek sees wd.names Stream.Ext.avio_seek.call inst.avio_seek
  avio_size : Equiv.Host.Seen.avioSize sees wd.names Stream.Ext.avio_size.call inst.avio_size
  avio_write : Equiv.Host.Seen.avioWrite sees wd.names Stream.Ext.avio_write.call inst.avio_write
  avio_flush : Equiv.Host.Seen.avioFlush sees inst.avio_error wd.names Stream.Ext.avio_flush.call inst.avio_flush
  av_aes_crypt : Equiv.Host.Seen.aesCrypt sees (fun a k => wd.keys a (some k)) Stream.Ext.av_aes_crypt.call rmpv_stream.aes.av_aes_crypt
  /-- No C key is one the port has not made. -/
  keyed : ∀ a, ¬ wd.keys a none

/-- In a world that answers by its arguments alone, this is `IoHost`. -/
theorem IoHostSeen.still {H : Type} {wd : World} {inst : host.Host H}
  [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] :
    IoHostSeen Host.Seen.Still wd inst ↔ IoHost wd inst := by
  constructor <;> intro h
  · exact ⟨(Host.Seen.readFn_still ..).mp h.read_fn,
      (Host.Seen.seekFn_still ..).mp h.seek_fn,
      (Host.Seen.sizeFn_still ..).mp h.size_fn,
      (Host.Seen.fstat_still ..).mp h.fstat,
      (Host.Seen.cancelGetFd_still ..).mp h.mp_cancel_get_fd,
      (Host.Seen.cancelWait_still ..).mp h.mp_cancel_wait,
      (Host.Seen.cancelTest_still ..).mp h.mp_cancel_test,
      (Host.Seen.mpMsg_still ..).mp h.mp_msg,
      (Host.Seen.poll_still ..).mp h.poll,
      (Host.Seen.read_still ..).mp h.read,
      (Host.Seen.lseekSet_still ..).mp h.lseek,
      (Host.Seen.write_still ..).mp h.write,
      (Host.Seen.avioReadPartial_still ..).mp h.avio_read_partial,
      (Host.Seen.avioSeek_still ..).mp h.avio_seek,
      (Host.Seen.avioSize_still ..).mp h.avio_size,
      (Host.Seen.avioWrite_still ..).mp h.avio_write,
      (Host.Seen.avioFlush_still ..).mp h.avio_flush,
      (Host.Seen.aesCrypt_still ..).mp h.av_aes_crypt, h.keyed⟩
  · exact ⟨(Host.Seen.readFn_still ..).mpr h.read_fn,
      (Host.Seen.seekFn_still ..).mpr h.seek_fn,
      (Host.Seen.sizeFn_still ..).mpr h.size_fn,
      (Host.Seen.fstat_still ..).mpr h.fstat,
      (Host.Seen.cancelGetFd_still ..).mpr h.mp_cancel_get_fd,
      (Host.Seen.cancelWait_still ..).mpr h.mp_cancel_wait,
      (Host.Seen.cancelTest_still ..).mpr h.mp_cancel_test,
      (Host.Seen.mpMsg_still ..).mpr h.mp_msg,
      (Host.Seen.poll_still ..).mpr h.poll,
      (Host.Seen.read_still ..).mpr h.read,
      (Host.Seen.lseekSet_still ..).mpr h.lseek,
      (Host.Seen.write_still ..).mpr h.write,
      (Host.Seen.avioReadPartial_still ..).mpr h.avio_read_partial,
      (Host.Seen.avioSeek_still ..).mpr h.avio_seek,
      (Host.Seen.avioSize_still ..).mpr h.avio_size,
      (Host.Seen.avioWrite_still ..).mpr h.avio_write,
      (Host.Seen.avioFlush_still ..).mpr h.avio_flush,
      (Host.Seen.aesCrypt_still ..).mpr h.av_aes_crypt, h.keyed⟩

variable {H : Type} {sees : Nat → H → Prop} (inst : host.Host H) {wd : World}

section
variable [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
  [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size] [Stream.Ext.avio_write]
  [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test] [Stream.Ext.av_aes_crypt] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
  [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«long(*)(struct_stream*)»]

/-- `IoAll` in a world that goes on. -/
structure IoAllSeen (sees : Nat → H → Prop) (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H) : Prop where
  fill : AllFillSeen sees Stream.Statics.init wd K d inst ioFill
  seek : AllSeekSeen sees Stream.Statics.init wd K d inst ioSeek
  size : AllStaysSeen sees Stream.Statics.init wd K d inst ioSize
  write : AllWriteSeen sees Stream.Statics.init wd K d inst ioWrite

variable (hc : IoHostSeen sees wd inst) (K : Nat → Prop) (d : Nat)
include hc

attribute [local instance] fileWrite lavfWrite

theorem io_fill_seen (ih : Below (fun e => IoAllSeen sees wd K e inst) d) : AllFillSeen sees Stream.Statics.init wd K d inst ioFill := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s b l => ⟨fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l,
      fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l, fun n => (io_le n).fill _ s b l,
      fun n => (io_le n).fill _ s b l⟩⟩
    all_goals
      intro m h s q v N buf t len h_sees hk hs hv hw ho h0 hl
      refine Equal.shift ?_
      dsimp only [ioFill, io, ioOver]
    · exact Equal.wrap ((bs_fills m s q v N buf t len hk hs hv hw ho h0 hl).goes_on (fun _ => by inward) h_sees)
        fun a m' y hy => ⟨_, rfl, hy⟩
    · exact stream_cb_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.read_fn
    · exact stream_file_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.fstat hc.mp_cancel_get_fd hc.mp_cancel_wait hc.mp_msg hc.poll hc.read
    · exact stream_lavf_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.avio_read_partial
    · cases d with
      | zero => exact absurd hv hs.flat.2.2
      | succ d =>
        have ih := ih d rfl
        exact stream_concat_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size)
    · cases d with
      | zero => exact absurd hv hs.flat.1
      | succ d => exact stream_slice_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.mp_cancel_test hc.mp_msg ioFill (ih d rfl).fill
    · cases d with
      | zero => exact absurd hv hs.flat.2.1
      | succ d => exact stream_aes_ctr_fill_buffer_seen H inst h sees m h_sees wd K d hk s q v N hs hv buf len t hw ho hl h0 hc.av_aes_crypt hc.keyed hc.mp_cancel_test hc.mp_msg ioFill (ih d rfl).fill

theorem io_seek_seen (ih : Below (fun e => IoAllSeen sees wd K e inst) d) : AllSeekSeen sees Stream.Statics.init wd K d inst ioSeek := by
    refine ⟨fun f hf => ?_, fun f s p n => (io_le n).seek f s p⟩
    intro m h s v N pos h_sees hk hs hv
    refine Equal.shift ?_
    dsimp only [ioSeek, io, ioOver]
    cases f with
    | Null => exact absurd rfl hf
    | BsSeek =>
      rw [port_bstr_seek inst h v _ hv]
      exact Equal.wrap (bs_seeks m s v N pos hs |>.goes_on (fun _ => by inward) h_sees)
        fun a m' y hy => ⟨_, rfl, ⟨hy.1.1, hy.2⟩, hy.1.2⟩
    | CbSeek => rw [port_cb_seek inst h v _ hv]; exact cb_seeks_seen inst hc.seek_fn m h h_sees s v N pos hk hs hv
    | FileSeek => rw [port_file_seek inst h v _ hv]; exact file_seeks_seen inst hc.lseek m h h_sees s v N pos hk hs hv
    | LavfSeek => rw [port_lavf_seek inst h v _ hv]; exact lavf_seeks_seen inst hc.avio_seek m h h_sees s v N pos hk hs hv
    | SliceSeek =>
      rw [port_slice_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.1
      | succ d => have ih := ih d rfl; exact stream_slice_seek_seen H inst h sees m h_sees wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size)
    | AesCtrSeek =>
      rw [port_aes_ctr_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.2.1
      | succ d => have ih := ih d rfl; exact stream_aes_ctr_seek_seen H inst h sees m h_sees wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size)
    | ConcatSeek =>
      rw [port_concat_seek inst h v _ hv]
      cases d with
      | zero => exact absurd hv hs.flat.1.2.2
      | succ d => have ih := ih d rfl; exact stream_concat_seek_seen H inst h sees m h_sees wd K d hk s v N hs hv pos hc.mp_cancel_test hc.mp_msg ioFill ih.fill ioSeek ih.seek ioSize (ih.size.size)

theorem io_size_seen (ih : Below (fun e => IoAllSeen sees wd K e inst) d) : AllStaysSeen sees Stream.Statics.init wd K d inst ioSize := by
    refine ⟨fun f hf => ?_, fun f s n => (io_le n).size f s⟩
    intro m h s v N h_sees hk hs hv
    refine Equal.shift ?_
    dsimp only [ioSize, io, ioOver]
    cases f with
    | Null => exact absurd rfl hf
    | BsGetSize =>
      rw [port_bstr_get_size inst h v hv]
      exact Equal.wrap ((bs_stays m s v N hs hv).goes_on (fun _ => by inward) h_sees) fun a m' y hy => ⟨_, rfl, hy⟩
    | CbGetSize => rw [port_cb_get_size inst h v hv]; exact cb_stays_seen inst hc.size_fn m h h_sees s v N hk hs hv
    | FileGetSize => rw [port_file_get_size inst h v hv]; exact file_stays_seen inst hc.fstat m h h_sees s v N hk hs hv
    | LavfGetSize => rw [port_lavf_get_size inst h v hv]; exact lavf_stays_seen inst hc.avio_size m h h_sees s v N hk hs hv
    | ConcatGetSize =>
      rw [port_concat_get_size inst h v hv]
      exact Equal.wrap ((concat_stays m s v N hs hv).goes_on (fun _ => by inward) h_sees) fun a m' y hy => ⟨_, rfl, hy⟩
    | SliceGetSize =>
      rw [port_slice_get_size inst h v hv]
      cases d with
      | zero => exact absurd hv hs.flat.2.1
      | succ d => exact slice_stays_seen inst (ih d rfl).size m h h_sees s v N hk hs hv
    | AesCtrGetSize =>
      rw [port_aes_ctr_get_size inst h v hv]
      cases d with
      | zero => exact absurd hv hs.flat.2.2
      | succ d => exact aes_stays_seen inst (ih d rfl).size m h h_sees s v N hk hs hv

theorem io_write_seen : AllWriteSeen sees Stream.Statics.init wd K d inst ioWrite := by
    refine ⟨fun f hf => ?_, ioWrite_mono⟩
    intro m h s v N buf t len h_sees hk hs hv hb ho h0 hl
    cases f with
    | Null => exact absurd rfl hf
    | FileWriteBuffer => rw [port_file_write_buffer inst h v _ _ hv]; exact file_writes_seen inst hc.write m h h_sees s v N buf t len hk hs hv hb h0 hl
    | LavfWriteBuffer => rw [port_lavf_write_buffer inst h v _ _ hv]; exact lavf_writes_seen inst hc.avio_write hc.avio_flush m h h_sees s v N buf t len hk hs hv hb h0 hl

omit hc in
/-- mpv's own functions do what the port's do, however deep the stream wraps
others. -/
theorem io_all_seen (hc : IoHostSeen sees wd inst) (K : Nat → Prop) : ∀ d, IoAllSeen sees wd K d inst
  | 0 => ⟨io_fill_seen inst hc K 0 nofun, io_seek_seen inst hc K 0 nofun, io_size_seen inst hc K 0 nofun, io_write_seen inst hc K 0⟩
  | d + 1 =>
    have ih : Below (fun e => IoAllSeen sees wd K e inst) (d + 1) := fun _ he => Nat.succ.inj he ▸ io_all_seen hc K d
    ⟨io_fill_seen inst hc K _ ih, io_seek_seen inst hc K _ ih, io_size_seen inst hc K _ ih, io_write_seen inst hc K _⟩

end

end Equiv.StreamGen
