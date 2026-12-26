import StreamEquiv.Wip.SeekUnbuffered
import StreamEquiv.Wip.SkipRead
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer] [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.«long(*)(struct_stream*)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_seek (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (pos : Achates.I64)
    (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c)
    (csk : SeekFns) (h_seek : AllSeek Stream.Statics.init wd K d inst csk)
    (csz : SizeFns) (h_size : AllSize Stream.Statics.init wd K d inst csz)
     :
    Equal (fun r m' y => y.1 = r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_seek ⟨c.aes fuel⟩ ⟨csz .AesCtrGetSize fuel⟩ ⟨csk .AesCtrSeek fuel⟩ ⟨c.bs fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csk .BsSeek fuel⟩ ⟨c.cb fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csk .CbSeek fuel⟩ ⟨c.concat fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csk .ConcatSeek fuel⟩ ⟨c.file fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csk .FileSeek fuel⟩ _ ⟨c.lavf fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csk .LavfSeek fuel⟩ _ ⟨c.slice fuel⟩ ⟨csz .SliceGetSize fuel⟩ ⟨csk .SliceSeek fuel⟩ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s pos) m
      (rmpv_stream.stream.stream_seek inst h v_s (i64 pos)) := by
  obtain ⟨pos, rfl⟩ := ex_i64 pos
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_seek
  rw [i64_imI64]
  tree_run

end Equiv.StreamGen
