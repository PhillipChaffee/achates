import StreamEquiv.Wip.Drop
import StreamEquiv.Wip.GetSize
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«long(*)(struct_stream*)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_seek_unbuffered (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (newpos : Achates.I64)
    (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (csk : SeekFns) (h_seek : AllSeek Stream.Statics.init wd K d inst csk)
    (csz : SizeFns) (h_size : AllSize Stream.Statics.init wd K d inst csz)
     :
    Equal (fun r m' y => y.1 = r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_seek_unbuffered ⟨csz .AesCtrGetSize fuel⟩ ⟨csk .AesCtrSeek fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csk .BsSeek fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csk .CbSeek fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csk .ConcatSeek fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csk .FileSeek fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csk .LavfSeek fuel⟩ ⟨csz .SliceGetSize fuel⟩ ⟨csk .SliceSeek fuel⟩ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s newpos) m
      (rmpv_stream.stream.stream_seek_unbuffered inst h v_s (i64 newpos)) := by
  obtain ⟨newpos, rfl⟩ := ex_i64 newpos
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_seek_unbuffered
  rw [i64_imI64]
  tree_run
  all_goals trace_state
  all_goals sorry

end Equiv.StreamGen
