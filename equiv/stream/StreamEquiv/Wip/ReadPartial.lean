import StreamEquiv.Wip.ReadMore
import StreamEquiv.Wip.Drop
import StreamEquiv.TreeRun
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_read_partial (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (buf : Achates.Ptr) (s_buf : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (h_buf : Host.Writable m buf (SInt.toInt len).toNat 1) (h_buf_off : Outside K N buf)
    (h_buf_room : SInt.toInt len ≤ s_buf.length)
    (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c) :
    Equal (fun r m' y => Got buf (SInt.toInt len) s_buf.val r m' y.1 y.2.2.2.val ∧
        After wd K d m s N (Span buf (SInt.toInt r).toNat) m' y.2.2.1)
      (fun fuel => @Stream.Stream.Stream_c.stream_read_partial ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩
    ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s buf len) m
      (rmpv_stream.stream.stream_read_partial inst h v_s s_buf (Equiv.i32 len)) := by
  obtain ⟨len, rfl⟩ := ex_i32 len
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_read_partial
  rw [i32_imI32]
  tree_run

end Equiv.StreamGen
