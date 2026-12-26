import StreamEquiv.Wip.Drop
import StreamEquiv.TreeRun
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

theorem stream_rebase_position (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    
    [Stream.Ext.mp_msg] (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
     :
    Equal (fun r m' y => True ∧ After wd K d m s N Nowhere m' y.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_rebase_position _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s) m
      (rmpv_stream.stream.stream_rebase_position inst h v_s) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_rebase_position
  tree_run

end Equiv.StreamGen
