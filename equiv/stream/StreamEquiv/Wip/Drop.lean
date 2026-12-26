import StreamEquiv.Wip.Resize
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

theorem stream_drop_buffers (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    [Stream.Ext.mp_msg] (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg) :
    Equal (fun _ m' y => True ∧ After wd K d m s N Nowhere m' y.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_drop_buffers _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s) m
      (rmpv_stream.stream.stream_drop_buffers inst h v_s) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_drop_buffers rmpv_stream.stream.stream_tell
  tree_steps
  tree_into
  tree_steps
  tree_math x hx hxv
  tree_port
  port_ok hx
  tree_steps
  tree_math y hy hyv
  port_ok hy
  tree_steps
  tree_port
  refine hS.fn (stream_resize_buffer _ inst h _ wd K d hS.kept (.obj b 0) _ _
    (by held_tree) (imI32 0#i32) (imI32 0#i32) (.inl (by decide)) contract_mp_msg) (by tree_mono) ?_
  clear hS
  rintro M ⟨x', h1, s1⟩ r' pp' P' x - hS
  tree_steps
  tree_port
  subst hP
  exact Sim.leaf ⟨_, rfl, trivial, hS.after_self⟩
end Equiv.StreamGen
