import StreamEquiv.Wip.ReadPartial
import StreamEquiv.TreeLocals
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_read_char_fallback (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    
     (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c)
     :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_read_char_fallback ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩ ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s) m
      (rmpv_stream.stream.stream_read_char_fallback inst h v_s) := by
  refine Sim.equal ?_
  tree_unfold
  unfold rmpv_stream.stream.stream_read_char_fallback
  have hl0 := Locals.none h_s h_statics
  refine Sim.step_ex2 (Q := fun c1 M => ∃ nb, c1 = .obj nb 0 ∧ Locals Stream.Statics.init wd K d m s v_s N [nb] M ∧
    Host.Writable M (.obj nb 0) 1 1 ∧ Outside K N (.obj nb 0)) ?_ ?_
  · obtain ⟨M', nb, h1, h2, h3, h4, -⟩ := hl0.push (sz := 1) (al := 1) (by decide)
    exact ⟨_, _, h1, nb, rfl, h2, h3, h4⟩
  rintro _ M ⟨nb, rfl, hl, hw, ho⟩
  refine Sim.assoc (Sim.step_ex (hl.undefine (by simp) hw) ?_)
  rintro M1 ⟨hl1, hm1⟩
  replace hw := hw.moved hm1 (by simp)
  refine Locals.pop (L := [nb]) hl1 ?_
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := hl1.tree.held hl1.kept Nowhere
  clear hl hl0 hm1
  have h_buf := hw
  have h_buf_off := ho
  generalize hP : Ret _ = P0
  dsimp only
  tree_run

end Equiv.StreamGen
