import StreamEquiv.Wip.ReadMore
import StreamEquiv.TreeRun
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_peek (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (forward_size : Achates.I32)
     (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c)
    (h_ask : SInt.toInt forward_size ≤ 2 ^ 24) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_peek ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩ ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s forward_size) m
      (rmpv_stream.stream.stream_peek inst h v_s (i32 forward_size)) := by
  obtain ⟨n, rfl⟩ := ex_i32 forward_size
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_peek
  rw [i32_imI32]
  tree_steps
  refine Sim.loop_both (rf := fun s => rmpv_stream.stream.stream_peek_loop inst s.1 s.2 n) (s := (h, v_s))
    (fun _ M s => Runs Stream.Statics.init wd K d m (b :: r :: P) Nowhere b s.2 M)
    (fun s => 2 ^ 32 - (avail s.2).val)
    (fun _ M s => Runs Stream.Statics.init wd K d m (b :: r :: P) Nowhere b s.2 M) ⟨r, pp, P, hS⟩ ?_ ?_
  · clear * - h_ask h_fill contract_mp_msg contract_mp_cancel_test
    rintro _ M ⟨h1, s1⟩ ⟨r', pp', P', hS⟩
    generalize hP : Round _ _ _ _ _ = P0
    dsimp only at hS ⊢
    unfold rmpv_stream.stream.stream_peek_loop
    tree_run
  clear hS
  rintro _ M ⟨h1, s1⟩ - ⟨r', pp', P', hS⟩
  dsimp only at hS ⊢
  tree_run

end Equiv.StreamGen
