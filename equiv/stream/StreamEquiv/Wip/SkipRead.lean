import StreamEquiv.Wip.ReadMore
import StreamEquiv.TreeRun
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_skip_read (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (len : Achates.I64)
     (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c)
     :
    Equal (fun r m' y => y.1 = r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_skip_read ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩ ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s len) m
      (rmpv_stream.stream.stream_skip_read inst h v_s (i64 len)) := by
  obtain ⟨len, rfl⟩ := ex_i64 len
  obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_skip_read
  rw [i64_imI64]
  tree_steps
  refine Sim.loop_end (rf := fun s => rmpv_stream.stream.stream_skip_read_loop inst s.1 s.2.1 s.2.2 true) (s := (h, v_s, len))
    (fun b M s => b = (none, imI64 s.2.2) ∧ Runs Stream.Statics.init wd K d m (b0 :: r :: P) Nowhere b0 s.2.1 M)
    (fun s => 2 * s.2.2.val.toNat + (1 - (avail s.2.1).val))
    (Ret fun b M y => y.1 = b.1.getD true ∧ Runs Stream.Statics.init wd K d m (b0 :: r :: P) Nowhere b0 y.2.2 M) ⟨rfl, r, pp, P, hS⟩ ?_ ?_
  · clear * - h_fill contract_mp_msg contract_mp_cancel_test
    rintro _ M ⟨h1, s1, len⟩ ⟨rfl, r', pp', P', hS⟩
    generalize hP : Round _ _ _ _ _ = P0
    dsimp only at hS ⊢
    unfold rmpv_stream.stream.stream_skip_read_loop
    tree_run
  clear hS
  rintro ⟨_ | x, _⟩ M ⟨⟨x', h1, s1⟩, hr, hq, r', pp', P', hS⟩
  all_goals
    dsimp only at hS hr hq ⊢
    rw [hr]
    tree_run

end Equiv.StreamGen
