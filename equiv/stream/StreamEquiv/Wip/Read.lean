import StreamEquiv.Wip.ReadPartial
import StreamEquiv.TreeReads
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_read (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (buf : Achates.Ptr) (s_buf : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (h_buf : Host.Writable m buf (SInt.toInt len).toNat 1) (h_buf_off : Outside K N buf)
    (h_buf_room : SInt.toInt len ≤ s_buf.length)
     (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c)
     :
    Equal (fun r m' y => Got buf (max (SInt.toInt len) 0) s_buf.val r m' y.1 y.2.2.2.val ∧ After wd K d m s N (Span buf (SInt.toInt r).toNat) m' y.2.2.1)
      (fun fuel => @Stream.Stream.Stream_c.stream_read ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩ ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s buf len) m
      (rmpv_stream.stream.stream_read inst h v_s s_buf (i32 len)) := by
  obtain ⟨len, rfl⟩ := ex_i32 len
  obtain ⟨c0, o, rfl, -⟩ := id h_buf
  obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_read
  rw [i32_imI32]
  tree_steps
  refine Sim.loop_both (rf := fun s : H × rmpv_stream.stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.Usize => rmpv_stream.stream.stream_read_loop inst s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 false)
    (s := (h, v_s, s_buf, len, 0#usize))
    (fun b M s => b = (Ptr.obj c0 (o + s.2.2.2.2.val), imI32 s.2.2.2.1) ∧
      (0 ≤ len.val ∧ 0 ≤ s.2.2.2.1.val ∧ s.2.2.2.2.val + s.2.2.2.1.val = len.val ∨ len.val < 0 ∧ s.2.2.2.1.val = len.val ∧ s.2.2.2.2.val = 0) ∧
      Reads Stream.Statics.init wd K d m (b0 :: r :: P) (Ptr.obj c0 o) (max len.val 0) s_buf.val b0 s.2.1 s.2.2.2.2.val s.2.2.1.val M)
    (fun s => s.2.2.2.1.val.toNat)
    (fun b M y => b.2 = imI32 y.2.2.2 ∧ (0 ≤ len.val ∧ 0 ≤ y.2.2.2.val ∧ y.2.2.2.val ≤ len.val ∨ len.val < 0 ∧ y.2.2.2.val = len.val) ∧
      Reads Stream.Statics.init wd K d m (b0 :: r :: P) (Ptr.obj c0 o) (max len.val 0) s_buf.val b0 y.2.1 (len.val - y.2.2.2.val) y.2.2.1.val M)
    ⟨by simp, by rcases Int.lt_or_le len.val 0 with h | h <;> simp [h], r, pp, P, .start h_buf (by change _ = len.val.toNat; omega) (by omega) h_buf_off _, hS⟩ ?_ ?_
  · clear hS
    rintro _ M ⟨h1, s1, mem, l, k⟩ ⟨rfl, hk, r', pp', P', hw0, hS⟩
    generalize hP : Round _ _ _ _ _ = P0
    dsimp only at hS hw0 hk ⊢
    replace h_buf := (h_buf.moved hw0.moved (fun b o h => (h_buf_off b o h).1)).sub (k := k.val) (l := l.val.toNat) (by change _ ≤ len.val.toNat; omega)
    replace h_buf_off : Outside K (b0 :: r' :: P') (Ptr.obj c0 (o + k.val)) := fun b i he => by cases he; exact hw0.out _ _ rfl
    have hlen : l.val.toNat + k.val ≤ mem.length := by
      have := hw0.filled.length
      replace h_buf_room : len.val ≤ s_buf.val.length := h_buf_room
      change _ ≤ mem.val.length
      omega
    unfold rmpv_stream.stream.stream_read_loop
    tree_run
    · subst hP
      exact Sim.leaf ⟨_, rfl, rfl, by dsimp only; omega, r', pp', P', by
        rw [show len.val - l.val = k.val by omega]; exact hw0, hS⟩
    · rename_i hl1 part back h_part h_back x h2 s2 s3 r2 pp2 P2 hw hx
      have h0 := hw.nonneg
      replace hl1 : ¬¬ 0 < l.val := hl1
      replace hx : x.val ≤ 0 := hx
      subst hP
      refine Sim.leaf ⟨_, rfl, rfl, by dsimp only; omega, r2, pp2, P2, ?_, hS⟩
      refine hw0.next hw (by change len.val ≤ s_buf.length at h_buf_room; change _ ≤ (s_buf.length : Int); omega)
        (by change l.val = _; omega) (h_part.1.trans (by simp)) ((h_back _).trans (by simp)) (by dsimp only; omega)
    · rename_i hl1 part back h_part h_back x h2 s2 s3 r2 pp2 P2 hx M1 hw z hz hzv z' hz' hzv'
      have h0 := hw.nonneg
      replace hl1 : ¬¬ 0 < l.val := hl1
      have hxl := hw.filled.le
      replace hxl : x.val ≤ l.val := hxl
      replace hx : ¬ x.val ≤ 0 := hx
      have hxu : ((Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val : Int) = x.val := ImageOmega.usize_i32 x h0
      subst hP
      refine Sim.leaf ⟨(_, _, _, _, _), rfl, ⟨?_, by dsimp only; omega, r2, pp2, P2, ?_, hS⟩, by dsimp only; omega⟩
      · refine Prod.ext (congrArg (Ptr.obj c0) ?_) rfl
        change o + k.val + x.val * 1 = o + z'.val
        omega
      · refine hw0.next hw (by change len.val ≤ s_buf.length at h_buf_room; change _ ≤ (s_buf.length : Int); omega)
          (by change l.val = _; omega) (h_part.1.trans (by simp)) ((h_back _).trans (by simp)) (by dsimp only; omega)
  · clear hS
    rintro ⟨p', l'⟩ M ⟨h1, s1, mem, l⟩ - ⟨hl, hk, r', pp', P', hw0, hS⟩
    dsimp only at hl hk hw0 hS ⊢
    subst hl
    tree_run
    rename_i z hz hzv
    subst hP
    refine Sim.leaf ⟨_, rfl, Wrote.after hw0 hS hzv hS.after_self⟩

end Equiv.StreamGen
