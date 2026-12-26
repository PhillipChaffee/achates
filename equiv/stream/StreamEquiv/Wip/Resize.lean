import StreamEquiv.TreeCalls
import StreamEquiv.Wip.RingCopy
set_option maxHeartbeats 400000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

theorem stream_resize_buffer (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (keep new : Achates.I32)
    (h_new_ask : SInt.toInt new ≤ 2 ^ 25 ∨ SInt.toInt new = v_s.buffer_mask.val + 1)
    [Stream.Ext.mp_msg] (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg) :
    Equal (fun r m' y => (y.1 = r ∧ SInt.toInt new ≤ y.2.2.buffer_mask.val + 1 ∧ avail y.2.2 = avail v_s) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_resize_buffer _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s keep new) m
      (rmpv_stream.stream.stream_resize_buffer inst h v_s (Equiv.i32 keep) (Equiv.i32 new)) := by
  obtain ⟨keep, rfl⟩ := ex_i32 keep
  obtain ⟨new, rfl⟩ := ex_i32 new
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_resize_buffer
  rw [i32_imI32, i32_imI32]
  have hsz := hS.size
  have hask := hS.struct.ask
  change 0 ≤ v_s.requested_buffer_size.val ∧ v_s.requested_buffer_size.val ≤ 2 ^ 24 at hask
  have hnew : new.val ≤ 2 ^ 25 ∨ new.val = v_s.buffer_mask.val + 1 := h_new_ask
  tree_steps
  tree_port
  tree_assert
  tree_steps
  tree_port
  tree_assert
  tree_steps
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, (z.val = max new.val v_s.requested_buffer_size.val) →
      Sim P0 (fun f => J f () (imI32 z)) m (rk z)
  · tree_if
    · tree_rest (hJ new (by img_omega))
    · tree_steps
      tree_rest (hJ v_s.requested_buffer_size (by img_omega))
  intro new1 h1
  tree_norm
  refine Sim.lift_ok mul_512_1024 ?_
  refine Sim.lift_ok mul_max ?_
  port_ok max_port
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, (z.val = min new1.val (2 ^ 29)) →
      Sim P0 (fun f => J f () (imI32 z)) m (rk z)
  · tree_if
    · tree_norm
      refine Sim.lift_ok mul_512_1024 ?_
      refine Sim.lift_ok mul_max ?_
      tree_rest (hJ 536870912#i32 (by img_omega))
    · tree_rest (hJ new1 (by img_omega))
  intro new2 h2
  tree_norm
  tree_img
  obtain ⟨w, w1, w2, w3, w0, w4, w5, w6, w7⟩ := round_ask (u := Aeneas.Std.IScalar.hcast .U32 new2) (by img_omega)
  refine Sim.head_fuel w2 ?_
  tree_port
  port_ok w1
  tree_steps
  tree_img
  obtain ⟨nw, hnw⟩ : ∃ nw, Aeneas.Std.UScalar.hcast .I32 w = nw := ⟨_, rfl⟩
  have hw : Aeneas.Std.IScalar.hcast .U32 nw = w := by rw [← hnw]; exact u32_round _
  have hn : nw.val = w.val := by img_omega
  rw [hnw]
  subst hw
  tree_assert
  tree_steps
  tree_port
  tree_if
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟨rfl, by change new.val ≤ v_s.buffer_mask.val + 1; img_omega, rfl⟩, hS.after_self⟩
  tree_steps
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, Sim P0 (fun f => J f () (imI32 z)) m (rk z)
  · tree_if
    · tree_math z hz hzv
      port_ok hz
      tree_rest (hJ z)
    · tree_rest (hJ 0#i32)
  intro skip
  tree_steps
  tree_msg
  tree_img
  have hN : nw.val ≤ 2 ^ 25 := by
    by_contra hc
    have h3 : new.val = v_s.buffer_mask.val + 1 := by img_omega
    have h4 := w7 (by
      rw [show (Aeneas.Std.IScalar.hcast .U32 new2 : Aeneas.Std.U32).val = v_s.buffer.val.length by img_omega]
      exact hS.ring.1.2.2.2.1.1)
    exact hq (Aeneas.Std.UScalar.eq_of_val_eq (by img_omega))
  have hm0 := hS.moved
  obtain ⟨M1, nb, ha, hS1, hm1, hW, hnb, hnew1, hpar⟩ := hS.alloc
    (sz := imU64 (Aeneas.Std.IScalar.hcast .U64 nw)) (by change (Aeneas.Std.IScalar.hcast .U64 nw : Aeneas.Std.U64).val < 2 ^ 26; img_omega)
  refine Sim.step ha ?_
  refine Sim.step (run_ta_dbg_set_loc hpar _) ?_
  tree_port
  port_ok (from_elem_u8 _ _)
  port_ok (vec_some (by omega))
  port_no (by simp)
  clear hS
  rename' hS1 => hS
  tree_steps
  tree_inline
  tree_steps
  tree_img
  refine Sim.call (ring_copy M1 wd K d hS.kept (.obj b 0) v_s _ hS.tree_self _ _ _ _ ?_ ?_ ?_) (by fuel_mono) ?_
  · change Host.Writable _ _ nw.val.toNat 1
    rwa [show nw.val.toNat = (Aeneas.Std.IScalar.hcast .U64 nw : Aeneas.Std.U64).val by img_omega]
  · intro _ _ he
    cases he; exact hnb
  · change nw.val ≤ (List.length _ : Int)
    rw [new_vec_length]; img_omega
  rintro a M2 ⟨a', s2⟩ - ⟨⟨ha, h0, hF⟩, N1, hT, hm2⟩
  obtain ⟨a, rfl⟩ := ex_i32 a
  have ha : a' = a := ha
  subst ha
  change 0 ≤ a'.val at h0
  change Moved M1 M2 _ _ (Span _ a'.val.toNat) at hm2
  change Filled M2 _ nw.val a'.val _ s2.val at hF
  have hS2 := hS.call hT hm2 (by rintro _ _ ⟨rfl, -⟩; exact hnb.2)
    (W1 := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  obtain ⟨r1, pp1, P1, rfl, hS2⟩ := hS2
  replace hS := hS2.root
  have hm12 := moved_new hm1 hm2
  tree_steps
  tree_math u hu huv
  port_ok hu
  tree_assert
  tree_steps
  tree_assert
  tree_steps
  tree_math t ht htv
  port_ok ht
  tree_assert
  tree_steps
  refine Sim.sub32_again ht ?_
  tree_steps
  obtain ⟨M3, hf, hS3, hm3⟩ := hS.free
  have hnb1 : nb ∉ b :: r1 :: P1 := fun hc => (hm2.own nb hc).elim hnb.1 fun h => by
    have := hnew1.1; omega
  have hnbr : nb ∉ [r1] := fun h => hnb1 (by simp at h ⊢; exact .inr (.inl h))
  have hlen : s2.val.length = nw.val.toNat := by
    have := hF.length
    rw [new_vec_length] at this; img_omega
  have hR : Ring M3 nb s2.val a'.val.toNat (nw.val.toNat - 1) := by
    refine Fresh.ring ?_ ((hF.moved hS.moved hnb1 (fun _ _ _ h => h)).moved hm3 hnbr
      (fun _ _ _ h => h)).region (by img_omega) ?_
    · have := ((hnew1.moved hm2 hnb.1).moved hS.moved hnb1).moved hm3 hnbr
      rwa [show (imU64 (Aeneas.Std.IScalar.hcast .U64 nw)).toNat = s2.val.length by
        change (Aeneas.Std.IScalar.hcast .U64 nw : Aeneas.Std.U64).val = _; img_omega] at this
    · rw [show s2.val.length = (Aeneas.Std.IScalar.hcast .U32 nw : Aeneas.Std.U32).val by img_omega]
      exact ⟨w4, w5⟩
  replace hS := hS3
  refine Sim.step hf ?_
  tree_step
  refine Sim.step_ex (hS.ring hm0 hm12 hR ⟨fun h => hnb1 (by simp at h ⊢; tauto), hnb.2⟩)
    (fun M hS => ?_)
  tree_steps
  tree_math z hz hzv
  port_ok hz
  tree_steps
  subst hP
  refine Sim.leaf ⟨_, rfl, ⟨rfl, by change new.val ≤ ((Aeneas.Std.IScalar.hcast .U32 z : Aeneas.Std.U32).val : Int) + 1; img_omega, ?_⟩, hS.after rfl rfl (by img_omega) (by img_omega)⟩
  change Aeneas.Std.core.num.U32.wrapping_sub (Aeneas.Std.IScalar.hcast .U32 a') (Aeneas.Std.IScalar.hcast .U32 t) = Aeneas.Std.core.num.U32.wrapping_sub v_s.buf_end v_s.buf_cur
  img_omega
end Equiv.StreamGen
