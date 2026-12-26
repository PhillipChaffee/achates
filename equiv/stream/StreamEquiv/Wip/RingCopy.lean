import StreamEquiv.TreeCalls
import Stream
set_option maxHeartbeats 400000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

theorem ring_copy (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (dst : Achates.Ptr) (s_dst : Aeneas.Std.Slice Aeneas.Std.U8) (len pos : Achates.I32)
    (h_dst : Host.Writable m dst (SInt.toInt len).toNat 1) (h_dst_off : Outside K N dst)
    (h_dst_room : SInt.toInt len ≤ s_dst.length) :
    Equal (fun r m' y => y.1 = i32 r ∧ 0 ≤ SInt.toInt r ∧ Tree wd K d m' s v_s N ∧
        Moved m m' N N (Span dst (SInt.toInt r).toNat) ∧
        Filled m' dst (SInt.toInt len) (SInt.toInt r) s_dst.val y.2.val)
      (fun fuel => Stream.Stream.Stream_c.ring_copy fuel s dst len pos) m
      (rmpv_stream.stream.ring_copy v_s s_dst (i32 len) (i32 pos)) := by
  obtain ⟨len, rfl⟩ := ex_i32 len
  obtain ⟨pos, rfl⟩ := ex_i32 pos
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics (Span dst 0)
  obtain ⟨bd, od, rfl, -⟩ := id h_dst
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.ring_copy
  rw [i32_imI32, i32_imI32]
  have hw : Host.Writable m (.obj bd od) len.val.toNat 1 := h_dst
  have hoff := h_dst_off bd od rfl
  have hroom : len.val ≤ s_dst.val.length := h_dst_room
  have hsz := hS.size
  clear h_dst h_dst_off h_dst_room
  tree_assert
  have leaf0 : Sim P0 (fun _ => pure (imI32 0#i32)) m (.ok (0#i32, s_dst)) := by
    subst hP
    exact Sim.leaf ⟨_, rfl, rfl, by decide, hS.tree_self, hS.moved,
      show Filled m (.obj bd od) len.val 0 _ _ from
        .none hw (show (0 : Int) ≤ len.val by img_omega) (by omega) _⟩
  tree_steps
  tree_if
  · tree_steps
    tree_if
    · exact leaf0
    tree_steps
    tree_join fun J rk => ∀ z : Aeneas.Std.I32, 0 ≤ z.val → z.val ≤ len.val →
        z.val ≤ v_s.buf_end.val - (Aeneas.Std.IScalar.hcast .U32 pos).val →
        Sim P0 (fun f => J f () (imU32 (Aeneas.Std.IScalar.hcast .U32 z))) m (rk z)
    · tree_if
      · tree_steps
        tree_rest (hJ (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.U32.wrapping_sub v_s.buf_end (Aeneas.Std.IScalar.hcast .U32 pos)))
          (by img_omega) (by img_omega) (by img_omega))
      · tree_rest (hJ len (by img_omega) (by img_omega) (by img_omega))
    intro len1 h1 h2 h3
    tree_norm
    tree_img
    tree_join_c fun J r => ∀ t : Prop, [Decidable t] → (t ↔ len1 ≠ 0#i32 ∧ Aeneas.Std.IScalar.hcast .U32 pos ≤ v_s.buffer_mask) →
      Sim P0 (fun f => J f () (decide t)) m r
    · tree_cond
      refine Sim.ite (fun h => ?_) (fun h => ?_)
      · tree_steps
        tree_rest (hJ (Aeneas.Std.IScalar.hcast .U32 pos ≤ v_s.buffer_mask) ⟨fun ht => ⟨h, ht⟩, fun ht => ht.2⟩)
      · exact hJ False ⟨False.elim, fun ht => h ht.1⟩
    intro t _ ht
    tree_join fun J rk => ∀ (dst1 : Aeneas.Std.Slice Aeneas.Std.U8) (c len2 pos1 : Aeneas.Std.I32) (M : Mem),
      Held Stream.Statics.init wd K d m (b :: r :: P) (Span (.obj bd od) c.val.toNat) b r pp P v_s
        (numsOf v_s) v_s.buffer.val v_s.buf_end.val v_s.buffer_mask.val M →
      Filled M (.obj bd od) len.val c.val s_dst.val dst1.val → 0 ≤ c.val → 0 ≤ len2.val →
      c.val + len2.val ≤ len.val → (0 < len2.val → v_s.buffer_mask.val + 1 ≤ v_s.buf_end.val) →
      Sim P0 (fun f => J f () (imI32 len2) (imI32 pos1) (imI32 c)) M (rk (dst1, c, len2, pos1))
    · by_cases h : t
      · obtain ⟨ha, hb⟩ := ht.mp h
        tree_yes h
        port_yes (by simpa using ha)
        port_yes hb
        tree_steps
        tree_join fun J rk => ∀ z : Aeneas.Std.I32, 0 ≤ z.val → z.val ≤ len1.val →
            z.val ≤ v_s.buffer_mask.val + 1 - (Aeneas.Std.IScalar.hcast .U32 pos).val →
            (z.val < len1.val → v_s.buffer_mask.val + 1 ≤ v_s.buf_end.val) →
            Sim P0 (fun f => J f () (imU32 (Aeneas.Std.IScalar.hcast .U32 z))) m (rk z)
        · tree_if
          · tree_steps
            tree_rest (hJ (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.U32.wrapping_sub (Aeneas.Std.core.num.U32.wrapping_add v_s.buffer_mask 1#u32) (Aeneas.Std.IScalar.hcast .U32 pos)))
              (by img_omega) (by img_omega) (by img_omega) (by img_omega))
          · tree_rest (hJ len1 (by img_omega) (by img_omega) (by img_omega) (by img_omega))
        intro z z0 z1 z2 z3
        tree_steps
        tree_img
        refine Sim.step_or (add_or m r 0 1 _) ?_
        rintro _ _ ⟨rfl, rfl, g1, g2⟩
        refine Sim.step_or (Held.copy (k := 0) (j := z.val) (i := pos.val) (s := s_dst.val) (s1 := s_dst.val)
          (len := len.val) hS (.none hw (by omega) (by omega) _) (by omega) z0 (by omega) hw (by omega)
          hoff.1 hoff (by simp) (by simp) (by img_omega) (by omega) (by img_omega)) ?_
        rintro _ M ⟨g3, hS, hF⟩
        tree_math c hc hcv
        tree_math l hl hlv
        tree_math p hp hpv
        have hz : ((Aeneas.Std.IScalar.hcast .Usize z : Aeneas.Std.Usize).val : Int) = z.val := ImageOmega.usize_i32 _ z0
        have hpo : ((Aeneas.Std.IScalar.hcast .Usize pos : Aeneas.Std.Usize).val : Int) = pos.val := ImageOmega.usize_i32 _ (by omega)
        obtain ⟨i12, hi, hiv⟩ := usize_sum (x := Aeneas.Std.IScalar.hcast .Usize pos) (y := Aeneas.Std.IScalar.hcast .Usize z) (by img_omega)
        port_ok (port_index_mut_to (show _ ≤ s_dst.val.length by omega))
        port_ok hi
        port_ok (port_vec_range (by omega))
        port_ok (port_copy_range (by omega) (by omega) (by omega) (by omega))
        port_ok hc
        port_ok hl
        port_ok hp
        have c0 : (0#i32 : Aeneas.Std.I32).val = 0 := by decide
        rw [show (0 : Int) + z.val = c.val by omega] at hS hF
        refine hJ _ _ _ _ _ hS ?_ (by omega) (by omega) (by omega) (by omega)
        rw [Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.from_val, slice_drop hpo (j := z.val) (by omega)]
        exact hF
      · tree_no h
        have h0 : Sim P0 (fun f => J f () (imI32 len1) (imI32 pos) (imI32 0#i32)) m (rk (s_dst, 0#i32, len1, pos)) := by
          refine hJ _ _ _ _ _ hS (.none hw (by img_omega) (by img_omega) _) (by img_omega) h1 (by img_omega) fun h4 => ?_
          have : ¬ Aeneas.Std.IScalar.hcast .U32 pos ≤ v_s.buffer_mask := fun h5 => h (ht.mpr ⟨by img_omega, h5⟩)
          img_omega
        by_cases h4 : len1 = 0#i32
        · port_no (by rw [h4]; decide)
          tree_rest h0
        · port_yes (by simpa using h4)
          port_no (fun h5 => h (ht.mpr ⟨h4, h5⟩))
          tree_rest h0
    intro dst1 c len2 pos1 M hS hF c0 l0 hle hend
    have leaf1 : ∀ M (c : Aeneas.Std.I32) (dst1 : Aeneas.Std.Slice Aeneas.Std.U8),
        Held Stream.Statics.init wd K d m (b :: r :: P) (Span (.obj bd od) c.val.toNat) b r pp P v_s
          (numsOf v_s) v_s.buffer.val v_s.buf_end.val v_s.buffer_mask.val M →
        Filled M (.obj bd od) len.val c.val s_dst.val dst1.val → 0 ≤ c.val →
        Sim P0 (fun _ => pure (imI32 c)) M (.ok (c, dst1)) := by
      intro M c dst1 hS hF c0
      subst hP
      exact Sim.leaf ⟨_, rfl, rfl, c0, hS.tree_self, hS.moved, hF⟩
    tree_port
    tree_if
    · refine Sim.step_or (add_or M bd od 1 _) ?_
      rintro _ _ ⟨rfl, rfl, g1, g2⟩
      tree_steps
      refine Sim.step_or (add_or _ r 0 1 _) ?_
      rintro _ _ ⟨rfl, rfl, g4, g5⟩
      tree_img
      have ho := hS.moved
      generalize hi : (Aeneas.Std.IScalar.hcast .U32 pos1 &&& v_s.buffer_mask : Aeneas.Std.U32) = i at *
      refine Sim.step_or (Held.copy (k := c.val) (j := len2.val) (i := i.val) (s := s_dst.val) (s1 := dst1.val)
        (len := len.val) hS hF c0 l0 (by omega) hw (by omega)
        hoff.1 hoff (by simp) (by simp) (by img_omega) (by omega) (by img_omega)) ?_
      rintro _ M ⟨g3, hS, hF1⟩
      tree_math c2 hc hcv
      have hF0 := hF.length
      have e1 : ((Aeneas.Std.IScalar.hcast .Usize c : Aeneas.Std.Usize).val : Int) = c.val := ImageOmega.usize_i32 _ c0
      have e2 : ((Aeneas.Std.IScalar.hcast .Usize len2 : Aeneas.Std.Usize).val : Int) = len2.val := ImageOmega.usize_i32 _ l0
      have e3 : (Aeneas.Std.UScalar.cast .Usize i : Aeneas.Std.Usize).val = i.val := ImageOmega.usize_u32 _
      obtain ⟨i9, h9, h9v⟩ := usize_sum (x := Aeneas.Std.IScalar.hcast .Usize c) (y := Aeneas.Std.IScalar.hcast .Usize len2) (by img_omega)
      obtain ⟨i11, h11, h11v⟩ := usize_sum (x := Aeneas.Std.UScalar.cast .Usize i) (y := Aeneas.Std.IScalar.hcast .Usize len2) (by img_omega)
      tree_port
      rw [hi]
      port_ok h9
      port_ok (port_index_mut_range (show _ ∧ _ ≤ dst1.val.length by omega))
      port_ok h11
      port_ok (port_vec_range (by omega))
      port_ok (port_copy_range (by omega) (by omega) (by omega) (by omega))
      port_ok hc
      rw [show c.val + len2.val = c2.val by omega] at hS hF1
      refine leaf1 _ _ _ hS ?_ (by omega)
      rw [Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.from_val, slice_drop (i := i.val) (by omega) (j := len2.val) (by omega), show (Aeneas.Std.IScalar.hcast .Usize c : Aeneas.Std.Usize).val = c.val.toNat by omega]
      exact hF1
    · exact leaf1 _ _ _ hS hF c0
  · exact leaf0

end Equiv.StreamGen
