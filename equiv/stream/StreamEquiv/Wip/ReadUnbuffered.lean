import StreamEquiv.TreeCallee
import Stream
set_option maxHeartbeats 400000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

/-- The C side's functions of the backends. -/
abbrev readUnbuffered (c : FillFns) [Stream.Ext.Stream_Stream_file_c_write_buffer]
    [Stream.Ext.Stream_Stream_lavf_c_write_buffer] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
    [Stream.Ext.mp_cancel_test] (fuel : Nat) (s buf : Ptr) (len : Achates.I32) : Achates.M Achates.I32 :=
  @Stream.Stream.Stream_c.stream_read_unbuffered ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩
    ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ fuel s buf len

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test]

theorem stream_read_unbuffered (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s q : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Bare wd K d m s q v_s N)
    (buf : Achates.Ptr) (s_buf : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (h_buf : Host.Writable m buf (SInt.toInt len).toNat 1) (h_buf_off : Outside K N buf)
    (h_buf_room : SInt.toInt len ≤ s_buf.length)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c) :
    Equal (fun r m' y => (Got buf (SInt.toInt len) s_buf.val r m' y.1 y.2.2.2.val ∧ SameRing v_s y.2.2.1) ∧
        AfterBare wd K d m s q N (Span buf (SInt.toInt r).toNat) m' y.2.2.1)
      (fun fuel => readUnbuffered c fuel s buf len) m
      (rmpv_stream.stream.stream_read_unbuffered inst h v_s s_buf (Equiv.i32 len)) := by
  obtain ⟨len, rfl⟩ := ex_i32 len
  obtain ⟨b, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics (Span buf 0)
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  unfold readUnbuffered
  tree_unfold
  unfold rmpv_stream.stream.stream_read_unbuffered
  rw [i32_imI32]
  tree_steps
  tree_port
  tree_assert
  have h0 : 0 ≤ len.val := by img_omega
  tree_steps
  tree_if
  · subst hP
    refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, Filled.none' h_buf h0 (Int.le_refl _) _⟩, rfl, rfl, rfl, rfl, rfl⟩, _, hS.bare_self, hS.moved⟩
  tree_steps
  tree_port
  port_ok (by cases v_s.fill_buffer <;> rfl :
    _ = Aeneas.Std.Result.ok (v_s.fill_buffer, fn_backend_FillBufferFn v_s.fill_buffer != Ptr.null))
  tree_eta
  tree_if
  · tree_steps
    tree_port
    refine Sim.call (contract_mp_cancel_test m h _ _ hcancel) (fun _ => FuelLe.refl _)
      (fun stop M y _ hy => ?_)
    obtain ⟨stop', h1⟩ := y
    obtain ⟨hu, rfl⟩ := hy
    have h_buf0 := h_buf
    replace h_buf := h_buf.moved (moved_unchanged hu [] Nowhere) (fun _ _ _ => by simp)
    replace hS := hS.unchanged hu
    clear hu h_s h_statics
    tree_join fun J rk => ∀ (M : Mem) (res : Aeneas.Std.I32) (h1 : H)
        (v1 : rmpv_stream.stream_h.Stream) (t1 : Aeneas.Std.Slice Aeneas.Std.U8) (pp1 : Ptr) (P1 : List Nat),
        Loose Stream.Statics.init wd K d m (b :: P) (Span buf res.val.toNat) b q pp1 P1 v1 (numsOf v1) M →
        Filled M buf len.val res.val s_buf.val t1.val → SameRing v_s v1 →
        Sim P0 (fun f => J f () (imI32 res)) M (rk (h1, v1, t1, res))
    · refine Sim.port (Equiv.port_ite_bind _ _ _) ?_
      refine Sim.ite_flip (by simp) (fun _ _ => ?_) (fun _ _ => ?_)
      · tree_steps
        tree_port
        refine Sim.head_at (x' := fun f => c.fn v_s.fill_buffer f (.obj b 0) buf (imI32 len))
          (fun f => by cases v_s.fill_buffer <;> rfl) ?_
        obtain ⟨g1, g2⟩ := h_fill.fn v_s.fill_buffer
        refine Sim.call (g1 M h1 _ q v_s _ buf s_buf (imI32 len) hS.kept hS.bare_self rfl h_buf h_buf_off
          (by change 0 < len.val; img_omega) h_buf_room) (g2 _ _ _) ?_
        rintro r M1 ⟨r', h2, v1, t1⟩ - ⟨⟨h4, h5, N1, h6, h7⟩, h8⟩
        obtain ⟨r, rfl⟩ := ex_i32 r
        have h4 : r' = r := h4
        subst h4
        obtain ⟨pp1, P1, rfl, hS1⟩ := hS.call h6 h7 (W1 := Span buf r'.val.toNat)
          (by intro i j hj; exact (span_outside h_buf_off hj).2) (span_mono (Nat.zero_le _)) (fun _ _ h => h)
        have h8 : v1 = withPriv v_s v1.priv_ := h8
        tree_port
        tree_norm
        exact hJ M1 r' h2 v1 t1 pp1 P1 hS1 h5 (by rw [h8]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
      · tree_rest (hJ M 0#i32 h1 v_s s_buf _ _ hS (Filled.none' h_buf h0 (Int.le_refl _) _) ⟨rfl, rfl, rfl, rfl, rfl⟩)
    intro M res h1 v1 t1 pp1 P1 hS hF hR
    have hm := hS.moved
    have ho := h_buf_off.moved hm h_buf0
    replace hS := hS.root
    tree_port
    tree_norm
    by_cases hr : res ≤ 0#i32
    · tree_yes hr
      port_ok (massert_ok (by simp [hr]))
      port_yes hr
      tree_steps
      subst hP
      have h1 : res.val ≤ 0 := by img_omega
      refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, ?_⟩, hR⟩, _, hS.bare rfl, ?_⟩
      · exact (hF.zero h1 h0).outside hS.moved ho
      · have := hm.own_after hS.moved
        rwa [show res.val.toNat = 0 by omega] at this
    tree_no hr
    have hle : res.val ≤ len.val := hF.le
    port_ok (massert_ok (by simp; right; img_omega))
    port_no hr
    tree_yes (by img_omega)
    tree_steps
    tree_math z hz hzv
    port_ok hz
    tree_steps
    subst hP
    exact Sim.leaf ⟨_, rfl, ⟨⟨rfl, by change 0 ≤ res.val; img_omega, hF.outside hS.moved ho⟩, hR⟩, _, hS.bare rfl, hm.own_after hS.moved⟩
  tree_steps
  tree_port
  port_ok (massert_ok (by simp))
  port_yes (by simp)
  tree_inline
  tree_steps
  subst hP
  refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, ?_⟩, ?_⟩, _, hS.bare rfl, hS.moved⟩
  · exact (Filled.none' h_buf h0 (Int.le_refl _) _).outside hS.moved.nowhere h_buf_off
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end Equiv.StreamGen
