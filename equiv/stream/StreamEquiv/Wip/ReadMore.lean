import StreamEquiv.Wip.Resize
import StreamEquiv.Wip.ReadUnbuffered
import Stream
set_option maxHeartbeats 3000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

/-- The C side's functions of the backends. -/
abbrev readMore (c : FillFns) [Stream.Ext.Stream_Stream_file_c_write_buffer]
    [Stream.Ext.Stream_Stream_lavf_c_write_buffer] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
    [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] (fuel : Nat) (s : Ptr) (forward : Achates.I32) : Achates.M Bool :=
  @Stream.Stream.Stream_c.stream_read_more ⟨c.aes fuel⟩ ⟨c.bs fuel⟩ ⟨c.cb fuel⟩ ⟨c.concat fuel⟩
    ⟨c.file fuel⟩ _ ⟨c.lavf fuel⟩ _ ⟨c.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s forward

variable [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer]
  [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg]

theorem stream_read_more (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (forward : Achates.I32) (h_forward_ask : SInt.toInt forward ≤ 2 ^ 24)
    (contract_mp_msg : Equiv.Host.mpMsg Stream.Ext.mp_msg.call inst.mp_msg)
    (contract_mp_cancel_test : Equiv.Host.cancelTest wd.names Stream.Ext.mp_cancel_test.call inst.mp_cancel_test)
    (c : FillFns) (h_fill : AllFill Stream.Statics.init wd K d inst c) :
    Equal (fun r m' y => (y.1 = r ∧ (r = true → (avail v_s).val < (avail y.2.2).val)) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => readMore c fuel s forward) m
      (rmpv_stream.stream.stream_read_more inst h v_s (Equiv.i32 forward)) := by
  obtain ⟨forward, rfl⟩ := ex_i32 forward
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  unfold readMore
  tree_unfold
  unfold rmpv_stream.stream.stream_read_more
  rw [i32_imI32]
  have hsz := hS.size
  have hask := hS.struct.ask
  change 0 ≤ v_s.requested_buffer_size.val ∧ v_s.requested_buffer_size.val ≤ 2 ^ 24 at hask
  have hfw : forward.val ≤ 2 ^ 24 := h_forward_ask
  tree_steps
  tree_port
  tree_assert
  tree_steps
  tree_port
  tree_if
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟨rfl, fun h => by simp at h⟩, hS.after_self⟩
  tree_steps
  tree_math half hhalf hhalfv
  port_ok hhalf
  have hhb : 0 ≤ half.val ∧ 2 * half.val ≤ v_s.requested_buffer_size.val := by
    have := tdiv2 v_s.requested_buffer_size.val
    omega
  clear hhalfv
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, (z.val = max forward.val half.val) →
      Sim P0 (fun f => J f () (imI32 z)) m (rk z)
  · tree_if
    · tree_rest (hJ forward (by img_omega))
    · tree_steps
      tree_again hhalf
      tree_rest (hJ half (by img_omega))
  intro fwd hfwd
  tree_norm
  tree_port
  tree_assert
  tree_steps
  tree_again hhalf
  tree_steps
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, (0 ≤ z.val ∧ z.val ≤ half.val) →
      Sim P0 (fun f => J f () (imU32 (Aeneas.Std.IScalar.hcast .U32 z))) m (rk z)
  · tree_if
    · tree_steps
      tree_again hhalf
      tree_rest (hJ half (by img_omega))
    · tree_steps
      tree_rest (hJ (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.U32.wrapping_sub v_s.buf_cur v_s.buf_start)) (by img_omega))
  intro old hold
  tree_steps
  tree_img
  tree_steps
  tree_math want hwant hwantv
  port_ok hwant
  tree_steps
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, ((z.val ≤ 2 ^ 25 ∨ z.val = v_s.buffer_mask.val + 1) ∧ want.val ≤ z.val) →
      Sim P0 (fun f => J f () (imU32 (Aeneas.Std.IScalar.hcast .U32 z))) m (rk z)
  · tree_if
    · tree_again hwant
      tree_rest (hJ want (by img_omega))
    · tree_steps
      tree_rest (hJ (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.U32.wrapping_add v_s.buffer_mask 1#u32)) (by img_omega))
  intro size ⟨hsize, hsize'⟩
  tree_steps
  tree_img
  tree_math keep hkeep hkeepv
  port_ok hkeep
  tree_port
  refine Sim.call (stream_resize_buffer _ inst h m wd K d hS.kept (.obj b 0) v_s _ hS.tree_self (imI32 keep) (imI32 size) hsize contract_mp_msg)
    (by tree_mono) ?_
  rintro a M1 ⟨a', h1, s1⟩ - ⟨⟨ha, hge, hav⟩, N1, hT, hm1⟩
  replace hav : avail s1 = avail v_s := hav
  have ha : a' = a := ha
  have hge : size.val ≤ s1.buffer_mask.val + 1 := hge
  have hT : Tree wd K d M1 (.obj b 0) s1 N1 := hT
  subst ha
  obtain ⟨r1, pp1, P1, rfl, hS1⟩ := hS.call hT hm1 (W1 := Nowhere) (fun _ _ h => h.elim) (fun _ _ h => h) (fun _ _ h => h)
  clear hS hT hm1
  rename' hS1 => hS
  tree_steps
  tree_port
  tree_if
  · have hq : a' = false := by simpa using hq
    subst hq hP
    exact Sim.leaf ⟨_, rfl, ⟨rfl, fun h => by simp at h⟩, hS.after_self⟩
  have hsz1 := hS.size
  tree_steps
  tree_img
  obtain ⟨al, hal⟩ : ∃ al : Aeneas.Std.I32, Aeneas.Std.core.num.U32.wrapping_add s1.buffer_mask 1#u32 =
      Aeneas.Std.IScalar.hcast .U32 al := ⟨Aeneas.Std.UScalar.hcast .I32 _, (u32_round (Aeneas.Std.core.num.U32.wrapping_add s1.buffer_mask 1#u32)).symm⟩
  tree_port
  rw [hal, i32_round]
  have hma : al.val = s1.buffer_mask.val + 1 := by img_omega
  tree_assert
  rename' hp => hsc
  tree_steps
  tree_assert
  rename' hp => hce
  tree_steps
  tree_math al2 hal2 hal2v
  replace hal2v : al2.val = 2 * al.val := by rw [hal2v, show (2#i32 : Aeneas.Std.I32).val = 2 from rfl]; omega
  port_ok hal2
  tree_assert
  rename' hp => hca
  tree_steps
  tree_again hal2
  tree_assert
  rename' hp => hea
  tree_steps
  tree_assert
  rename' hp => hsa
  tree_again hkeep
  tree_math rd hrd hrdv
  port_ok hrd
  tree_steps
  tree_img
  obtain ⟨pos, hpos⟩ : ∃ pos : Aeneas.Std.I32, s1.buf_end &&& s1.buffer_mask =
      Aeneas.Std.IScalar.hcast .U32 pos := ⟨Aeneas.Std.UScalar.hcast .I32 _, (u32_round (s1.buf_end &&& s1.buffer_mask)).symm⟩
  tree_port
  rw [hpos, i32_round]
  have hposv := hS.ring.pos hpos (by
    have := ImageOmega.and32 s1.buf_end s1.buffer_mask
    rw [hpos] at this
    img_omega)
  have hpm := Nat.mod_lt s1.buf_end.val (show 0 < s1.buffer.val.length by omega)
  tree_math room hroom hroomv
  port_ok hroom
  tree_join fun J rk => ∀ z : Aeneas.Std.I32, (z.val = min rd.val room.val) →
      Sim P0 (fun f => J f () (imI32 z)) M1 (rk z)
  · tree_if
    · tree_again hroom
      tree_rest (hJ room (by img_omega))
    · tree_rest (hJ rd (by img_omega))
  intro len hlen
  have hrd0 : 0 < rd.val := by img_omega
  tree_steps
  refine Sim.step (hS.ring.add (i := pos.val) (by omega) (by omega)) ?_
  obtain ⟨stop, hstop, hstopv⟩ := i32_sum (x := pos) (y := len) (by omega)
  tree_port
  port_ok hstop
  have hposu := usize_i32 (x := pos) (by omega)
  have hstopu := usize_i32 (x := stop) (by omega)
  obtain ⟨back, hback, hbackv⟩ := port_vec_mut (t := s1.buffer)
    (i := Aeneas.Std.IScalar.hcast .Usize pos) (j := Aeneas.Std.IScalar.hcast .Usize stop) (by omega)
  port_ok hback
  refine Sim.call (stream_read_unbuffered _ inst h1 M1 wd K d hS.kept (.obj b 0) (.obj r1 0) _ (b :: P1)
    (hS.bare rfl) (.obj r1 pos.val) _ (imI32 len) ?_ (hS.outside _) ?_ contract_mp_cancel_test c h_fill) (by tree_mono) ?_
  · have := hS.ring.writable (i := pos.val.toNat) (l := len.val.toNat) (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  · change len.val ≤ ((Aeneas.Std.Slice.from _ _ : Aeneas.Std.Slice Aeneas.Std.U8).val.length : Int)
    rw [Aeneas.Std.Slice.from_val, length_slice (by omega)]
    omega
  rintro x M2 ⟨x', h2, s3, t3⟩ - ⟨⟨⟨hx, hx0, hF⟩, hR⟩, N2, hB, hm2⟩
  obtain ⟨x, rfl⟩ := ex_i32 x
  have hx : x' = x := hx
  subst hx
  replace hF : Filled M2 (.obj r1 pos.val) len.val x'.val (Aeneas.Std.Slice.from _ _ : Aeneas.Std.Slice Aeneas.Std.U8).val t3.val := hF
  replace hm2 : Moved M1 M2 (b :: P1) N2 (Span (.obj r1 pos.val) x'.val.toNat) := hm2
  replace hB : Bare wd K d M2 (.obj b 0) (.obj r1 0) s3 N2 := hB
  replace hx0 : 0 ≤ x'.val := hx0
  rw [Aeneas.Std.Slice.from_val, hposu, hstopu, show pos.val = (pos.val.toNat : Int) by omega,
    show len.val = (len.val.toNat : Int) by omega, show stop.val.toNat = pos.val.toNat + len.val.toNat by omega] at hF
  rw [show pos.val = (pos.val.toNat : Int) by omega] at hm2
  obtain ⟨pp3, P3, hS3⟩ := hS.filled hB hm2 (by omega) (by omega) hF hx0
  rw [← hposu, ← hbackv t3] at hS3
  have hle := hF.le
  obtain ⟨e1, e2, e3, e4, -⟩ := hR
  replace e1 : s3.buf_start = s1.buf_start := e1
  replace e2 : s3.buf_cur = s1.buf_cur := e2
  replace e3 : s3.buf_end = s1.buf_end := e3
  replace e4 : s3.buffer_mask = s1.buffer_mask := e4
  have hstp : (Aeneas.Std.core.num.U32.wrapping_add s3.buf_end (Aeneas.Std.IScalar.hcast .U32 x')).val =
      s1.buf_end.val + x'.val.toNat := by rw [e3]; img_omega
  have hbl := hS3.size.1
  have hall : (Aeneas.Std.IScalar.hcast .U32 al : Aeneas.Std.U32).val = (back t3).val.length := by img_omega
  have hnum : s3.buf_start.val ≤ s3.buf_cur.val ∧ s3.buf_cur.val ≤ s1.buf_end.val ∧
      s3.buf_start.val < (back t3).val.length ∧ s1.buf_end.val < 2 * (back t3).val.length ∧
      (back t3).val.length ≤ 2 ^ 29 ∧ x'.val.toNat ≤ (back t3).val.length := by
    rw [e1, e2, hbl]; img_omega
  have hmk : s3.buffer_mask.val + 1 = (back t3).val.length := by rw [e4, hbl]
  have hgain : (avail v_s).val = s1.buf_end.val - s3.buf_cur.val := by
    rw [← hav, e2]
    have : (avail s1).val = _ := congrArg Aeneas.Std.UScalar.val (show avail s1 = Aeneas.Std.core.num.U32.wrapping_sub s1.buf_end s1.buf_cur from rfl)
    rw [this]
    img_omega
  rw [← e4] at hS3
  clear hS
  rename' hS3 => hS
  clear * - hP hS hstp hall hnum hmk hgain hx0
  tree_steps
  tree_port
  tree_join fun J rk => ∀ (M : Mem) (n : Nums),
      Held Stream.Statics.init wd K d m (b :: r :: P) Nowhere b r1 pp3 P3 s3 n (back t3).val n.stop.val n.mask.val M →
      (x'.val ≠ 0 → (avail v_s).val < (Aeneas.Std.core.num.U32.wrapping_sub n.stop n.cur).val) →
      Sim P0 (fun f => J f ()) M (rk (withNums s3 n (back t3)))
  · unfold rmpv_stream.stream.read_more_wrap
    tree_proj
    by_cases hw : Aeneas.Std.core.num.U32.wrapping_sub (Aeneas.Std.core.num.U32.wrapping_add s3.buf_end
        (Aeneas.Std.IScalar.hcast .U32 x')) s3.buf_start ≥ Aeneas.Std.IScalar.hcast .U32 al
    · have hge : (back t3).val.length ≤ s1.buf_end.val + x'.val.toNat := by img_omega
      tree_yes hw
      port_ok (massert_ok (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact .inr (by img_omega)))
      port_yes hw
      tree_steps
      tree_yes (by img_omega)
      tree_steps
      tree_assert
      tree_steps
      tree_assert
      tree_steps
      tree_if
      · tree_steps
        tree_port
        exact hJ _ _ (hS.stop (.inr hge)) (fun hz => by dsimp only; img_omega)
      · tree_port
        exact hJ _ _ (hS.stop (.inr hge)) (fun hz => by dsimp only; img_omega)
    · tree_no hw
      port_ok (massert_ok (by simp [hw]))
      port_no hw
      tree_port
      exact hJ _ _ (hS.stop (.inl (Nat.le_of_eq hstp))) (fun hz => by dsimp only; img_omega)
  clear hS
  intro M n hS hmore
  tree_proj
  tree_steps
  tree_assert
  tree_steps
  tree_port
  tree_join fun J rk => ∀ (M : Mem) (x : Aeneas.Std.I32),
      Held Stream.Statics.init wd K d m (b :: r :: P) Nowhere b r1 pp3 P3 s3 { n with eof := x }
        (back t3).val n.stop.val n.mask.val M →
      Sim P0 (fun f => J f ()) M (rk x)
  · tree_if
    · tree_steps
      tree_port
      exact hJ _ _ hS
    · tree_port
      exact hJ _ _ hS
  intro M x hS
  tree_steps
  tree_port
  subst hP
  exact Sim.leaf ⟨_, rfl, ⟨(by simp only [img]; by_cases h0 : x' = 0#i32 <;> simp [h0]), fun h => hmore (by simpa [img] using h)⟩, hS.after rfl rfl rfl rfl⟩
end Equiv.StreamGen
