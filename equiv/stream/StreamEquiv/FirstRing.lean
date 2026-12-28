import StreamEquiv.FileSteps
import StreamEquiv.TreeRun
import Equiv.HeapBorn

/-!
# The first ring

`stream_create_instance` ends with `stream_resize_buffer (s, 0, 0)` on a
stream that has no ring yet. The theorem about that function takes a stream
with one (`Tree`), so this is its first call: the new ring is of the size
the option asks for, rounded up to a power of two, and holds nothing.
-/

set_option maxRecDepth 8192
namespace Equiv.StreamGen
open Achates Equiv rmpv_stream Equiv.TreeTactic Equiv.SimTactic

/-- The stream `v` with a ring of `k + 1` bytes, `buf`, that holds nothing. -/
def ringV (v : stream_h.Stream) (k : Aeneas.Std.U32) (buf : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    stream_h.Stream :=
  withNums v { numsOf v with start := 0#u32, cur := 0#u32, stop := 0#u32, mask := k } buf

/-- The C object's members of the same. -/
def ringC (c : CStream) (k : Aeneas.Std.U32) (p : Ptr) : CStream :=
  { c with start := imU32 0#u32, cur := imU32 0#u32, stop := imU32 0#u32, mask := imU32 k, buffer := p }

/-- A call that wrote the struct `b` and made one allocation under it, as the
functions of a stream state what they did. -/
theorem moved_of_leaf {m M : Mem} {b nb k : Nat} {c c' : CStream} {x x' : List Cell}
    (hh : ∃ blk, m.blocks[b]? = some blk ∧ streamS c x blk)
    (hW : Heap m 0 b (openRim b) [(b, streamS c' x'), (nb, objS (some b) k [])] M)
    (hn : ∀ i blk, M.blocks[i]? = some blk → blk.live = true → m.blocks.size ≤ i → i = nb) :
    Moved m M [b] [b, nb] Nowhere := by
  obtain ⟨blk0, hb0, h0⟩ := hh
  obtain ⟨blk1, hb1, h1⟩ := hW.ent (j := 0) rfl
  obtain ⟨blk2, hb2, h2⟩ := hW.ent (j := 1) rfl
  have hnb := (hW.ent_at (j := 1) rfl).1
  have hne := hW.ent_ne (j := 0) (j' := 1) rfl rfl (by decide)
  have hnew : m.blocks.size ≤ nb := hnb.resolve_left fun h => hne (List.mem_singleton.mp h)
  have hsame : ∀ i, i < m.blocks.size → i ≠ b → M.blocks[i]? = m.blocks[i]? := fun i hi hib =>
    hW.old i hi fun h => hib (List.mem_singleton.mp h)
  obtain ⟨hl0, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
  refine ⟨hW.size, fun i hi hA => ?_, ?_, ?_, fun i hi h_ge hA => ?_, fun i hi hl => ?_,
    fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  · rw [hsame i hi (by simpa using hA)]
    exact ⟨_, Array.getElem?_eq_getElem hi, rfl, rfl, fun _ _ => rfl⟩
  · rintro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl (by simp)
    · exact .inr (List.mem_singleton.mp hi ▸ hnew)
  · rintro i hi hn'
    exact absurd (List.mem_singleton.mp hi ▸ List.mem_cons_self) hn'
  · by_contra hc
    exact hA (hn i _ (Array.getElem?_eq_getElem hi) (by simpa using hc) h_ge ▸ by simp)
  · by_cases hlt : i < m.blocks.size
    · left
      by_cases hib : i = b
      · subst hib
        obtain ⟨hi1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
        exact ⟨hlt, h0.1, h1.2.2.2.2.1.trans h0.2.2.2.2.1.symm, h1.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.1.symm,
          h1.2.2.2.2.2.1.trans h0.2.2.2.2.2.1.symm⟩
      · have := (Array.getElem?_eq_getElem hi).symm.trans ((hsame i hlt hib).trans (Array.getElem?_eq_getElem hlt))
        have := Option.some.inj this
        rw [this] at hl ⊢
        exact ⟨hlt, hl, rfl, rfl, rfl⟩
    · obtain rfl := hn i _ (Array.getElem?_eq_getElem hi) hl (by omega)
      obtain ⟨hi1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb2
      refine .inr ⟨by omega, h2.2.2.2.2.2.1, fun q hq => ?_⟩
      rw [h2.2.2.2.2.2.2.1] at hq
      cases hq
      exact ⟨by have := hW.size; omega, .inl (by simp)⟩
  · by_cases hqb : q = b
    · subst hqb
      obtain ⟨hi1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
      rw [h1.1] at hd; cases hd
    · have := (Array.getElem?_eq_getElem hq').symm.trans ((hsame q hq hqb).trans (Array.getElem?_eq_getElem hq))
      rw [Option.some.inj this, hl] at hd; cases hd

theorem massert_yes {p : Prop} [Decidable p] (h : p) : Aeneas.Std.massert p = .ok () := by
  simp [Aeneas.Std.massert, h]

/-- What both sides ask of whole numbers. -/
macro "num" : tactic => `(tactic| first | decide | img_omega | (simp only [img, decide_eq_true_eq]; img_omega))

/-- What holds of the parent of each live block, by the block's number. -/
def Meta (Q : Nat → Option Nat → Prop) (M : Mem) : Prop :=
  ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true → Q i blk.parent

/-- A store changes bytes alone. -/
theorem Meta.store {α : Type} [CVal α] {Q : Nat → Option Nat → Prop} {M M' : Mem} {b : Nat} {o : Int} {x : α}
    (h : Meta Q M) (hx : CVal.noBytes x = none) (hr : (Mem.store (.obj b o) x).run M = .ok ((), M')) :
    Meta Q M' := by
  rw [run_store_if _ _ _ _ hx] at hr
  split at hr
  · cases hr
    unfold Meta
    intro i blk hb hl
    unfold wr at hb
    split at hb
    · rw [Array.getElem?_modify] at hb
      split at hb
      · obtain ⟨blk0, h1, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact h i blk0 h1 hl
      · exact h i blk hb hl
    · exact h i blk hb hl
  · cases hr

/-- `ta_alloc_size` under a block of the struct's: one more allocation, which
has no children, where the calls so far left no other. -/
theorem _root_.Equiv.St.alloc_leaf {m M : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot}
    (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) {p : Nat} (hp : InTree M b p)
    (hpl : TallocParent M (.obj p 0)) {sz : U64} (hsz : sz.toNat < Mem.allocLimit)
    {k : Nat} (hd : ∀ i blk, k ≤ i → M.blocks[i]? = some blk → blk.live = false) :
    ∃ M' nb, (Talloc.ta_alloc_size (.obj p 0) sz).run M = .ok (.obj nb 0, M') ∧
      St (Heap m n b R (E ++ [(nb, objS (some p) sz.toNat [])])) m.blocks.size fr M' ∧
      Meta (fun i q => q ≠ some nb ∧ (k ≤ i → i = nb)) M' := by
  refine ⟨_, _, run_ta_alloc_size hpl sz hsz, hS.heap_push hn hp (p := p) (objS_new (by simp)) rfl rfl rfl, ?_⟩
  unfold Meta
  intro i blk hbk hl
  by_cases hi : i < M.blocks.size
  · have hbk' : M.blocks[i]? = some blk := by
      rw [← hbk]
      change _ = (M.blocks.push _)[i]?
      rw [Array.getElem?_push, if_neg (by omega)]
    obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hbk'
    refine ⟨fun hpar => ?_, fun hk => ?_⟩
    · have := hS.world.parents i h1 hl _ hpar
      omega
    · rw [hd i _ hk hbk'] at hl
      cases hl
  · have h1 := (Array.getElem?_eq_some_iff.mp hbk).1
    simp only [Array.size_push] at h1
    obtain rfl : i = M.blocks.size := by omega
    simp only [Array.getElem?_push_size, Option.some.injEq] at hbk
    subst hbk
    refine ⟨fun hpar => ?_, fun _ => rfl⟩
    cases hpar
    obtain ⟨p', blk', he, hb', -⟩ := hpl.resolve_left nofun
    cases he
    have := (Array.getElem?_eq_some_iff.mp hb').1
    omega

theorem lev_debug : rmpv_stream.msg.MSGL_DEBUG = i32 6 := by
  unfold rmpv_stream.msg.MSGL_DEBUG
  rfl

set_option maxHeartbeats 2000000 in
theorem ring_first {H : Type} (inst : host.Host H) [E1 : Stream.Ext.mp_msg] [E2 : Stream.Ext.mp_round_next_power_of_2]
    (hE2 : E2 = ⟨Misc.Common.Common_c.mp_round_next_power_of_2 0⟩)
    (contract_mp_msg : Host.mpMsg E1.call inst.mp_msg)
    (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream)
    (hp : ParentsIn m) (h_statics : StaticsReady Stream.Statics.init m)
    (hh : ∃ blk, m.blocks[b]? = some blk ∧ streamS c (headCells ip gp) blk)
    (hn : c.start = 0 ∧ c.cur = 0 ∧ c.stop = 0 ∧ c.mask = 0 ∧ c.buffer = .null)
    (hv : v.buf_start = 0#u32 ∧ v.buf_cur = 0#u32 ∧ v.buf_end = 0#u32 ∧ v.buffer_mask = 0#u32 ∧ v.buffer.val = [])
    (ha : c.ask = imI32 v.requested_buffer_size)
    (hr : 2 ^ 12 ≤ v.requested_buffer_size.val ∧ v.requested_buffer_size.val ≤ 2 ^ 24) :
    Equal (fun r m' y => r = true ∧ y.1 = true ∧ ∃ (k : Aeneas.Std.U32) (buf : _) (nb : Nat),
        y.2.2 = ringV v k buf ∧ buf.val.length = k.val + 1 ∧
        Heap m 0 b (openRim b) [(b, streamS (ringC c k (.obj nb 0)) (headCells ip gp)), (nb, objS (some b) buf.val.length [])] m' ∧
        Ring m' nb buf.val 0 k.val ∧ Moved m m' [b] [b, nb] Nowhere)
      (fun fuel => Stream.Stream.Stream_c.stream_resize_buffer fuel (.obj b 0) (imI32 0#i32) (imI32 0#i32)) m
      (stream.stream_resize_buffer inst h v 0#i32 0#i32) := by
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hn
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  have hS : St (Heap m 0 b (openRim b) [(b, streamS c (headCells ip gp))]) m.blocks.size [] m :=
    Begin.heap_one (n := 0) (Begin.nil m) rfl hh (fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩) hp
  unfold Stream.Stream.Stream_c.stream_resize_buffer stream.stream_resize_buffer
  simp only [hv1, hv2, hv3, hv4]
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 27) (o := 204) (x := c.stop) rfl rfl (by decide) (by decide)
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 26) (o := 200) (x := c.cur) rfl rfl (by decide) (by decide)
  rw [hn2, hn3]
  refine Sim.if_true (by decide) ?_
  refine Sim.if_true (by decide) ?_
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 24) (o := 192) (x := c.ask) rfl rfl (by decide) (by decide)
  rw [ha]
  obtain ⟨w, w1, w2, w3, w0, w4, w5, w6, w7⟩ :=
    round_ask (u := Aeneas.Std.IScalar.hcast .U32 v.requested_buffer_size) (by img_omega)
  obtain ⟨nw, hnw⟩ : ∃ nw, Aeneas.Std.UScalar.hcast .I32 w = nw := ⟨_, rfl⟩
  have hw : Aeneas.Std.IScalar.hcast .U32 nw = w := by rw [← hnw]; exact u32_round _
  have hw25 : w.val ≤ 2 ^ 25 := w6 (by img_omega)
  have hn : nw.val = w.val := by img_omega
  have hw12 : 2 ^ 12 ≤ nw.val := by img_omega
  refine Sim.if_false (by simp only [img, decide_eq_true_eq]; img_omega) ?_
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 24) (o := 192) (x := c.ask) rfl rfl (by decide) (by decide)
  rw [ha]
  refine Sim.lift_ok mul_512_1024 ?_
  refine Sim.lift_ok mul_max ?_
  refine Sim.if_false (by simp only [img, decide_eq_true_eq]; img_omega) ?_
  subst hE2
  refine Sim.head_fuel (fun f => w2 0) ?_
  refine Sim.if_true (by num) ?_
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 28) (o := 208) (x := c.mask) rfl rfl (by decide) (by decide)
  rw [hn4]
  refine Sim.if_false (fun h => ?_) ?_
  · have h1 := congrArg (fun x : U32 => x.bv.toNat) (beq_iff_eq.mp h)
    rw [show (0 : U32) + SInt.toU 32 1 = imU32 1#u32 by decide] at h1
    have h2 : (Aeneas.Std.IScalar.hcast .U32 (Aeneas.Std.UScalar.hcast .I32 w : Aeneas.Std.I32) : Aeneas.Std.U32).val = 1 := h1
    rw [hnw, hw] at h2
    omega
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 26) (o := 200) (x := c.cur) rfl rfl (by decide) (by decide)
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 25) (o := 196) (x := c.start) rfl rfl (by decide) (by decide)
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 27) (o := 204) (x := c.stop) rfl rfl (by decide) (by decide)
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 25) (o := 196) (x := c.start) rfl rfl (by decide) (by decide)
  rw [hn1, hn2, hn3]
  have e1 : UInt.toS 32 ((0 : U32) - 0) = imI32 0#i32 := by decide
  have e2 : UInt.toS 32 (imU32 w) = imI32 nw := by rw [← hnw]; rfl
  rw [e1, e2]
  refine Sim.if_false (by num) ?_
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 20) (o := 152) (x := c.log) rfl rfl (by decide) (by decide)
  tree_port
  port_ok (massert_yes (by num))
  port_ok (massert_yes (by num))
  port_no (by num)
  port_ok max_port
  port_no (by num)
  port_ok w1
  port_ok (massert_yes (by num))
  port_no (by num)
  port_no (by num)
  rw [hnw, lev_debug]
  refine Sim.call (contract_mp_msg m h c.log v.log 6 Stream.Statics.str_163 _ _ _ (by static_region h_statics)
    (two_args (by exact ⟨rfl, rfl⟩) (by exact ⟨rfl, rfl⟩))) (fun _ => FuelLe.refl _) ?_
  rintro - M1 h1 - hU
  replace hS := hS.heap_grew rfl (.unchanged hU)
  obtain ⟨M2, nb, e, hS2, hkid⟩ := hS.alloc_leaf rfl .root (hS.stream_parent (j := 0) rfl)
    (sz := SInt.toU 64 (imI32 nw)) (by change (Aeneas.Std.IScalar.hcast .U64 nw : Aeneas.Std.U64).val < 2 ^ 26; img_omega)
    (k := m.blocks.size) (fun i blk hi hb => by
      obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact hU.2.2 i h1 hi)
  replace hS := hS2
  clear hS2
  refine Sim.step e ?_
  clear e
  join_head
  obtain ⟨blk, hb, h1⟩ := hS.world.ent (j := 1) rfl
  join_by run_ta_dbg_set_loc (.inr ⟨nb, blk, rfl, hb, h1.1, h1.2.2.2.2.1⟩) _
  clear hb h1

  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 29) (o := 216) (x := c.buffer) rfl rfl (by decide) (by decide)
  rw [hn5]
  try refine Sim.if_false (by decide) ?_
  refine Sim.lift_ok (a := imI32 0#i32) (by decide) ?_
  join_head
  refine Sim.lift_ok (a := imI32 0#i32) (by decide) ?_
  join_head
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  obtain ⟨M3, e, hS⟩ := hS.obj_store rfl (j := 0) (j' := 25) (o := 196) (x := imU32 0#u32) rfl rfl rfl rfl rfl (by decide) rfl (by decide) (by decide)
  replace hkid := hkid.store rfl e
  refine Sim.step e ?_
  clear e
  join_head
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.lift_ok (a := imI32 0#i32) (by decide) ?_
  join_head
  obtain ⟨M4, e, hS⟩ := hS.obj_store rfl (j := 0) (j' := 26) (o := 200) (x := imU32 0#u32) rfl rfl rfl rfl rfl (by decide) rfl (by decide) (by decide)
  replace hkid := hkid.store rfl e
  refine Sim.step e ?_
  clear e
  join_head
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  obtain ⟨M5, e, hS⟩ := hS.obj_store rfl (j := 0) (j' := 27) (o := 204) (x := imU32 0#u32) rfl rfl rfl rfl rfl (by decide) rfl (by decide) (by decide)
  replace hkid := hkid.store rfl e
  refine Sim.step e ?_
  clear e
  join_head
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  join_by hS.obj_load (j := 0) (j' := 29) (o := 216) (x := c.buffer) rfl rfl (by decide) (by decide)
  rw [hn5]
  refine Sim.free_null ?_
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  obtain ⟨M6, e, hS⟩ := hS.obj_store rfl (j := 0) (j' := 29) (o := 216) (x := Ptr.obj nb 0) rfl rfl rfl rfl
    (CStr.size_encode_ptr _) (CStr.decode_encode_obj _ _) rfl (by decide) (by decide)
  replace hkid := hkid.store rfl e
  refine Sim.step e ?_
  clear e
  join_head
  join_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  have e3 : (Aeneas.Std.UScalar.hcast Aeneas.Std.IScalarTy.I32 (Aeneas.Std.core.num.U32.wrapping_sub 0#u32 0#u32)
      : Aeneas.Std.I32) = 0#i32 := by decide
  have e4 : (0#i32 - 0#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok 0#i32 := by with_unfolding_all rfl
  rw [e3]
  tree_port
  port_ok (from_elem_u8 _ _)
  port_ok (show v.buffer.is_empty = .ok true by
    simp [Aeneas.Std.alloc.vec.Vec.is_empty, Aeneas.Std.alloc.vec.Vec.length, hv5])
  port_yes rfl
  port_ok e4
  port_ok (massert_yes rfl)
  port_ok (massert_yes (by decide))
  port_ok e4
  port_ok (massert_yes (by decide))
  tree_math z hz hzv
  port_ok hz
  obtain ⟨M7, e, hS⟩ := hS.obj_store rfl (j := 0) (j' := 28) (o := 208) (x := imU32 (Aeneas.Std.IScalar.hcast .U32 z)) rfl rfl rfl rfl rfl (Loop.decode_encode_uint rfl _) rfl (by decide) (by decide)
  replace hkid := hkid.store rfl e
  refine Sim.step e ?_
  clear e
  subst hP
  have hz1 : (Aeneas.Std.IScalar.hcast .U32 z : Aeneas.Std.U32).val + 1 = nw.val.toNat := by img_omega
  have hu : (Aeneas.Std.IScalar.hcast .Usize nw : Aeneas.Std.Usize).val = nw.val.toNat := by img_omega
  generalize hbuf : (Aeneas.Std.alloc.vec.Vec.from (List.replicate (Aeneas.Std.IScalar.hcast .Usize nw : Aeneas.Std.Usize).val 0#u8) _ : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) = buf
  have hvl : buf.val.length = nw.val.toNat := by
    rw [← hbuf, Aeneas.Std.alloc.vec.Vec.from_val, List.length_replicate, hu]
  have hsz : (SInt.toU 64 (imI32 nw)).toNat = buf.val.length := by
    rw [hvl]; change (Aeneas.Std.IScalar.hcast .U64 nw : Aeneas.Std.U64).val = _; img_omega
  have hW := hS.world
  rw [hsz] at hS hW
  replace hW : Heap m 0 b (openRim b) [(b, streamS (ringC c (Aeneas.Std.IScalar.hcast .U32 z) (.obj nb 0)) (headCells ip gp)),
    (nb, objS (some b) buf.val.length [])] M7 := hW
  obtain ⟨blk, hb, h1⟩ := hS.world.ent (j := 1) rfl
  refine Sim.leaf ⟨_, rfl, rfl, rfl, Aeneas.Std.IScalar.hcast .U32 z, buf, nb, rfl, by omega, hW, ?_, ?_⟩
  have hbo := blockOf_eq hb
  rotate_left
  · exact moved_of_leaf hh hW fun i blk h1 h2 => (hkid i blk h1 h2).2
  refine ⟨⟨?_, by rw [hbo]; exact h1.2.2.2.1, by omega, ⟨?_, ?_⟩, by rw [hbo]; exact h1.2.2.2.2.1, by rw [hbo]; exact h1.2.2.2.2.2.1, ?_⟩, by rw [hbo]; exact h1.2.1⟩
  · exact ⟨nb, 0, blk, rfl, hb, h1.1, le_refl _, by simp, fun i h => absurd h (by simp)⟩
  · rw [hvl, hn, Int.toNat_natCast]; exact w4
  · unfold ringMax; omega
  · intro i hi hl _ q hq
    exact ⟨hW.parents i hi hl q hq, fun he => (hkid i _ (Array.getElem?_eq_getElem hi) hl).1 (he ▸ hq)⟩
end Equiv.StreamGen
