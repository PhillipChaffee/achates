import StreamEquiv.BstrMade
import StreamEquiv.Opening
import Equiv.AllocStruct

/-!
# `stream_bstr_open2` as a callee

`stream_memory.c` and `stream_env.c` hand `stream_bstr_open2`
(stream/stream_bstr.c) the stream they open and the copy of the bytes it is
to read. `bstr_open_made` is that call in the world of its caller (`Heap`):
the members it sets, its `priv`, and the copy moved under the `priv`.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- `c` as `stream_bstr_open2` leaves it, with its `priv` at `q`. -/
def bstrC (c : CStream) (q : Ptr) : CStream :=
  { c with
    fill := fn_backend_FillBufferFn .BsFillBuffer, seek := fn_backend_SeekFn .BsSeek
    size := fn_backend_GetSizeFn .BsGetSize, priv := q
    bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1) }

theorem objS_new {p n : Nat} {bs : Array MByte} (h : bs.size = n) :
    objS (some p) n [] { data := bs, align := 16, kind := .talloc, parent := some p } :=
  ⟨rfl, rfl, rfl, h, rfl, rfl, rfl, fun _ h => absurd h (List.not_mem_nil)⟩

/-- A `struct bstr` written over an allocation of its size. -/
theorem _root_.Equiv.St.obj_agg {m M : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot}
    (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) {j i : Nat} {par : Option Nat}
    {cs : List Cell} (hj : E[j]? = some (i, objS par 16 cs)) {v : Agg} {p : Ptr} {k : U64}
    (hv : v.bytes.size = 16) (h1 : Agg.get Ptr v 0 = .ok p) (h2 : Agg.get U64 v 8 = .ok k) :
    ∃ M', (Mem.storeAgg (.obj i 0) v 8).run M = .ok ((), M') ∧
      St (Heap m n b R (E.set j (i, objS par 16 [valC 0 p, valC 8 k]))) m.blocks.size fr M' := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.world.ent hj
  refine ⟨_, run_storeBytes (al := 8) hb hl (by decide) (by rw [hv, hsz]; decide) hro
    (.inr ⟨rfl, by rw [hal]⟩), hS.heap_put hn hj fun blk h => ?_⟩
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', -⟩ := h
  have hw : write blk.data (0 : Int).toNat v.bytes = v.bytes := Loop.write_all _ _ (by rw [hv, h4'])
  rw [hw]
  refine ⟨h1', h2', h3', hv, h5', h6', h7', fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | he
  · exact h1
  · obtain rfl := List.mem_singleton.mp he
    exact h2

theorem decode_fn (f : backend.FillBufferFn) :
    CVal.decode (CVal.encode (fn_backend_FillBufferFn f)) = .ok (fn_backend_FillBufferFn f) := by
  cases f <;> first | rfl | exact decode_encode_fn _

/-- `v` as `stream_bstr_open2` leaves it, reading `w`. -/
def bstrV (v : stream_h.Stream) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : stream_h.Stream :=
  .mk v.info .BsFillBuffer v.write_buffer .BsSeek .BsGetSize v.control v.close v.pos v.eof v.mode
    v.stream_origin (.Bstr { data := w }) v.url v.path v.effective_url v.mime_type v.server_filename
    v.demuxer v.lavf_type v.streaming true v.fast_skip v.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur
    v.buf_end v.buffer_mask v.buffer

theorem bstr_open_made (m : Mem) (h_parents : ParentsIn m) (b d : Nat) (c : CStream) (ip gp : Ptr)
    (hs : ∃ blk, m.blocks[b]? = some blk ∧ streamS c (headCells ip gp) blk)
    (args : Ptr) (data : Agg) (bs : List Aeneas.Std.U8)
    (hd : ∃ blk, m.blocks[d]? = some blk ∧ txtS (some b) bs blk) (hv : ViewOf data d bs.length)
    (hbd : b ≠ d) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs)
    (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Equal (fun r m' y => r = 1 ∧ y = (1#i32, bstrV v w) ∧
        ∃ q, Heap m 0 b ⟨[b, d], fun _ => False, fun _ => False⟩
          [(b, streamS (bstrC c (.obj q 0)) (headCells ip gp)), (d, txtS (some q) bs),
            (q, objS (some b) 16 [valC 0 (Ptr.obj d 0), valC 8 (UInt.ofNat 64 bs.length)])] m')
      (fun fuel => Stream.Stream.Stream_bstr_c.stream_bstr_open2 fuel (.obj b 0) args data) m
      (stream_bstr.stream_bstr_open2 v a w) := by
  obtain ⟨hv_size, hv_ptr, hv_len⟩ := id hv
  refine Sim.equal ?_
  sim_unfold
  have hB : ∀ {fr : List Slot} {M : Mem} {n : Nat}, Begin m fr M → fr.length = n →
      St (Heap m n b ⟨[b, d], fun _ => False, fun _ => False⟩
        [(b, streamS c (headCells ip gp)), (d, txtS (some b) bs)]) m.blocks.size fr M := by
    intro fr M n h hn
    obtain ⟨blk, hb, h1⟩ := id hs
    obtain ⟨blk', hb', h2⟩ := id hd
    refine h.heap hn ?_ (by simp [hbd]) (by simp) ?_ (fun _ h => h) h_parents
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by simp, hs⟩, by simp, hd⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨.root, blk, hb, h1.2.2.2.2.1, .inl h1.2.2.2.2.2.1⟩,
        .child hb' h2.1 h2.2.1 h2.2.2.2.1 .root, blk', hb', h2.2.1, .inl h2.2.2.1⟩
  sim_begin_as hB
  refine Sim.step_ex (hS.storeAgg (j := 0) rfl hv_size) fun M1 hS => ?_
  sim_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.step_ex (hS.stream_ptr rfl (j := 0) (j' := 0)
    (c' := { c with fill := fn_backend_FillBufferFn .BsFillBuffer }) rfl 8 (decode_encode_fn _)
    rfl rfl rfl (by decide)) fun M2 hS => ?_
  sim_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.step_ex (hS.stream_ptr rfl (j := 0) (j' := 2)
    (c' := { c with fill := fn_backend_FillBufferFn .BsFillBuffer, seek := fn_backend_SeekFn .BsSeek })
    rfl 24 (decode_encode_fn _) rfl rfl rfl (by decide)) fun M3 hS => ?_
  sim_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.step_ex (hS.stream_bit rfl (j := 0) (j' := 18) (y := c.bits0)
    (c' := { c with
      fill := fn_backend_FillBufferFn .BsFillBuffer, seek := fn_backend_SeekFn .BsSeek
      bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1) })
    rfl 144 rfl (by decide) rfl rfl (by decide)) fun M4 hS => ?_
  sim_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.step_ex (hS.stream_ptr rfl (j := 0) (j' := 3)
    (c' := bstrC c c.priv) rfl 32 (decode_encode_fn _) rfl rfl rfl (by decide)) fun M5 hS => ?_
  obtain ⟨blk, hb, h1⟩ := hS.world.ent (j := 0) rfl
  have hbt : TallocParent M5 (.obj b 0) := .inr ⟨b, blk, rfl, hb, h1.1, h1.2.2.2.2.1⟩
  sim_by run_ta_zalloc_size hbt _ (by decide)
  replace hS := hS.heap_push rfl (p := b) .root (objS_new (p := b) (n := 16)
    (bs := Array.replicate 16 (.byte 0)) (by simp)) rfl rfl rfl
  generalize hq : M5.blocks.size = q at hS
  have hbq : b ≠ q := by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  obtain ⟨blk', hb', h1'⟩ := hS.world.ent (j := 2) rfl
  sim_by run_ta_dbg_set_loc (.inr ⟨q, blk', rfl, hb', h1'.1, h1'.2.2.2.2.1⟩) _
  simp only [Stream.Ta.Ta_h.ta_oom_p]
  sim_head
  sim_by hS.obj_add (j := 0) rfl (by decide) (by decide)
  refine Sim.step_ex (hS.stream_ptr rfl (j := 0) (j' := 10)
    (c' := bstrC c (.obj q 0)) rfl 80 (CStr.decode_encode_obj _ _) rfl rfl rfl (by decide))
    fun M6 hS => ?_
  replace hS : St (Heap m 1 b ⟨[b, d], fun _ => False, fun _ => False⟩
    [(b, streamS (bstrC c (.obj q 0)) (headCells ip gp)), (d, txtS (some b) bs),
      (q, objS (some b) 16 [])]) m.blocks.size [aggS data] M6 := hS
  sim_by hS.load_ptr_agg (j := 0) rfl hv_ptr
  obtain ⟨M7, hrun, -, hS⟩ := hS.heap_adopt rfl (j := 1) (j' := 2) (s' := txtS (some q) bs) rfl rfl
    (by decide) (Ne.symm hbd) (fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ h => ⟨h.1, h.2.2.2.2.1, fun _ => h.2.2.2.2.2.2.1⟩)
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩)
  sim_by hrun
  sim_by hS.loadAgg (j := 0) rfl
  refine Sim.step_ex (hS.obj_agg rfl (j := 2) rfl hv_size hv_ptr hv_len) fun M8 hS => ?_
  exact Sim.leaf (hS.heap_left rfl rfl fun M' hW => ⟨rfl, by simp [bstrV, stream_h.STREAM_OK], q, hW⟩)

end Equiv.StreamGen
