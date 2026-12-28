import StreamEquiv.LavfOpen

/-!
# The opens that set no backend

`stream_null.c`, `stream_mpv.c`, `stream_avdevice.c`, `stream_mf.c` and
`stream_edl.c` open a stream with nothing to read: their `open` returns
`STREAM_OK` at once, and all but the first name the demuxer that takes the URL
from the stream (`named`). `namedOpen` is that code with the name left open;
each emitted function is it by definition.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The emitted code of an `open` that stores the string `lit` in the member
`demuxer`. -/
def namedOpen (lit st : Ptr) : M I32 := do
  let mut st_v : Ptr := st
  let t1 : Ptr ← Ptr.add st_v 1 128
  let t2 : Ptr := lit
  Mem.store t1 t2
  return (1 : I32)

/-- The port's stream `v` with the demuxer `w`. -/
def named (v : stream_h.Stream) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode v.stream_origin
    v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename (some w) v.lavf_type v.streaming v.seekable
    v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read
    v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size
    v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M : Mem} {b : Nat} {c c' : CStream}
  {ip gp : Ptr} {v v' : stream_h.Stream}

/-- A new stream that is open and has no backend, whose demuxer alone may be
another than at the call. -/
theorem Newborn.opened_plain (h : Newborn init wd K m b c ip gp v)
    (hW : Heap m 0 b (openRim b) [(b, streamS c' (headCells ip gp))] M)
    (he : c'.effective = c.effective ∧ v'.effective_url = v.effective_url)
    (hm : c'.mime = c.mime ∧ v'.mime_type = v.mime_type)
    (hfits : ∀ (K' : Nat → Prop) (M' : Mem), (∀ i, K i → K' i) → (∀ i, K i → M'.blocks[i]? = m.blocks[i]?) →
      StreamFits wd.names K' M' b c' v')
    (hbuf : c'.buffer = c.buffer ∧ v'.buffer = v.buffer) (hpriv : c'.priv = c.priv ∧ v'.priv_ = v.priv_)
    (hn : (numsOf v', v'.requested_buffer_size, v'.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read))
    (hu : v'.fill_buffer = v.fill_buffer ∧ v'.write_buffer = v.write_buffer ∧ v'.seek = v.seek ∧ v'.get_size = v.get_size ∧ v'.close = v.close) :
    OpenLeft init wd K G m b c ip gp v 1 M v' := by
  have hF := h.fits
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := h.plain
  obtain ⟨w1, w2, w3, w4, w5⟩ := hu
  refine Equiv.LavfOpen.opened_leaf (P := []) (T := []) h hW rfl (fun _ h => h) (fun _ h => h) (fun K' M' hK hs _ _ => hfits K' M' hK hs)
    ?_ ?_ (hbuf.1.trans h.no_ring) hbuf.2 hn ?_ ?_ (fun i o he => nomatch (hpriv.1.trans h.no_priv).symm.trans he)
    List.nodup_nil (fun i hi => nomatch hi)
    (fun K' _ => .inl ⟨w1.trans u1, w3.trans u3, w4.trans u4, rfl, hpriv.2.trans u7⟩)
  · rw [he.1, he.2]
    exact .of_opt (Equiv.LavfOpen.text_of hF hF.effective (by simp [CStream.texts]))
  · rw [hm.1, hm.2]
    exact .of_opt (Equiv.LavfOpen.text_of hF hF.mime (by simp [CStream.texts]))
  · rw [w5, hpriv.2, u6, u7]; trivial
  · rw [w2, hpriv.2, u2]; trivial

/-- The `open` that does nothing. -/
theorem Newborn.opens_plain (h : Newborn init wd K m b c ip gp v) :
    Equal (fun r m' y => y.1 = i32 r ∧ OpenLeft init wd K G m b c ip gp v r m' y.2) (fun _ => (pure 1 : Achates.M I32)) m
      (.ok (1#i32, v)) :=
  ⟨0, fun _ _ => .inl ⟨1, m, rfl, _, rfl, rfl,
    h.opened_plain (h.begin (Begin.nil m) rfl).world ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ hK hs => h.fits.mono hK hs)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩

/-- The `open` that names the demuxer. -/
theorem Newborn.opens_named (h : Newborn init wd K m b c ip gp v) {lit : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hlit : ∀ M, StaticsReady init M → Equiv.LavfOpen.LitAt M lit s) {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (hw : w.val = s.val) :
    Equal (fun r m' y => y.1 = i32 r ∧ OpenLeft init wd K G m b c ip gp v r m' y.2) (fun _ => namedOpen lit (.obj b 0)) m
      (.ok (1#i32, named v w)) := by
  have ht := Equiv.LavfOpen.lit_at h hlit
  have hS := h.begin (Begin.nil m) rfl
  obtain ⟨i, o, rfl⟩ : ∃ i o, lit = .obj i o := by
    obtain ⟨⟨i, o, h1, -⟩, -⟩ := ht
    exact ⟨i, o, h1⟩
  obtain ⟨M', hrun, hS'⟩ := hS.stream_ptr (c' := { c with demuxer := .obj i o }) (j' := 16) (j := 0) rfl rfl 128
    (CStr.decode_encode_obj _ _) rfl rfl rfl (by decide)
  replace hrun : (Mem.store (Ptr.obj b 128) (Ptr.obj i o)).run m = .ok ((), M') := hrun
  refine ⟨0, fun _ _ => .inl ⟨1, M', ?_, _, rfl, rfl, ?_⟩⟩
  · have ha := hS.obj_add (j := 0) rfl (o := 128) (by decide) (by decide)
    unfold namedOpen
    simp only [StateT.run_bind, ha, except_bind_ok, hrun]
    rfl
  · refine h.opened_plain hS'.world ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun K' M' hK hs => ?_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hF := h.fits.mono hK hs
    have ht' := ht.mono hK hs
    have ho : OptStrAt K' M' (.obj i o) (some w.val) := by rw [hw]; exact ht'.1
    refine { hF with demuxer := ho, held := ?_ }
    have h0 := hF.held
    simp only [CStream.texts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, ht'.2, h0.2.2.2.2.2.2⟩

end

end Equiv.StreamGen
