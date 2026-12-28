import Equiv.Avio
import Equiv.SimAvio
import StreamEquiv.TreeCallee
import Stream

/-!
# Bytes written to the `AVIOContext` of a stream

`stream_lavf.c`'s `write_buffer` against the port's, in the form of
`Writes` (`StreamEquiv/TreeSeek.lean`): what it asks of the stream and of the
bytes, and what it leaves. `avio_write` and `avio_flush` change the context's
own 208 bytes, whose member `error` the function reads; those are the only
bytes it may write that are not the stream's, where `Writes`
allows none.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A call that wrote bytes of the context alone. -/
theorem moved_context {m m' : Mem} {b n : Nat} {o : Int} (h : UnchangedIn m m' [(.obj b o, n)]) (A : List Nat) :
    Moved m m' A A (Span (.obj b o) n) := by
  have h0 := moved_unchangedIn h [] (by simp) (by simp)
  refine ⟨h.1, fun i hi _ => h0.old i hi (by simp), fun i hi => .inl hi, fun i hi hn => absurd hi hn,
    fun i hi hs _ => h.2.2 i hi hs, fun i hi hl => ?_⟩
  by_cases hs : i < m.blocks.size
  · obtain ⟨blk', h1, h2, -⟩ := h.2.1 i hs
    rw [Array.getElem?_eq_getElem hi] at h1
    cases Option.some.inj h1
    exact .inl ⟨hs, (block_meta h2).1 ▸ hl, (block_meta h2).2.1, (block_meta h2).2.2.1⟩
  · rw [h.2.2 i hi (by omega)] at hl
    cases hl

/-- `write_buffer` of `stream_lavf.c`. -/
theorem lavf_writes {H : Type} (inst : host.Host H) {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat}
    [Stream.Ext.avio_flush] [Stream.Ext.avio_write]
    (hw : Host.avioWrite wd.names Stream.Ext.avio_write.call inst.avio_write)
    (hf : Host.avioFlush inst.avio_error wd.names Stream.Ext.avio_flush.call inst.avio_flush)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (pb : avio.AvioContext) (c : Ptr) (hp : v.priv_ = .Lavf pb) (hc : FieldIs m s 80 Ptr c)
    (hn : wd.names c pb.id) (ho : Outside K N c)
    (hb : Region m buf (t.val.take (SInt.toInt len).toNat)) (h0 : 0 < SInt.toInt len) (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => (y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ After wd K d m s N (Span c Host.avioSizeof) m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.write_buffer fuel s buf len) m
      (stream_lavf.write_buffer inst h v t (i32 len)) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hH⟩ := hs.held hk (Span c Host.avioSizeof)
  obtain ⟨q, h1, h2⟩ := hc
  have hv : ∀ x h', (.ok (x, h', stream_h.Stream.mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control
      v.close v.pos v.eof v.mode v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename
      v.demuxer v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular
      v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes
      v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer) :
      Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream)) = .ok (x, h', v) := by
    intro x h'
    cases v
    rfl
  unfold Stream.Stream.Stream_lavf_c.write_buffer stream_lavf.write_buffer
  simp only [hv]
  rw [hp]
  refine Sim.equal ?_
  refine Sim.step h1 (Sim.step h2 ?_)
  refine Sim.call (hw _ _ _ pb _ t len hn hb (by omega) hl) (FuelMono.of_const fun _ _ => rfl) fun _ m1 h1 _ hu1 => ?_
  refine Sim.call (hf m1 h1 _ pb hn) (FuelMono.of_const fun _ _ => rfl) fun _ m2 h2 _ h_flushed => ?_
  obtain ⟨hu2, e, h3, h_error, q2, h_add2, h_load2⟩ := h_flushed
  refine Sim.step h_add2 (Sim.step h_load2 ?_)
  refine Sim.port (show _ = _ from congrArg (Aeneas.Std.bind · _) h_error) ?_
  rw [Aeneas.Std.bind_ok]
  obtain ⟨bc, oc, rfl, -⟩ := run_add_ok_obj h_add2
  have hT := (hH.wrote (moved_context (unchangedIn_trans hu1 hu2)) (fun i j h => by
      obtain ⟨rfl, -⟩ := h
      exact ho _ _ rfl)
    (Span (.obj bc oc) Host.avioSizeof) (fun _ _ h => h) fun _ _ h => h)
  refine Sim.ite_same (i32_ne_zero_test e) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, ?_⟩, _, hT.tree_self, hT.moved⟩)
    fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, le_refl _⟩, _, hT.tree_self, hT.moved⟩
  exact Int.le_trans (by decide) (Int.le_of_lt h0)

end Equiv.StreamGen
