import Equiv.Avio
import Equiv.SimAvio
import StreamEquiv.TreeContext
import StreamEquiv.TreeSeek
import Stream

/-!
# The calls of `stream_lavf.c` on its `AVIOContext`

`write_buffer`, `seek` and `get_size` against the port's, in the form of
`Writes`, `Seeks` and `Sizes` (`StreamEquiv/TreeSeek.lean`): what each asks
of the stream and of the bytes, and what it leaves. libavformat keeps its
state in the context, so each call changes its bytes: a block of the
stream's own (`CtxAt`).
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

variable {H : Type} (inst : host.Host H) {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat}

/-- The port hands the stream back member by member. -/
theorem lavf_back {α β : Type} (v : stream_h.Stream) (x : α) (h : β) :
    (.ok (x, h, stream_h.Stream.mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control
      v.close v.pos v.eof v.mode v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename
      v.demuxer v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular
      v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes
      v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer) :
      Aeneas.Std.Result (α × β × stream_h.Stream)) = .ok (x, h, v) := by cases v; rfl

/-- `write_buffer` of `stream_lavf.c`. -/
theorem lavf_writes [Stream.Ext.avio_flush] [Stream.Ext.avio_write]
    (hw : Host.avioWrite wd.names Stream.Ext.avio_write.call inst.avio_write)
    (hf : Host.avioFlush inst.avio_error wd.names Stream.Ext.avio_flush.call inst.avio_flush)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.write_buffer = .LavfWriteBuffer)
    (hb : Region m buf (t.val.take (SInt.toInt len).toNat)) (h0 : 0 < SInt.toInt len) (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => (y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.write_buffer fuel s buf len) m
      (stream_lavf.write_buffer inst h v t (i32 len)) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inl hv)
  obtain ⟨b, i, rfl, -, -, -, -, -, ⟨q, h1, h2⟩, hn, hT⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.write_buffer stream_lavf.write_buffer
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal ?_
  refine Sim.step h1 (Sim.step h2 ?_)
  refine Sim.call (hw _ _ _ pb _ t len hn hb (by omega) hl) (FuelMono.of_const fun _ _ => rfl) fun _ m1 h1 _ hu1 => ?_
  refine Sim.call (hf m1 h1 _ pb hn) (FuelMono.of_const fun _ _ => rfl) fun _ m2 h2 _ h_flushed => ?_
  obtain ⟨hu2, e, h3, h_error, q2, h_add2, h_load2⟩ := h_flushed
  refine Sim.step h_add2 (Sim.step h_load2 ?_)
  refine Sim.port (show _ = _ from congrArg (Aeneas.Std.bind · _) h_error) ?_
  rw [Aeneas.Std.bind_ok]
  obtain ⟨g1, -, g2⟩ := hT m2 _ (unchangedIn_trans hu1 hu2)
  refine Sim.ite_same (i32_ne_zero_test e) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, ?_⟩, _, g1, g2⟩)
    fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, le_refl _⟩, _, g1, g2⟩
  exact Int.le_trans (by decide) (Int.le_of_lt h0)

/-- `seek` of `stream_lavf.c`. -/
theorem lavf_seeks [Stream.Ext.avio_seek] (hc : Host.avioSeek wd.names Stream.Ext.avio_seek.call inst.avio_seek)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : Achates.I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .LavfSeek) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.seek fuel s pos) m (stream_lavf.seek inst h v (i64 pos)) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inr (.inl hv))
  obtain ⟨b, i, rfl, -, -, -, -, -, ⟨q, h1, h2⟩, hn, hT⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.seek stream_lavf.seek avio.SEEK_SET
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal (Sim.step h1 (Sim.step h2 ?_))
  refine Sim.call (hc m h _ pb pos hn) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ ⟨hU, hy⟩ => ?_
  obtain ⟨x, h'⟩ := y
  dsimp only at hy
  subst hy
  obtain ⟨g1, -, g2⟩ := hT m1 _ hU
  refine Sim.ite_same (show _ from by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ _ => Sim.leaf ⟨_, rfl, rfl, _, g1, g2⟩)
    fun _ _ => Sim.leaf ⟨_, rfl, rfl, _, g1, g2⟩

/-- `get_size` of `stream_lavf.c`. -/
theorem lavf_sizes [Stream.Ext.avio_size] (hc : Host.avioSize wd.names Stream.Ext.avio_size.call inst.avio_size)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.get_size = .LavfGetSize) :
    Equal (fun r m' y => (y.1 = i64 r ∧ OnlyPriv v y.2.2 ∧ SameBlock m m' s) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.get_size fuel s) m (stream_lavf.get_size inst h v) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inr (.inr hv))
  obtain ⟨b, i, rfl, hb, -, -, hbi, -, ⟨q, h1, h2⟩, hn, hT⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.get_size stream_lavf.get_size
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal (Sim.step h1 (Sim.step h2 ?_))
  rw [show (fun _ : Nat => Stream.Ext.avio_size.call (.obj i 0)) = fun _ => Stream.Ext.avio_size.call (.obj i 0) >>= pure
    from funext fun _ => (bind_pure _).symm]
  refine Sim.call (hc m h _ pb hn) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ ⟨hU, hy⟩ => ?_
  obtain ⟨x, h'⟩ := y
  dsimp only at hy
  subst hy
  obtain ⟨g1, -, g2⟩ := hT m1 _ hU
  exact Sim.leaf ⟨_, rfl, ⟨rfl, OnlyPriv.refl v, fun _ _ he => by cases he; exact (moved_context hU).same hb (by simp) fun j hj => hbi hj.1⟩, _, g1, g2⟩

end Equiv.StreamGen
