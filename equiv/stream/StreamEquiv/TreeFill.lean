import StreamEquiv.TreeCalls

/-! # What a backend's functions do to a stream

A stream's reads and seeks reach its backend through three function
pointers. `Fills` says what a `fill_buffer` does, `Seeks` what a `seek` and
`Sizes` what a `get_size`: each is what the backend's own theorem states, and
what a theorem of a caller asks of a backend whose C the caller's file does
not hold. `d` is how deep the streams nest: a backend that wraps streams
reaches streams that nest less, so that the theorems at depth `d` need these
of the backends at depth `d` only for streams that wrap no more than that.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream
open Aeneas.Std (Result)

/-- The stream `v` with the backend's value `p` in place of its own. -/
def withPriv (v : stream_h.Stream) (p : backend.Priv) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin p v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur
    v.buf_end v.buffer_mask v.buffer

/-- The port hands a stream on member by member. -/
theorem stream_eta (v : stream_h.Stream) : stream_h.Stream.mk v.info v.fill_buffer v.write_buffer v.seek
    v.get_size v.control v.close v.pos v.eof v.mode v.stream_origin v.priv_ v.url v.path v.effective_url
    v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming v.seekable v.fast_skip v.is_network
    v.is_local_fs v.is_directory v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log
    v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size
    v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer = v := by
  cases v; rfl

/-- `v'` has the ring of `v` and its numbers. -/
def SameRing (v v' : stream_h.Stream) : Prop :=
  v'.buf_start = v.buf_start ∧ v'.buf_cur = v.buf_cur ∧ v'.buf_end = v.buf_end ∧
    v'.buffer_mask = v.buffer_mask ∧ v'.buffer = v.buffer

/-- After a read of `r` bytes into the caller's `len` bytes at `buf`, which
the port has in `t`: the port returns `r`, the stream it returns, `v'`, is
the one at `s`, whose ring no one touched, and the first `r` bytes at `buf`
are the port's. -/
def ReadOf (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (s q : Ptr) (N : List Nat) (buf : Ptr)
    (len : Achates.I32) (t : List Aeneas.Std.U8) (r : Achates.I32) (m' : Mem) (r' : Aeneas.Std.I32)
    (v' : stream_h.Stream) (t' : List Aeneas.Std.U8) : Prop :=
  r' = i32 r ∧ BufFilled m' buf (SInt.toInt len) (SInt.toInt r) t t' ∧
    ∃ N', Bare wd K d m' s q v' N' ∧ Moved m m' N N' (Span buf (SInt.toInt r).toNat)

/-- `c` is the C side's `fill_buffer` of the backend `f`, and `g` the port's:
handed a stream of that backend and a caller's buffer of `len` writable
bytes, both read the same (`ReadOf`), and change of the stream only what its
backend keeps. -/
def Fills (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.FillBufferFn)
    {H : Type} (c : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (s q : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32),
    KeptIn init K m → Bare wd K d m s q v N → v.fill_buffer = f →
    Host.Writable m buf (SInt.toInt len).toNat 1 → Outside K N buf → 0 < SInt.toInt len →
    SInt.toInt len ≤ t.length →
    Equal (fun r m' y => ReadOf wd K d m s q N buf len t.val r m' y.1 y.2.2.1 y.2.2.2.val ∧
        y.2.2.1 = withPriv v y.2.2.1.priv_)
      (fun fuel => c fuel s buf len) m (g h v t (i32 len))

/-- `Fills` in a world that goes on between calls: `sees` relates the state
of what lies outside the C side to the port's, before the call and after. -/
def FillsSeen {H : Type} (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (f : backend.FillBufferFn) (c : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (s q : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32),
    sees m.world h → KeptIn init K m → Bare wd K d m s q v N → v.fill_buffer = f →
    Host.Writable m buf (SInt.toInt len).toNat 1 → Outside K N buf → 0 < SInt.toInt len →
    SInt.toInt len ≤ t.length →
    Equal (fun r m' y => (ReadOf wd K d m s q N buf len t.val r m' y.1 y.2.2.1 y.2.2.2.val ∧
        y.2.2.1 = withPriv v y.2.2.1.priv_) ∧ sees m'.world y.2.1)
      (fun fuel => c fuel s buf len) m (g h v t (i32 len))

theorem span_mono {p : Ptr} {k l : Nat} (h : k ≤ l) : ∀ i j, Span p k i j → Span p l i j := by
  intro i j
  cases p with
  | obj b o => rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  | null => exact id
  | addr _ => exact id
  | fn _ => exact id

theorem span_outside {K : Nat → Prop} {N : List Nat} {p : Ptr} (h : Outside K N p) {k i j : Nat}
    (hj : Span p k i j) : i ∉ N ∧ ¬ K i := by
  cases p with
  | obj b o => obtain ⟨rfl, -⟩ := hj; exact h _ _ rfl
  | null => exact hj.elim
  | addr _ => exact hj.elim
  | fn _ => exact hj.elim

/-- No byte of the caller's was written. -/
theorem _root_.Equiv.Moved.nowhere {m m' : Mem} {A A' : List Nat} {p : Ptr}
    (h : Moved m m' A A' (Span p 0)) : Moved m m' A A' Nowhere :=
  h.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h) (fun i j hj => by
    cases p with
    | obj b o => obtain ⟨-, h1, h2⟩ := hj; omega
    | null => exact hj.elim
    | addr _ => exact hj.elim
    | fn _ => exact hj.elim)

/-- An error of the callee, as a read of no byte. -/
theorem _root_.Equiv.BufFilled.zero {m : Mem} {p : Ptr} {len n : Int} {t t' : List Aeneas.Std.U8}
    (h : BufFilled m p len n t t') (hn : n ≤ 0) (hl : 0 ≤ len) : BufFilled m p len 0 t t' := by
  have e : n.toNat = (0 : Int).toNat := by omega
  exact ⟨hl, h.length, e ▸ h.region, e ▸ h.rest⟩

/-- The C side's `fill_buffer` of each backend, by its fuel. -/
structure FillFns where
  bs : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  cb : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  file : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  lavf : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  concat : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  slice : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32
  aesCtr : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32

/-- Each of them does with a stream that wraps others at most `d` deep what
the port's does (`Fills`), and more fuel changes no run of it. -/
structure AllFill (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) {H : Type}
    (inst : host.Host H) (c : FillFns) : Prop where
  bs : Fills init wd K d .BsFillBuffer c.bs (fun (h : H) s t l =>
    Aeneas.Std.bind (stream_bstr.bs_fill_buffer s t l) fun (i, s1, t1) => .ok (i, h, s1, t1))
  cb : Fills init wd K d .CbFillBuffer c.cb (stream_cb.fill_buffer inst)
  file : Fills init wd K d .FileFillBuffer c.file (stream_file.fill_buffer inst)
  lavf : Fills init wd K d .LavfFillBuffer c.lavf (stream_lavf.fill_buffer inst)
  concat : Fills init wd K d .ConcatFillBuffer c.concat (stream_concat.fill_buffer inst)
  slice : Fills init wd K d .SliceFillBuffer c.slice (stream_slice.fill_buffer inst)
  aes : Fills init wd K d .AesCtrFillBuffer c.aesCtr (stream_aes_ctr.fill_buffer inst)
  mono : ∀ s b l, FuelMono (fun f => c.bs f s b l) ∧ FuelMono (fun f => c.cb f s b l) ∧
    FuelMono (fun f => c.file f s b l) ∧ FuelMono (fun f => c.lavf f s b l) ∧
    FuelMono (fun f => c.concat f s b l) ∧ FuelMono (fun f => c.slice f s b l) ∧
    FuelMono (fun f => c.aesCtr f s b l)

/-- `AllFill` in a world that goes on between calls (`FillsSeen`). -/
structure AllFillSeen {H : Type} (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : FillFns) : Prop where
  bs : FillsSeen sees init wd K d .BsFillBuffer c.bs (fun (h : H) s t l =>
    Aeneas.Std.bind (stream_bstr.bs_fill_buffer s t l) fun (i, s1, t1) => .ok (i, h, s1, t1))
  cb : FillsSeen sees init wd K d .CbFillBuffer c.cb (stream_cb.fill_buffer inst)
  file : FillsSeen sees init wd K d .FileFillBuffer c.file (stream_file.fill_buffer inst)
  lavf : FillsSeen sees init wd K d .LavfFillBuffer c.lavf (stream_lavf.fill_buffer inst)
  concat : FillsSeen sees init wd K d .ConcatFillBuffer c.concat (stream_concat.fill_buffer inst)
  slice : FillsSeen sees init wd K d .SliceFillBuffer c.slice (stream_slice.fill_buffer inst)
  aes : FillsSeen sees init wd K d .AesCtrFillBuffer c.aesCtr (stream_aes_ctr.fill_buffer inst)
  mono : ∀ s b l, FuelMono (fun f => c.bs f s b l) ∧ FuelMono (fun f => c.cb f s b l) ∧
    FuelMono (fun f => c.file f s b l) ∧ FuelMono (fun f => c.lavf f s b l) ∧
    FuelMono (fun f => c.concat f s b l) ∧ FuelMono (fun f => c.slice f s b l) ∧
    FuelMono (fun f => c.aesCtr f s b l)

/-- The C side's function that a stream's `fill_buffer` points to. -/
def FillFns.fn (c : FillFns) : backend.FillBufferFn → Nat → Ptr → Ptr → Achates.I32 →
    Achates.M Achates.I32
  | .Null => fun _ _ _ _ => Achates.ub "call through a null pointer"
  | .BsFillBuffer => c.bs
  | .CbFillBuffer => c.cb
  | .FileFillBuffer => c.file
  | .LavfFillBuffer => c.lavf
  | .ConcatFillBuffer => c.concat
  | .SliceFillBuffer => c.slice
  | .AesCtrFillBuffer => c.aesCtr

/-- The backends' functions, one by one. -/
def FillFns.all (c : FillFns) : List (Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32) :=
  [c.bs, c.cb, c.file, c.lavf, c.concat, c.slice, c.aesCtr]

theorem AllFill.mono_le {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type}
    {inst : host.Host H} {c : FillFns} (h : AllFill init wd K d inst c)
    (g : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32) (hg : g ∈ c.all) (n : Nat) (s b : Ptr)
    (l : Achates.I32) : FuelLe (g n s b l) (g (n + 1) s b l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.mono s b l
  simp only [FillFns.all, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1 n, h2 n, h3 n, h4 n, h5 n, h6 n, h7 n]

/-- The call through the pointer does what the port's `call_fill_buffer`
does. -/
theorem AllFill.fn {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type}
    {inst : host.Host H} {c : FillFns} (h : AllFill init wd K d inst c) (f : backend.FillBufferFn) :
    Fills init wd K d f (c.fn f) (backend.call_fill_buffer inst) ∧
      ∀ s b l, FuelMono (fun fu => c.fn f fu s b l) := by
  have hcall : ∀ g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8),
      (∀ h v t l, v.fill_buffer = f → backend.call_fill_buffer inst h v t l = g h v t l) →
      ∀ {x}, Fills init wd K d f x g → Fills init wd K d f x (backend.call_fill_buffer inst) := by
    intro g hg x hx m h s q v N buf t len h1 h2 h3 h4 h5 h6 h7
    rw [hg _ _ _ _ h3]
    exact hx m h s q v N buf t len h1 h2 h3 h4 h5 h6 h7
  have heq : ∀ (h : H) (v : stream_h.Stream) t l, backend.call_fill_buffer inst h v t l = _ :=
    fun h v t l => by rw [backend.call_fill_buffer]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  cases f
  case Null =>
    refine ⟨fun m h s q v N buf t len _ _ _ _ _ _ _ => ⟨0, fun _ _ => ?_⟩, fun _ _ _ _ => FuelLe.refl _⟩
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  case BsFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g1, fun s b l => (g8 s b l).1⟩
  case CbFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g2, fun s b l => (g8 s b l).2.1⟩
  case FileFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g3, fun s b l => (g8 s b l).2.2.1⟩
  case LavfFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g4, fun s b l => (g8 s b l).2.2.2.1⟩
  case ConcatFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g5, fun s b l => (g8 s b l).2.2.2.2.1⟩
  case SliceFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g6, fun s b l => (g8 s b l).2.2.2.2.2.1⟩
  case AesCtrFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g7, fun s b l => (g8 s b l).2.2.2.2.2.2⟩

theorem AllFillSeen.mono_le {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type} {sees : Nat → H → Prop}
    {inst : host.Host H} {c : FillFns} (h : AllFillSeen sees init wd K d inst c)
    (g : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32) (hg : g ∈ c.all) (n : Nat) (s b : Ptr)
    (l : Achates.I32) : FuelLe (g n s b l) (g (n + 1) s b l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.mono s b l
  simp only [FillFns.all, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1 n, h2 n, h3 n, h4 n, h5 n, h6 n, h7 n]

/-- `AllFill.fn` in a world that goes on between calls. -/
theorem AllFillSeen.fn {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type} {sees : Nat → H → Prop}
    {inst : host.Host H} {c : FillFns} (h : AllFillSeen sees init wd K d inst c) (f : backend.FillBufferFn) :
    FillsSeen sees init wd K d f (c.fn f) (backend.call_fill_buffer inst) ∧
      ∀ s b l, FuelMono (fun fu => c.fn f fu s b l) := by
  have hcall : ∀ g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8),
      (∀ h v t l, v.fill_buffer = f → backend.call_fill_buffer inst h v t l = g h v t l) →
      ∀ {x}, FillsSeen sees init wd K d f x g → FillsSeen sees init wd K d f x (backend.call_fill_buffer inst) := by
    intro g hg x hx m h s q v N buf t len h0 h1 h2 h3 h4 h5 h6 h7
    rw [hg _ _ _ _ h3]
    exact hx m h s q v N buf t len h0 h1 h2 h3 h4 h5 h6 h7
  have heq : ∀ (h : H) (v : stream_h.Stream) t l, backend.call_fill_buffer inst h v t l = _ :=
    fun h v t l => by rw [backend.call_fill_buffer]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  cases f
  case Null =>
    refine ⟨fun m h s q v N buf t len _ _ _ _ _ _ _ _ => ⟨0, fun _ _ => ?_⟩, fun _ _ _ _ => FuelLe.refl _⟩
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  case BsFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g1, fun s b l => (g8 s b l).1⟩
  case CbFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g2, fun s b l => (g8 s b l).2.1⟩
  case FileFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g3, fun s b l => (g8 s b l).2.2.1⟩
  case LavfFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g4, fun s b l => (g8 s b l).2.2.2.1⟩
  case ConcatFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g5, fun s b l => (g8 s b l).2.2.2.2.1⟩
  case SliceFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g6, fun s b l => (g8 s b l).2.2.2.2.2.1⟩
  case AesCtrFillBuffer => exact ⟨hcall _ (fun h v t l hv => by rw [heq]; cases v; cases hv; rfl) g7, fun s b l => (g8 s b l).2.2.2.2.2.2⟩

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums}

/-- The state after a call that left the stream as its theorem says. -/
theorem Loose.call (h : Loose init wd K d m0 N0 W b q pp P v n m)
    {v' : stream_h.Stream} {W' W1 : Nat → Nat → Prop}
    (ht : Bare wd K d m' (.obj b 0) q v' N) (hm : Moved m m' (b :: P) N W')
    (hW : ∀ i j, W' i j → ¬ K i) (h1 : ∀ i j, W i j → W1 i j) (h2 : ∀ i j, W' i j → W1 i j) :
    ∃ pp' P', N = b :: P' ∧ Loose init wd K d m0 N0 W1 b q pp' P' v' (numsOf v') m' := by
  have hk := h.kept.moved hm (fun i hi => (h.apart i hi).2) hW
  obtain ⟨⟨b', pp', P', he, rfl, g1, g2⟩, g4, g5⟩ := ht
  cases he
  refine ⟨pp', P', rfl, g1, g2, g4, g5, hk, ?_⟩
  have g : Moved m0 m N0 (b :: P) W1 := h.moved.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h1 i j h))
  exact g.trans (hm.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h2 i j h)))

/-- The state seen from its own memory, and what came before. -/
theorem Loose.root (h : Loose init wd K d m0 N0 W b q pp P v n m) :
    Loose init wd K d m (b :: P) Nowhere b q pp P v n m :=
  ⟨h.struct, h.back, h.nodup, h.apart, h.kept, Moved.refl _ _ _⟩

/-- A caller's buffer is none of the blocks a stream has after a call. -/
theorem Outside.moved {p : Ptr} {N' : List Nat} (h : Outside K N p) (hm : Moved m m' N N' W)
    {k al : Nat} (hw : Host.Writable m p k al) : Outside K N' p := by
  rintro c o rfl
  obtain ⟨h1, h2⟩ := h c o rfl
  refine ⟨fun hc => ?_, h2⟩
  have := hw.lt
  rcases hm.own c hc with h | h
  · exact h1 h
  · omega

/-- What was read is still there after stores to the stream's own blocks. -/
theorem _root_.Equiv.BufFilled.outside {A A' : List Nat} {p : Ptr} {len r : Int} {t t' : List Aeneas.Std.U8}
    (h : BufFilled m p len r t t') (hm : Moved m m' A A' Nowhere) (hA : Outside K A p) :
    BufFilled m' p len r t t' := by
  obtain ⟨c, o, _, he, _⟩ := id h.region
  subst he
  exact h.moved hm (hA c o rfl).1 (fun _ _ _ h => h)

/-- A read, and then stores to the stream's own blocks. -/
theorem _root_.Equiv.Moved.own_after {A A1 A2 : List Nat} (h : Moved m0 m A A1 W)
    (h' : Moved m m' A1 A2 Nowhere) : Moved m0 m' A A2 W :=
  h.trans (h'.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
    (fun _ _ h => h.elim))

theorem Loose.unchanged (h : Loose init wd K d m0 N0 W b q pp P v n m)
    (hu : Unchanged m m') : Loose init wd K d m0 N0 W b q pp P v n m' :=
  h.wrote (fun A => moved_unchanged hu A Nowhere) (fun _ _ h => h.elim) W (fun _ _ h => h)
    (fun _ _ h => h.elim)

end
end Equiv.StreamGen

/-- The port's streams, handed on member by member, as they are. -/
macro "tree_eta" : tactic => `(tactic|
  conv => arg 4; simp -zeta -zetaUnused only [Equiv.StreamGen.stream_eta])
