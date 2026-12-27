import Equiv.Heap
import StreamEquiv.Tree

/-!
# A stream that is being opened

`stream_create_instance` allocates a `struct stream`, writes what every
stream has, and hands it to the `open` of a backend, which writes what is its
own. `CStream` is the C struct as a value, one field for each member the
relation of `StreamEquiv/Tree.lean` speaks of, `streamCells` what its bytes
hold, and `StreamFits` the relation between that value and the port's `Stream`.
So a store into a member is a record update, and what an `open` leaves is
the relation again (`bare_of_fits`).
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The members of a C `struct stream`. `bits0` and `bits1` are the two
bytes of its bit-fields. -/
structure CStream where
  fill : Ptr
  write : Ptr
  seek : Ptr
  size : Ptr
  control : Ptr
  close : Ptr
  pos : I64
  eof : I32
  mode : I32
  origin : I32
  priv : Ptr
  url : Ptr
  path : Ptr
  effective : Ptr
  mime : Ptr
  server : Ptr
  demuxer : Ptr
  lavf : Ptr
  bits0 : UInt8
  bits1 : UInt8
  log : Ptr
  cancel : Ptr
  read : U64
  seeks : U64
  ask : I32
  start : U32
  cur : U32
  stop : U32
  mask : U32
  buffer : Ptr

/-- What the bytes of the C struct `c` hold. -/
def streamCells (c : CStream) : List Cell :=
  [valC 8 c.fill, valC 16 c.write, valC 24 c.seek, valC 32 c.size, valC 40 c.control,
    valC 48 c.close, valC 56 c.pos, valC 64 c.eof, valC 68 c.mode, valC 72 c.origin, valC 80 c.priv,
    valC 88 c.url, valC 96 c.path, valC 104 c.effective, valC 112 c.mime, valC 120 c.server,
    valC 128 c.demuxer, valC 136 c.lavf, bitsC 144 c.bits0, bitsC 145 c.bits1, valC 152 c.log,
    valC 168 c.cancel, valC 176 c.read, valC 184 c.seeks, valC 192 c.ask, valC 196 c.start,
    valC 200 c.cur, valC 204 c.stop, valC 208 c.mask, valC 216 c.buffer]

/-- The allocation that holds the C struct `c`, the root of a talloc tree,
with what else is known of its bytes. -/
abbrev streamS (c : CStream) (x : List Cell) : Slot := objS none 224 (streamCells c ++ x)

/-- `p` points to the bytes of `s` and a NUL, in a block of `K`. -/
def StrAt (K : Nat → Prop) (m : Mem) (p : Ptr) (s : List Aeneas.Std.U8) : Prop :=
  ∃ b i, p = .obj b i ∧ Region m (.obj b i) (s ++ [⟨0⟩]) ∧ K b

/-- As `StrAt`, or NULL for `none`. -/
def OptStrAt (K : Nat → Prop) (m : Mem) (p : Ptr) : Option (List Aeneas.Std.U8) → Prop
  | none => p = .null
  | some s => StrAt K m p s

/-- The byte `y` holds the flags `fs`, from its lowest bit. -/
def FlagsAre (y : UInt8) (fs : List Bool) : Prop :=
  ∀ s f, fs[s]? = some f → (y.toNat >>> s) % 2 = f.toNat

/-- The flags of a stream in the byte 144 of the C struct. -/
def flags0 (v : stream_h.Stream) : List Bool :=
  [v.streaming, v.seekable, v.fast_skip, v.is_network, v.is_local_fs, v.is_directory, v.is_regular,
    v.access_references]

/-- Those in the byte 145. -/
def flags1 (v : stream_h.Stream) : List Bool := [v.allow_partial_read, v.autoprobed]

/-- The texts of a stream. -/
def CStream.texts (c : CStream) : List Ptr :=
  [c.url, c.path, c.effective, c.mime, c.server, c.demuxer, c.lavf]

/-- The C struct `c`, in the block `b`, holds the port's stream `v`: what
`FixedAt` and `NumsAt` say, of the value the bytes hold. Each text that is a
talloc allocation is one under `b`. -/
structure StreamFits (names : Ptr → Aeneas.Std.U64 → Prop) (K : Nat → Prop) (m : Mem) (b : Nat) (c : CStream)
    (v : stream_h.Stream) : Prop where
  fill : c.fill = fn_backend_FillBufferFn v.fill_buffer
  write : c.write = fn_backend_WriteBufferFn v.write_buffer
  seek : c.seek = fn_backend_SeekFn v.seek
  size : c.size = fn_backend_GetSizeFn v.get_size
  control : c.control = fn_backend_ControlFn v.control
  close : c.close = fn_backend_CloseFn v.close
  mode : c.mode = imI32 v.mode
  origin : c.origin = imI32 v.stream_origin
  url : StrAt K m c.url v.url.val
  path : StrAt K m c.path v.path.val
  effective : OptStrAt K m c.effective (v.effective_url.map (·.val))
  mime : OptStrAt K m c.mime (v.mime_type.map (·.val))
  server : OptStrAt K m c.server (v.server_filename.map (·.val))
  demuxer : OptStrAt K m c.demuxer (v.demuxer.map (·.val))
  lavf : OptStrAt K m c.lavf (v.lavf_type.map (·.val))
  bits0 : FlagsAre c.bits0 (flags0 v)
  bits1 : FlagsAre c.bits1 (flags1 v)
  ask : c.ask = imI32 v.requested_buffer_size
  cancel : Host.Named names c.cancel v.cancel.ptr
  pos : c.pos = imI64 v.pos
  eof : c.eof = imI32 v.eof
  read : c.read = imU64 v.total_unbuffered_read_bytes
  seeks : c.seeks = imU64 v.total_stream_seeks
  start : c.start = imU32 v.buf_start
  cur : c.cur = imU32 v.buf_cur
  stop : c.stop = imU32 v.buf_end
  mask : c.mask = imU32 v.buffer_mask
  asks : RingAsk v.requested_buffer_size.val
  held : ∀ p ∈ c.texts, ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i

theorem flagsAre_set {y : UInt8} {fs : List Bool} (h : FlagsAre y fs) {s v : Nat} {f : Bool}
    (hs : s < 8) (hl : fs.length ≤ 8) (hv : v % 2 = f.toNat) :
    FlagsAre (UInt8.ofNat (setBitsNat y.toNat s 1 v)) (fs.set s f) := by
  intro s' f' h'
  rw [List.getElem?_set] at h'
  split at h'
  · rename_i he
    subst he
    split at h'
    · cases h'
      exact (getBits_setBits_same y s 1 v (by omega)).trans hv
    · cases h'
  · rename_i he
    have := (List.getElem?_eq_some_iff.mp h').1
    exact (getBits_setBits_other y s 1 v s' 1 (by omega) (by omega) (by omega)).trans (h s' f' h')

section
variable {names : Ptr → Aeneas.Std.U64 → Prop} {K K' : Nat → Prop} {m m' : Mem}
  {v : stream_h.Stream} {c : CStream} {b : Nat}

theorem region_eq {b : Nat} {i : Int} {s : List Aeneas.Std.U8} (h : m'.blocks[b]? = m.blocks[b]?)
    (hr : Region m (.obj b i) s) : Region m' (.obj b i) s := by
  obtain ⟨b', i', blk, he, hb, h'⟩ := hr
  cases he
  exact ⟨b, i, blk, rfl, h.trans hb, h'⟩

theorem StrAt.mono (hK : ∀ i, K i → K' i) (hm : ∀ i, K i → m'.blocks[i]? = m.blocks[i]?) {p : Ptr}
    {s : List Aeneas.Std.U8} (h : StrAt K m p s) : StrAt K' m' p s := by
  obtain ⟨b, i, rfl, hr, hb⟩ := h
  exact ⟨b, i, rfl, region_eq (hm b hb) hr, hK b hb⟩

theorem OptStrAt.mono (hK : ∀ i, K i → K' i) (hm : ∀ i, K i → m'.blocks[i]? = m.blocks[i]?)
    {p : Ptr} {s : Option (List Aeneas.Std.U8)} (h : OptStrAt K m p s) : OptStrAt K' m' p s := by
  cases s with
  | none => exact h
  | some s => exact StrAt.mono hK hm h

theorem StrAt.block {p : Ptr} {s : List Aeneas.Std.U8} (h : StrAt K m p s) {i : Nat} {o : Int}
    (he : p = .obj i o) : K i := by
  obtain ⟨b, j, rfl, -, hb⟩ := h
  cases he
  exact hb

theorem OptStrAt.block {p : Ptr} {s : Option (List Aeneas.Std.U8)} (h : OptStrAt K m p s) {i : Nat}
    {o : Int} (he : p = .obj i o) : K i := by
  cases s with
  | none => cases h.symm.trans he
  | some s => exact StrAt.block h he

/-- Every text is in a block of `K`. -/
theorem StreamFits.text (h : StreamFits names K m b c v) {p : Ptr} (hp : p ∈ c.texts) {i : Nat} {o : Int}
    (he : p = .obj i o) : K i := by
  simp only [CStream.texts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h.url.block he, h.path.block he, h.effective.block he, h.mime.block he, h.server.block he,
    h.demuxer.block he, h.lavf.block he]

theorem StreamFits.mono (hK : ∀ i, K i → K' i) (hm : ∀ i, K i → m'.blocks[i]? = m.blocks[i]?)
    (h : StreamFits names K m b c v) : StreamFits names K' m' b c v :=
  { h with
    url := h.url.mono hK hm, path := h.path.mono hK hm, effective := h.effective.mono hK hm
    mime := h.mime.mono hK hm, server := h.server.mono hK hm, demuxer := h.demuxer.mono hK hm
    lavf := h.lavf.mono hK hm
    held := fun p hp i o he => (h.held p hp i o he).same (hm i (h.text hp he)) }

/-! ### The relation of `Tree.lean`, from the bytes and back -/

section
variable {b : Nat} {blk : Block} {par : Option Nat} {x : List Cell} {q pp : Ptr}

theorem strAt_of (hb : m.blocks[b]? = some blk) {o : Nat} {s : List Aeneas.Std.U8}
    (h : StrIn K m (.obj b 0) o s) : ∃ p, (valC o p).is (blk.data.extract o (o + 8)) ∧
      StrAt K m p s ∧ ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i := by
  obtain ⟨b', i, h1, h2, h3, h4⟩ := h
  exact ⟨_, valC_of_field hb h1, ⟨b', i, rfl, h2, h3⟩, fun _ _ he => by cases he; exact h4⟩

theorem optStrAt_of (hb : m.blocks[b]? = some blk) {o : Nat} {s : Option (List Aeneas.Std.U8)}
    (h : OptStrIn K m (.obj b 0) o s) : ∃ p, (valC o p).is (blk.data.extract o (o + 8)) ∧
      OptStrAt K m p s ∧ ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i := by
  cases s with
  | none => exact ⟨_, valC_of_field hb h, rfl, fun _ _ he => nomatch he⟩
  | some s => exact strAt_of hb h

theorem flags_of {o : Nat} {fs : List Bool} (hb : m.blocks[b]? = some blk) (hl : fs.length ≤ 8)
    (h0 : 0 < fs.length) (h : ∀ s f, fs[s]? = some f → BitsAre m (.obj b 0) o s 1 f.toNat) :
    ∃ y, (bitsC o y).is (blk.data.extract o (o + 1)) ∧
      ∀ s f, fs[s]? = some f → (y.toNat >>> s) % 2 = f.toNat := by
  have h1 := h 0 fs[0] (by simp [h0])
  obtain ⟨y, hy⟩ := bitsC_of_bits (by omega) hb h1
  refine ⟨y, hy, fun s f hs => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨q, hq, hrun⟩ := h s f hs
  rw [run_add_if] at hq
  split at hq
  · rename_i hadd
    simp only [Except.ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    have hy' : bytesAt m b (0 + (o : Int) * ((1 : Nat) : Int)) 1 = #[.byte y] := by
      unfold bytesAt blockOf
      rw [hb]
      simpa [bitsC] using hy
    have hk : Mem.bitBytes s 1 = 1 := by unfold Mem.bitBytes; omega
    by_cases ha : AccessOk m b (0 + (o : Int) * ((1 : Nat) : Int)) 1 1 false
    · rw [run_loadBits_one m b _ s 1 hk _ hy' ha] at hrun
      exact congrArg Prod.fst (Except.ok.inj hrun)
    · unfold Mem.loadBits at hrun
      simp only [hk, StateT.run_bind, run_loadBytes_if, ha, ite_false] at hrun
      cases hrun
  · cases hq

/-- A `struct stream` related to `v`, as the value its bytes hold. -/
theorem cells_of_at (hb : m.blocks[b]? = some blk) (h : At names K m b v (numsOf v) q pp) :
    ∃ c, CellsS (streamCells c) blk.data ∧ StreamFits names K m b c v ∧ c.buffer = q ∧ c.priv = pp := by
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, b1, b2, b3, b4, b5,
    b6, b7, b8, b9, b10, h16, ⟨g, h17⟩, ⟨g', h18, h19⟩⟩, ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, hq, hp,
    ha, -⟩ := h
  obtain ⟨p9, h9, h9', k1⟩ := strAt_of hb h9
  obtain ⟨p10, h10, h10', k2⟩ := strAt_of hb h10
  obtain ⟨p11, h11, h11', k3⟩ := optStrAt_of hb h11
  obtain ⟨p12, h12, h12', k4⟩ := optStrAt_of hb h12
  obtain ⟨p13, h13, h13', k5⟩ := optStrAt_of hb h13
  obtain ⟨p14, h14, h14', k6⟩ := optStrAt_of hb h14
  obtain ⟨p15, h15, h15', k7⟩ := optStrAt_of hb h15
  obtain ⟨y0, hy0, hf0⟩ := flags_of (fs := flags0 v) (o := 144) hb (by simp [flags0])
    (by simp [flags0]) (fun s f hs => by
      rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s <;> simp [flags0] at hs <;> subst hs <;>
        assumption)
  obtain ⟨y1, hy1, hf1⟩ := flags_of (fs := flags1 v) (o := 145) hb (by simp [flags1])
    (by simp [flags1]) (fun s f hs => by
      rcases s with _ | _ | s <;> simp [flags1] at hs <;> subst hs <;> assumption)
  refine ⟨⟨_, _, _, _, _, _, _, _, _, _, pp, p9, p10, p11, p12, p13, p14, p15, y0, y1, g, g', _, _, _,
    _, _, _, _, q⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h9', h10', h11', h12', h13', h14',
    h15', hf0, hf1, rfl, h19, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha, ?_⟩, rfl, rfl⟩
  swap
  · simp only [CStream.texts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨k1, k2, k3, k4, k5, k6, k7⟩
  simp only [streamCells, CellsS, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨valC_of_field hb h1, valC_of_field hb h2, valC_of_field hb h3, valC_of_field hb h4,
    valC_of_field hb h5, valC_of_field hb h6, valC_of_field hb n1, valC_of_field hb n2,
    valC_of_field hb h7, valC_of_field hb h8, valC_of_field hb hp, h9, h10, h11, h12, h13, h14, h15,
    hy0, hy1, valC_of_field hb h17, valC_of_field hb h18, valC_of_field hb n3, valC_of_field hb n4,
    valC_of_field hb h16, valC_of_field hb n5, valC_of_field hb n6, valC_of_field hb n7,
    valC_of_field hb n8, valC_of_field hb hq⟩

theorem strIn_of {o : Nat} {p : Ptr} {s : List Aeneas.Std.U8}
    (h : FieldIs m (.obj b 0) o Ptr p) (hs : StrAt K m p s) (hk : ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i) :
    StrIn K m (.obj b 0) o s := by
  obtain ⟨b', i, rfl, h1, h2⟩ := hs
  exact ⟨b', i, h, h1, h2, hk _ _ rfl⟩

theorem optStrIn_of {o : Nat} {p : Ptr} {s : Option (List Aeneas.Std.U8)}
    (h : FieldIs m (.obj b 0) o Ptr p) (hs : OptStrAt K m p s)
    (hk : ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i) : OptStrIn K m (.obj b 0) o s := by
  cases s with
  | none =>
    obtain rfl : p = .null := hs
    exact h
  | some s => exact strIn_of h hs hk

/-- A block that holds a C struct that fits `v` is the stream `v`. -/
theorem at_of_cells {names : Ptr → Aeneas.Std.U64 → Prop} (hb : m.blocks[b]? = some blk)
    (hs : objS par 224 (streamCells c ++ x) blk)
    (h : StreamFits names K m b c v) (hC : Clan m b v c.buffer c.priv) :
    At names K m b v (numsOf v) c.buffer c.priv := by
  have hf : ∀ {α : Type} [CVal α] (j : Nat) (o : Nat) (x' : α),
      (streamCells c)[j]? = some (valC o x') → o + CVal.size α ≤ 224 →
      (CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) →
      FieldIs m (.obj b 0) o α x' := fun j o x' hj h1 h2 =>
    hs.field hb (j := j) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
                             exact hj) h1 h2
  have hbit0 : ∀ s f, (flags0 v)[s]? = some f → BitsAre m (.obj b 0) (144 : Nat) s 1 f.toNat :=
    fun s f hs' => (hs.bits_iff hb (j := 18) (y := c.bits0) rfl (by decide) (by
      have := (List.getElem?_eq_some_iff.mp hs').1
      simpa [flags0] using this)).mpr (h.bits0 s f hs')
  have hbit1 : ∀ s f, (flags1 v)[s]? = some f → BitsAre m (.obj b 0) (145 : Nat) s 1 f.toNat :=
    fun s f hs' => (hs.bits_iff hb (j := 19) (y := c.bits1) rfl (by decide) (by
      have := (List.getElem?_eq_some_iff.mp hs').1
      simp only [flags1, List.length_cons, List.length_nil] at this
      omega)).mpr (h.bits1 s f hs')
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := id hs
  refine ⟨⟨blk, hb, h1, h4, h3, h2, h5⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    strIn_of (hf 11 88 _ rfl (by decide) (by decide)) h.url (h.held c.url (by simp [CStream.texts])),
    strIn_of (hf 12 96 _ rfl (by decide) (by decide)) h.path (h.held c.path (by simp [CStream.texts])),
    optStrIn_of (hf 13 104 _ rfl (by decide) (by decide)) h.effective (h.held c.effective (by simp [CStream.texts])),
    optStrIn_of (hf 14 112 _ rfl (by decide) (by decide)) h.mime (h.held c.mime (by simp [CStream.texts])),
    optStrIn_of (hf 15 120 _ rfl (by decide) (by decide)) h.server (h.held c.server (by simp [CStream.texts])),
    optStrIn_of (hf 16 128 _ rfl (by decide) (by decide)) h.demuxer (h.held c.demuxer (by simp [CStream.texts])),
    optStrIn_of (hf 17 136 _ rfl (by decide) (by decide)) h.lavf (h.held c.lavf (by simp [CStream.texts])),
    hbit0 0 _ rfl, hbit0 1 _ rfl, hbit0 2 _ rfl, hbit0 3 _ rfl, hbit0 4 _ rfl, hbit0 5 _ rfl,
    hbit0 6 _ rfl, hbit0 7 _ rfl, hbit1 0 _ rfl, hbit1 1 _ rfl, ?_,
    ⟨_, hf 20 152 _ rfl (by decide) (by decide)⟩, _,
    hf 21 168 _ rfl (by decide) (by decide), h.cancel⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hf 29 216 _ rfl (by decide) (by decide), hf 10 80 _ rfl (by decide) (by decide), h.asks, hC⟩
  · rw [← h.fill]; exact hf 0 8 _ rfl (by decide) (by decide)
  · rw [← h.write]; exact hf 1 16 _ rfl (by decide) (by decide)
  · rw [← h.seek]; exact hf 2 24 _ rfl (by decide) (by decide)
  · rw [← h.size]; exact hf 3 32 _ rfl (by decide) (by decide)
  · rw [← h.control]; exact hf 4 40 _ rfl (by decide) (by decide)
  · rw [← h.close]; exact hf 5 48 _ rfl (by decide) (by decide)
  · rw [← h.mode]; exact hf 8 68 _ rfl (by decide) (by decide)
  · rw [← h.origin]; exact hf 9 72 _ rfl (by decide) (by decide)
  · rw [← h.ask]; exact hf 24 192 _ rfl (by decide) (by decide)
  · rw [numsOf_pos, ← h.pos]; exact hf 6 56 _ rfl (by decide) (by decide)
  · rw [numsOf_eof, ← h.eof]; exact hf 7 64 _ rfl (by decide) (by decide)
  · rw [numsOf_read, ← h.read]; exact hf 22 176 _ rfl (by decide) (by decide)
  · rw [numsOf_seeks, ← h.seeks]; exact hf 23 184 _ rfl (by decide) (by decide)
  · rw [numsOf_start, ← h.start]; exact hf 25 196 _ rfl (by decide) (by decide)
  · rw [numsOf_cur, ← h.cur]; exact hf 26 200 _ rfl (by decide) (by decide)
  · rw [numsOf_stop, ← h.stop]; exact hf 27 204 _ rfl (by decide) (by decide)
  · rw [numsOf_mask, ← h.mask]; exact hf 28 208 _ rfl (by decide) (by decide)

end

end

end Equiv.StreamGen
