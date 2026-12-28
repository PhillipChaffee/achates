import Equiv.Owned
import Equiv.Keeps
import Equiv.Env
import StreamEquiv.Structs
import StreamEquiv.Clan

/-! # A stream and every stream it wraps

mpv reads and seeks a `struct stream` through its backend, and three
backends (`stream_slice.c`, `stream_concat.c`, `stream_aes_ctr.c`) keep
other streams in their `priv` and read and seek those, to any depth. What
such a call writes is the struct, its ring, the backend's `priv`, and the
same of each stream it wraps. `Tree` relates all of it to the port's
`Stream`, which owns its wrapped streams as values.

Each of these objects is a talloc allocation of its own in mpv, so the
relation lists their blocks (`N`): that no two share a byte is that no
block is listed twice. What the reads and seeks only read, the strings a
stream's members point to and the program's static objects, lies in blocks
of `K`, none of which is listed. A theorem takes `K` as it takes `names`:
for every one.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-! ## The members the reads and seeks write -/

/-- The members of a `Stream` the reads and seeks write: `pos`, `eof`, the
two totals, `buf_start`, `buf_cur`, `buf_end` and `buffer_mask`. -/
structure Nums where
  pos : Aeneas.Std.I64
  eof : Aeneas.Std.I32
  read : Aeneas.Std.U64
  seeks : Aeneas.Std.U64
  start : Aeneas.Std.U32
  cur : Aeneas.Std.U32
  stop : Aeneas.Std.U32
  mask : Aeneas.Std.U32

/-- Those of `v`. -/
def numsOf (v : stream_h.Stream) : Nums :=
  ⟨v.pos, v.eof, v.total_unbuffered_read_bytes, v.total_stream_seeks, v.buf_start, v.buf_cur,
    v.buf_end, v.buffer_mask⟩

@[img] theorem numsOf_pos (v : stream_h.Stream) : (numsOf v).pos = v.pos := rfl
@[img] theorem numsOf_eof (v : stream_h.Stream) : (numsOf v).eof = v.eof := rfl
@[img] theorem numsOf_read (v : stream_h.Stream) : (numsOf v).read = v.total_unbuffered_read_bytes := rfl
@[img] theorem numsOf_seeks (v : stream_h.Stream) : (numsOf v).seeks = v.total_stream_seeks := rfl
@[img] theorem numsOf_start (v : stream_h.Stream) : (numsOf v).start = v.buf_start := rfl
@[img] theorem numsOf_cur (v : stream_h.Stream) : (numsOf v).cur = v.buf_cur := rfl
@[img] theorem numsOf_stop (v : stream_h.Stream) : (numsOf v).stop = v.buf_end := rfl
@[img] theorem numsOf_mask (v : stream_h.Stream) : (numsOf v).mask = v.buffer_mask := rfl

/-- `v` with the members `n` and the ring `buf`. -/
def withNums (v : stream_h.Stream) (n : Nums) (buf : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close n.pos n.eof v.mode
    v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    n.read n.seeks v.requested_buffer_size n.start n.cur n.stop n.mask buf

theorem withNums_self (v : stream_h.Stream) : withNums v (numsOf v) v.buffer = v := by
  cases v; rfl

/-- The C side's members `n` of the `struct stream` at the start of block `b`. -/
def NumsAt (m : Mem) (b : Nat) (n : Nums) : Prop :=
  FieldIs m (.obj b 0) 56 I64 (imI64 n.pos) ∧
  FieldIs m (.obj b 0) 64 I32 (imI32 n.eof) ∧
  FieldIs m (.obj b 0) 176 U64 (imU64 n.read) ∧
  FieldIs m (.obj b 0) 184 U64 (imU64 n.seeks) ∧
  FieldIs m (.obj b 0) 196 U32 (imU32 n.start) ∧
  FieldIs m (.obj b 0) 200 U32 (imU32 n.cur) ∧
  FieldIs m (.obj b 0) 204 U32 (imU32 n.stop) ∧
  FieldIs m (.obj b 0) 208 U32 (imU32 n.mask)

/-! ## The members they only read -/

/-- The `char *` member at byte `o` points to the bytes of `s` and a NUL, in
a block of `K`: no talloc allocation, or one under the struct at `p`. -/
def StrIn (K : Nat → Prop) (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ b i, FieldIs m p o Ptr (.obj b i) ∧ Region m (.obj b i) (s ++ [⟨0⟩]) ∧ K b ∧ HeldBy m p b

/-- As `StrIn`, or NULL for `none`. -/
def OptStrIn (K : Nat → Prop) (m : Mem) (p : Ptr) (o : Int) :
    Option (List Aeneas.Std.U8) → Prop
  | none => FieldIs m p o Ptr .null
  | some s => StrIn K m p o s

/-- The members of the `struct stream` at the start of block `b` that the
reads and seeks do not write: as `Rel_stream` relates them, with each
string in a block of `K`, the log a pointer, and `cancel` the object the
port's handle names. -/
def FixedAt (names : Ptr → Aeneas.Std.U64 → Prop) (K : Nat → Prop) (m : Mem) (b : Nat)
    (v : stream_h.Stream) : Prop :=
  FieldIs m (.obj b 0) 8 Ptr (fn_backend_FillBufferFn v.fill_buffer) ∧
  FieldIs m (.obj b 0) 16 Ptr (fn_backend_WriteBufferFn v.write_buffer) ∧
  FieldIs m (.obj b 0) 24 Ptr (fn_backend_SeekFn v.seek) ∧
  FieldIs m (.obj b 0) 32 Ptr (fn_backend_GetSizeFn v.get_size) ∧
  FieldIs m (.obj b 0) 40 Ptr (fn_backend_ControlFn v.control) ∧
  FieldIs m (.obj b 0) 48 Ptr (fn_backend_CloseFn v.close) ∧
  FieldIs m (.obj b 0) 68 I32 (imI32 v.mode) ∧
  FieldIs m (.obj b 0) 72 I32 (imI32 v.stream_origin) ∧
  StrIn K m (.obj b 0) 88 v.url.val ∧
  StrIn K m (.obj b 0) 96 v.path.val ∧
  OptStrIn K m (.obj b 0) 104 (v.effective_url.map (·.val)) ∧
  OptStrIn K m (.obj b 0) 112 (v.mime_type.map (·.val)) ∧
  OptStrIn K m (.obj b 0) 120 (v.server_filename.map (·.val)) ∧
  OptStrIn K m (.obj b 0) 128 (v.demuxer.map (·.val)) ∧
  OptStrIn K m (.obj b 0) 136 (v.lavf_type.map (·.val)) ∧
  BitsAre m (.obj b 0) 144 0 1 v.streaming.toNat ∧
  BitsAre m (.obj b 0) 144 1 1 v.seekable.toNat ∧
  BitsAre m (.obj b 0) 144 2 1 v.fast_skip.toNat ∧
  BitsAre m (.obj b 0) 144 3 1 v.is_network.toNat ∧
  BitsAre m (.obj b 0) 144 4 1 v.is_local_fs.toNat ∧
  BitsAre m (.obj b 0) 144 5 1 v.is_directory.toNat ∧
  BitsAre m (.obj b 0) 144 6 1 v.is_regular.toNat ∧
  BitsAre m (.obj b 0) 144 7 1 v.access_references.toNat ∧
  BitsAre m (.obj b 0) 145 0 1 v.allow_partial_read.toNat ∧
  BitsAre m (.obj b 0) 145 1 1 v.autoprobed.toNat ∧
  FieldIs m (.obj b 0) 192 I32 (imI32 v.requested_buffer_size) ∧
  (∃ c, FieldIs m (.obj b 0) 152 Ptr c) ∧
  (∃ c, FieldIs m (.obj b 0) 168 Ptr c ∧ Host.Named names c v.cancel.ptr)

/-- The `struct stream` at the start of block `b`, an allocation of its own:
`v`'s members but for the ones in `n`, whose C values are `n`'s; its `buffer`
is `q` and its `priv` is `pp`. The ask of its ring is one the C model can
allocate (`RingAsk`). Its allocations hang under it (`Clan`). -/
structure At (names : Ptr → Aeneas.Std.U64 → Prop) (K : Nat → Prop) (m : Mem) (b : Nat)
    (v : stream_h.Stream) (n : Nums) (q pp : Ptr) : Prop where
  struct : StructAt m b 224
  fixed : FixedAt names K m b v
  nums : NumsAt m b n
  buffer : FieldIs m (.obj b 0) 216 Ptr q
  priv : FieldIs m (.obj b 0) 80 Ptr pp
  ask : RingAsk v.requested_buffer_size.val
  clan : Clan m b v q pp

/-! ## The backends -/

/-- What the relation takes of the outside world: `names` relates the C
side's pointers to the world's objects and the port's handles, `cbs` gives
a client's registration its callbacks, `keys` relates a cipher context of
`stream_aes_ctr.c` to the port's. -/
structure World where
  names : Ptr → Aeneas.Std.U64 → Prop
  cbs : Aeneas.Std.U64 → Host.Callbacks
  keys : Ptr → Option aes.AvAes → Prop

/-- `RingAt`, in a block that may be written. -/
def Ring (m : Mem) (r : Nat) (s : List Aeneas.Std.U8) (n k : Nat) : Prop :=
  RingAt m r s n k ∧ (blockOf m r).readonly = false

/-- A stream that a `priv` keeps or a caller holds: the struct at `p`, in
the block `b`; its ring, in the block `r`; and its backend, by `B`, whose
blocks are `P`. -/
def Node (B : Ptr → backend.FillBufferFn → backend.SeekFn → backend.GetSizeFn → backend.Priv →
      List Nat → Prop) (wd : World) (K : Nat → Prop) (m : Mem) (p : Ptr) (v : stream_h.Stream)
    (N : List Nat) : Prop :=
  ∃ b r pp P, p = .obj b 0 ∧ N = b :: r :: P ∧ At wd.names K m b v (numsOf v) (.obj r 0) pp ∧
    Ring m r v.buffer.val v.buf_end.val v.buffer_mask.val ∧
    B pp v.fill_buffer v.seek v.get_size v.priv_ P

/-- The block `i` is an open `AVIOContext`: memory of the world's (`avio_open2`
made it), in no talloc tree and with nothing under it. libavformat writes it
in each call on the context. -/
def CtxAt (m : Mem) (i : Nat) : Prop :=
  (∃ blk, m.blocks[i]? = some blk ∧ blk.live = true ∧ WorldBlock blk ∧ blk.parent = none) ∧
  ∀ (j : Nat) (blk : Block), m.blocks[j]? = some blk → blk.live = true → blk.kind = .talloc → blk.parent ≠ some i

/-- The backend of a stream that wraps none, whose `priv` is `pp`, against
the port's value: no backend yet, or `stream_bstr.c`, `stream_file.c`,
`stream_lavf.c` or `stream_cb.c`. `f`, `s` and `g` are the members
`fill_buffer`, `seek` and `get_size`: each is a function of the backend the
`priv` is of, or null. `P` lists the blocks the backend's functions may
write: the `priv`, which for `stream_lavf.c` is the `AVIOContext`. -/
def Leaf (wd : World) (K : Nat → Prop) (m : Mem) (pp : Ptr) (f : backend.FillBufferFn)
    (s : backend.SeekFn) (g : backend.GetSizeFn) (pv : backend.Priv) (P : List Nat) : Prop :=
  -- none
  (f = .Null ∧ s = .Null ∧ g = .Null ∧ P = [] ∧ pv = .Null) ∨
  -- stream_bstr.c
  (∃ b i j w, pp = .obj b 0 ∧ P = [b] ∧ pv = .Bstr w ∧ (f = .Null ∨ f = .BsFillBuffer) ∧
    (s = .Null ∨ s = .BsSeek) ∧ (g = .Null ∨ g = .BsGetSize) ∧ StructAt m b 16 ∧
    FieldIs m pp 0 Ptr (.obj i j) ∧ FieldIs m pp 8 U64 (UInt.ofNat 64 w.data.val.length) ∧
    Region m (.obj i j) w.data.val ∧ K i) ∨
  -- stream_file.c
  (∃ b c w, pp = .obj b 0 ∧ P = [b] ∧ pv = .File w ∧ (f = .Null ∨ f = .FileFillBuffer) ∧
    (s = .Null ∨ s = .FileSeek) ∧ (g = .Null ∨ g = .FileGetSize) ∧ StructAt m b 24 ∧
    Rel_priv_stream_file m pp w ∧ FieldIs m pp 16 Ptr c ∧ Host.Named wd.names c w.cancel.ptr) ∨
  -- stream_lavf.c
  (∃ b k, pp = .obj b 0 ∧ P = [b] ∧ pv = .Lavf k ∧ (f = .Null ∨ f = .LavfFillBuffer) ∧
    (s = .Null ∨ s = .LavfSeek) ∧ (g = .Null ∨ g = .LavfGetSize) ∧ CtxAt m b ∧
    wd.names pp k.id) ∨
  -- stream_cb.c
  (∃ b w, pp = .obj b 0 ∧ P = [b] ∧ pv = .Cb w ∧ (f = .Null ∨ f = .CbFillBuffer) ∧
    (s = .Null ∨ s = .CbSeek) ∧ (g = .Null ∨ g = .CbGetSize) ∧ StructAt m b 56 ∧
    Host.CbInfoAt wd.cbs m pp w.info)

/-- The backend of a stream whose `priv` is `pp` against the port's value,
for a stream that wraps others at most `d` deep: one that wraps none
(`Leaf`), or a `priv` that keeps other streams, whose structs, rings and
backends are in `P` with it. -/
def Backing (wd : World) (K : Nat → Prop) (m : Mem) : Nat → Ptr → backend.FillBufferFn →
    backend.SeekFn → backend.GetSizeFn → backend.Priv → List Nat → Prop
  | 0, pp, f, s, g, pv, P => Leaf wd K m pp f s g pv P
  | d + 1, pp, f, s, g, pv, P =>
    Leaf wd K m pp f s g pv P ∨
    -- stream_slice.c
    (∃ b w ip iv N, pp = .obj b 0 ∧ P = b :: N ∧ pv = .Slicing w ∧
      (f = .Null ∨ f = .SliceFillBuffer) ∧ (s = .Null ∨ s = .SliceSeek) ∧
      (g = .Null ∨ g = .SliceGetSize) ∧ StructAt m b 24 ∧ Rel_priv_stream_slice m pp w ∧
      FieldIs m pp 16 Ptr ip ∧ w.inner = some iv ∧ Node (Backing wd K m d) wd K m ip iv N) ∨
    -- stream_aes_ctr.c
    (∃ b w ip a iv N, pp = .obj b 0 ∧ P = b :: N ∧ pv = .AesCtr w ∧
      (f = .Null ∨ f = .AesCtrFillBuffer) ∧ (s = .Null ∨ s = .AesCtrSeek) ∧
      (g = .Null ∨ g = .AesCtrGetSize) ∧ StructAt m b 32 ∧ FieldIs m pp 0 Ptr ip ∧
      FieldIs m pp 8 Ptr a ∧ (wd.keys a w.aes ∧ Equiv.Outside a) ∧ Region m (.obj b 16) w.iv.val ∧
      w.inner = some iv ∧ Node (Backing wd K m d) wd K m ip iv N) ∨
    -- stream_concat.c
    (∃ (b : Nat) (w : stream_concat.Priv) (ab : Nat) (ps : List Ptr) (Ns : List (List Nat)), pp = .obj b 0 ∧ P = b :: List.flatten Ns ∧ pv = .Concat w ∧
      (f = .Null ∨ f = .ConcatFillBuffer) ∧ (s = .Null ∨ s = .ConcatSeek) ∧
      (g = .Null ∨ g = .ConcatGetSize) ∧ StructAt m b 32 ∧ Rel_priv_stream_concat m pp w ∧
      FieldIs m pp 0 Ptr (.obj ab 0) ∧ (K ab ∧ HeldBy m pp ab) ∧ 0 ≤ w.cur.val ∧ w.cur.val < w.streams.val.length ∧
      FieldIs m pp 8 I32 (SInt.ofInt 32 w.streams.val.length) ∧
      w.streams.val.length < 2 ^ 20 ∧
      ps.length = w.streams.val.length ∧ Ns.length = w.streams.val.length ∧
      ∀ (j : Nat) (hv : j < w.streams.val.length) (hp : j < ps.length) (hN : j < Ns.length),
        FieldIs m (.obj ab 0) (8 * j : Nat) Ptr ps[j] ∧
        Node (Backing wd K m d) wd K m ps[j] w.streams.val[j] Ns[j])

/-- The stream at `p`, related to `v`, wraps others at most `d` deep; the
blocks of `N`, each listed once and none of them in `K`, are what its reads
and seeks may write. -/
structure Tree (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (p : Ptr) (v : stream_h.Stream)
    (N : List Nat) : Prop where
  node : Node (Backing wd K m d) wd K m p v N
  nodup : N.Nodup
  apart : ∀ i ∈ N, i < m.blocks.size ∧ ¬ K i

/-- As `Tree`, but for the ring, of which it says only that the member
`buffer` is `q`. The port takes a stream's ring out of it to read into it,
and hands the backend the stream without it; the C side's backend does not
touch it. -/
structure Bare (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (p : Ptr) (q : Ptr)
    (v : stream_h.Stream) (N : List Nat) : Prop where
  node : ∃ b pp P, p = .obj b 0 ∧ N = b :: P ∧ At wd.names K m b v (numsOf v) q pp ∧
    Backing wd K m d pp v.fill_buffer v.seek v.get_size v.priv_ P
  nodup : N.Nodup
  apart : ∀ i ∈ N, i < m.blocks.size ∧ ¬ K i

/-- The memory `m` has the static objects of the C program as `init` leaves
them, in blocks of `K`, and every block of `K`. -/
def KeptIn (init : Achates.M Unit) (K : Nat → Prop) (m : Mem) : Prop :=
  (∀ i, K i → i < m.blocks.size) ∧
    ∃ m0, init.run {} = .ok ((), m0) ∧ Extends m0 m ∧ ∀ i, i < m0.blocks.size → K i

/-! ## What outlives a call that does not touch it -/

section
variable {wd : World} {K : Nat → Prop} {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop}

/-- No block of `K` is one of `A`, or holds a byte of `W`. -/
def Off (K : Nat → Prop) (m : Mem) (A : List Nat) (W : Nat → Nat → Prop) : Prop :=
  ∀ i, K i → i < m.blocks.size ∧ i ∉ A ∧ ∀ j, ¬ W i j

theorem Ring.moved {r : Nat} {s : List Aeneas.Std.U8} {n k : Nat} (hr : Ring m r s n k)
    (h : Moved m m' A A' W) (hA : r ∉ A) (hW : ∀ j, ¬ W r j) : Ring m' r s n k := by
  refine ⟨h.ringAt hA hW hr.1, ?_⟩
  have := hr.2
  unfold blockOf at this ⊢
  rwa [h.same (ringAt_lt hr.1) hA hW]

theorem _root_.Equiv.StructAt.live {b n : Nat} (h : StructAt m b n) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true := by
  obtain ⟨blk, h1, h2, -⟩ := h
  exact ⟨blk, h1, h2⟩

theorem Clan.wr {b n : Nat} {v : stream_h.Stream} {q pp : Ptr} (h : Clan m b v q pp) (hs : StructAt m b n)
    (o : Int) (bs : Array MByte) : Clan (Equiv.wr m b o bs) b v q pp :=
  h.moved (moved_wr (A := [b]) (by simp) o bs Nowhere) (hs.wr o bs).live

theorem StrIn.moved (h : Moved m m' A A' W) (hK : Off K m A W) {b : Nat} {o : Int}
    {s : List Aeneas.Std.U8} (hb : m'.blocks[b]? = m.blocks[b]?) (hs : StrIn K m (.obj b 0) o s) :
    StrIn K m' (.obj b 0) o s := by
  obtain ⟨c, i, h1, h2, h3⟩ := hs
  exact ⟨c, i, fieldIs_of_block hb h1, h.region (hK c h3.1).2.1 (hK c h3.1).2.2 h2, h3.1, h3.2.moved h⟩

theorem OptStrIn.moved (h : Moved m m' A A' W) (hK : Off K m A W) {b : Nat} {o : Int}
    {s : Option (List Aeneas.Std.U8)} (hb : m'.blocks[b]? = m.blocks[b]?)
    (hs : OptStrIn K m (.obj b 0) o s) : OptStrIn K m' (.obj b 0) o s := by
  cases s with
  | none => exact fieldIs_of_block hb hs
  | some s => exact StrIn.moved h hK hb hs

theorem FixedAt.moved (h : Moved m m' A A' W) (hK : Off K m A W) {b : Nat} {v : stream_h.Stream}
    (hb : m'.blocks[b]? = m.blocks[b]?) (hf : FixedAt wd.names K m b v) :
    FixedAt wd.names K m' b v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, b1, b2, b3, b4, b5, b6,
    b7, b8, b9, b10, h16, ⟨c, h17⟩, ⟨c', h18, h19⟩⟩ := hf
  exact ⟨fieldIs_of_block hb h1, fieldIs_of_block hb h2, fieldIs_of_block hb h3,
    fieldIs_of_block hb h4, fieldIs_of_block hb h5, fieldIs_of_block hb h6,
    fieldIs_of_block hb h7, fieldIs_of_block hb h8, h9.moved h hK hb, h10.moved h hK hb,
    h11.moved h hK hb, h12.moved h hK hb, h13.moved h hK hb, h14.moved h hK hb, h15.moved h hK hb,
    bitsAre_same hb b1, bitsAre_same hb b2, bitsAre_same hb b3, bitsAre_same hb b4,
    bitsAre_same hb b5, bitsAre_same hb b6, bitsAre_same hb b7, bitsAre_same hb b8,
    bitsAre_same hb b9, bitsAre_same hb b10, fieldIs_of_block hb h16,
    ⟨c, fieldIs_of_block hb h17⟩, ⟨c', fieldIs_of_block hb h18, h19⟩⟩

theorem NumsAt.same {b : Nat} {n : Nums} (hb : m'.blocks[b]? = m.blocks[b]?) (h : NumsAt m b n) :
    NumsAt m' b n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fieldIs_of_block hb h1, fieldIs_of_block hb h2, fieldIs_of_block hb h3,
    fieldIs_of_block hb h4, fieldIs_of_block hb h5, fieldIs_of_block hb h6,
    fieldIs_of_block hb h7, fieldIs_of_block hb h8⟩

theorem At.moved (h : Moved m m' A A' W) (hK : Off K m A W) {b : Nat} {v : stream_h.Stream}
    {n : Nums} {q pp : Ptr} (hA : b ∉ A) (hW : ∀ j, ¬ W b j) (ha : At wd.names K m b v n q pp) :
    At wd.names K m' b v n q pp := by
  have hb := h.same ha.struct.lt hA hW
  exact ⟨ha.struct.same hb, ha.fixed.moved h hK hb, ha.nums.same hb, fieldIs_of_block hb ha.buffer,
    fieldIs_of_block hb ha.priv, ha.ask, ha.clan.moved h (ha.struct.same hb).live⟩

theorem Node.moved (h : Moved m m' A A' W) (hK : Off K m A W)
    {B B' : Ptr → backend.FillBufferFn → backend.SeekFn → backend.GetSizeFn → backend.Priv →
      List Nat → Prop}
    (hB : ∀ {pp f s g pv P}, (∀ i ∈ P, i ∉ A ∧ ∀ j, ¬ W i j) → B pp f s g pv P → B' pp f s g pv P)
    {p : Ptr} {v : stream_h.Stream} {N : List Nat} (hN : ∀ i ∈ N, i ∉ A ∧ ∀ j, ¬ W i j)
    (hn : Node B wd K m p v N) : Node B' wd K m' p v N := by
  obtain ⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩ := hn
  have hb := hN b (by simp)
  have hr := hN r (by simp)
  exact ⟨b, r, pp, P, rfl, rfl, h1.moved h hK hb.1 hb.2, h2.moved h hr.1 hr.2,
    hB (fun i hi => hN i (by simp [hi])) h3⟩

theorem CtxAt.lt {i : Nat} (h : CtxAt m i) : i < m.blocks.size := by
  obtain ⟨⟨blk, h, -⟩, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

/-- A call that changed no block's kind, parent or liveness, but for those it
made or ended, leaves a context that it did not end. -/
theorem CtxAt.keep {i : Nat} (h : CtxAt m i) (hm : Moved m m' A A' W) (hA : i ∉ A)
    (hs : ∃ blk, m'.blocks[i]? = some blk ∧ blk.live = true ∧ WorldBlock blk ∧ blk.parent = none) : CtxAt m' i := by
  refine ⟨hs, fun j blk hj hl hk hp => ?_⟩
  obtain ⟨hj', rfl⟩ := Array.getElem?_eq_some_iff.mp hj
  rcases hm.tall j hj' hl with ⟨g1, g2, g3, g4, -⟩ | ⟨-, -, g⟩
  · exact h.2 j _ (Array.getElem?_eq_getElem g1) g2 (g3 ▸ hk) (g4 ▸ hp)
  · have := h.lt
    exact (g i hp).2.elim hA (by omega)

theorem CtxAt.moved {i : Nat} (h : CtxAt m i) (hm : Moved m m' A A' W) (hA : i ∉ A) (hW : ∀ j, ¬ W i j) :
    CtxAt m' i :=
  h.keep hm hA (by rw [hm.same h.lt hA hW]; exact h.1)

/-- Nothing is in the tree of a context but itself. -/
theorem CtxAt.alone {i r : Nat} (h : CtxAt m r) (hi : InTree m r i) : i = r := by
  induction hi with
  | root => rfl
  | child hb hl hk hp _ ih => exact absurd (ih ▸ hp) (h.2 _ _ hb hl hk)

theorem Leaf.moved (h : Moved m m' A A' W) (hK : Off K m A W) {pp : Ptr}
    {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn} {pv : backend.Priv}
    {P : List Nat} (hP : ∀ i ∈ P, i ∉ A ∧ ∀ j, ¬ W i j) (hb : Leaf wd K m pp f s g pv P) :
    Leaf wd K m' pp f s g pv P := by
  rcases hb with hb | ⟨b, i, j, w, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
    ⟨b, c, w, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2, g3, g4, g5, g6⟩, h7, h8⟩ | ⟨b, k, rfl, rfl, h1, h2, h3, h4, h5, h6⟩ |
    ⟨b, w, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2, g3, g4, g5, g6, g7⟩⟩
  · exact .inl hb
  · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
    exact .inr (.inl ⟨b, i, j, w, rfl, rfl, h1, h2, h3, h4, h5.same hs, fieldIs_of_block hs h6,
      fieldIs_of_block hs h7, h.region (hK i h9).2.1 (hK i h9).2.2 h8, h9⟩)
  · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
    exact .inr (.inr (.inl ⟨b, c, w, rfl, rfl, h1, h2, h3, h4, h5.same hs,
      ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2, fieldIs_of_block hs g3,
        fieldIs_of_block hs g4, fieldIs_of_block hs g5, fieldIs_of_block hs g6⟩,
      fieldIs_of_block hs h7, h8⟩))
  · exact .inr (.inr (.inr (.inl ⟨b, k, rfl, rfl, h1, h2, h3, h4, h5.moved h (hP b (by simp)).1 (hP b (by simp)).2, h6⟩)))
  · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
    exact .inr (.inr (.inr (.inr ⟨b, w, rfl, rfl, h1, h2, h3, h4, h5.same hs,
      ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2, fieldIs_of_block hs g3,
        fieldIs_of_block hs g4, fieldIs_of_block hs g5, fieldIs_of_block hs g6, g7⟩⟩)))

theorem Backing.moved (h : Moved m m' A A' W) (hK : Off K m A W) : ∀ {d : Nat} {pp : Ptr}
    {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn} {pv : backend.Priv}
    {P : List Nat}, (∀ i ∈ P, i ∉ A ∧ ∀ j, ¬ W i j) → Backing wd K m d pp f s g pv P →
      Backing wd K m' d pp f s g pv P := by
  intro d
  induction d with
  | zero => intro pp f s g pv P hP hb; exact Leaf.moved h hK hP hb
  | succ d ih =>
    intro pp f s g pv P hP hb
    rcases hb with hb | ⟨b, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2⟩, h7, h8, h9⟩ |
      ⟨b, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
      ⟨b, w, ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2⟩, h7, h8, h9, h10, h11, h12, h13,
        h14, h15⟩
    · exact .inl (Leaf.moved h hK hP hb)
    · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
      exact .inr (.inl ⟨b, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, h5.same hs,
        ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2⟩, fieldIs_of_block hs h7, h8,
        h9.moved h hK ih fun i hi => hP i (by simp [hi])⟩)
    · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
      exact .inr (.inr (.inl ⟨b, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, h5.same hs,
        fieldIs_of_block hs h6, fieldIs_of_block hs h7, h8,
        h.region (hP b (by simp)).1 (hP b (by simp)).2 h9, h10,
        h11.moved h hK ih fun i hi => hP i (by simp [hi])⟩))
    · have hs := h.same h5.lt (hP b (by simp)).1 (hP b (by simp)).2
      have hab := h.same (hK ab h8.1).1 (hK ab h8.1).2.1 (hK ab h8.1).2.2
      refine .inr (.inr (.inr ⟨b, w, ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, h5.same hs,
        ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2⟩, fieldIs_of_block hs h7, ⟨h8.1, h8.2.moved h⟩, h9, h10,
        fieldIs_of_block hs h11, h12, h13, h14, fun j hv hp hN => ?_⟩))
      obtain ⟨k1, k2⟩ := h15 j hv hp hN
      exact ⟨fieldIs_of_block hab k1, k2.moved h hK ih fun i hi => hP i
        (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hi⟩))⟩

end

/-! ## A stream's members read and written -/

section
variable {names : Ptr → Aeneas.Std.U64 → Prop} {K : Nat → Prop} {m : Mem} {b : Nat}
  {v : stream_h.Stream} {n : Nums} {q pp : Ptr}

/-- The address of a member. -/
theorem At.add (h : At names K m b v n q pp) (k : Int) (hk : 0 ≤ k ∧ k ≤ 224) :
    (Ptr.add (.obj b 0) 1 k).run m = .ok (.obj b k, m) := h.struct.add k hk

/-- What a write to the struct at the members `NumsAt` lists, or `buffer`,
leaves of the members the reads and seeks do not write. -/
theorem FixedAt.wr (h : FixedAt names K m b v) (hb : ¬ K b) {o : Int} {bs : Array MByte}
    (ho : 56 ≤ o ∧ o + bs.size ≤ 68 ∨ 176 ≤ o ∧ o + bs.size ≤ 192 ∨ 196 ≤ o) :
    FixedAt names K (wr m b o bs) b v := by
  have hstr : ∀ {k : Int} {s : List Aeneas.Std.U8}, 80 ≤ k ∧ k ≤ 136 →
      StrIn K m (.obj b 0) k s → StrIn K (Equiv.wr m b o bs) (.obj b 0) k s := by
    intro k s hk ⟨c, i, h1, h2, h3⟩
    refine ⟨c, i, h1.wr_apart ?_, region_wr_apart h2 (.inl ?_), h3.1,
      h3.2.moved (moved_wr (A := [b]) (by simp) o bs Nowhere)⟩
    · have : CVal.size Ptr = 8 := rfl
      omega
    · rintro rfl; exact hb h3.1
  have hopt : ∀ {k : Int} {s : Option (List Aeneas.Std.U8)}, 80 ≤ k ∧ k ≤ 136 →
      OptStrIn K m (.obj b 0) k s → OptStrIn K (Equiv.wr m b o bs) (.obj b 0) k s := by
    intro k s hk h
    cases s with
    | none =>
      refine FieldIs.wr_apart h ?_
      have : CVal.size Ptr = 8 := rfl
      omega
    | some s => exact hstr hk h
  have hptr : CVal.size Ptr = 8 := rfl
  have hint : CVal.size I32 = 4 := rfl
  have hbit0 : ∀ j, j < 8 → Mem.bitBytes j 1 = 1 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, b1, b2, b3, b4, b5, b6,
    b7, b8, b9, b10, h16, ⟨c, h17⟩, ⟨c', h18, h19⟩⟩ := h
  refine ⟨h1.wr_apart ?_, h2.wr_apart ?_, h3.wr_apart ?_, h4.wr_apart ?_, h5.wr_apart ?_,
    h6.wr_apart ?_, h7.wr_apart ?_, h8.wr_apart ?_, hstr (by omega) h9, hstr (by omega) h10,
    hopt (by omega) h11, hopt (by omega) h12, hopt (by omega) h13, hopt (by omega) h14,
    hopt (by omega) h15, b1.wr_apart ?_, b2.wr_apart ?_, b3.wr_apart ?_, b4.wr_apart ?_,
    b5.wr_apart ?_, b6.wr_apart ?_, b7.wr_apart ?_, b8.wr_apart ?_, b9.wr_apart ?_,
    b10.wr_apart ?_, h16.wr_apart ?_, ⟨c, h17.wr_apart ?_⟩, ⟨c', h18.wr_apart ?_, h19⟩⟩
  all_goals first
    | (rw [hptr]; omega)
    | (rw [hint]; omega)
    | (rw [hbit0 _ (by decide)]; omega)

theorem At.load_pos (h : At names K m b v n q pp) :
    (Mem.load I64 (.obj b 56)).run m = .ok (imI64 n.pos, m) := h.nums.1.load

theorem At.store_pos (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.I64) :
    ∃ m', (Mem.store (.obj b 56) (imI64 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with pos := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_sint (imI64 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 56) (imI64 x) rfl hsz
    (Equiv.Loop.decode_encode_sint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨h2, g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_eof (h : At names K m b v n q pp) :
    (Mem.load I32 (.obj b 64)).run m = .ok (imI32 n.eof, m) := h.nums.2.1.load

theorem At.store_eof (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.I32) :
    ∃ m', (Mem.store (.obj b 64) (imI32 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with eof := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_sint (imI32 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 64) (imI32 x) rfl hsz
    (Equiv.Loop.decode_encode_sint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), h2, g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_read (h : At names K m b v n q pp) :
    (Mem.load U64 (.obj b 176)).run m = .ok (imU64 n.read, m) := h.nums.2.2.1.load

theorem At.store_read (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 176) (imU64 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with read := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU64 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 176) (imU64 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), h2, g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_seeks (h : At names K m b v n q pp) :
    (Mem.load U64 (.obj b 184)).run m = .ok (imU64 n.seeks, m) := h.nums.2.2.2.1.load

theorem At.store_seeks (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 184) (imU64 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with seeks := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU64 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 184) (imU64 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), h2, g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_start (h : At names K m b v n q pp) :
    (Mem.load U32 (.obj b 196)).run m = .ok (imU32 n.start, m) := h.nums.2.2.2.2.1.load

theorem At.store_start (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 196) (imU32 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with start := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU32 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 196) (imU32 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), h2, g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_cur (h : At names K m b v n q pp) :
    (Mem.load U32 (.obj b 200)).run m = .ok (imU32 n.cur, m) := h.nums.2.2.2.2.2.1.load

theorem At.store_cur (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 200) (imU32 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with cur := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU32 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 200) (imU32 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), h2, g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_stop (h : At names K m b v n q pp) :
    (Mem.load U32 (.obj b 204)).run m = .ok (imU32 n.stop, m) := h.nums.2.2.2.2.2.2.1.load

theorem At.store_stop (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 204) (imU32 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with stop := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU32 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 204) (imU32 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), h2, g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_mask (h : At names K m b v n q pp) :
    (Mem.load U32 (.obj b 208)).run m = .ok (imU32 n.mask, m) := h.nums.2.2.2.2.2.2.2.load

theorem At.store_mask (h : At names K m b v n q pp) (hb : ¬ K b) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 208) (imU32 x)).run m = .ok ((), m') ∧
      At names K m' b v { n with mask := x } q pp ∧
      ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_uint (imU32 x)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 208) (imU32 x) rfl hsz
    (Equiv.Loop.decode_encode_uint (by decide) _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb ?_, ?_, h.buffer.wr_apart ?_, h.priv.wr_apart ?_,
    h.ask, h.clan.wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · rw [hsz]; decide
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide), g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide), g7.wr_apart (by rw [hsz]; decide), h2⟩
  · rw [hsz]; decide
  · rw [hsz]; decide

theorem At.load_buffer (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 216)).run m = .ok (q, m) := h.buffer.load

theorem At.load_priv (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 80)).run m = .ok (pp, m) := h.priv.load

theorem At.load_mode (h : At names K m b v n q pp) :
    (Mem.load I32 (.obj b 68)).run m = .ok (imI32 v.mode, m) := h.fixed.2.2.2.2.2.2.1.load

theorem At.load_requested (h : At names K m b v n q pp) :
    (Mem.load I32 (.obj b 192)).run m = .ok (imI32 v.requested_buffer_size, m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h.fixed
  exact h.load

theorem At.load_fill (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 8)).run m = .ok (fn_backend_FillBufferFn v.fill_buffer, m) :=
  h.fixed.1.load

theorem At.load_seek (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 24)).run m = .ok (fn_backend_SeekFn v.seek, m) :=
  h.fixed.2.2.1.load

theorem At.load_write_buffer (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 16)).run m = .ok (fn_backend_WriteBufferFn v.write_buffer, m) :=
  h.fixed.2.1.load

theorem At.load_get_size (h : At names K m b v n q pp) :
    (Mem.load Ptr (.obj b 32)).run m = .ok (fn_backend_GetSizeFn v.get_size, m) :=
  h.fixed.2.2.2.1.load

/-- The struct a pointer points to is byte for byte as it was. -/
def SameBlock (m m' : Mem) (s : Ptr) : Prop :=
  ∀ b o, s = .obj b o → m'.blocks[b]? = m.blocks[b]?

theorem SameBlock.same {m m' : Mem} {b : Nat} (h : SameBlock m m' (.obj b 0)) : m'.blocks[b]? = m.blocks[b]? :=
  h b 0 rfl

theorem At.load_log (h : At names K m b v n q pp) :
    ∃ c, (Mem.load Ptr (.obj b 152)).run m = .ok (c, m) ∧ FieldIs m (.obj b 0) 152 Ptr c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨c, h⟩, -⟩ := h.fixed
  exact ⟨c, h.load, h⟩

theorem At.load_cancel (h : At names K m b v n q pp) :
    ∃ c, (Mem.load Ptr (.obj b 168)).run m = .ok (c, m) ∧ Host.Named names c v.cancel.ptr := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨c, h, h'⟩⟩ :=
    h.fixed
  exact ⟨c, h.load, h'⟩

theorem BitsAre.load {b : Nat} {k : Int} {sh w x : Nat} (h : BitsAre m (.obj b 0) k sh w x) :
    (Mem.loadBits (.obj b k) sh w).run m = .ok (x, m) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, -⟩ := run_add_ok_obj hq
  cases he
  simpa using hl

theorem At.load_seekable (h : At names K m b v n q pp) :
    (Mem.loadBits (.obj b 144) 1 1).run m = .ok (v.seekable.toNat, m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h.fixed
  exact BitsAre.load h

theorem At.load_is_directory (h : At names K m b v n q pp) :
    (Mem.loadBits (.obj b 144) 5 1).run m = .ok (v.is_directory.toNat, m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h.fixed
  exact BitsAre.load h

theorem At.load_allow_partial_read (h : At names K m b v n q pp) :
    (Mem.loadBits (.obj b 145) 0 1).run m = .ok (v.allow_partial_read.toNat, m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h.fixed
  exact BitsAre.load h

theorem At.load_fast_skip (h : At names K m b v n q pp) :
    (Mem.loadBits (.obj b 144) 2 1).run m = .ok (v.fast_skip.toNat, m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h.fixed
  exact BitsAre.load h

/-- A store of a new ring's pointer. -/
theorem At.store_buffer (h : At names K m b v n q pp) (hb : ¬ K b) (r : Nat) (o : Int) (hr : Kid m b r) :
    ∃ m', (Mem.store (.obj b 216) (Ptr.obj r o)).run m = .ok ((), m') ∧
      At names K m' b v n (.obj r o) pp ∧ ∀ A W, b ∈ A → Moved m m' A A W := by
  have hsz := Equiv.CStr.size_encode_ptr (Ptr.obj r o)
  obtain ⟨h1, h2⟩ := h.struct.store (k := 216) (Ptr.obj r o) rfl hsz
    (Equiv.CStr.decode_encode_obj _ _) (by decide) (by decide)
  refine ⟨_, h1, ⟨h.struct.wr _ _, h.fixed.wr hb (by omega), ?_, h2, h.priv.wr_apart ?_,
    h.ask,
    (h.clan.ringTo fun r' j he => by cases he; exact hr).wr h.struct _ _⟩, fun A W hA => moved_wr hA _ _ _⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.nums
    exact ⟨g1.wr_apart (by rw [hsz]; decide), g2.wr_apart (by rw [hsz]; decide), g3.wr_apart (by rw [hsz]; decide),
      g4.wr_apart (by rw [hsz]; decide), g5.wr_apart (by rw [hsz]; decide), g6.wr_apart (by rw [hsz]; decide),
      g7.wr_apart (by rw [hsz]; decide), g8.wr_apart (by rw [hsz]; decide)⟩
  · rw [hsz]; decide

end

/-- A pointer into no block of the stream's, nor of `K`: a caller's buffer. -/
def Outside (K : Nat → Prop) (N : List Nat) (p : Ptr) : Prop :=
  ∀ b o, p = .obj b o → b ∉ N ∧ ¬ K b

/-! ## The state of a function on a stream -/

theorem KeptIn.ready {init : Achates.M Unit} {K : Nat → Prop} {m : Mem} (h : KeptIn init K m) :
    StaticsReady init m := by
  obtain ⟨-, m0, h1, h2, -⟩ := h
  exact ⟨m0, h1, h2⟩

theorem KeptIn.moved {init : Achates.M Unit} {K : Nat → Prop} {m m' : Mem} {A A' : List Nat}
    {W : Nat → Nat → Prop} (h : KeptIn init K m) (hm : Moved m m' A A' W)
    (hA : ∀ i ∈ A, ¬ K i) (hW : ∀ i j, W i j → ¬ K i) : KeptIn init K m' := by
  obtain ⟨h1, m0, h2, h3, h4⟩ := h
  refine ⟨fun i hi => hm.lt (h1 i hi), m0, h2, ⟨Nat.le_trans h3.1 hm.size, fun i hi => ?_⟩, h4⟩
  have hK := h4 i hi
  rw [hm.same (h1 i hK) (fun h => hA i h hK) (fun j h => hW i j h hK)]
  exact h3.2 i hi

theorem KeptIn.off {init : Achates.M Unit} {K : Nat → Prop} {m : Mem} (h : KeptIn init K m)
    {A : List Nat} {W : Nat → Nat → Prop} (hA : ∀ i ∈ A, ¬ K i) (hW : ∀ i j, W i j → ¬ K i) :
    Off K m A W :=
  fun i hi => ⟨h.1 i hi, fun h => hA i h hi, fun j h => hW i j h hi⟩

/-- The state of a function on the stream at block `b`, while it runs: the
port has `withNums v n buf` where the C side has the struct with the members
`n` and the ring `r`, whose first `e` bytes are `buf`'s. `m0` is the memory
the function was called at, `N0` the blocks the stream had there, and `W`
the bytes of the caller's that were written. -/
structure Held (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem)
    (N0 : List Nat) (W : Nat → Nat → Prop) (b r : Nat) (pp : Ptr) (P : List Nat)
    (v : stream_h.Stream) (n : Nums) (buf : List Aeneas.Std.U8) (e k : Nat) (m : Mem) : Prop where
  struct : At wd.names K m b v n (.obj r 0) pp
  ring : Ring m r buf e k
  back : Backing wd K m d pp v.fill_buffer v.seek v.get_size v.priv_ P
  nodup : (b :: r :: P).Nodup
  apart : ∀ i ∈ b :: r :: P, i < m.blocks.size ∧ ¬ K i
  kept : KeptIn init K m
  moved : Moved m0 m N0 (b :: r :: P) W

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b r : Nat} {pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums} {buf : List Aeneas.Std.U8} {e k : Nat}

theorem Tree.held {p : Ptr} (h : Tree wd K d m p v N) (hk : KeptIn init K m)
    (W : Nat → Nat → Prop) :
    ∃ b r pp P, p = .obj b 0 ∧ N = b :: r :: P ∧
      Held init wd K d m N W b r pp P v (numsOf v) v.buffer.val v.buf_end.val v.buffer_mask.val m := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  exact ⟨b, r, pp, P, rfl, rfl, h1, h2, h3, h4, h5, hk, Moved.refl _ _ _⟩

/-- The fixed members of `v` are those of `v` with other numbers and ring. -/
theorem At.withNums {q : Ptr} (h : At wd.names K m b v n q pp)
    (n' : Nums) (buf : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    At wd.names K m b (withNums v n' buf) n q pp :=
  ⟨h.struct, h.fixed, h.nums, h.buffer, h.priv, h.ask, h.clan.record rfl rfl (.refl _)⟩

/-- The stream as the port has it. -/
theorem Held.tree {buf : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (h : Held init wd K d m0 N0 W b r pp P v n buf.val n.stop.val n.mask.val m) :
    Tree wd K d m (.obj b 0) (withNums v n buf) (b :: r :: P) :=
  ⟨⟨b, r, pp, P, rfl, rfl, h.struct.withNums _ _, h.ring, h.back⟩, h.nodup, h.apart⟩

/-- `Held.tree` of a stream whose numbers are its own. -/
theorem Held.tree_self (h : Held init wd K d m0 N0 W b r pp P v (numsOf v) v.buffer.val
    v.buf_end.val v.buffer_mask.val m) : Tree wd K d m (.obj b 0) v (b :: r :: P) := by
  have := Held.tree (buf := v.buffer) h
  rwa [withNums_self] at this

/-- The size of the ring, a power of two that `mpv` asks for. -/
theorem Held.size (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) :
    buf.length = k + 1 ∧ k + 1 ≤ 2 ^ 29 := by
  obtain ⟨-, -, h1, ⟨-, h2⟩, -⟩ := h.ring.1
  exact ⟨h1, h1 ▸ h2⟩

/-- A call that changed no more than the struct. -/
theorem Held.own (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {n' : Nums}
    (hs : At wd.names K m' b v n' (.obj r 0) pp) (hm : ∀ A W, b ∈ A → Moved m m' A A W) :
    Held init wd K d m0 N0 W b r pp P v n' buf e k m' := by
  have hb := h.apart b (by simp)
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have h1 := hm [b] Nowhere (by simp)
  have hbK : ∀ i ∈ [b], ¬ K i := by simpa using hb.2
  refine ⟨hs, h.ring.moved h1 (by simpa using fun h => hnd.1.1 h.symm) (fun _ h => h),
    h.back.moved h1 (h.kept.off hbK fun _ _ h => h.elim) (fun i hi => ⟨?_, fun _ h => h⟩),
    h.nodup, fun i hi => ⟨h1.lt (h.apart i hi).1, (h.apart i hi).2⟩,
    h.kept.moved h1 hbK (fun _ _ h => h.elim), h.moved.trans (hm _ _ (by simp))⟩
  simp only [List.mem_singleton]
  rintro rfl
  exact hnd.1.2 hi

/-- A call that wrote only bytes of the caller's. -/
theorem Held.wrote (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {W' : Nat → Nat → Prop} (hm : ∀ A, Moved m m' A A W')
    (hW : ∀ i j, W' i j → i ∉ b :: r :: P ∧ ¬ K i) (W1 : Nat → Nat → Prop)
    (h1 : ∀ i j, W i j → W1 i j) (h2 : ∀ i j, W' i j → W1 i j) :
    Held init wd K d m0 N0 W1 b r pp P v n buf e k m' := by
  have h0 := hm []
  have hoff : Off K m [] W' := h.kept.off (by simp) fun i j h => (hW i j h).2
  have hN : ∀ i ∈ b :: r :: P, i ∉ ([] : List Nat) ∧ ∀ j, ¬ W' i j :=
    fun i hi => ⟨by simp, fun j h => (hW i j h).1 hi⟩
  refine ⟨h.struct.moved h0 hoff (by simp) (hN b (by simp)).2,
    h.ring.moved h0 (by simp) (hN r (by simp)).2,
    h.back.moved h0 hoff (fun i hi => hN i (by simp [hi])), h.nodup,
    fun i hi => ⟨h0.lt (h.apart i hi).1, (h.apart i hi).2⟩,
    h.kept.moved h0 (by simp) (fun i j h => (hW i j h).2), ?_⟩
  have g1 : Moved m0 m N0 (b :: r :: P) W1 := h.moved.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h1 i j h))
  exact g1.trans ((hm _).widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h2 i j h)))

theorem Held.store_pos (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.I64) :
    ∃ m', (Mem.store (.obj b 56) (imI64 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with pos := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_pos (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_eof (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.I32) :
    ∃ m', (Mem.store (.obj b 64) (imI32 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with eof := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_eof (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_read (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 176) (imU64 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with read := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_read (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_seeks (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 184) (imU64 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with seeks := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_seeks (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_start (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 196) (imU32 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with start := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_start (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_cur (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 200) (imU32 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with cur := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_cur (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_stop (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 204) (imU32 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with stop := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_stop (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Held.store_mask (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 208) (imU32 x)).run m = .ok ((), m') ∧
      Held init wd K d m0 N0 W b r pp P v { n with mask := x } buf e k m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_mask (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

end

/-! ## A stream without its ring -/

/-- As `Held`, for a function that has nothing to say of the ring: the
struct's member `buffer` is `q`. The port takes a stream's ring out of it to
read into it; and between `ta_free` and the new pointer there is none. -/
structure Loose (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem)
    (N0 : List Nat) (W : Nat → Nat → Prop) (b : Nat) (q pp : Ptr) (P : List Nat)
    (v : rmpv_stream.stream_h.Stream) (n : Nums) (m : Mem) : Prop where
  struct : At wd.names K m b v n q pp
  back : Backing wd K m d pp v.fill_buffer v.seek v.get_size v.priv_ P
  nodup : (b :: P).Nodup
  apart : ∀ i ∈ b :: P, i < m.blocks.size ∧ ¬ K i
  kept : KeptIn init K m
  moved : Moved m0 m N0 (b :: P) W

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums}

theorem Bare.loose {p : Ptr} (h : Bare wd K d m p q v N) (hk : KeptIn init K m)
    (W : Nat → Nat → Prop) :
    ∃ b pp P, p = .obj b 0 ∧ N = b :: P ∧ Loose init wd K d m N W b q pp P v (numsOf v) m := by
  obtain ⟨⟨b, pp, P, rfl, rfl, h1, h2⟩, h4, h5⟩ := h
  exact ⟨b, pp, P, rfl, rfl, h1, h2, h4, h5, hk, Moved.refl _ _ _⟩

/-- The stream as the port has it, with whatever it holds for a ring. -/
theorem Loose.bare (h : Loose init wd K d m0 N0 W b q pp P v n m) {v' : stream_h.Stream}
    (hv : v' = withNums v n v'.buffer) : Bare wd K d m (.obj b 0) q v' (b :: P) := by
  rw [hv]
  exact ⟨⟨b, pp, P, rfl, rfl, h.struct.withNums _ _, h.back⟩, h.nodup, h.apart⟩

/-- `Loose.bare` of a stream whose numbers are its own. -/
theorem Loose.bare_self (h : Loose init wd K d m0 N0 W b q pp P v (numsOf v) m) :
    Bare wd K d m (.obj b 0) q v (b :: P) := h.bare (withNums_self v).symm

theorem Loose.own (h : Loose init wd K d m0 N0 W b q pp P v n m) {n' : Nums}
    (hs : At wd.names K m' b v n' q pp) (hm : ∀ A W, b ∈ A → Moved m m' A A W) :
    Loose init wd K d m0 N0 W b q pp P v n' m' := by
  have hb := h.apart b (by simp)
  have hnd := h.nodup
  simp only [List.nodup_cons] at hnd
  have h1 := hm [b] Nowhere (by simp)
  have hbK : ∀ i ∈ [b], ¬ K i := by simpa using hb.2
  refine ⟨hs, h.back.moved h1 (h.kept.off hbK fun _ _ h => h.elim) (fun i hi => ⟨?_, fun _ h => h⟩),
    h.nodup, fun i hi => ⟨h1.lt (h.apart i hi).1, (h.apart i hi).2⟩,
    h.kept.moved h1 hbK (fun _ _ h => h.elim), h.moved.trans (hm _ _ (by simp))⟩
  simp only [List.mem_singleton]
  rintro rfl
  exact hnd.1 hi

/-- A call that wrote only bytes of the caller's. -/
theorem Loose.wrote (h : Loose init wd K d m0 N0 W b q pp P v n m)
    {W' : Nat → Nat → Prop} (hm : ∀ A, Moved m m' A A W')
    (hW : ∀ i j, W' i j → i ∉ b :: P ∧ ¬ K i) (W1 : Nat → Nat → Prop)
    (h1 : ∀ i j, W i j → W1 i j) (h2 : ∀ i j, W' i j → W1 i j) :
    Loose init wd K d m0 N0 W1 b q pp P v n m' := by
  have h0 := hm []
  have hoff : Off K m [] W' := h.kept.off (by simp) fun i j h => (hW i j h).2
  have hN : ∀ i ∈ b :: P, i ∉ ([] : List Nat) ∧ ∀ j, ¬ W' i j :=
    fun i hi => ⟨by simp, fun j h => (hW i j h).1 hi⟩
  refine ⟨h.struct.moved h0 hoff (by simp) (hN b (by simp)).2,
    h.back.moved h0 hoff (fun i hi => hN i (by simp [hi])), h.nodup,
    fun i hi => ⟨h0.lt (h.apart i hi).1, (h.apart i hi).2⟩,
    h.kept.moved h0 (by simp) (fun i j h => (hW i j h).2), ?_⟩
  have g1 : Moved m0 m N0 (b :: P) W1 := h.moved.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h1 i j h))
  exact g1.trans ((hm _).widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h2 i j h)))

theorem Loose.store_pos (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.I64) :
    ∃ m', (Mem.store (.obj b 56) (imI64 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with pos := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_pos (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_eof (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.I32) :
    ∃ m', (Mem.store (.obj b 64) (imI32 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with eof := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_eof (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_read (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 176) (imU64 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with read := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_read (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_seeks (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U64) :
    ∃ m', (Mem.store (.obj b 184) (imU64 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with seeks := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_seeks (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_start (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 196) (imU32 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with start := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_start (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_cur (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 200) (imU32 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with cur := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_cur (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_stop (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 204) (imU32 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with stop := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_stop (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

theorem Loose.store_mask (h : Loose init wd K d m0 N0 W b q pp P v n m) (x : Aeneas.Std.U32) :
    ∃ m', (Mem.store (.obj b 208) (imU32 x)).run m = .ok ((), m') ∧
      Loose init wd K d m0 N0 W b q pp P v { n with mask := x } m' := by
  obtain ⟨m', h1, h2, h3⟩ := h.struct.store_mask (h.apart b (by simp)).2 x
  exact ⟨m', h1, h.own h2 h3⟩

end

end Equiv.StreamGen
