import StreamEquiv.TreeBorn
import StreamEquiv.Infos

/-!
# The open of a backend

What the `open` or `open2` of a backend is handed (`Newborn`: the
`struct stream` that `stream_create_instance` has just filled, `ArgsAt`: the
`struct stream_open_args`), and what it leaves (`OpenLeft`). `OpenSpec` is the
whole of it for one function; `stream_create_instance` takes it of each
backend it may call.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The members `info` and `global` of a C `struct stream`. -/
def headCells (ip gp : Ptr) : List Cell := [valC 0 ip, valC 160 gp]

/-- `p` is the `struct mpv_global` the port's handle names. Its first member,
the log, is not NULL: mpv makes it with the global. -/
def GlobalArg (wd : World) (K : Nat → Prop) (m : Mem) (p : Ptr) (g : global.MpvGlobal) : Prop :=
  wd.names p g.id ∧ ∃ i lg, p = .obj i 0 ∧ K i ∧ FieldIs m p 0 Ptr lg ∧ lg ≠ .null

/-- The backend members of a stream that no backend has opened. -/
def Unopened (v : stream_h.Stream) : Prop :=
  v.fill_buffer = .Null ∧ v.write_buffer = .Null ∧ v.seek = .Null ∧ v.get_size = .Null ∧
    v.control = .Null ∧ v.close = .Null ∧ v.priv_ = .Null

/-- The block `b` is the `struct stream` `c` that `stream_create_instance`
hands to an `open`: an allocation of its own, whose members are the port's
`v`, with no backend and no ring yet. Its `info` is the static object of its
backend. Its URL is a C string's text, and leaves 8 bytes for a scheme in
front of it (`stream_lavf.c` writes `https://` for `davs://`). -/
structure Newborn (init : M Unit) (wd : World) (K : Nat → Prop) (m : Mem) (b : Nat) (c : CStream)
    (ip gp : Ptr) (v : stream_h.Stream) : Prop where
  kept : KeptIn init K m
  parents : ParentsIn m
  holds : ∃ blk, m.blocks[b]? = some blk ∧ streamS c (headCells ip gp) blk
  apart : ¬ K b
  fits : StreamFits wd.names K m b c v
  global : GlobalArg wd K m gp v.global
  url_room : v.url.val.length + 8 < allocBound
  path_room : v.path.val.length + 8 < allocBound
  plain : Unopened v
  no_priv : c.priv = .null
  no_ring : c.buffer = .null
  info : ip = infoPtr v.info
  no_nul : ∀ x ∈ v.url.val, x ≠ 0#u8

/-- `{list, num}` at the start of the block `i`, the `struct` that
`stream_concat_open` passes: the array of the streams `ss`, whose own blocks
are `G`. Neither the struct nor the array is the block `b`. -/
def ConcatAt (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b i : Nat) (ss : List stream_h.Stream) : Prop :=
  ∃ (ab : Nat) (ps : List Ptr) (Ns : List (List Nat)) (d : Nat),
    i ≠ b ∧ ab ≠ b ∧ ab < m.blocks.size ∧
    FieldIs m (.obj i 0) 0 Ptr (.obj ab 0) ∧
    FieldIs m (.obj i 0) 8 I32 (SInt.ofInt 32 ss.length) ∧ ss.length < 2 ^ 20 ∧
    ps.length = ss.length ∧ Ns.length = ss.length ∧ List.flatten Ns = G ∧ G.Nodup ∧
    ∀ (j : Nat) (hv : j < ss.length) (hp : j < ps.length) (hN : j < Ns.length),
      FieldIs m (.obj ab 0) (8 * j : Nat) Ptr ps[j] ∧ Tree wd K d m ps[j] ss[j] Ns[j]

/-- What the member `special_arg` points to: NULL; a `struct bstr`, for the
open of a `stream_memory.c` stream; or the list of `stream_concat.c`. None of
it is in the block `b` of the stream. `G` are the blocks of the streams of
the list: they go to the new stream. -/
def SpecialAt (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b : Nat) (p : Ptr) : backend.SpecialArg → Prop
  | .Null => p = .null ∧ G = []
  | .Bstr v => G = [] ∧ ∃ i o a, p = .obj i o ∧ i ≠ b ∧ AccessOk m i o 16 8 false ∧ bytesAt m i o 16 = a.bytes ∧
      IsBstr m a (Aeneas.Std.alloc.vec.Vec.deref v) ∧ (∀ j o', Agg.get Ptr a 0 = .ok (.obj j o') → j ≠ b) ∧
      v.val.length < allocBound
  | .Concat ss => b ∉ G ∧ ∃ i, p = .obj i 0 ∧ ConcatAt wd K G m b i ss.val

/-- The `struct stream_open_args` at `p`, not in the block `b`, is the
port's `a`. The member `sinfo` is NULL where the port has none. -/
def ArgsAt (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b : Nat) (p : Ptr)
    (a : stream_h.StreamOpenArgs) : Prop :=
  ∃ ab gp cp up ip sp, p = .obj ab 0 ∧ ab ≠ b ∧
    FieldIs m (.obj ab 0) 0 Ptr gp ∧ GlobalArg wd K m gp a.global ∧
    FieldIs m (.obj ab 0) 8 Ptr cp ∧ Host.Named wd.names cp a.cancel.ptr ∧
    FieldIs m (.obj ab 0) 16 Ptr up ∧ StrAt K m up a.url.val ∧
    FieldIs m (.obj ab 0) 24 I32 (imI32 a.flags) ∧
    FieldIs m (.obj ab 0) 32 Ptr ip ∧ (ip = .null ↔ a.sinfo = none) ∧
    FieldIs m (.obj ab 0) 40 Ptr sp ∧ SpecialAt wd K G m b sp a.special_arg

/-- What the allocations under a stream that may have a destructor have:
`stream_aes_ctr.c`'s, and no two of them. -/
def DtorsOk (R : Rim) (b : Nat) (m : Mem) : Prop :=
  (∀ i j, R.dt i → R.dt j → i = j) ∧ ¬ R.dt b ∧
    ∀ i blk d, R.dt i → m.blocks[i]? = some blk → blk.dtor = some d → d = aesPrivDtor ∧ AesHeld m i

/-- How the record of the opened stream `v'` hangs in its talloc tree: right
under the struct, of the backend whose `close` and `write_buffer` the stream has, and the only
allocation that may have a destructor, where it is `stream_aes_ctr.c`'s. -/
structure Housed (R : Rim) (m : Mem) (b : Nat) (pp : Ptr) (v : stream_h.Stream) : Prop where
  fits : CloseFits v.close v.priv_
  pens : WriteFits v.write_buffer v.priv_
  kid : ∀ i o, pp = .obj i o → Stowed m b v.close i
  heir : ∀ i, R.dt i → pp = .obj i 0 ∧ ∃ w, v.priv_ = .AesCtr w

/-- An allocation right under the struct. -/
theorem kid_of_objS {m : Mem} {b i n : Nat} {cs : List Cell}
    (h : ∃ blk, m.blocks[i]? = some blk ∧ objS (some b) n cs blk) : Kid m b i := by
  obtain ⟨blk, hb, -, -, -, -, h1, -, h2, -⟩ := h
  exact ⟨blk, hb, fun _ => ⟨h1, h2⟩⟩

/-- A text of the stream's own. -/
theorem heldBy_of_txtS {m : Mem} {b i : Nat} {t : List Aeneas.Std.U8}
    (h : ∃ blk, m.blocks[i]? = some blk ∧ txtS (some b) t blk) : HeldBy m (.obj b 0) i := by
  obtain ⟨blk, hb, -, -, -, h1, -⟩ := h
  exact ⟨blk, hb, fun _ _ => ⟨b, 0, rfl, h1⟩⟩

/-- The texts of a stream, one of them another. -/
theorem held_set {m : Mem} {b : Nat} {c c' : CStream} {j : Nat} {p : Ptr}
    (h : ∀ p ∈ c.texts, ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i) (hc : c'.texts = c.texts.set j p)
    (hp : ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i) :
    ∀ p ∈ c'.texts, ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i := by
  intro x hx
  rw [hc] at hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact hp

/-- What a backend's `open`, called at `m`, leaves at `m'` when it returns
`r`: the stream `v'` in the block `b`, all it allocated under it. Where it
returns 1 (`STREAM_OK`) the stream has its backend, whose blocks `P` are new,
or of the streams it was given (`G`); what is under another root than the
stream is under one of `P`. `K'` are the blocks of `K` and the new ones that
hold what the backend only reads. -/
def OpenLeft (init : M Unit) (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b : Nat) (c : CStream)
    (ip gp : Ptr) (v : stream_h.Stream) (r : I32) (m' : Mem) (v' : stream_h.Stream) : Prop :=
  ∃ R c', R.own = [b] ∧ Heap m 0 b R [(b, streamS c' (headCells ip gp))] m' ∧ DtorsOk R b m' ∧
    (r ≠ 1 → ∀ i, ¬ R.far i) ∧
    (r = 1 → c'.buffer = .null ∧ (numsOf v', v'.requested_buffer_size, v'.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read) ∧ v'.buffer = v.buffer ∧
      ∃ K' d P, KeptIn init K' m' ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧
        StreamFits wd.names K' m' b c' v' ∧
        Backing wd K' m' d c'.priv v'.fill_buffer v'.seek v'.get_size v'.priv_ P ∧ P.Nodup ∧
        (∀ i ∈ P, (m.blocks.size ≤ i ∨ i ∈ G) ∧ i < m'.blocks.size ∧ ¬ K' i) ∧ Housed R m' b c'.priv v' ∧
        ∀ i, R.far i → ∃ r ∈ P, InTree m' r i)

/-- The arguments a backend gives back: as they were, but for the list of
`stream_concat.c`, which goes to the stream. -/
def ArgsBack (a a' : stream_h.StreamOpenArgs) : Prop :=
  { a' with special_arg := a.special_arg } = a ∧ ((∃ ss, a.special_arg = .Concat ss) ∨ a' = a)

/-- The backend's `open` `f` against the port's `g`, for the arguments that
`ok` holds of. -/
def OpenSpec {H : Type} (init : M Unit) (wd : World) (K : Nat → Prop)
    (ok : stream_h.StreamOpenArgs → Prop) (f : Nat → Ptr → Ptr → M I32)
    (g : H → stream_h.Stream → stream_h.StreamOpenArgs →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs)) : Prop :=
  ∀ (G : List Nat) (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream) (ap : Ptr)
    (a : stream_h.StreamOpenArgs), Newborn init wd K m b c ip gp v → ArgsAt wd K G m b ap a → ok a →
    Equal (fun r m' y => y.1 = i32 r ∧ ArgsBack a y.2.2.2 ∧ OpenLeft init wd K G m b c ip gp v r m' y.2.2.1)
      (fun fuel => f fuel (.obj b 0) ap) m (g h v a)

/-! ## The struct written -/

section
variable {m M : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot} {j j' i : Nat}
  {c c' : CStream} {ip gp : Ptr}

/-- A pointer member of the stream written. -/
theorem _root_.Equiv.St.stream_ptr (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : E[j]? = some (i, streamS c (headCells ip gp))) (o : Nat) {q y : Ptr}
    (hx : CVal.decode (CVal.encode q) = .ok q)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o q) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 8 = true)
    (h1 : o + 8 ≤ 224 ∧ o % 8 = 0) :
    ∃ M', (Mem.store (.obj i o) q).run M = .ok ((), M') ∧
      St (Heap m n b R (E.set j (i, streamS c' (headCells ip gp)))) m.blocks.size fr M' := by
  obtain ⟨M', hrun, hS⟩ := hS.obj_store hn hj hc (o := o) (x := q) rfl rfl
    (CStr.size_encode_ptr q) hx ha h1.1 (.inr ⟨h1.2, rfl⟩)
  exact ⟨M', hrun, by rw [hc'] at hS; exact hS⟩

/-- A flag of the stream written. -/
theorem _root_.Equiv.St.stream_bit (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : E[j]? = some (i, streamS c (headCells ip gp))) (o : Nat) {y : UInt8}
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (bitsC o y)) {s v : Nat} (hs : s < 8)
    (hc' : (streamCells c ++ headCells ip gp).set j'
      (bitsC o (UInt8.ofNat (setBitsNat y.toNat s 1 v))) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 1 = true) (h1 : o + 1 ≤ 224) :
    ∃ M', (Mem.storeBits (.obj i o) s 1 v).run M = .ok (v % 2 ^ 1, M') ∧
      St (Heap m n b R (E.set j (i, streamS c' (headCells ip gp)))) m.blocks.size fr M' := by
  obtain ⟨M', hrun, hS⟩ := hS.obj_bits hn hj hc (v := v) hs ha h1
  exact ⟨M', hrun, by rw [hc'] at hS; exact hS⟩

end

end Equiv.StreamGen
