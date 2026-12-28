import Equiv.BytesAt
import Equiv.Contracts
import Equiv.Host
/-!
# FFmpeg's hash functions

`av_hash_alloc`, `av_hash_get_size`, `av_hash_init`, `av_hash_update`,
`av_hash_final` and `av_hash_freep` (`libavutil/hash.h`), as mpv's
`mp_hash_to_bstr` calls them: a context made for the name of an algorithm,
given bytes, asked for the digest and freed. The port has MD5 and SHA-256
as functions of the bytes (`hash::md5`, `hash::sha256`).

What the library keeps in its context is its own, so the contracts are
stated for every predicate `HashState` that says which contexts stand for
which bytes: each call takes a context that stands for some and leaves one
that stands for what the call makes of them. The library keeps a second
allocation behind the context, which no caller sees; the contracts have one
block for both.

`docs/research/contract-check/av_hash_check.rs` checks them on FFmpeg's
library and the port.
-/
namespace Equiv.Contract
open Achates

/-- `H md5 d bytes`: a context with these bytes is one of MD5 (`md5 = true`)
or of SHA-256, and has been given the bytes `d` since it was started, or was
not started yet (`none`). -/
abbrev HashState := Bool → Option (List Aeneas.Std.U8) → Array MByte → Prop

/-- The C string `s` names the algorithm: `"MD5"` or `"SHA256"`. -/
def HashName (s : Aeneas.Std.Slice Aeneas.Std.U8) (md5 : Bool) : Prop :=
  cut s.val s.length =
    if md5 then [77#u8, 68#u8, 53#u8] else [83#u8, 72#u8, 65#u8, 50#u8, 53#u8, 54#u8]

/-- The bytes of a digest. -/
def hashSize (md5 : Bool) : Nat := if md5 then 16 else 32

/-- The digest of `x` by the port's functions. -/
def digest (md5 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 16#usize))
    (sha256 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 32#usize))
    (is_md5 : Bool) (x : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8) :=
  if is_md5 then Aeneas.Std.bind (md5 x) fun d => .ok d.to_slice
  else Aeneas.Std.bind (sha256 x) fun d => .ok d.to_slice

/-- In `m`, the block `b` is a live context that stands for `d`. -/
def HashAt (H : HashState) (m : Mem) (b : Nat) (md5 : Bool)
    (d : Option (List Aeneas.Std.U8)) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧ H md5 d blk.data

/-- `m` with other bytes in the block `b`. -/
def withData (m : Mem) (b : Nat) (d : Array MByte) : Mem :=
  { m with blocks := m.blocks.modify b fun blk => { blk with data := d } }

/-- `av_hash_alloc (pp, p)`: given a pointer the program may write and the
name of an algorithm at `p`, the callee makes a new block that is a context of that
algorithm, not started yet, stores its start at `pp`, returns 0 and writes
nothing else. -/
def hashAlloc (H : HashState) (f : Ptr → Ptr → M I32) : Prop :=
  ∀ (m : Mem) (pp p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (md5 : Bool),
    Host.Writable m pp 8 8 → IsCStr m p s → HashName s md5 →
    ∃ blk m', (blk.live = true ∧ blk.readonly = false ∧ blk.kind = .malloc ∧ blk.parent = none ∧
        H md5 none blk.data) ∧
      (Mem.store pp (Ptr.obj m.blocks.size 0)).run { m with blocks := m.blocks.push blk } =
        .ok ((), m') ∧
      (f pp p).run m = .ok (0, m')

/-- `av_hash_get_size (ctx)`: 16 for MD5 and 32 for SHA-256, and nothing
written. -/
def hashGetSize (H : HashState) (f : Ptr → M I32) : Prop :=
  ∀ (m : Mem) (b : Nat) (md5 : Bool) (d : Option (List Aeneas.Std.U8)), HashAt H m b md5 d →
    (f (.obj b 0)).run m = .ok (if md5 then 16 else 32, m)

/-- `av_hash_init (ctx)`: starts the context, which stands for no bytes yet,
and writes nothing else. -/
def hashInit (H : HashState) (f : Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (b : Nat) (md5 : Bool) (d : Option (List Aeneas.Std.U8)), HashAt H m b md5 d →
    ∃ d', H md5 (some []) d' ∧ (f (.obj b 0)).run m = .ok ((), withData m b d')

/-- `av_hash_update (ctx, p, n)`: gives a started context the `n` bytes at
`p`, which are not in the context, and writes nothing else. `p` may be NULL
where `n` is 0. -/
def hashUpdate (H : HashState) (f : Ptr → Ptr → U64 → M Unit) : Prop :=
  ∀ (m : Mem) (b : Nat) (md5 : Bool) (x s : List Aeneas.Std.U8) (p : Ptr) (n : U64),
    HashAt H m b md5 (some x) → BytesAt m p s → n.toNat = s.length → (∀ o, p ≠ .obj b o) →
    ∃ d', H md5 (some (x ++ s)) d' ∧ (f (.obj b 0) p n).run m = .ok ((), withData m b d')

/-- `av_hash_final (ctx, out)`: where the program may write a digest at `out`,
outside the context, leaves there the digest the port's function gives for
the bytes the context stands for, and writes nothing else but the context,
which has to be started again before it is used again. -/
def hashFinal (H : HashState)
    (md5 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 16#usize))
    (sha256 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 32#usize))
    (f : Ptr → Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (b : Nat) (is_md5 : Bool) (x : Aeneas.Std.Slice Aeneas.Std.U8) (out : Ptr),
    HashAt H m b is_md5 (some x.val) → Host.Writable m out (hashSize is_md5) 1 →
    (∀ o, out ≠ .obj b o) →
    Equal (fun _ m' y => ∃ d', H is_md5 none d' ∧
        UnchangedIn (withData m b d') m' [(out, hashSize is_md5)] ∧ Region m' out y.val)
      (fun _ => f (.obj b 0) out) m (digest md5 sha256 is_md5 x)

/-- `av_hash_freep (pp)`: ends the context whose start is at `pp` and stores
NULL there. -/
def hashFreep (H : HashState) (f : Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (pp : Ptr) (b : Nat) (md5 : Bool) (d : Option (List Aeneas.Std.U8)),
    Host.Writable m pp 8 8 → (Mem.load Ptr pp).run m = .ok (.obj b 0, m) → HashAt H m b md5 d →
    (∀ o, pp ≠ .obj b o) →
    ∃ m', (Mem.store pp Ptr.null).run m = .ok ((), m') ∧
      (f pp).run m = .ok ((), { m' with blocks := m'.blocks.modify b kill })

end Equiv.Contract
