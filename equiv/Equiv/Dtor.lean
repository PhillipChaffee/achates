import Equiv.Struct
import Equiv.Alloc
import Equiv.Env
import Equiv.Alias
/-!
# The destructors of the blocks a call keeps

`talloc_set_destructor` gives an allocation a function that `talloc_free`
runs before it frees the allocation. The C the pilot emits sets one in one
place: `stream_aes_ctr.c`'s `open2`, `priv_destructor` on the record it
allocates under the stream and points `priv` at, which frees the AES state
the record's member `aes` (byte 8) points to.

* `NewDtor m i blk`: the block `i` of `m` has no destructor, or that one,
  with what it frees in its byte 8 (`AesHeld`): NULL, or FFmpeg's AES state,
  which is no block of the model's memory (`Outside`).
* `Host.avFree`: the contract of FFmpeg's `av_free`, which that destructor
  calls.
* `OpenedInner m m' s rs`: the frame of a call that may open another stream
  than `s` on any backend (`stream_slice.c`'s and `stream_aes_ctr.c`'s
  `open2`, `stream_create` and what calls it): as `Opened`
  (`Equiv/Open2.lean`) says, but that a block the call keeps may have such a
  destructor, and may be the root of a tree of its own (`talloc_zero(NULL)`,
  as `stream_create_instance` makes each stream).

`Opened` and `Rebuffered` (`Equiv/Ring.lean`) say that no block a call keeps
has a destructor, so they hold only of a call that opens no other stream.

`docs/research/destructor-check/destructor_check.py` checks these claims on
mpv's C and on the emitted Lean. The destructors it finds and the emitted
code does not have are those of `mp_log_new`, of the option cache
`mp_get_config_group` makes, and of `mp_cancel_new`. The contracts of the
first two say that what they make with a destructor is no block of the
model's memory (`Host.logNew`: the memory is unchanged; `Host.NewCopy`: the
copy has no destructor and no live block under it; `Host.NewTree`: the
strings of the copy, which end with it, are under it, with no destructor).
`mp_cancel_new` has no
contract yet (`stream_cb.c`'s `open_cb` and `stream_file.c`'s `open_f` call
it, and neither has a theorem); a contract for it must say the same, as the
contracts of the `mp_cancel` calls already take the object as the world's.
-/

namespace Equiv
open Achates

/-- `stream_aes_ctr.c`'s `priv_destructor`: the one destructor the emitted C
gives a talloc allocation. -/
def aesPrivDtor : Ptr := .fn "Stream.Stream_aes_ctr_c.priv_destructor"

/-- `p` points to no block of the model's memory: it is NULL, or an address
the outside world gave the program. -/
def Outside (p : Ptr) : Prop := ∀ b off, p ≠ .obj b off

/-- What a call run from `m` gives when it returns and writes no byte of `m`,
or its C is undefined (the outcome `x`). -/
def QuietRun (m : Mem) (x : Except Err (Unit × Mem)) : Prop :=
  (∃ m', x = .ok ((), m') ∧ Unchanged m m') ∨ ∃ e, x = .error e ∧ Undefined e

/-- `av_free (p)`, on NULL or a pointer to no block of the model's memory
(`Outside`): it returns and writes no byte of the model's memory, or `p` is
nothing FFmpeg allocated and the C is undefined. What it frees is FFmpeg's own
allocation, which the model does not hold.
`docs/research/contract-check/av_free_check.c` checks it on the FFmpeg the
build links, and `docs/research/destructor-check/destructor_check.py` that the
emitted C calls it on what `av_aes_alloc` returned alone. -/
def Host.avFree (f : Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (p : Ptr), Outside p → QuietRun m ((f p).run m)

/-- The record at the start of the block `i` holds in its byte 8 (`aes`) what
`priv_destructor` frees: NULL, or the AES state `av_aes_alloc` made, which is
no block of the model's memory. -/
def AesHeld (m : Mem) (i : Nat) : Prop := ∃ x, FieldIs m (.obj i 0) 8 Ptr x ∧ Outside x

/-- What the block `i` of `m`, one a call kept, has for a destructor: none, or
`priv_destructor`, with what that frees. -/
def NewDtor (m : Mem) (i : Nat) (blk : Block) : Prop :=
  blk.dtor = none ∨ (blk.dtor = some aesPrivDtor ∧ AesHeld m i)

/-- `m'` is `m` after a call that wrote the bytes `rs`, kept what it
allocated under the talloc block `s`, and may have opened other streams:
every block of `m` is in `m'`, the same but for its bytes in `rs` and its
talloc parent, which is the same or a block the call made; every block after
them that is live is a talloc allocation with a destructor `NewDtor` allows,
whose parent is `s`'s block, another block the call made, or none (the root
of another stream's tree), or the world's memory (`WorldBlock`); and no
pointer the call stored in a block of `m` points to a block of `m` other
than static memory (`NoNewAlias`, `Equiv/Alias.lean`). -/
def OpenedInner (m m' : Mem) (s : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data, parent := m.blocks[i].parent } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j) ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
    (blk.kind = .talloc ∧ NewDtor m' i blk ∧
      (blk.parent = none ∨ blk.parent = parentOf s ∨
        ∃ j, blk.parent = some j ∧ m.blocks.size ≤ j)) ∨
    WorldBlock blk) ∧
  NoNewAlias m m'

end Equiv
