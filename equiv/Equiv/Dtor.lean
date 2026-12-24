import Equiv.Struct
import Equiv.Alloc
import Equiv.Env
/-!
# The destructors of the blocks a call keeps

`talloc_set_destructor` gives an allocation a function that `talloc_free`
runs before it frees the allocation. The C the pilot emits sets one in one
place: `stream_aes_ctr.c`'s `open2`, `priv_destructor` on the record it
allocates under the stream and points `priv` at, which frees the AES state
the record's member `aes` (byte 8) points to.

* `NewDtor m i blk`: the block `i` of `m` has no destructor, or that one,
  with a pointer in its byte 8 for it to free.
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
code does not have are those of `mp_log_new` and of the option cache
`mp_get_config_group` makes: their contracts say that they keep no block of
the model's memory.
-/

namespace Equiv
open Achates

/-- `stream_aes_ctr.c`'s `priv_destructor`: the one destructor the emitted C
gives a talloc allocation. -/
def aesPrivDtor : Ptr := .fn "Stream.Stream_aes_ctr_c.priv_destructor"

/-- What the block `i` of `m`, one a call kept, has for a destructor: none, or
`priv_destructor`, which then finds a pointer in the record's byte 8. -/
def NewDtor (m : Mem) (i : Nat) (blk : Block) : Prop :=
  blk.dtor = none ∨
    (blk.dtor = some aesPrivDtor ∧ ∃ x, FieldIs m (.obj i 0) 8 Ptr x)

/-- `m'` is `m` after a call that wrote the bytes `rs`, kept what it
allocated under the talloc block `s`, and may have opened other streams:
every block of `m` is in `m'`, the same but for its bytes in `rs` and its
talloc parent, which is the same or a block the call made; every block after
them that is live is a talloc allocation with a destructor `NewDtor` allows,
whose parent is `s`'s block, another block the call made, or none (the root
of another stream's tree), or the world's memory (`WorldBlock`). -/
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
    WorldBlock blk)

end Equiv
