import Equiv.Struct
import Equiv.Alloc
/-!
# A NULL-terminated array of C strings

`stream_lavf.c`'s `get_safe_protocols`, and the dispatchers' protocol
lists after it, return `char **`: a talloc array of pointers to C strings
that ends with NULL. The port returns `Vec<Vec<u8>>`, the strings' bytes
without the NULL at the end of the list.

* `StrList m p l`: the array at `p` holds, at place `i`, a pointer to the
  bytes of `l[i]` and a NUL, and at place `l.length` NULL.
* `NewStrList m m' p l`: `p` is also the first byte of a block that is
  not in `m`, as a list a call allocated starts.
* `Made m m' ctx`: the memory after a call that only allocated: every
  block of `m` is in `m'` as it was but for its talloc parent, which is
  the same or a later block, and each later block that is live is a
  talloc allocation with no destructor, under `ctx`'s block (none for
  NULL) or under another later block (a list's strings are children of
  the array). The model's `ta_realloc_size` moves an allocation to a new
  block and gives it the children of the old one: every block, live or
  not, that names the old block as its parent names the new one after.
* `Host.strList`: the contract of `common/av_common.c`'s
  `mp_get_lavf_protocols` and `mp_get_lavf_demuxers` against the world's
  methods of those names.

Only the theorems whose statement names one of them import this module.
-/

namespace Equiv
open Achates

/-- The array at `p` holds a pointer for each string of `l`, then NULL:
for each place `i` below `l.length`, the pointer at byte `8 * i` points
to the bytes of `l[i]` and a NUL; the pointer at byte `8 * l.length` is
NULL. -/
def StrList (m : Mem) (p : Ptr) (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  (∀ i (h : i < l.length), ∃ q, FieldIs m p ((8 * i : Nat) : Int) Ptr q ∧ IsCStr m q l[i].slice) ∧
  FieldIs m p ((8 * l.length : Nat) : Int) Ptr .null

/-- `StrList m' p l`, where `p` is the first byte of a block that `m` does
not hold: a list the call allocated. -/
def NewStrList (m m' : Mem) (p : Ptr) (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) :
    Prop :=
  (∃ b, p = .obj b 0 ∧ m.blocks.size ≤ b) ∧ StrList m' p l

/-- No string of `l` holds a NUL byte: each is the content of a C string. -/
def NoNul (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ∀ s ∈ l, ∀ x ∈ s.val, x ≠ ⟨0⟩

/-- `m'` is `m` after a call that only allocated: every block of `m` is
in `m'` as it was, but for its talloc parent, which is the same or a
block after them; every block after them that is live is a talloc
allocation with no destructor, whose parent is `ctx`'s block (none for
NULL) or another block after them. -/
def Made (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with parent := m.blocks[i].parent } = m.blocks[i] ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j)) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].dtor = none ∧
    (m'.blocks[i].parent = parentOf ctx ∨
      ∃ j, m'.blocks[i].parent = some j ∧ m.blocks.size ≤ j))

theorem made_refl (m : Mem) (ctx : Ptr) : Made m m ctx :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, .inl rfl⟩,
    fun i h hle _ => absurd h (Nat.not_lt.mpr hle)⟩

namespace Host

/-- A list of names of the world against the world's method that gives
it: `mp_get_lavf_protocols` and `mp_get_lavf_demuxers` of
`common/av_common.c`, which `stream_lavf.c`'s `get_safe_protocols`
calls. The C callee returns a new talloc array under NULL that holds the
world's names as C strings and ends with NULL (its strings are talloc
allocations under the array); it changes no block of the model's memory
it did not make (`Made` allows the parent of one to become a block the
call made, which this call does not do), and no name holds a NUL byte (each is the name of an
`FFmpeg` object, a C string). The world's method returns the names
without the NULL, in the same order. The port's world asks the
libavformat the embedding program installs, in its order
(`avio_enum_protocols (.., 0)`, `av_demuxer_iterate`), as
`docs/research/contract-check/lavf_list_check.c` checks against mpv's
`av_common.c` and the system's `FFmpeg`. -/
def strList {H : Type} (f : M Ptr)
    (g : H → Aeneas.Std.Result
      (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H),
    Equal (fun r m' y => Made m m' .null ∧ NewStrList m m' r y.1.val ∧ NoNul y.1.val)
      (fun _ => f) m (g h)

end Host

end Equiv
