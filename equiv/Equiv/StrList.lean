import Equiv.Struct
import Equiv.Alloc
import Equiv.Parents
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
  block of `m` is in `m'` as it was, and each later block that is live is
  a talloc allocation with no destructor, under `ctx`'s block (none for
  NULL) or under another later block (a list's strings are children of
  the array). The model's `ta_realloc_size` moves an allocation to a new
  block and gives it the children of the old one: every block, live or
  not, that names the old block as its parent names the new one after.
  So a call that grows its array keeps the blocks of `m` as they were
  only where none of them names a block the call makes: `ParentsIn m`,
  which every theorem with this frame assumes.
* `ListOnly m m' p`: `Made` under NULL, where the only later blocks left
  live are the array at `p`, with no parent, and allocations under it;
  and every block's parent is in `m'`.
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
not hold, and each string is a block of its own whose parent is that
block: a list the call allocated. -/
def NewStrList (m m' : Mem) (p : Ptr) (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) :
    Prop :=
  ∃ b, p = .obj b 0 ∧ m.blocks.size ≤ b ∧ StrList m' p l ∧
    ∀ i, i < l.length → ∃ c blk, FieldIs m' p ((8 * i : Nat) : Int) Ptr (.obj c 0) ∧
      m'.blocks[c]? = some blk ∧ blk.parent = some b

/-- No string of `l` holds a NUL byte: each is the content of a C string. -/
def NoNul (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ∀ s ∈ l, ∀ x ∈ s.val, x ≠ ⟨0⟩

/-- The strings of `l` are fewer than `2 ^ k`, each is shorter than 4096
bytes, and none holds a NUL byte. -/
def Names (k : Nat) (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  l.length < 2 ^ k ∧ (∀ s ∈ l, s.val.length < 2 ^ 12) ∧ NoNul l

/-- `m'` is `m` after a call that only allocated: every block of `m` is
in `m'` as it was; every block after them that is live is a talloc
allocation with no destructor, whose parent is `ctx`'s block (none for
NULL) or another block after them. -/
def Made (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].dtor = none ∧
    (m'.blocks[i].parent = parentOf ctx ∨
      ∃ j, m'.blocks[i].parent = some j ∧ m.blocks.size ≤ j))

theorem made_refl (m : Mem) (ctx : Ptr) : Made m m ctx :=
  ⟨Nat.le_refl _, fun i h => by simp [h], fun i h hle _ => absurd h (Nat.not_lt.mpr hle)⟩

/-- `Made m m' NULL`, where the call leaves live no block after those of
`m` but the array at `p`, which has no parent, and other allocations
whose parent is the array; and every block of `m'` names as its parent, if
any, a block of `m'`. Freeing the array then frees all the call made. -/
def ListOnly (m m' : Mem) (p : Ptr) : Prop :=
  Made m m' .null ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    (p = .obj i 0 ∧ m'.blocks[i].parent = none) ∨
      ∃ b, p = .obj b 0 ∧ i ≠ b ∧ m'.blocks[i].parent = some b) ∧
  ParentsIn m'

/-- What a function leaves that returns a new list of names, `l`, at `p`:
nothing live but the list (`ListOnly`), which is `l` (`NewStrList`), of
fewer than `2 ^ k` names (`Names`). -/
def NewNames (k : Nat) (m m' : Mem) (p : Ptr)
    (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ListOnly m m' p ∧ NewStrList m m' p l ∧ Names k l

namespace Host

/-- A list of names of the world against the world's method that gives
it: `mp_get_lavf_protocols` and `mp_get_lavf_demuxers` of
`common/av_common.c`, which `stream_lavf.c`'s `get_safe_protocols`
calls. Called in a memory where every block's parent is a block of the
memory (`ParentsIn`), the C callee returns a new talloc array under NULL
that holds the world's names as C strings and ends with NULL (its
strings are talloc allocations under the array), leaves live nothing
else it made, changes no block of the model's memory it did not make,
and keeps every block's parent in the memory (`ListOnly`); and no name
holds a NUL byte (each is the name of an `FFmpeg` object, a C string).
There are fewer than 4096 names, each shorter than 4096 bytes: the C model
refuses an allocation of `2 ^ 26` bytes or more, so a function that copies
the names has a theorem only where their number is bounded.
The world's method returns the names without the NULL, in the same
order. The port's world asks the libavformat the embedding program
installs, in its order (`avio_enum_protocols (.., 0)`,
`av_demuxer_iterate`), as
`docs/research/contract-check/lavf_list_check.c` checks against mpv's
`av_common.c` and the system's `FFmpeg`. -/
def strList {H : Type} (f : M Ptr)
    (g : H → Aeneas.Std.Result
      (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H), ParentsIn m →
    Equal (fun r m' y => NewNames 12 m m' r y.1.val)
      (fun _ => f) m (g h)

end Host

end Equiv
