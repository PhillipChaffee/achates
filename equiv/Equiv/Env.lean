import Equiv.Struct
import Equiv.Alloc
/-!
# `getenv`: a string in the world's memory

`getenv (name)` returns a pointer into the environment: memory the
program did not allocate, and may neither free nor write (POSIX: the
application shall not modify the string `getenv` returns). The call
itself allocates nothing. The model holds the string once the call
returns: in a block it already held, or in a block after them, which is
then the world's (`WorldBlock`): no allocation of the program (`static`),
read-only, with no destructor and no talloc parent.

* `WorldBlock blk`: `blk` is memory of the world the model holds.
* `Host.getenvWorld`: the contract of `getenv` against the world's
  method of that name: as `Equiv.Host.getenv` says, and every block after
  the memory's before that is live after the call is the world's.
  `docs/research/contract-check/getenv_check.c` checks it against glibc.

`Equiv.Opened` (`Equiv/Open2.lean`), the frame of a call that opens a
stream, allows such blocks: `stream_env.c`'s `open2` calls `getenv`.
Only the theorems that take this contract, or state that frame, import
this module.
-/

namespace Equiv
open Achates

/-- A block of the world's memory that the model holds once a callee of
the world returned a pointer into it: no allocation of the program
(`static`), read-only (the program may not write it) and with no
destructor. -/
def WorldBlock (blk : Block) : Prop :=
  blk.kind = .static ∧ blk.readonly = true ∧ blk.dtor = none

namespace Host

/-- `getenv (name)` against the world's: given the C string `s` at `p`
with no NUL byte in it (a NUL would end C's name early, where the world
is asked about all of `s`), the C callee returns NULL exactly where the
world's `getenv` finds no variable, and otherwise a pointer to the
world's bytes followed by a NUL, in the world's memory (`WorldBlock`: into
no allocation of the program). It changes no block of the model's
memory, and every block after them that is live after the call is the
world's memory (`WorldBlock`) with no talloc parent: the string it
points to may be in a block the model did not hold before (the
environment is not one of the program's objects), and the call
allocates nothing.

POSIX fixes this: `getenv` searches the environment for a string
`name=value` and returns a pointer to its value, or NULL, and the
application shall not modify that string. The port's world compares
`name=` with each entry of the environment as glibc does (rmpv
`crates/stream/src/real/os.rs`).
`docs/research/contract-check/getenv_check.c` checks both against glibc:
the answers, that the pointer is into an entry of `environ`, and that the
call allocates nothing and writes nothing. -/
def getenvWorld {H : Type} (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => (m.blocks.size ≤ m'.blocks.size ∧
          (∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
          ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
            WorldBlock blk ∧ blk.parent = none) ∧
        match y.1 with
        | none => r = .null
        | some v => Region m' r (v.val ++ [⟨0⟩]) ∧
            ∃ b o blk, r = .obj b o ∧ m'.blocks[b]? = some blk ∧ WorldBlock blk)
      (fun _ => f p) m (g h s)

end Host

end Equiv
