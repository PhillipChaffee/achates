import Equiv.Contracts
import Equiv.TaBuf
/-!
# `talloc_strdup_append_buffer` and `talloc_strndup_append_buffer`

mpv's allocator appends to a string that fills its allocation
(`strndup_append_at` of `ta/ta_utils.c`, at the allocation's size less one):
it asks for as many bytes more as it appends, and copies them and a NUL
after what is there. `mp_normalize_path` builds its result so, one component
after the other. The port has no such call: its vector does the same.

The contracts say what the call leaves for an allocation that holds just a
string and its NUL. As every reallocation of the C model, it moves the
allocation to a new block, and the old one ends.
`docs/research/contract-check/ta_append_check.c` checks them on mpv's code.
-/
namespace Equiv.Contract
open Achates

/-- The blocks after the allocation `old` at block `b` of `bs` moved to a
new block with the string `t` and a NUL: the old one has ended, and its
children are the new one's. -/
def appended (bs : Array Block) (b : Nat) (old : Block) (t : List Aeneas.Std.U8) : Array Block :=
  ((bs.map (reparent b bs.size)).modify b kill).push
    { data := (List.map byte (t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
      parent := old.parent, dtor := old.dtor }

/-- The block `b` is a live talloc allocation `blk` that holds just the
string `t` and a NUL, which the program may write. -/
def JustStr (m : Mem) (b : Nat) (blk : Block) (t : List Aeneas.Std.U8) : Prop :=
  m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧
    blk.data = (List.map byte (t ++ [⟨0⟩])).toArray

/-- `talloc_strdup_append_buffer (s, a)`: for an allocation `s` that holds
just the string `t` and a NUL, and a C string `u` at `a` in another block,
not empty, returns the allocation, moved, with `t` and then `u` in it. -/
def strdupAppendBuffer (f : Ptr → Ptr → M Ptr) : Prop :=
  ∀ (m : Mem) (b : Nat) (blk : Block) (t u : List Aeneas.Std.U8) (a : Ptr), JustStr m b blk t →
    Region m a (u ++ [⟨0⟩]) → (∀ c ∈ u, c ≠ ⟨0⟩) → u ≠ [] → (∀ o, a ≠ .obj b o) →
    blk.parent ≠ some b → t.length + u.length + 1 < Mem.allocLimit →
    (f (.obj b 0) a).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := appended m.blocks b blk (t ++ u) })

/-- `talloc_strndup_append_buffer (s, a, n)`: the same for the `n` bytes `u`
at `a`, none of them a NUL. -/
def strndupAppendBuffer (f : Ptr → Ptr → U64 → M Ptr) : Prop :=
  ∀ (m : Mem) (b : Nat) (blk : Block) (t u : List Aeneas.Std.U8) (a : Ptr) (n : U64),
    JustStr m b blk t → Region m a u → n.toNat = u.length → (∀ c ∈ u, c ≠ ⟨0⟩) → u ≠ [] →
    (∀ o, a ≠ .obj b o) → blk.parent ≠ some b → t.length + u.length + 1 < Mem.allocLimit →
    (f (.obj b 0) a n).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := appended m.blocks b blk (t ++ u) })

end Equiv.Contract
