import Equiv.Alloc
/-!
A hypothesis of a theorem whose C side frees a talloc allocation
(`bstr_decode_hex`'s `talloc_free(arr)`) or calls a function that frees
one it made: every block of the caller's memory, live or freed, of any
kind, names as its parent, if it has one, a block that memory already
holds.

The C model's `ta_free` frees an allocation and every live talloc
allocation whose chain of parents reaches it. A new allocation takes the
next block number, so in a memory where a live allocation names a parent
number past the end, freeing the new allocation would free that one too,
and the caller would lose memory the port never touches. The model's
`ta_realloc_size` gives every block whose parent is the allocation it
moves the new block as its parent, live or freed, of any kind, so a
block that names a number past the end would change too.

No C program builds such a memory. The model gives a block a parent
only from a live talloc allocation (`setParent` of `Talloc.block`) or,
when it moves an allocation, the new block; a new block has none
(`Mem.alloc`); the array of blocks only grows; and freeing a block keeps
its parent. talloc itself gives an allocation a parent only by a pointer
to a live allocation, and frees an allocation's children first
(`docs/research/parents-check` runs mpv's talloc to check this).
-/
namespace Equiv
open Achates

/-- Every block's parent, if it has one, is a block the memory holds:
live or freed, of any kind. -/
def ParentsIn (m : Mem) : Prop :=
  ∀ i (h : i < m.blocks.size), ∀ q, m.blocks[i].parent = some q → q < m.blocks.size

/-- The parent a talloc parent names is a block of the memory. -/
theorem parentOf_lt {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) :
    ∀ q, parentOf ctx = some q → q < m.blocks.size := by
  intro q hq
  rcases h with rfl | ⟨b, blk, rfl, hb, -, -⟩
  · cases hq
  · cases hq
    exact (Array.getElem?_eq_some_iff.mp hb).1

end Equiv
