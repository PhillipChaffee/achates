import Equiv.Alloc
/-!
A hypothesis of a theorem whose C side frees a talloc allocation it made
(`bstr_decode_hex`'s `talloc_free(arr)`): every live talloc allocation of
the caller's memory names as its parent, if it has one, a block that
memory already holds.

The C model's `ta_free` frees an allocation and every live talloc
allocation whose chain of parents reaches it. A new allocation takes the
next block number, so in a memory where a live allocation names a parent
number past the end, freeing the new allocation would free that one too,
and the caller would lose memory the port never touches. No C program
builds such a memory: talloc gives an allocation a parent only by a
pointer to a live allocation, and freeing an allocation frees its
children first, so every parent a live allocation names is live
(`docs/research/parents-check` runs mpv's talloc to check this).
-/
namespace Equiv
open Achates

/-- Every live talloc allocation's parent, if it has one, is a block the
memory holds. -/
def ParentsIn (m : Mem) : Prop :=
  ∀ i (h : i < m.blocks.size), m.blocks[i].live = true → m.blocks[i].kind = .talloc →
    ∀ q, m.blocks[i].parent = some q → q < m.blocks.size

/-- The parent a talloc parent names is a block of the memory. -/
theorem parentOf_lt {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) :
    ∀ q, parentOf ctx = some q → q < m.blocks.size := by
  intro q hq
  rcases h with rfl | ⟨b, blk, rfl, hb, -, -⟩
  · cases hq
  · cases hq
    exact (Array.getElem?_eq_some_iff.mp hb).1

end Equiv
