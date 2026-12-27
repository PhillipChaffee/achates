import Equiv.Alloc
/-!
The frame of a function that moves what a callee allocated under its own
talloc parent (`talloc_steal`), where the callee's theorem does not say that
it left one allocation alone (`Equiv/SimStolen.lean`).
-/
namespace Equiv
open Achates

/-- `m'` is `m` after a call that only allocated: every block of `m` is in
`m'` as it was, and every block after them that is live is a talloc
allocation whose parent is `ctx`'s block, or that has none, and it has no
destructor. -/
def GrownOrLoose (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ (m'.blocks[i].parent = parentOf ctx ∨ m'.blocks[i].parent = none) ∧
      m'.blocks[i].dtor = none)

end Equiv
