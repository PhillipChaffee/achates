import Equiv.LoopTactic
import Equiv.Offsets
/-!
# A loop callee's view, stated again with the block it lies in

A caller that keeps a callee's view past a store to its own locals states
the callee's theorem again with where the view lies: in the block of one
of the callee's `bstr` arguments (`Equiv.SameBlock`, added by
`src/equiv/blocks.rs`'s `with_block`). The callee's own script proves
the theorem as the callee states it. For a script of the loop template,
each leaf that `loop_leaf` closes there is left open by the added fact;
`view_block_leaf` closes it: the leaf as `loop_leaf` proves it, and the
fact, from the invariant's `start`, which names the argument's block.

Only the theorems whose scripts use it import this module
(`blocks::imports`), so its text enters only their cache keys.
-/

namespace Equiv
open Achates

/-- `Agree` of a relation with one more fact about the C result: the
relation without the fact, and the fact of every result C returns. -/
theorem agree_and_block {α β : Type} {A B : α → Mem → β → Prop} {C : α → Prop}
    {x : Except Err (α × Mem)} {r : Aeneas.Std.Result β}
    (h : Agree (fun a m' y => A a m' y ∧ B a m' y) x r)
    (hc : ∀ a m', x = .ok (a, m') → C a) :
    Agree (fun a m' y => A a m' y ∧ B a m' y ∧ C a) x r := by
  rcases h with ⟨a, m', hx, y, hy, h1, h2⟩ | ⟨e, hx, hu⟩ | ⟨e, hx, he, f, hf⟩
  · exact Or.inl ⟨a, m', hx, y, hy, h1, h2, hc a m' hx⟩
  · exact Or.inr (Or.inl ⟨e, hx, hu⟩)
  · exact Or.inr (Or.inr ⟨e, hx, he, f, hf⟩)

end Equiv

/-- A leaf of a loop-template callee stated again with `SameBlock`: the
leaf as the callee's script proves it (`loop_leaf`), then the block of
the view C returns, which the invariant gives as the argument's. -/
macro "view_block_leaf" : tactic => `(tactic| (
    refine Equiv.agree_and_block ?_ ?_
    · loop_leaf
    · intro _ _ hx
      cases hx
      exact Equiv.sameBlock_mk (List.mem_cons_self ..) (by with_reducible assumption)
        (by with_reducible assumption)))
