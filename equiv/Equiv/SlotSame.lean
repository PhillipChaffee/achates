import Equiv.LocalSlot

/-!
# The block of a view read from a local

`mp_strip_ext` (`misc/path_utils.c`) returns what its callee left in a local
`struct bstr`, or its argument. Its own theorem says which bytes the result
views; a caller that goes on with the result needs besides that these lie in
the argument's block (`Equiv.SameBlock`). The callee's theorem says so of the
local (`Equiv.SlotOrNull`), and here is the leaf that takes the fact from
there.
-/

namespace Equiv
open Achates

/-- A leaf whose result also lies in the block of one of `args`. -/
theorem agree_same_block {m m1 : Mem} {r : Agg} {y y' : Aeneas.Std.Slice Aeneas.Std.U8}
    {args : List Agg}
    (h : Agree (fun r m' y => Unchanged m m' ∧ IsBstr m' r y) (.ok (r, m1)) (.ok y))
    (hs : SameBlock args r) (hy : y' = y) :
    Agree (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ SameBlock args r) (.ok (r, m1))
      (.ok y') := by
  subst hy
  rw [agree_ok_ok] at h ⊢
  exact ⟨h.1, h.2, hs⟩

/-- The leaf of a function that returns a view of its argument that it read
from a local. -/
macro "view_same_leaf" : tactic => `(tactic| (
    refine Equiv.agree_same_block ?_ ?_ rfl
    · first | loop_leaf | slot_leaf
    · first
      | assumption
      | exact Equiv.sameBlock_mk (List.Mem.head _) (by assumption) (by assumption)))

macro_rules | `(tactic| slot_leaf) => `(tactic| view_same_leaf)

end Equiv
