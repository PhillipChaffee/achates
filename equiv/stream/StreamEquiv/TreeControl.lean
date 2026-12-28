import StreamEquiv.TreeLeaf
import Equiv.TreeGrow
import Equiv.LocalSlot

/-!
# A stream handed to its `control`

The steps of `control` on a stream by the blocks it owns; what a call on its
`AVIOContext` leaves is `Tree.context` (`StreamEquiv/TreeContext.lean`).
-/

namespace Equiv.StreamGen
open rmpv_stream Achates Equiv
set_option linter.unusedSimpArgs false

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m m1 : Mem} {b : Nat}
  {v : stream_h.Stream} {N : List Nat}

/-- After a call that changed the stream's own blocks alone, and another. -/
theorem After.from (h : Moved m m1 N N Nowhere) {m2 : Mem} {p : Ptr} {v' : stream_h.Stream}
    (h' : After wd K d m1 p N Nowhere m2 v') : After wd K d m p N Nowhere m2 v' := by
  obtain ⟨N', h1, h2⟩ := h'
  exact ⟨N', h1, h.trans h2⟩

/-- The stream as it is, after nothing. -/
theorem Tree.after_self (h : Tree wd K d m (.obj b 0) v N) {W : Nat → Nat → Prop} :
    After wd K d m (.obj b 0) N W m v := ⟨N, h, Moved.refl _ _ _⟩

/-- The member `control`. -/
theorem Tree.control (h : Tree wd K d m (.obj b 0) v N) :
    FieldIs m (.obj b 0) 40 Ptr (fn_backend_ControlFn v.control) := by
  obtain ⟨⟨b', r, pp, P, he, rfl, h1, -, -⟩, -, -⟩ := h
  cases he
  exact h1.fixed.2.2.2.2.1

end Equiv.StreamGen
