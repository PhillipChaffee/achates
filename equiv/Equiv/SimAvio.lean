import Equiv.Avio
import Equiv.Chain
import Equiv.SimGrown

/-!
# Two calls in turn

What two calls that may each write the same ranges leave together.
-/

namespace Equiv
open Achates

/-- Two calls in turn that may write the regions `rs`. -/
theorem unchangedIn_trans {m m1 m2 : Mem} {rs : List (Ptr × Nat)} (h1 : UnchangedIn m m1 rs)
    (h2 : UnchangedIn m1 m2 rs) : UnchangedIn m m2 rs := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨a1.trans b1, fun i hi => ?_, fun i hi hle => ?_⟩
  · obtain ⟨x, hx, hxe, hxs, hxd⟩ := a2 i hi
    have hi1 : i < m1.blocks.size := by omega
    have hx' : m1.blocks[i] = x := by
      rw [Array.getElem?_eq_getElem hi1] at hx
      exact Option.some.inj hx
    obtain ⟨y, hy, hye, hys, hyd⟩ := b2 i hi1
    rw [hx'] at hye hys hyd
    refine ⟨y, hy, ?_, hys.trans hxs, fun j hj => (hyd j hj).trans (hxd j hj)⟩
    rw [← hxe, ← hye]
  · by_cases hi1 : i < m1.blocks.size
    · obtain ⟨y, hy, hye, -⟩ := b2 i hi1
      rw [Array.getElem?_eq_getElem hi] at hy
      rw [Option.some.inj hy]
      exact (congrArg Block.live hye).trans (a3 i hi1 hle)
    · exact b3 i hi (by omega)

end Equiv
