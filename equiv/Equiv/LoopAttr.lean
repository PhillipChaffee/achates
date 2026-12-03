import Lean
/-- The memory of a loop's locals in normal form, and loads of what a
store wrote, for the loop tier. Kept apart from `equiv_mem`: tier 2 runs
without it. -/
register_simp_attr equiv_loop

/-- Arithmetic normal forms the loop tier adds to `equiv_nat`. Kept apart
from it: the other tiers run without them. -/
register_simp_attr equiv_loop_nat
