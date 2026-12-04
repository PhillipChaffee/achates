import Equiv.Lemmas
import Equiv.OffsetsTactic
/-!
The tier-2 script: one list of steps, from every file that adds some.
-/

/-- Tier 2: symbolic execution of the C side's locals and loads through the
`Equiv.Mem` lemmas, of pointer equality through `s_eq_frame` and `s_eq`
(a case for each answer, the layout's included), of `memcmp` and the C
string functions on both sides, of single bytes, and of offsets into a
region with the Rust side's sub-slices; a C side that stops at undefined
behaviour closes its goal, and the Rust side's branches that contradict a
returned C side are dropped. A goal no step applies to stops the proof,
unless it is a leaf. The leaves whose result is a `struct bstr` go to
`leaf_same` and `leaf_view`, the others to `leaf_close`; the arithmetic left
over goes to `off_arith`. Loop-free C only (fuel bound 0). -/
syntax "equiv_tier2" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_tier2 [$xs,*]) => `(tactic| (
      tier2_intro [$xs,*]
      repeat' (first | sym_step_ub | sym_step_memcmp | sym_step_cstr | sym_step_eq | sym_step_byte |
        sym_step_off | sym_step_prune | sym_step_mem | sym_step_slice | sym_stuck_abort)
      all_goals try (first | leaf_same | leaf_view | leaf_any)
      all_goals try simp only [Equiv.drop_val]
      all_goals try off_canon
      leaf_close
      all_goals off_arith))

/-- Tier 2 with branches merged: as `equiv_tier2`, but the code after an
`if` that only assigns a variable (a join point of the C side's `do` block,
a bind over an `if` on the Rust side) runs once, on a value written as an
`if`, where `equiv_tier2` runs it once for each branch. The cases that
remain are those where the two sides do different things: a return, an
operation that can be undefined, an index that can fail. -/
syntax "equiv_tier2m" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_tier2m [$xs,*]) => `(tactic| (
      tier2j_intro [$xs,*]
      repeat' (first | sym_step_ub | sym_step_memcmp | sym_step_cstr | sym_step_eq | sym_step_byte |
        sym_step_off | sym_step_merge | sym_step_mem_run | sym_step_split | sym_step_slice | sym_stuck_abort)
      all_goals try (first | leaf_same | leaf_view | leaf_any)
      all_goals try simp only [Equiv.drop_val]
      all_goals try off_canon
      leaf_close
      all_goals off_arith))
