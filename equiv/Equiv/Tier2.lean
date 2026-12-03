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
      all_goals try (first | leaf_same | leaf_view)
      all_goals try simp only [Equiv.drop_val]
      all_goals try off_canon
      leaf_close
      all_goals off_arith))
