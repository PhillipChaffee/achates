import Equiv.Tactic
import Equiv.Lemmas
import Equiv.Tables
import Misc
import MiscRec

/-! `ucdGraphemeJoins`: the statement and the unfold list as `achates equiv`
generates them, proved by the fixed table script. -/

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 8000000 in
/-- `Misc.Misc.Codepoint_width_c.ucdGraphemeJoins` and `rmpv_misc.codepoint_width.ucd_grapheme_joins`. Shape: scalar arguments, scalar result. -/
theorem ucdGraphemeJoins (m : Achates.Mem) (h_statics : Equiv.StaticsReady m) (state : Achates.I32) (lead : Achates.I32) (trail : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Codepoint_width_c.ucdGraphemeJoins fuel state lead trail) m
      (rmpv_misc.codepoint_width.ucd_grapheme_joins (Equiv.i32 state) (Equiv.i32 lead) (Equiv.i32 trail)) := by
  equiv_tables_auto [Misc.Misc.Codepoint_width_c.ucdGraphemeJoins, Misc.Statics.g_Misc_Codepoint_width_c_s_joinRules, rmpv_misc.codepoint_width.tables.S_JOIN_RULES, rmpv_misc.codepoint_width.ucd_grapheme_joins]
#print axioms Equiv.Gen.ucdGraphemeJoins

end Equiv.Gen
