import Equiv.Tactic
import Equiv.Lemmas
import Equiv.Tables
import Misc
import MiscRec

/-! `ucdLookup`: the statement and the unfold list as `achates equiv`
generates them, proved by the fixed table script. -/

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 8000000 in
/-- `Misc.Misc.Codepoint_width_c.ucdLookup` and `rmpv_misc.codepoint_width.ucd_lookup`. Shape: scalar arguments, scalar result. -/
theorem ucdLookup (m : Achates.Mem) (h_statics : Equiv.StaticsReady m) (cp : Achates.U32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Codepoint_width_c.ucdLookup fuel cp) m
      (rmpv_misc.codepoint_width.ucd_lookup (Equiv.u32 cp)) := by
  equiv_tables_auto [Misc.Misc.Codepoint_width_c.ucdLookup, Misc.Statics.g_Misc_Codepoint_width_c_s_stage0, Misc.Statics.g_Misc_Codepoint_width_c_s_stage1, Misc.Statics.g_Misc_Codepoint_width_c_s_stage2, Misc.Statics.g_Misc_Codepoint_width_c_s_stage3, rmpv_misc.codepoint_width.tables.S_STAGE0, rmpv_misc.codepoint_width.tables.S_STAGE1, rmpv_misc.codepoint_width.tables.S_STAGE2, rmpv_misc.codepoint_width.tables.S_STAGE3, rmpv_misc.codepoint_width.ucd_lookup]
#print axioms Equiv.Gen.ucdLookup

end Equiv.Gen
