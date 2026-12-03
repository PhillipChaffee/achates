import Equiv.Tactic
import Equiv.Lemmas
import Equiv.OffsetsTactic
import Misc
import MiscRec

/-! The statement as `achates equiv` generates it, proved by the tier-2 script. -/

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 4000000 in
/-- `Misc.Misc.Bstr_c.bstr_splice` and `rmpv_misc.bstr.bstr_splice`. Shape: bstr and scalar arguments, bstr view result. -/
theorem bstr_splice (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (start : Achates.I32) (v_end : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_splice fuel str start v_end) m
      (rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)) := by
  equiv_tier2 [Misc.Misc.Bstr_c.bstr_splice, rmpv_misc.bstr.bstr_splice]
#print axioms Equiv.Gen.bstr_splice

end Equiv.Gen
