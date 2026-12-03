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
/-- `Misc.Misc.Bstr_h.bstr_endswith` and `rmpv_misc.bstr.bstr_endswith`. Shape: bstr arguments, scalar result. -/
theorem bstr_endswith (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (suffix : Achates.Agg) (s_suffix : Aeneas.Std.Slice Aeneas.Std.U8) (h_suffix : Equiv.IsBstr m suffix s_suffix) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = r)
      (fun fuel => Misc.Misc.Bstr_h.bstr_endswith fuel str suffix) m
      (rmpv_misc.bstr.bstr_endswith s_str s_suffix) := by
  equiv_tier2 [Misc.Misc.Bstr_h.bstr_endswith, rmpv_misc.bstr.bstr_endswith, rmpv_misc.clib.memcmp]
#print axioms Equiv.Gen.bstr_endswith

end Equiv.Gen
