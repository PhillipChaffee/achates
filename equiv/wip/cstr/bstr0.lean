import Equiv.Tactic
import Equiv.Lemmas
import Misc
import MiscRec

/-! The theorem as `achates equiv` generates it, with the tier 2 script. -/

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 4000000 in
/-- `Misc.Misc.Bstr_h.bstr0` and `rmpv_misc.bstr.bstr0`. Shape: C string arguments, bstr view result. -/
theorem bstr0 (m : Achates.Mem) (s : Achates.Ptr) (s_s : Aeneas.Std.Slice Aeneas.Std.U8) (h_s : Equiv.IsCStr m s s_s) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_h.bstr0 fuel s) m
      (rmpv_misc.bstr.bstr0 s_s) := by
  equiv_tier2 [Misc.Misc.Bstr_h.bstr0, rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen]
#print axioms Equiv.Gen.bstr0

end Equiv.Gen
