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
/-- `Misc.Misc.Bstr_h.bstr_startswith0` and `rmpv_misc.bstr.bstr_startswith0`. Shape: C string and bstr arguments, scalar result. -/
theorem bstr_startswith0 (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (v_prefix : Achates.Ptr) (s_v_prefix : Aeneas.Std.Slice Aeneas.Std.U8) (h_v_prefix : Equiv.IsCStr m v_prefix s_v_prefix) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = r)
      (fun fuel => Misc.Misc.Bstr_h.bstr_startswith0 fuel str v_prefix) m
      (rmpv_misc.bstr.bstr_startswith0 s_str s_v_prefix) := by
  equiv_tier2 [Misc.Misc.Bstr_h.bstr0, Misc.Misc.Bstr_h.bstr_startswith, Misc.Misc.Bstr_h.bstr_startswith0, rmpv_misc.bstr.bstr0, rmpv_misc.bstr.bstr_startswith, rmpv_misc.bstr.bstr_startswith0, rmpv_misc.clib.cstr, rmpv_misc.clib.memcmp, rmpv_misc.clib.strlen]
#print axioms Equiv.Gen.bstr_startswith0

end Equiv.Gen
