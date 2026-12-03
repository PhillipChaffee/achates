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
/-- `Misc.Misc.Bstr_h.bstr_equals0` and `rmpv_misc.bstr.bstr_equals0`. Shape: C string and bstr arguments, scalar result. -/
theorem bstr_equals0 [Achates.Adjacency] (m : Achates.Mem) (str1 : Achates.Agg) (s_str1 : Aeneas.Std.Slice Aeneas.Std.U8) (h_str1 : Equiv.IsBstr m str1 s_str1) (str2 : Achates.Ptr) (s_str2 : Aeneas.Std.Slice Aeneas.Std.U8) (h_str2 : Equiv.IsCStr m str2 s_str2) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = r)
      (fun fuel => Misc.Misc.Bstr_h.bstr_equals0 fuel str1 str2) m
      (rmpv_misc.bstr.bstr_equals0 s_str1 s_str2) := by
  equiv_tier2 [Misc.Misc.Bstr_c.bstrcmp, Misc.Misc.Bstr_h.bstr0, Misc.Misc.Bstr_h.bstr_equals, Misc.Misc.Bstr_h.bstr_equals0, rmpv_misc.bstr.bstr0, rmpv_misc.bstr.bstr_equals, rmpv_misc.bstr.bstr_equals0, rmpv_misc.bstr.bstrcmp, rmpv_misc.clib.cstr, rmpv_misc.clib.memcmp, rmpv_misc.clib.strlen]
#print axioms Equiv.Gen.bstr_equals0

end Equiv.Gen
