import Equiv.Tactic
import Equiv.Lemmas
import Equiv.LoopTactic
import Misc
import MiscRec
set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false
namespace Equiv.Gen
equiv_budget 4000000 in
theorem bstrchr (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (c : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Bstr_c.bstrchr fuel str c) m
      (rmpv_misc.bstr.bstrchr s_str (Equiv.i32 c)) := by
  bstr_cases h_str
  loop_intro [Misc.Misc.Bstr_c.bstrchr, rmpv_misc.bstr.bstrchr, rmpv_misc.clib.memchr] 0
  loop_run
#print axioms Equiv.Gen.bstrchr
end Equiv.Gen
