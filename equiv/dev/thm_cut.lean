
namespace Equiv.Gen

equiv_budget 4000000 in
/-- `Misc.Misc.Bstr_h.bstr_cut` and `rmpv_misc.bstr.bstr_cut`. Shape: bstr and scalar arguments, bstr view result. -/
theorem bstr_cut (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (n : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_h.bstr_cut fuel str n) m
      (rmpv_misc.bstr.bstr_cut s_str (Equiv.i32 n)) := by
  equiv_tier2x [Misc.Misc.Bstr_h.bstr_cut, rmpv_misc.bstr.bstr_cut]
#print axioms Equiv.Gen.bstr_cut

end Equiv.Gen
