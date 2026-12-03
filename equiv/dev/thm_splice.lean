namespace Equiv.Gen

equiv_budget 4000000 in
/-- `Misc.Misc.Bstr_c.bstr_splice` and `rmpv_misc.bstr.bstr_splice`. Shape: bstr and scalar arguments, bstr view result. -/
theorem bstr_splice (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (start : Achates.I32) (v_end : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_splice fuel str start v_end) m
      (rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)) := by
  equiv_tier2x [Misc.Misc.Bstr_c.bstr_splice, rmpv_misc.bstr.bstr_splice]
#print axioms Equiv.Gen.bstr_splice

end Equiv.Gen
