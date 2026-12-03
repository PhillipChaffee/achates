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
theorem bstrcspn (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (reject : Achates.Ptr) (s_reject : Aeneas.Std.Slice Aeneas.Std.U8) (h_reject : Equiv.IsCStr m reject s_reject) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Bstr_c.bstrcspn fuel str reject) m
      (rmpv_misc.bstr.bstrcspn s_str s_reject) := by
  bstr_cases h_str
  cstr_cases h_reject
  loop_intro [Misc.Misc.Bstr_c.bstrcspn, rmpv_misc.bstr.bstrcspn, rmpv_misc.clib.cstr_at, rmpv_misc.clib.strchr] (s_str.val.length + 1)
  loop_run
  loop_rule (rf := fun i => rmpv_misc.bstr.bstrcspn_loop s_str s_reject i)
    (inv := fun (_ : PUnit) m' (i : Aeneas.Std.I32) => ∃ d0 d1, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push { data := d1, align := 4, kind := .stack } } ∧ d0.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d0⟩ 0 = .ok (.obj h_str_b h_str_o) ∧ Achates.Agg.get Achates.U64 ⟨d0⟩ 8 = .ok (Achates.UInt.ofNat 64 s_str.val.length) ∧ d1 = Achates.CVal.encode (Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ s_str.val.length)
    (post := fun (_ : PUnit) m' (i : Aeneas.Std.I32) => ∃ d0 d1, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push { data := d1, align := 4, kind := .stack } } ∧ d0.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d0⟩ 0 = .ok (.obj h_str_b h_str_o) ∧ Achates.Agg.get Achates.U64 ⟨d0⟩ 8 = .ok (Achates.UInt.ofNat 64 s_str.val.length) ∧ d1 = Achates.CVal.encode (Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ s_str.val.length)
    (measure := fun i => s_str.val.length - i.val.toNat) (start := 0#i32)
    (eq := rmpv_misc.bstr.bstrcspn_loop.eq_1) (out := y) [Misc.Misc.Bstr_c.bstrcspn, rmpv_misc.bstr.bstrcspn, rmpv_misc.clib.cstr_at, rmpv_misc.clib.strchr]
  loop_run
#print axioms Equiv.Gen.bstrcspn
end Equiv.Gen
