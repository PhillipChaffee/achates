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
theorem bstr_strip (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_strip fuel str) m
      (rmpv_misc.bstr.bstr_strip s_str) := by
  bstr_cases h_str
  loop_intro [Misc.Misc.Bstr_c.bstr_lstrip, Misc.Misc.Bstr_c.bstr_strip, Misc.Misc.Ctype_h.mp_isspace, rmpv_misc.bstr.bstr_lstrip, rmpv_misc.bstr.bstr_strip, rmpv_misc.ctype.mp_isspace] (s_str.val.length + 1)
  loop_run
  loop_rule (rf := fun i => rmpv_misc.bstr.bstr_lstrip_loop s_str i)
    (inv := fun (_ : PUnit) m' (i : Aeneas.Std.Usize) => ∃ d0 d, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push { data := d, align := 8, kind := .stack } } ∧ d0.size = 16 ∧ d.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d⟩ 0 = .ok (.obj h_str_b (h_str_o + i.val)) ∧ Achates.Agg.get Achates.U64 ⟨d⟩ 8 = .ok (Achates.UInt.ofNat 64 (s_str.val.length - i.val)) ∧ i.val ≤ s_str.val.length)
    (post := fun (_ : PUnit) m' (i : Aeneas.Std.Usize) => ∃ d0 d, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push { data := d, align := 8, kind := .stack } } ∧ d0.size = 16 ∧ d.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d⟩ 0 = .ok (.obj h_str_b (h_str_o + i.val)) ∧ Achates.Agg.get Achates.U64 ⟨d⟩ 8 = .ok (Achates.UInt.ofNat 64 (s_str.val.length - i.val)) ∧ i.val ≤ s_str.val.length)
    (measure := fun i => s_str.val.length - i.val) (start := 0#usize)
    (eq := rmpv_misc.bstr.bstr_lstrip_loop.eq_1) (out := y) [Misc.Misc.Bstr_c.bstr_lstrip, Misc.Misc.Bstr_c.bstr_strip, Misc.Misc.Ctype_h.mp_isspace, rmpv_misc.bstr.bstr_lstrip, rmpv_misc.bstr.bstr_strip, rmpv_misc.ctype.mp_isspace]
  loop_run
  loop_rule (rf := fun n => rmpv_misc.bstr.bstr_strip_loop (s_str.drop y) n)
    (inv := fun (_ : PUnit) m' (n : Aeneas.Std.Usize) => ∃ d0 d, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push (Equiv.kill { data := d, align := 8, kind := .stack }) } ∧ d0.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d0⟩ 0 = .ok (.obj h_str_b (h_str_o + y.val)) ∧ Achates.Agg.get Achates.U64 ⟨d0⟩ 8 = .ok (Achates.UInt.ofNat 64 n.val) ∧ y.val + n.val ≤ s_str.val.length)
    (post := fun (_ : PUnit) m' (n : Aeneas.Std.Usize) => ∃ d0 d, m' = { m with blocks := (m.blocks.push { data := d0, align := 8, kind := .stack }).push (Equiv.kill { data := d, align := 8, kind := .stack }) } ∧ d0.size = 16 ∧ Achates.Agg.get Achates.Ptr ⟨d0⟩ 0 = .ok (.obj h_str_b (h_str_o + y.val)) ∧ Achates.Agg.get Achates.U64 ⟨d0⟩ 8 = .ok (Achates.UInt.ofNat 64 n.val) ∧ y.val + n.val ≤ s_str.val.length)
    (measure := fun n => n.val) (start := Aeneas.Std.Slice.len (s_str.drop y))
    (eq := rmpv_misc.bstr.bstr_strip_loop.eq_1) (out := z) [Misc.Misc.Bstr_c.bstr_lstrip, Misc.Misc.Bstr_c.bstr_strip, Misc.Misc.Ctype_h.mp_isspace, rmpv_misc.bstr.bstr_lstrip, rmpv_misc.bstr.bstr_strip, rmpv_misc.ctype.mp_isspace]
  loop_run
#print axioms Equiv.Gen.bstr_strip
end Equiv.Gen
