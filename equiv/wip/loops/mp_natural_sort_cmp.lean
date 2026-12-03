import Equiv.Tactic
import Equiv.Lemmas
import Equiv.Tables
import Equiv.LoopTactic
import Misc
import MiscRec

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 8000000 in
theorem mp_natural_sort_cmp (m : Achates.Mem) (name1 : Achates.Ptr) (s_name1 : Aeneas.Std.Slice Aeneas.Std.U8) (h_name1 : Equiv.IsCStr m name1 s_name1) (name2 : Achates.Ptr) (s_name2 : Aeneas.Std.Slice Aeneas.Std.U8) (h_name2 : Equiv.IsCStr m name2 s_name2) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Natural_sort_c.mp_natural_sort_cmp fuel name1 name2) m
      (rmpv_misc.natural_sort.mp_natural_sort_cmp s_name1 s_name2) := by
  have h_mp_isdigit : ∀ (m : Achates.Mem) (c : Achates.I8), Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ r = Equiv.ofBool y) (fun fuel => Misc.Misc.Ctype_h.mp_isdigit fuel c) m (rmpv_misc.ctype.mp_isdigit (Equiv.charU8 c)) := by
    intro m c
    equiv_tier1 [Misc.Misc.Ctype_h.mp_isdigit, rmpv_misc.ctype.mp_isdigit]
  have h_mp_tolower : ∀ (m : Achates.Mem) (c : Achates.I8), Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.charU8 r)) (fun fuel => Misc.Misc.Ctype_h.mp_tolower fuel c) m (rmpv_misc.ctype.mp_tolower (Equiv.charU8 c)) := by
    intro m c
    equiv_tier1 [Misc.Misc.Ctype_h.mp_isupper, Misc.Misc.Ctype_h.mp_tolower, rmpv_misc.ctype.mp_isupper, rmpv_misc.ctype.mp_tolower]
  have h_mp_isdigit_nul : rmpv_misc.ctype.mp_isdigit 0#u8 = .ok false := by
    simp [rmpv_misc.ctype.mp_isdigit]
  have h_mp_isdigit_ascii : ∀ c, rmpv_misc.ctype.mp_isdigit c = .ok true → c.val < 128 := by
    intro c h
    simp only [rmpv_misc.ctype.mp_isdigit] at h
    repeat' (split at h)
    all_goals (try simp at h)
    all_goals (try scalar_tac)
  cstr_cases h_name1
  cstr_cases h_name2
  loop_intro [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros] (s_name1.val.length + s_name2.val.length + 1)
  loop_run
  loop_nest (rf := fun (s : Aeneas.Std.Usize × Aeneas.Std.Usize) => rmpv_misc.natural_sort.mp_natural_sort_cmp_loop s_name1 s_name2 s.1 s.2)
    (inv := fun (b : Option Achates.I32 × Achates.Ptr × Achates.Ptr) m' ((i1, i2) : Aeneas.Std.Usize × Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ b = (none, Achates.Ptr.obj h_name1_b (h_name1_o + ((i1.val : Nat) : Int)), Achates.Ptr.obj h_name2_b (h_name2_o + ((i2.val : Nat) : Int))) ∧ i1.val ≤ s_name1.val.length ∧ i2.val ≤ s_name2.val.length)
    (post := fun (b : Option Achates.I32 × Achates.Ptr × Achates.Ptr) m' (y : Aeneas.Std.I32) => ∃ (i1 i2 : Aeneas.Std.Usize) (r : Option Achates.I32), Equiv.Unchanged m m' ∧ b = (r, Achates.Ptr.obj h_name1_b (h_name1_o + ((i1.val : Nat) : Int)), Achates.Ptr.obj h_name2_b (h_name2_o + ((i2.val : Nat) : Int))) ∧ i1.val ≤ s_name1.val.length ∧ i2.val ≤ s_name2.val.length ∧ (r = some (Equiv.Loop.cI32 y) ∨ (r = none ∧ y = (if (Equiv.Loop.cat s_name2.val i2.val != 0#u8) = true then (-1)#i32 else if (Equiv.Loop.cat s_name1.val i1.val != 0#u8) = true then 1#i32 else 0#i32))))
    (measure := fun s => s_name1.val.length - s.1.val) (start := (0#usize, 0#usize))
    (eq := rmpv_misc.natural_sort.mp_natural_sort_cmp_loop.eq_1) (names := i1 i2) (out := y) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_rule (rf := fun (i : Aeneas.Std.Usize) => rmpv_misc.natural_sort.skip_zeros_loop s_name1 i)
    (inv := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name1_b (h_name1_o + ((i.val : Nat) : Int)) ∧ i1.val ≤ i.val ∧ i.val ≤ s_name1.val.length)
    (post := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name1_b (h_name1_o + ((i.val : Nat) : Int)) ∧ i1.val ≤ i.val ∧ i.val ≤ s_name1.val.length)
    (measure := fun i => s_name1.val.length - i.val) (start := i1)
    (eq := rmpv_misc.natural_sort.skip_zeros_loop.eq_1) (out := i11) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_rule (rf := fun (i : Aeneas.Std.Usize) => rmpv_misc.natural_sort.skip_zeros_loop s_name2 i)
    (inv := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name2_b (h_name2_o + ((i.val : Nat) : Int)) ∧ i2.val ≤ i.val ∧ i.val ≤ s_name2.val.length)
    (post := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name2_b (h_name2_o + ((i.val : Nat) : Int)) ∧ i2.val ≤ i.val ∧ i.val ≤ s_name2.val.length)
    (measure := fun i => s_name2.val.length - i.val) (start := i2)
    (eq := rmpv_misc.natural_sort.skip_zeros_loop.eq_1) (out := i21) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_rule (rf := fun (i : Aeneas.Std.Usize) => rmpv_misc.natural_sort.skip_digits_loop s_name1 i)
    (inv := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name1_b (h_name1_o + ((i.val : Nat) : Int)) ∧ i11.val ≤ i.val ∧ i.val ≤ s_name1.val.length ∧ (∀ k, i11.val ≤ k → k < i.val → rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name1.val k) = .ok true))
    (post := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name1_b (h_name1_o + ((i.val : Nat) : Int)) ∧ i11.val ≤ i.val ∧ i.val ≤ s_name1.val.length ∧ (∀ k, i11.val ≤ k → k < i.val → rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name1.val k) = .ok true) ∧ rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name1.val i.val) = .ok false)
    (measure := fun i => s_name1.val.length - i.val) (start := i11)
    (eq := rmpv_misc.natural_sort.skip_digits_loop.eq_1) (out := end1) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_rule (rf := fun (i : Aeneas.Std.Usize) => rmpv_misc.natural_sort.skip_digits_loop s_name2 i)
    (inv := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name2_b (h_name2_o + ((i.val : Nat) : Int)) ∧ i21.val ≤ i.val ∧ i.val ≤ s_name2.val.length ∧ (∀ k, i21.val ≤ k → k < i.val → rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name2.val k) = .ok true))
    (post := fun (p : Achates.Ptr) m' (i : Aeneas.Std.Usize) => Equiv.Unchanged m m' ∧ p = Achates.Ptr.obj h_name2_b (h_name2_o + ((i.val : Nat) : Int)) ∧ i21.val ≤ i.val ∧ i.val ≤ s_name2.val.length ∧ (∀ k, i21.val ≤ k → k < i.val → rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name2.val k) = .ok true) ∧ rmpv_misc.ctype.mp_isdigit (Equiv.Loop.cat s_name2.val i.val) = .ok false)
    (measure := fun i => s_name2.val.length - i.val) (start := i21)
    (eq := rmpv_misc.natural_sort.skip_digits_loop.eq_1) (out := end2) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_run
  loop_rule (rf := fun (s : Aeneas.Std.Usize × Aeneas.Std.Usize × Aeneas.Std.I32) => rmpv_misc.natural_sort.cmp_digit_runs_loop s_name1 end1 s_name2 s.1 s.2.1 s.2.2)
    (inv := fun (b : Option Achates.I32 × Achates.Ptr × Achates.Ptr) m' ((j1, j2, ret) : Aeneas.Std.Usize × Aeneas.Std.Usize × Aeneas.Std.I32) => Equiv.Unchanged m m' ∧ b = (none, Achates.Ptr.obj h_name1_b (h_name1_o + ((j1.val : Nat) : Int)), Achates.Ptr.obj h_name2_b (h_name2_o + ((j2.val : Nat) : Int))) ∧ ret = 0#i32 ∧ i11.val ≤ j1.val ∧ j1.val ≤ end1.val ∧ j2.val + i11.val = j1.val + i21.val)
    (post := fun (b : Option Achates.I32 × Achates.Ptr × Achates.Ptr) m' (ret : Aeneas.Std.I32) => ∃ (j1 j2 : Aeneas.Std.Usize) (r : Option Achates.I32), Equiv.Unchanged m m' ∧ b = (r, Achates.Ptr.obj h_name1_b (h_name1_o + ((j1.val : Nat) : Int)), Achates.Ptr.obj h_name2_b (h_name2_o + ((j2.val : Nat) : Int))) ∧ j1.val ≤ s_name1.val.length ∧ j2.val ≤ s_name2.val.length ∧ ((r = some (Equiv.Loop.cI32 ret) ∧ ret ≠ 0#i32) ∨ (r = none ∧ ret = 0#i32 ∧ j1.val = end1.val ∧ j2.val = end2.val)))
    (measure := fun s => end1.val - s.1.val) (start := (i11, i21, 0#i32))
    (eq := rmpv_misc.natural_sort.cmp_digit_runs_loop.eq_1) (out := ret) [Misc.Misc.Natural_sort_c.mp_natural_sort_cmp, rmpv_misc.natural_sort.cmp_digit_runs, rmpv_misc.natural_sort.mp_natural_sort_cmp, rmpv_misc.natural_sort.skip_digits, rmpv_misc.natural_sort.skip_zeros]
  loop_run
#print axioms Equiv.Gen.mp_natural_sort_cmp
end Equiv.Gen
