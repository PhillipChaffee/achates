import Equiv.Alloc
import Equiv.LoopTactic
/-!
The allocation tier after a loop: a theorem whose C side takes a talloc
parent and loops runs the loop rule first (`loop_rule`, with the
invariant the generator writes), then `alloc_rest` from where the loop
ends, as `equiv_alloc` runs from the start.

* `cut_append_nul`: `talloc_strndup` of a C string's bytes and its NUL
  copies what the port's `strndup` of the bytes copies.
* `toNat_of_eq`: an `int` counter whose value is a `usize` count, passed
  as a `size_t` (`col_dup`'s `length`).
-/
open Achates
namespace Equiv

/-- At most `n` bytes up to the first NUL, of bytes and then a NUL: the
same as of the bytes alone. -/
theorem cut_append_nul (s : List Aeneas.Std.U8) (n : Nat) :
    cut (s ++ [⟨0⟩]) n = cut s n := by
  unfold cut
  by_cases h : n ≤ s.length
  · rw [List.take_append_of_le_length h]
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega),
      List.takeWhile_append]
    split
    · rename_i hl
      have he : List.takeWhile (fun x => x != 0#u8) s = s :=
        (List.takeWhile_prefix _).eq_of_length hl
      have h0 : List.takeWhile (fun x => x != 0#u8) [(⟨0⟩ : Aeneas.Std.U8)] = [] := rfl
      rw [h0, he, List.append_nil]
    · rfl

/-- An `int` whose value is the count `n`, as a natural number. -/
theorem toNat_of_eq {j : Aeneas.Std.I32} {n : Nat} (h : j.val = (n : Int)) : j.val.toNat = n := by
  rw [h, Int.toNat_natCast]

end Equiv

/-- The allocation tier from where a loop ends (`equiv_alloc` after its
`tier2_intro`): the steps, the C side's count normalized to the port's
(`toNat_of_eq` by the loop's postcondition, `cut_append_nul`), the
allocation's leaves and tier 2's closers. -/
macro "alloc_rest" : tactic => `(tactic| (
    try simp only [] at *
    repeat' (sym_running; first | sym_step_rg | alloc_step)
    all_goals try simp (disch := assumption) only [Equiv.toNat_of_eq, Equiv.cut_append_nul]
    all_goals try simp (disch := alloc_omega) only [Equiv.uofNat_toNat_lt]
    all_goals try alloc_leaf
    all_goals try (first | leaf_same | leaf_view | leaf_any)
    all_goals try simp only [Equiv.drop_val]
    all_goals try off_canon
    leaf_close
    all_goals off_arith))
