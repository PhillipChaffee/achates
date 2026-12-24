import Equiv.ArrayMember
import Equiv.ByValue
/-!
# A loop with a literal number of passes

`mp_rand_seed` fills the elements 1 to 3 of its state in a loop, and the
port in a loop function of its own. The number of passes is a literal on
both sides, so the theorem unrolls the two loops instead of finding an
invariant (`src/equiv/sides/passes.rs`):

* the C side's fuel is taken to be more than the passes by a literal
  (`equal_shift`), and each unit of that surplus unrolls one pass
  (`forIn_fuel_succ`);
* the port's loop function is unrolled where its index is a literal: the
  script gives its equation at one (`UScalar.ofNatCore k _`), and the sum
  and the test of the index are computed (`usize_lit_succ`,
  `usize_lit_lt`), so the next call has a literal, too.
-/
open Achates
namespace Equiv

/-- A theorem about the C side at `k` more fuel than it is given is one
about the C side. -/
theorem equal_shift {α β : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (k : Nat) (h : Equal R (fun n => c (n + k)) m r) : Equal R c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + k, fun fuel hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + k := ⟨fuel - k, by omega⟩
  exact hn j (by omega)

/-- One pass of a C loop that has fuel left. -/
theorem forIn_fuel_succ {β : Type} (n : Nat) (b : β) (f : Unit → β → M (ForInStep β)) :
    forIn (Fuel.mk (n + 1)) b f = (f () b >>= fun r => match r with
      | .done b => pure b
      | .yield b => forIn (Fuel.mk n) b f) := rfl

theorem pow32_le : 2 ^ 32 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by decide) (by
    show 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega)

/-- `i + 1` at a literal index of the port's. -/
theorem usize_lit_succ {k : Nat} {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    (h : k + 1 < 2 ^ 32) :
    ((Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize) + 1#usize : Aeneas.Std.Result _) =
      .ok (Aeneas.Std.UScalar.ofNatCore (k + 1) (Nat.lt_of_lt_of_le h pow32_le)) := by
  have hv : (Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize).val = k :=
    Aeneas.Std.UScalar.ofNatCore_val_eq hk
  rw [Loop.usize_succ _ (by rw [hv]; exact Nat.lt_of_lt_of_le h pow32_le)]
  congr 1
  apply Aeneas.Std.UScalar.eq_of_val_eq
  rw [Aeneas.Std.UScalar.ofNatCore_val_eq, Aeneas.Std.UScalar.ofNatCore_val_eq, hv]

/-- The port's test of a literal index against a literal bound. -/
theorem usize_lit_lt {j k : Nat} {hj : j < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits} :
    ((Aeneas.Std.UScalar.ofNatCore j hj : Aeneas.Std.Usize) <
      (Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize)) ↔ j < k := by
  rw [Aeneas.Std.UScalar.lt_equiv, Aeneas.Std.UScalar.ofNatCore_val_eq,
    Aeneas.Std.UScalar.ofNatCore_val_eq]

end Equiv
