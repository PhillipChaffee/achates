import Equiv.ArrayMember
import Equiv.ByValue
import Equiv.LoopTactic
/-!
# A loop with a literal number of passes

`mp_rand_seed` fills the elements 1 to 3 of its state in a loop, and the
port in a loop function of its own. The number of passes is a literal on
both sides, so the theorem unrolls the two loops instead of finding an
invariant (`src/equiv/sides/passes.rs`):

* the C side's fuel is taken to be more than the passes by a literal
  (`equal_shift`), and each unit of that surplus unrolls one pass
  (`forIn_fuel_succ`);
* the port's loop function is computed first, apart from the theorem's
  goal: the script takes the equation of the function that calls it
  (`h_passes`) and rewrites it with the loop's equation at each index the
  loop takes. The sum and the test of the index are computed
  (`usize_lit_succ`, `usize_lit_lt`, `Nat.reduceAdd`, `Nat.reduceLT`), so
  the next call has a literal, too;
* that equation is kept where the tier's rewriting does not use it
  (`Passes.Later`) until the C side has run: the values a pass computes
  are large, and each step of the tier would walk them. The tier's last
  step (`passes_unroll`) then rewrites the port's call with it.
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

/-- `i + 1` at a literal index of the port's. That the sum is below
`2 ^ 32` is an instance, which Lean finds for a literal by computing the
difference: the simplifier could not prove a hypothesis `k + 1 < 2 ^ 32`
with the lemmas it is given, and the lemma would never apply
(`index_usize_lit` in `Equiv/ArrayMember.lean` is the same). `2 ^ 32` is
written out, 4294967296: the search for an instance computes a difference
of two numerals and not a power. The script gives the lemma before the
sum's own rewriting (`↓`), which would write the sum as a bit vector of
the platform's width. -/
theorem usize_lit_succ {k : Nat} {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    [h : NeZero (4294967296 - (k + 1))] :
    ((Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize) + 1#usize : Aeneas.Std.Result _) =
      .ok (Aeneas.Std.UScalar.ofNatCore (k + 1)
        (Nat.lt_of_lt_of_le (by have := h.out; omega) pow32_le)) := by
  have hlt : k + 1 < 2 ^ 32 := by have := h.out; omega
  have hv : (Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize).val = k :=
    Aeneas.Std.UScalar.ofNatCore_val_eq hk
  rw [Loop.usize_succ _ (by rw [hv]; exact Nat.lt_of_lt_of_le hlt pow32_le)]
  congr 1

/-- The port's test of a literal index against a literal bound. -/
theorem usize_lit_lt {j k : Nat} {hj : j < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits} :
    ((Aeneas.Std.UScalar.ofNatCore j hj : Aeneas.Std.Usize) <
      (Aeneas.Std.UScalar.ofNatCore k hk : Aeneas.Std.Usize)) ↔ j < k := by
  rw [Aeneas.Std.UScalar.lt_equiv, Aeneas.Std.UScalar.ofNatCore_val_eq,
    Aeneas.Std.UScalar.ofNatCore_val_eq]

/-- A fact the tier's rewriting is not to use yet. -/
def Passes.Later (p : Prop) : Prop := p

theorem Passes.later {p : Prop} (h : p) : Passes.Later p := h

theorem Passes.Later.out {p : Prop} (h : Passes.Later p) : p := h

end Equiv

/-- The port's loop, computed: the equation `h_passes` of the function
that calls it, where no other step of the tier is left. The first of two
alternatives, so that it only fails where the tier runs its last step with
error recovery. -/
macro "passes_unroll" : tactic => do
  let h := Lean.mkIdent `h_passes
  `(tactic| first
    | simp only [Equiv.Passes.Later.out $h]
    | fail "passes_unroll: no loop of the port's to compute")

macro_rules | `(tactic| struct_step) => `(tactic| passes_unroll)
