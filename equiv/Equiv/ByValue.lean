import Equiv.Struct
/-!
# A struct the C side returns by value

`mp_rand_seed` returns an `mp_rand_state`, not a pointer to one: the C
side's result is the struct's bytes (`Achates.Agg`), which it loads from a
local before the local ends. The relation of such a result
(`src/equiv/byvalue.rs`) is the one the struct has in memory, member by
member, read in those bytes: `ValueIs` where the struct in memory has
`FieldIs`.

A member of the loaded value is what a load of the member gives
(`valueIs_loaded`), so the steps for members in memory do for it.
-/
open Achates
namespace Equiv

/-- The member of type `α` at byte `o` of the struct whose bytes are `a`
is `x`. -/
def ValueIs (a : Agg) (o : Nat) (α : Type) [CVal α] (x : α) : Prop := Agg.get α a o = .ok x

/-- A member of a struct of `n` bytes loaded whole from byte `o` of block
`b`: the value a load of the member gives. -/
theorem valueIs_loaded {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o : Int} {n k : Nat} {x : α}
    (h0 : 0 ≤ o) (hk : k + CVal.size α ≤ n)
    (h : (Mem.load α (.obj b (o + k))).run m = .ok (x, m')) :
    ValueIs ⟨bytesAt m b o n⟩ k α x := by
  show CVal.decode (α := α) ((bytesAt m b o n).extract k (k + CVal.size α)) = .ok x
  rw [extract_bytesAt m b o n k (k + CVal.size α) h0 (Nat.le_add_right _ _) hk,
    Nat.add_sub_cancel_left]
  exact decode_of_run_load h

/-- `valueIs_loaded` for a member of the struct at `p`, as a contract's
postcondition gives it. -/
theorem valueIs_field {α : Type} [CVal α] {m : Mem} {b : Nat} {o : Int} {n k : Nat} {x : α}
    (h0 : 0 ≤ o) (hk : k + CVal.size α ≤ n) (h : FieldIs m (.obj b o) k α x) :
    ValueIs ⟨bytesAt m b o n⟩ k α x := by
  obtain ⟨q, h1, h2⟩ := h
  rw [run_add_if] at h1
  split at h1
  · simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at h1
    subst h1
    refine valueIs_loaded h0 hk ?_
    simpa using h2
  · cases h1

end Equiv
