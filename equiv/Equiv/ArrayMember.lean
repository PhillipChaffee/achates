import Equiv.Locals
import Equiv.Struct
/-!
# A member that is an array of integers

`mp_rand_state` keeps its state in `uint64_t v[4]`, and the port in
`[u64; 4]`. The relation of such a member is one `FieldIs` for each element
(`src/equiv/arrays.rs`): the C side reads and writes the element at its own
byte of the struct, as it does a member of its own, and the port's element
is `elt a k`, for `k` a literal.

The port reads and writes an element with `Array.index_usize` and
`Array.update`, which fail past the array's end. Where the index and the
length are literals, the two lemmas on them give the element (`elt`) and
the array with it replaced (`put`), and `elt_put_same` and `elt_put_other`
read an element of that array: the relation at the end is then about the values the two sides
computed.
-/
open Achates
namespace Equiv

section
variable {α : Type} [Inhabited α]

/-- The `k`th element of a Rust array, or any value of its type where the
array has no such element. -/
def elt {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) (k : Nat) : α := a.val.getD k default

/-- The array with its `k`th element replaced by `x`. -/
def put {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) (k : Nat) (x : α) :
    Aeneas.Std.Array α n :=
  .from (a.val.set k x) (by rw [List.length_set]; exact a.property)

theorem put_val {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) (k : Nat) (x : α) :
    (put a k x).val = a.val.set k x := by
  simp only [put, Aeneas.Std.Array.from_val]

/-- The port's read of an element the array has. -/
theorem index_usize_elt {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) (i : Aeneas.Std.Usize)
    (h : i.val < n.val) : Aeneas.Std.Array.index_usize a i = .ok (elt a i.val) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  simp only [elt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The port's write of an element the array has. -/
theorem update_put {n : Aeneas.Std.Usize} (a : Aeneas.Std.Array α n) (i : Aeneas.Std.Usize)
    (x : α) (h : i.val < n.val) : Aeneas.Std.Array.update a i x = .ok (put a i.val x) := by
  have hi : i.val < a.val.length := by rw [a.property]; exact h
  unfold Aeneas.Std.Array.update
  rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  rfl

/-- `index_usize_elt` at a literal index of an array of a literal length.
Taken before the index's own rewriting (`↓`), which would write it as a bit
vector of the platform's width.

That the index is below the length is an instance, `NeZero (n - k)`, which
Lean finds for two literals by computing the difference. A hypothesis
`k < n` would be for the simplifier to prove with the lemmas it was given,
and none of the tier's is about the order of two numbers: the lemma would
never apply. -/
@[equiv_unfold ↓] theorem index_usize_lit {n k : Nat} {hn : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    (a : Aeneas.Std.Array α (Aeneas.Std.UScalar.ofNatCore n hn)) [h : NeZero (n - k)] :
    Aeneas.Std.Array.index_usize a (Aeneas.Std.UScalar.ofNatCore k hk) = .ok (elt a k) := by
  have hkn : k < n := by have := h.out; omega
  have := index_usize_elt a (Aeneas.Std.UScalar.ofNatCore k hk)
    (by rw [Aeneas.Std.UScalar.ofNatCore_val_eq, Aeneas.Std.UScalar.ofNatCore_val_eq]; exact hkn)
  rwa [Aeneas.Std.UScalar.ofNatCore_val_eq] at this

/-- `update_put` at a literal index of an array of a literal length. -/
@[equiv_unfold ↓] theorem update_lit {n k : Nat} {hn : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    {hk : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    (a : Aeneas.Std.Array α (Aeneas.Std.UScalar.ofNatCore n hn)) (x : α) [h : NeZero (n - k)] :
    Aeneas.Std.Array.update a (Aeneas.Std.UScalar.ofNatCore k hk) x = .ok (put a k x) := by
  have hkn : k < n := by have := h.out; omega
  have := update_put a (Aeneas.Std.UScalar.ofNatCore k hk) x
    (by rw [Aeneas.Std.UScalar.ofNatCore_val_eq, Aeneas.Std.UScalar.ofNatCore_val_eq]; exact hkn)
  rwa [Aeneas.Std.UScalar.ofNatCore_val_eq] at this

/-- The element of an array that was replaced. -/
@[equiv_unfold] theorem elt_put_same {n k : Nat} {hn : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    (a : Aeneas.Std.Array α (Aeneas.Std.UScalar.ofNatCore n hn)) (x : α) [h : NeZero (n - k)] :
    elt (put a k x) k = x := by
  have hl : k < a.val.length := by
    rw [a.property, Aeneas.Std.UScalar.ofNatCore_val_eq]; have := h.out; omega
  simp only [elt, put_val, List.getD_eq_getElem?_getD, List.getElem?_set, hl, if_true,
    Option.getD_some]

/-- Another element of an array one of whose elements was replaced: the
two places differ, an instance as the bound above is. -/
@[equiv_unfold] theorem elt_put_other {n i k : Nat} {hn : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits}
    (a : Aeneas.Std.Array α (Aeneas.Std.UScalar.ofNatCore n hn)) (x : α)
    [h : NeZero ((i - k) + (k - i))] : elt (put a i x) k = elt a k := by
  have hne : i ≠ k := by have := h.out; omega
  simp only [elt, put_val, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

end

end Equiv
