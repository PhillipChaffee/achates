import Equiv.BstrRef
import Equiv.Struct

/-!
# An integer the C side only writes, through a pointer that may be NULL

`mp_guess_lang_from_filename(bstr name, int *lang_start, enum track_flags
*flags)` tests each pointer and writes an integer there where it is not
NULL; the port returns the integers. Before the call the pointer is NULL or
points to bytes the C side may write (`IntSlot`), whatever they hold; after
it, a pointer that is not NULL points to the port's integer (`IntOutIs`).
-/

namespace Equiv
open Achates

/-- `p` is NULL, or points to `n` bytes the C side may write an integer of
that size into: in a live block it may write, aligned as the integer. -/
def IntSlot (m : Mem) (p : Ptr) (n : Nat) : Prop :=
  p = .null ∨ ∃ b o, p = .obj b o ∧ AccessOk m b o n n true

/-- Where `p` is not NULL, it points to the integer `x`. -/
def IntOutIs (m : Mem) (p : Ptr) (α : Type) [CVal α] (x : α) : Prop :=
  p ≠ .null → FieldIs m p 0 α x

theorem intOutIs_null (m : Mem) (α : Type) [CVal α] (x : α) : IntOutIs m .null α x :=
  fun h => absurd rfl h

end Equiv
