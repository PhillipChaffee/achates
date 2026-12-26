import Equiv.BstrRef
import Equiv.Struct

/-!
# An array of pointers into a string

`parse_line (char **ptr, char *cols[7])` stores through `cols` the places
in the string at `*ptr` where its columns start. The port holds the array
as offsets into the string's bytes, and gives it back. A caller does not
fill the array first, so what a statement asks of it is only that the
bytes are there to write.
-/

namespace Equiv
open Achates

/-- `n` pointers at `p` the C side may write. -/
def PtrSlots (m : Mem) (p : Ptr) (n : Nat) : Prop :=
  ∃ b o, p = .obj b o ∧ AccessOk m b o (8 * n) 8 true

/-- What the call leaves in the array `p`, for the array `x` the port was
given and the array `y` it gives back: each entry points as far into the
string at `q` as the port's entry says; or the port's entry is the one it
was given, and a pointer that was there is still there. The port gives the
same answer for each `x`, so an entry that differs from some `x` is one the
C side wrote. -/
def ColumnsAre (m m' : Mem) (p : Ptr) (b : Nat) (o : Int) (x y : List Aeneas.Std.Usize) : Prop :=
  ∀ (i : Nat) (u v : Aeneas.Std.Usize), x[i]? = some u → y[i]? = some v →
    FieldIs m' p ((8 * i : Nat) : Int) Ptr (.obj b (o + (v.val : Int))) ∨
      (v = u ∧ ∀ q, FieldIs m p ((8 * i : Nat) : Int) Ptr q →
        FieldIs m' p ((8 * i : Nat) : Int) Ptr q)

end Equiv
