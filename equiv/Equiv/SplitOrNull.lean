import Equiv.LocalSlot
import Equiv.NullBstr
/-!
# A first part returned and the rest written, or `(bstr){0}` and no write

Some C functions split a `bstr`: they return its first part and write the
rest through a pointer, and where there is no first part they return
`(bstr){0}` and leave the pointer's bytes alone (`bstr_split_utf8`, where
the bytes decode to no code point). The port returns both parts, and gives
back the slice it took as the rest where there is no first part.

`SplitOrNull` is the relation of the two: the caller of the C side knows
from the result's `start` (NULL or not) which of the two cases it is in.
The generator states it (`src/equiv/bstrref.rs`) where each `return`
before the store is of `(bstr){0}`, and none after it is.
-/
open Achates
namespace Equiv

/-- What a function that splits the bytes of `s` leaves: `r` is a view of
the first part `y1`, and the 16 bytes at `p` hold the rest `y2`; or `r` is
`(bstr){0}`, `y1` is empty, no block of the caller's changed, and the port
gives back `s` itself. -/
def SplitOrNull (m m' : Mem) (p : Ptr) (r : Agg) (y1 y2 s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Prop :=
  (IsBstr m' r y1 ∧ BstrIn m' p y2) ∨ (NullBstr r y1 ∧ Unchanged m m' ∧ y2 = s)

section
variable {m : Mem} {rs : List (Ptr × Nat)} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
  {x : Except Err (Agg × Mem)}
  {r : Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Slice Aeneas.Std.U8)}

/-- The statement, where the function returned a first part: a view, and a
`struct bstr` written, as the other functions that split a `bstr` leave. -/
theorem agree_split_view
    (h : Agree (fun r m' y => UnchangedIn m m' rs ∧ IsBstr m' r y.1 ∧ BstrIn m' p y.2) x r) :
    Agree (fun r m' y => UnchangedIn m m' rs ∧ SplitOrNull m m' p r y.1 y.2 s) x r :=
  agree_mono h fun _ _ _ h => ⟨h.1, .inl h.2⟩

/-- The statement, where the function returned `(bstr){0}`. -/
theorem agree_split_null
    (h : Agree (fun r m' y => Unchanged m m' ∧ NullBstr r y.1 ∧ y.2 = s) x r) :
    Agree (fun r m' y => UnchangedIn m m' rs ∧ SplitOrNull m m' p r y.1 y.2 s) x r :=
  agree_mono h fun _ _ _ h => ⟨unchangedIn_of_unchanged h.1 _, .inr ⟨h.2.1, h.1, h.2.2⟩⟩

end

end Equiv
