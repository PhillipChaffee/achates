import Equiv.Struct
/-!
An array of pointers to records that a C record holds with its count,
against the port's vector of the records' Rust structs: `stream_concat.c`'s
`struct stream **streams` and `int num_streams` against `Vec<Stream>`. The
relation of the array names the relation of one record, which the module
of the relations defines (`Rel_stream`), and holds of it at each place.
-/

namespace Equiv
open Achates

/-- The pointer at byte `oa` of the record at `p` points to an array of
`l.length` pointers, the `int` at byte `on` holds that length, and the
pointer at place `i` of the array points to a record that `R` relates to
`l[i]`. An `int` holds the length, so the list is shorter than 2^31. -/
def PtrArray {α : Type} (R : Mem → Ptr → α → Prop) (m : Mem) (p : Ptr) (oa on : Int)
    (l : List α) : Prop :=
  l.length < 2 ^ 31 ∧ FieldIs m p on I32 ⟨BitVec.ofNat 32 l.length⟩ ∧
  ∃ a, FieldIs m p oa Ptr a ∧
    ∀ i (h : i < l.length), ∃ q, FieldIs m a (8 * i) Ptr q ∧ R m q l[i]

end Equiv
