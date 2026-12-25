import Equiv.LocalSlot
import Equiv.NullView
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

A leaf of such a function is one of the two cases: `slot_leaf` tries the
view (`agree_split_view`) and then `(bstr){0}` (`split_null_leaf`) before
its other alternatives, in the files that import this module.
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
  agree_mono h fun _ _ _ h => ⟨⟨h.1.1, fun i hi => ⟨_, h.1.2.1 i hi, rfl, rfl, fun _ _ => rfl⟩,
    h.1.2.2⟩, .inr ⟨h.2.1, h.1, h.2.2⟩⟩

end

end Equiv

/-- The leaf where the C side returned `(bstr){0}` and wrote nothing
through the pointer: a frame that leaves no byte out, the literal the C
side returns against the port's empty slice, and the port's own slice
given back. Fails at once where the goal is no `SplitOrNull`. -/
macro "split_null_leaf" : tactic => `(tactic| (
  refine Equiv.agree_split_null ?_
  simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
  refine And.intro ?_ (And.intro ?_ ?_)
  · first
    | assumption
    | slot_pop
    | loop_frame
  · exact Equiv.nullBstr_mk (by
      simp only [Aeneas.Std.Slice.from_val, List.take_zero, List.slice, Nat.sub_zero,
        List.drop_zero])
  · first
    | rfl
    | assumption))

macro_rules | `(tactic| slot_leaf) => `(tactic| split_null_leaf)
macro_rules
  | `(tactic| slot_leaf) => `(tactic| (refine Equiv.agree_split_view ?_
                                       slot_leaf))

/-- A local the caller made is 16 bytes a callee may fill, where no call
came before this one: the memory is the caller's with its locals pushed,
and the block is one of them (`bstr_split_utf8`'s `rest`, the second of
three). `Equiv/LocalSlot.lean` has the rule for a memory an earlier call
left. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      target_is Equiv.BstrSlot
      refine Equiv.BstrSlot.of_unchanged (Equiv.unchanged_refl _) ?_
      simp only [Array.getElem?_push, Array.size_push]
      simp
      done))
