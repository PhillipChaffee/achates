import CommonRec.RmpvCommon
import Equiv.Write
import Equiv.Tags
/-!
# `qsort` of an array of pointers

`qsort(base, n, 8, compar)` of glibc 2.39 is a merge sort that halves the
array from the top (`stdlib/qsort.c`). The port has the same sort
(`rmpv_common::clib::qsort`), which calls its comparison on the same pairs in
the same order. The C standard fixes the result only where the comparison is an
order. The contract here is glibc's: the array is left as the port's sort
leaves its own, whatever the comparison says of each pair.

C's comparison is a function of the selection (`cmp`), which the C model passes
by its name. `qsort` gives it two places of the array, where a pointer of the
array stands, as the C standard says (7.22.5). What the contract asks of it:
on any two places, in any memory that differs from the caller's only in the
array, it returns what the port's returns and writes nothing. Where it is
undefined as soon as one element takes part, the sort of two elements or more
is undefined too: each element takes part at least once.

An array of more than 1024 bytes is sorted with a buffer from `malloc`. Where
that fails glibc sorts in another way. The contract leaves that out, as the C
model has no allocation that fails.

`docs/research/contract-check/qsort_check.rs` checks the contract on the
compiled library.
-/

namespace Equiv.Contract
open Achates

/-- `m1` is `m` with the pointers `ps` in the array at the start of block `a`,
and no other byte changed. -/
def Arranged (m : Mem) (a : Nat) (ps : List Ptr) (m1 : Mem) : Prop :=
  ∃ bs : Array MByte, bs.size = 8 * ps.length ∧ m1 = wr m a (0 : Nat) bs ∧
    ∀ (i : Nat) (p : Ptr), ps[i]? = some p → (Mem.load Ptr (.obj a ((8 * i : Nat) : Int))).run m1 = .ok (p, m1)

/-- The comparison `cmp` of `s` at one place with `t` at another, in every
memory in which the array at block `a` holds some of the elements `base`. -/
def Compares {T : Type} (cmp : Nat → Ptr → Ptr → M I32) (m : Mem) (a : Nat) (enc : T → Ptr) (base : List T) (s t : T)
    (Q : Mem → Except Err (I32 × Mem) → Prop) : Prop :=
  ∀ (es : List T) (m1 : Mem), es.length = base.length → (∀ x ∈ es, x ∈ base) → Arranged m a (es.map enc) m1 →
    ∀ i j : Nat, i ≠ j → es[i]? = some s → es[j]? = some t →
      ∃ f, ∀ fuel, f ≤ fuel → Q m1 ((cmp fuel (.obj a ((8 * i : Nat) : Int)) (.obj a ((8 * j : Nat) : Int))).run m1)

/-- The comparison returns `v` and writes nothing. -/
def Says (v : Aeneas.Std.I32) (m1 : Mem) (o : Except Err (I32 × Mem)) : Prop := ∃ r : I32, o = .ok (r, m1) ∧ r.toInt = v.val
/-- The comparison is undefined. -/
def Undefined (_ : Mem) (o : Except Err (I32 × Mem)) : Prop := ∃ s, o = .error (.ub s)

/-- `qsort` of pointers with the comparison `cmp`, which C names `called`, and
the port's sort. -/
def qsort (called : String) (cmp : Nat → Ptr → Ptr → M I32) (call : Ptr → U64 → U64 → Ptr → M Unit)
    (sort : {T C : Type} → Aeneas.Std.core.marker.Copy T → rmpv_common.clib.Compar C T → Aeneas.Std.Slice T → C →
      Aeneas.Std.Result (Aeneas.Std.Slice T)) : Prop :=
  ∀ {T C : Type} (copy : Aeneas.Std.core.marker.Copy T) (inst : rmpv_common.clib.Compar C T) (compar : C) (enc : T → Ptr)
    (base : Aeneas.Std.Slice T) (m : Mem) (a : Nat) (n : U64),
    Equiv.Tags.Own m a → 8 * base.val.length ≤ (blockOf m a).data.size → n.toNat = base.val.length →
    (∀ (i : Nat) (t : T), base.val[i]? = some t → (Mem.load Ptr (.obj a ((8 * i : Nat) : Int))).run m = .ok (enc t, m)) →
    ((2 ≤ base.val.length → ∀ s ∈ base.val, ∀ t ∈ base.val, ∃ v, inst.compar compar s t = .ok v ∧ Compares cmp m a enc base.val s t (Says v)) →
      ∀ out, sort copy inst base compar = .ok out →
        ∃ m1, Arranged m a (out.val.map enc) m1 ∧ (call (.obj a 0) n 8 (.fn called)).run m = .ok ((), m1)) ∧
    (2 ≤ base.val.length →
      (∀ s ∈ base.val, ∀ t ∈ base.val, Compares cmp m a enc base.val s t Undefined ∨ ∃ v, Compares cmp m a enc base.val s t (Says v)) →
      (∃ x ∈ base.val, ∀ t ∈ base.val, Compares cmp m a enc base.val x t Undefined ∧ Compares cmp m a enc base.val t x Undefined) →
      ∃ s, (call (.obj a 0) n 8 (.fn called)).run m = .error (.ub s))

end Equiv.Contract
