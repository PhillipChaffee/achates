import Equiv.Freed
import Equiv.Struct
/-!
# A stream and the streams it keeps

`stream_slice.c`, `stream_aes_ctr.c` and `stream_concat.c` keep other streams
in their own records and free them with their own. A theorem about freeing one
takes a relation of all of them:

* `Wraps`: a stream and each stream it keeps, and those they keep: what the
  closing function of each and `talloc_free` take of it (`Node`), the streams
  it keeps (`Kids`), and that no tree the closing functions free is read
  after it is gone.
* `OneKid`, `ArrayKids`: the streams a record keeps, in a pointer member or in
  an array with its length.

`Equiv/Closing.lean` has the proofs. This module has no tactic, so that a
module of relations may import it.
-/

namespace Equiv
open Achates

/-- The pointer `q`, if it points into a block, points into one of `U`. -/
def PtrIn (U : Nat → Prop) (q : Ptr) : Prop := ∀ b off, q = .obj b off → U b

/-- The struct at the pointer `p` of `m`, against the port's `v`, and each
struct it keeps and closes with itself. `Node m b v own xs` says what the closing
function and `talloc_free` take of the struct at the start of the block `b`,
all of it in the blocks `own`, and that the closing function frees the blocks
`xs`, which are no talloc allocations (an `AVIOContext`); `Kids m own p v ks`
that it keeps the structs `ks`, each a pointer and the port's value, in order.
`rs` lists the first blocks of all of them, each the root of its own talloc
tree, the outermost first, and after each the blocks its closing function
frees; `us` holds the blocks they read. No block that closing a kept struct
frees is one that the outer struct reads, or that another struct kept beside
it does. -/
inductive Wraps {V : Type} (Node : Mem → Nat → V → (Nat → Prop) → List Nat → Prop)
    (Kids : Mem → (Nat → Prop) → Ptr → V → List (Ptr × V) → Prop) (m : Mem) :
    Ptr → V → List Nat → (Nat → Prop) → Prop
  | mk {b : Nat} {v : V} {own us : Nat → Prop} {xs : List Nat} {ks : List (Ptr × V)}
      {rss : Nat → List Nat} {uss : Nat → Nat → Prop}
      (hn : Node m b v own xs) (hk : Kids m own (.obj b 0) v ks)
      (hw : ∀ k (h : k < ks.length), Wraps Node Kids m (ks[k]'h).1 (ks[k]'h).2 (rss k) (uss k))
      (hs : ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree m r i →
        ¬ own i ∧ ∀ j, j < ks.length → j ≠ k → ¬ uss j i)
      (ho : ∀ i, own i → us i) (hu : ∀ k, k < ks.length → ∀ i, uss k i → us i) :
      Wraps Node Kids m (.obj b 0) v (b :: (xs ++ (List.range ks.length).flatMap rss)) us

/-- The pointer member at byte `byte` of the record at `q` points to the one
struct the record keeps, `x`: NULL where the port has none. -/
def OneKid {V : Type} (m : Mem) (q : Ptr) (byte : Int) (x : Option V) (ks : List (Ptr × V)) : Prop :=
  match x with
  | none => ks = [] ∧ FieldIs m q byte Ptr .null
  | some v => ∃ i, ks = [(i, v)] ∧ FieldIs m q byte Ptr i

/-- The pointer member at byte `arr` of the record at `q` points to an array,
in a block of `own`, of the pointers to the structs the record keeps, `l`, and
its `int` member at byte `count` holds how many they are. -/
def ArrayKids {V : Type} (m : Mem) (own : Nat → Prop) (q : Ptr) (arr count : Int) (l : List V)
    (ks : List (Ptr × V)) : Prop :=
  ks.map Prod.snd = l ∧ ks.length < 2 ^ 31 ∧ FieldIs m q count I32 (SInt.ofInt 32 ks.length) ∧
  ∃ a, FieldIs m q arr Ptr a ∧ PtrIn own a ∧
    ∀ k (h : k < ks.length), FieldIs m a (8 * k) Ptr (ks[k]'h).1

end Equiv
