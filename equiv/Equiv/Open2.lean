import Equiv.Struct
import Equiv.Alloc
import Equiv.Copy
/-!
# A struct a call opens: what it allocates and keeps under it

A backend's `open2` (`stream_memory.c`, `stream_env.c`, and
`stream_bstr_open2`, which both end in) writes the stream's members, and
keeps what it allocates under the stream: its `priv` with `talloc_zero`,
copies of the data with `bstrdup`, and the data's allocation itself,
which `ta_set_parent` moves under `priv`. `UnchangedIn`, the frame of a
struct given back, says the call keeps no block, which is false of that.

* `Opened m m' s rs`: every block of `m` is in `m'`, the same but for its
  bytes in the regions `rs` and its talloc parent, which may be a block
  the call made; every block after them that is live is a talloc
  allocation with no destructor, under `s`'s block or under another block
  the call made.
* `ViewApart`: the bytes a `struct bstr` argument views are apart from a
  struct and what its members point to (Rust's borrow rules give an owned
  `Vec` next to a `&mut` struct that).
* `TaView`: the `start` of a `struct bstr` argument is the start of a live
  talloc allocation, as `bstrdup` makes it: `ta_set_parent` takes no other
  pointer.

Only the theorems whose statement names `Opened` import this module.
-/
open Achates
namespace Equiv

/-- The bytes the `struct bstr` value `v` views, `n` of them, satisfy `P`,
an apartness a struct's predicate states of a region. -/
def ViewApart (P : Ptr → Nat → Prop) (v : Agg) (n : Nat) : Prop :=
  ∃ p, Agg.get Ptr v 0 = .ok p ∧ P p n

/-- The `start` of the `struct bstr` value `v` is NULL or the start of a
live talloc allocation, as `bstrdup` makes it. -/
def TaView (m : Mem) (v : Agg) : Prop :=
  ∃ p, Agg.get Ptr v 0 = .ok p ∧ TallocParent m p

/-- `m'` is `m` after a call that wrote the bytes `rs` and kept what it
allocated under the talloc block `s`: every block of `m` is in `m'`, the
same but for its bytes in `rs` and its talloc parent, which is the same
or a block the call made; every block after them that is live is a
talloc allocation with no destructor, whose parent is `s`'s block or
another block the call made. -/
def Opened (m m' : Mem) (s : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data, parent := m.blocks[i].parent } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j) ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].dtor = none ∧
    (m'.blocks[i].parent = parentOf s ∨ ∃ j, m'.blocks[i].parent = some j ∧ m.blocks.size ≤ j))

end Equiv
