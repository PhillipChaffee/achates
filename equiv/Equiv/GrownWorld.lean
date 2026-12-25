import Equiv.Outs
import Equiv.Env
/-!
# A call that allocates and asks the world for a string

`mp_getcwd` returns what it allocates under its talloc parent, and asks
`getenv` for `PWD`: the string `getenv` points to is the world's, not the
program's, and stays when the call ends. `GrownWorld` is `GrownIn` with
such blocks allowed: what the call leaves live after the caller's blocks
is a talloc allocation under the parent, or memory of the world
(`WorldBlock`, `Equiv/Env.lean`).

Only the theorems whose statement names it import this module.
-/
open Achates
namespace Equiv

/-- `m'` is `m` after a call that allocated under `ctx`, wrote the regions
`rs` and was given strings in the world's memory: every block of `m` is in
`m'` with the same size, liveness and everything but its bytes, and each
byte outside the regions as it was; every block after them that is live is
a talloc allocation whose parent is `ctx`'s block (none for NULL), or a
block of the world's with no parent. -/
def GrownWorld (m m' : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
    (blk.kind = .talloc ∧ blk.parent = parentOf ctx) ∨ (WorldBlock blk ∧ blk.parent = none))

/-- A call that asked the world for nothing. -/
theorem grownWorld_of_grownIn {m m' : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)}
    (h : GrownIn m m' ctx rs) : GrownWorld m m' ctx rs := by
  refine ⟨h.1, h.2.1, fun i blk hi hb hl => ?_⟩
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact .inl (h.2.2 i hlt hi hl)

end Equiv
