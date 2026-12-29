import Achates.Talloc
/-!
Freeing a talloc tree that may hold a destructor. `Achates.Talloc` cannot
call back into emitted code, so its `ta_free` stops as unsupported on such a
tree. An emitted function that frees a pointer whose C type says that its
tree may hold a destructor calls `ta_free_run` instead, and passes it the
emitted functions the destructor may be. Only the emitted files with such a
function import this file.
-/
namespace Achates.Talloc

open Achates

/-- The allocations of `bs` that have a destructor, each with it. -/
def destructors (m : Mem) (bs : List Nat) : List (Nat × Ptr) :=
  bs.filterMap fun b => (m.blocks[b]?.bind (·.dtor)).map (b, ·)

/-- `ta_free` of a tree in which at most one allocation has a destructor,
which `run` runs: it takes the destructor and the allocation, and calls the
emitted function the destructor names. The destructor runs once, while the
whole tree is live, and the tree is freed after it. C frees the siblings
that were allocated after the one with the destructor before it runs, so a
destructor that reads one of them, undefined in C, reads it here. A tree
with two destructors stops as unsupported: the model does not keep the order
of siblings, which is the order C runs them in. So does a destructor that
gives another allocation of the tree a destructor. -/
def ta_free_run (run : Ptr → Ptr → M Unit) (p : Ptr) : M Unit := do
  let some b ← block "ta_free" p | pure ()
  match destructors (← get) (descendants (← get) b) with
  | [] => freeBlocks "ta_free" (descendants (← get) b)
  | [(i, d)] =>
    run d (.obj i 0)
    ta_set_destructor (.obj i 0) .null
    freeBlocks "ta_free" (descendants (← get) b)
  | _ => unsupported "ta_free of a tree with two destructors"

end Achates.Talloc
