import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F18_tally_spoil

def heap : Heap := #[
  -- 0: tally
  ⟨8, #[
    ⟨0, .int true 32⟩,
    ⟨4, .bool⟩]⟩
]

def rd0 : H Ptr := do
  readObj heap 0 .null

def ob1 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  match ← call (Fix.Heap_c.tally_spoil 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob1 r)
    out := out ++ (← obsHeap heap)
    out := out ++ (← Terminal.written [(Fix.Statics.x_stderr, 2), (Fix.Statics.x_stdout, 1)])
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F18_tally_spoil
