import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F33_with_dead_branch

def heap : Heap := #[
]

def rd0 : H I32 := do
  sint 32

def ob1 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  match ← call (Fix.Shapes_c.with_dead_branch 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob1 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F33_with_dead_branch
