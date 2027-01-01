import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F25_held

def heap : Heap := #[
]

def rd0 : H Ptr := do
  pure Ptr.null

def rd1 : H Agg := do
  let mut a := Agg'.zero 8
  a := Agg'.put a 0 (← rd0)
  pure a

def ob2 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd1
  match ← call (Fix.Shapes_c.held 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F25_held
