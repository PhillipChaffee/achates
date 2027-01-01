import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F11_both

def heap : Heap := #[
]

def rd0 : H Bool := do
  bool

def rd1 : H Bool := do
  bool

def ob2 (v : Bool) : H String := do
  pure (if v then "1" else "0")

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Shapes_c.both 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F11_both
