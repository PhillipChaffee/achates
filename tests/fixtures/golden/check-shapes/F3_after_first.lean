import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F3_after_first

def heap : Heap := #[
]

def rd0 : H Ptr := do
  cstr

def ob1 (v : Ptr) : H String := do
  obsCStr v

def run : H String := do
  let a0 ← rd0
  match ← call (Fix.Shapes_c.after_first 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob1 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F3_after_first
