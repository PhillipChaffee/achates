import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F29_copy_name

def heap : Heap := #[
]

def rd0 : H Ptr := do
  tallocCtx

def rd1 : H Ptr := do
  cstr

def ob2 (v : Ptr) : H String := do
  obsCStr v

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Shapes_c.copy_name 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F29_copy_name
