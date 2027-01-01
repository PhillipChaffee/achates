import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F0_clamp_add

def heap : Heap := #[
]

def rd0 : H I32 := do
  sint 32

def rd1 : H I32 := do
  sint 32

def ob2 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Check_c.clamp_add 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F0_clamp_add
