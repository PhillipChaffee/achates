import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F8_mode_level

def heap : Heap := #[
]

def rd0 : H U32 := do
  uint 32

def rd1 : H I32 := do
  sint 32

def rd2 : H Agg := do
  let mut a := Agg'.zero 8
  a := Agg'.put a 0 (← rd0)
  a := Agg'.put a 4 (← rd1)
  pure a

def ob3 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd2
  match ← call (Fix.Shapes_c.mode_level 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob3 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F8_mode_level
