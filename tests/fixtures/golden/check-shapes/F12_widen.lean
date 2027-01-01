import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F12_widen

def heap : Heap := #[
]

def rd0 : H I8 := do
  sint 8

def rd1 : H U16 := do
  uint 16

def rd2 : H U64 := do
  uint 64

def ob3 (v : I64) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  let a2 ← rd2
  match ← call (Fix.Shapes_c.widen 100000 a0 a1 a2) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob3 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F12_widen
