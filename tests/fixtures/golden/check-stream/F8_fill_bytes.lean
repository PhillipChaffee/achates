import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F8_fill_bytes

def heap : Heap := #[
]

def rd0 : H Ptr := do
  pure (← buffer false false).1

def rd1 : H I32 := do
  sint 32

def rd2 : H I32 := do
  sint 32

def ob3 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  let a2 ← rd2
  match ← call (Fix.Stream_c.fill_bytes 100000 a0 a1 a2) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob3 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F8_fill_bytes
