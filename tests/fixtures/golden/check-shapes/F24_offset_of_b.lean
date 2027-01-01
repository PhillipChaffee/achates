import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F24_offset_of_b

def heap : Heap := #[
]

def ob0 (v : U64) : H String := do
  pure (toString v)

def run : H String := do
  match ← call (Fix.Shapes_c.offset_of_b 100000) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob0 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F24_offset_of_b
