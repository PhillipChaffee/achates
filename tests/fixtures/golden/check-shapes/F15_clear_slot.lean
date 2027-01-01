import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F15_clear_slot

def heap : Heap := #[
]

def rd0 : H Ptr := do
  pure Ptr.null

def rd1 : H Ptr := do
  pointee 8 8 (do pure (CVal.encode (← rd0)))

def ob2 (v : Ptr) : H String := do
  obsPtr v

def ob3 (v : Ptr) : H String := do
  observe do
    if v == .null then pure "null"
    else
      let x ← (Mem.load Ptr v : M Ptr)
      pure ("*" ++ (← ob2 x))

def run : H String := do
  let a0 ← rd1
  match ← call (Fix.Shapes_c.clear_slot 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " a0=" ++ (← ob3 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F15_clear_slot
