import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F6_read_through

def heap : Heap := #[
]

def rd0 : H I32 := do
  sint 32

def rd1 : H Ptr := do
  pointee 4 4 (do pure (CVal.encode (← rd0)))

def ob2 (v : I32) : H String := do
  pure (toString v)

def ob3 (v : Ptr) : H String := do
  observe do
    if v == .null then pure "null"
    else
      let x ← (Mem.load I32 v : M I32)
      pure ("*" ++ (← ob2 x))

def ob4 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd1
  match ← call (Fix.Shapes_c.read_through 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob4 r)
    out := out ++ " a0=" ++ (← ob3 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F6_read_through
