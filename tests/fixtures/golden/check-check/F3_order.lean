import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F3_order

def heap : Heap := #[
]

def rd0 : H I32 := do
  sint 32

def rd1 : H I32 := do
  sint 32

def rd2 : H Agg := do
  let mut a := Agg'.zero 8
  a := Agg'.put a 0 (← rd0)
  a := Agg'.put a 4 (← rd1)
  pure a

def rd3 : H Ptr := do
  pointee 8 4 (do pure ((← rd2).bytes))

def ob4 (v : I32) : H String := do
  pure (toString v)

def ob5 (v : I32) : H String := do
  pure (toString v)

def ob6 (v : Agg) : H String := do
  observe do
    let mut out := "{"
    out := out ++ (← ob4 (← (liftExcept (Agg.get I32 v 0) : M I32)))
    out := out ++ "," ++ (← ob5 (← (liftExcept (Agg.get I32 v 4) : M I32)))
    pure (out ++ "}")

def ob7 (v : Ptr) : H String := do
  observe do
    if v == .null then pure "null"
    else
      let x ← (Mem.loadAgg v 8 4 : M Agg)
      pure ("*" ++ (← ob6 x))

def run : H String := do
  let a0 ← rd3
  match ← call (Fix.Check_c.order 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " a0=" ++ (← ob7 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F3_order
