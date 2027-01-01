import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F4_pair_sum

def heap : Heap := #[
]

def rd0 : H I32 := do
  sint 32

def rd1 : H I16 := do
  sint 16

def rd2 : H U8 := do
  uint 8

def rd3 : H Agg := do
  let mut a := Agg'.zero 3
  for i in List.range 3 do
    a := Agg'.put a (i * 1) (← rd2)
  pure a

def rd4 : H F64 := do
  f64

def rd5 : H Agg := do
  let mut a := Agg'.zero 24
  a := Agg'.put a 0 (← rd0)
  a := Agg'.put a 4 (← rd1)
  a := Agg'.putAgg a 6 (← rd3)
  a := Agg'.put a 16 (← rd4)
  pure a

def ob6 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd5
  match ← call (Fix.Shapes_c.pair_sum 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob6 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F4_pair_sum
