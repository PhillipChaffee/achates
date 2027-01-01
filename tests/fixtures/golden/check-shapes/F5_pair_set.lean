import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F5_pair_set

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

def rd6 : H Ptr := do
  pointee 24 8 (do pure ((← rd5).bytes))

def ob7 (v : I32) : H String := do
  pure (toString v)

def ob8 (v : I16) : H String := do
  pure (toString v)

def ob9 (v : U8) : H String := do
  pure (toString v)

def ob10 (v : Agg) : H String := do
  observe do
    let mut out := "["
    for i in List.range 3 do
      out := out ++ (← ob9 (← (liftExcept (Agg.get U8 v (i * 1)) : M U8))) ++ ","
    pure (out ++ "]")

def ob11 (v : F64) : H String := do
  pure (obsFloat v)

def ob12 (v : Agg) : H String := do
  observe do
    let mut out := "{"
    out := out ++ (← ob7 (← (liftExcept (Agg.get I32 v 0) : M I32)))
    out := out ++ "," ++ (← ob8 (← (liftExcept (Agg.get I16 v 4) : M I16)))
    out := out ++ "," ++ (← ob10 (Agg.sub v 6 3))
    out := out ++ "," ++ (← ob11 (← (liftExcept (Agg.get F64 v 16) : M F64)))
    pure (out ++ "}")

def ob13 (v : Ptr) : H String := do
  observe do
    if v == .null then pure "null"
    else
      let x ← (Mem.loadAgg v 24 8 : M Agg)
      pure ("*" ++ (← ob12 x))

def rd14 : H I32 := do
  sint 32

def run : H String := do
  let a0 ← rd6
  let a1 ← rd14
  match ← call (Fix.Shapes_c.pair_set 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " a0=" ++ (← ob13 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F5_pair_set
