import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F1_bstr_rest

def heap : Heap := #[
]

def rd0 : H Agg := do
  bstr false

def ob1 (v : Agg) : H String := do
  obsBstr v

def run : H String := do
  let a0 ← rd0
  match ← call (Fix.Shapes_c.bstr_rest 100000 a0) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob1 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F1_bstr_rest
