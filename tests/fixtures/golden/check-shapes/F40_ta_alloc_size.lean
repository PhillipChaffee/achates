import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F40_ta_alloc_size

def heap : Heap := #[
]

def rd0 : H Ptr := do
  pure (← buffer false false).1

def rd1 : H U64 := do
  uint 64

def ob2 (v : Ptr) : H String := do
  obsPtr v

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Ta.Ta_h.ta_alloc_size 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F40_ta_alloc_size
