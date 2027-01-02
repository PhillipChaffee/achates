import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F22_take_both

def heap : Heap := #[
  -- 0: (typedef pthread_mutex_t)
  ⟨40, #[
    ⟨0, .lock⟩]⟩
]

def rd0 : H Ptr := do
  readObj heap 0 .null

def rd1 : H Ptr := do
  readObj heap 0 .null

def ob2 (v : I32) : H String := do
  pure (toString v)

def run [Adjacency] : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Heap_c.take_both 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsHeap heap)
    out := out ++ (← Terminal.written [(Fix.Statics.x_stderr, 2), (Fix.Statics.x_stdout, 1)])
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F22_take_both
