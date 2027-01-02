import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F21_box_paint

def heap : Heap := #[
  -- 0: box
  ⟨32, #[
    ⟨0, .int false 32⟩,
    ⟨4, .int true 32⟩,
    ⟨8, .int true 32⟩,
    ⟨12, .int true 32⟩,
    ⟨16, .list (.value 1) 24 32 none⟩,
    ⟨24, .count true 32⟩,
    ⟨28, .int true 32⟩]⟩,
  -- 1: point
  ⟨8, #[
    ⟨0, .int true 32⟩,
    ⟨4, .int true 32⟩]⟩
]

def rd0 : H Ptr := do
  readObj heap 0 .null

def rd1 : H I32 := do
  sint 32

def ob2 (v : U32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Heap_c.box_paint 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsHeap heap)
    out := out ++ (← Terminal.written [(Fix.Statics.x_stderr, 2), (Fix.Statics.x_stdout, 1)])
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F21_box_paint
