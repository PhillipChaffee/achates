import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F4_item_near

def heap : Heap := #[
  -- 0: item
  ⟨88, #[
    ⟨0, .obj 1⟩,
    ⟨8, .int true 32⟩,
    ⟨16, .str⟩,
    ⟨24, .words⟩,
    ⟨32, .bstr⟩,
    ⟨48, .bytes 8⟩,
    ⟨56, .bits 0 3⟩,
    ⟨57, .bool⟩,
    ⟨64, .f64⟩,
    ⟨72, .int true 32⟩,
    ⟨76, .int true 32⟩]⟩,
  -- 1: list
  ⟨80, #[
    ⟨0, .lock⟩,
    ⟨40, .list (.obj 0) 48 32 none⟩,
    ⟨48, .count true 32⟩,
    ⟨56, .obj 0⟩,
    ⟨64, .f32⟩]⟩
]

def rd0 : H Ptr := do
  readObj heap 0 .null

def rd1 : H I32 := do
  sint 32

def ob2 (v : Ptr) : H String := do
  obsObj heap 0 v

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Heap_c.item_near 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsHeap heap)
    out := out ++ (← Terminal.written [(Fix.Statics.x_stderr, 2), (Fix.Statics.x_stdout, 1)])
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F4_item_near
