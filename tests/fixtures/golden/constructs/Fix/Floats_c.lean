import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Floats_c

/-- C function `scale`, floats.c:3.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def scale (fuel : Nat) (x : F64) : M F64 := do
  let mut x_v : F64 := x
  return (x_v * (Float.ofBits 0x3ff8000000000000))

/-- C function `truncate`, floats.c:5.
-/
def truncate (fuel : Nat) (x : F64) : M I32 := do
  let mut x_v : F64 := x
  let t1 : I32 ← F64.toS 32 x_v
  return t1

end Fix.Floats_c
