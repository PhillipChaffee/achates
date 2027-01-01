import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Sys.Rare_system_h

/-- C function `from_the_system`, ./rare_system.h:3.
-/
def from_the_system (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.add x_v (5 : I32)
  return t1

end Fix.Sys.Rare_system_h
