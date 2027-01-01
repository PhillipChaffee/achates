import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Rare_h

/-- C function `same_everywhere`, ./rare.h:5.
-/
def same_everywhere (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  return (SInt.bxor x_v (1 : I32))

end Fix.Rare_h
