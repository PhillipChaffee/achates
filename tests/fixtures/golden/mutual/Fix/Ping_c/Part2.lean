import Achates
import Fix.Statics
import Fix.Externals
import Fix.Apart_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Ping_c

/-- C function `ping_to_apart`, ping.c:21.
-/
def ping_to_apart (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Apart_c.apart fuel n_v
  return t1

end Fix.Ping_c
