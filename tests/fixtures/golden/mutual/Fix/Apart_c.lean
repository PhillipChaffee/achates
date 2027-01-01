import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Apart_c

/-- C function `deeper`, apart.c:2.
-/
def deeper (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  return (SInt.bxor n_v (8 : I32))

/-- C function `apart`, apart.c:3.
-/
def apart (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Apart_c.deeper fuel n_v
  return t1

/-- C function `apart_too`, apart.c:4.
-/
def apart_too (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Apart_c.apart fuel n_v
  return t1

end Fix.Apart_c
