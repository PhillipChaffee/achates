import Achates
import Fix.Statics
import Fix.Externals
import Fix.Ping_c.Part3
import Fix.Pong_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Pong_c

/-- C function `pong_fourth`, pong.c:8.
-/
def pong_fourth (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Ping_c.ping_third fuel n_v
  let t2 : I32 ← Pong_c.pong_second fuel n_v
  return (SInt.bxor t1 t2)

/-- C function `pong_fifth`, pong.c:10.
-/
def pong_fifth (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Pong_c.pong_fourth fuel n_v
  let t2 : I32 ← Ping_c.ping_recursive fuel n_v
  return (SInt.bxor t1 t2)

end Fix.Pong_c
