import Achates
import Fix.Statics
import Fix.Externals
import Fix.Ping_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Pong_c

/-- C function `pong_second`, pong.c:6.
-/
def pong_second (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Ping_c.ping_first fuel n_v
  return (SInt.bxor t1 (4 : I32))

/-- C function `pong_odd`, pong.c:12.
-/
def pong_odd [Ext.pong_odd] (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut t3 : I32 := default
  if (n_v != 0) then
    let t1 : I32 ← SInt.sub n_v (1 : I32)
    let t2 : I32 ← Ping_c.ping_even fuel t1
    t3 := t2
  else
    t3 := (0 : I32)
  return t3

end Fix.Pong_c
