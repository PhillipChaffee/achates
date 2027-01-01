import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Ping_c

/-- C function `ping_first`, ping.c:8.
-/
def ping_first (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  return (SInt.bxor n_v (1 : I32))

/-- C function `ping_same_part`, ping.c:10.
-/
def ping_same_part (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Ping_c.ping_first fuel n_v
  return (SInt.bxor t1 (2 : I32))

/-- C function `ping_even`, ping.c:19.
-/
def ping_even [Ext.pong_odd] (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut t3 : I32 := default
  if (n_v != 0) then
    let t1 : I32 ← SInt.sub n_v (1 : I32)
    let t2 : I32 ← Ext.pong_odd.call t1
    t3 := t2
  else
    t3 := (1 : I32)
  return t3

end Fix.Ping_c
