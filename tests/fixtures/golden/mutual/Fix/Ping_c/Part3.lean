import Achates
import Fix.Statics
import Fix.Externals
import Fix.Ping_c
import Fix.Pong_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Ping_c

/-- C function `ping_third`, ping.c:12.
-/
def ping_third (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Pong_c.pong_second fuel n_v
  let t2 : I32 ← Ping_c.ping_same_part fuel n_v
  return (SInt.bxor t1 t2)

mutual

/-- C function `within_b`, ping.c:15.
-/
def within_b (fuel : Nat) (n : I32) : M I32 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut n_v : I32 := n
    let mut t4 : I32 := default
    if (n_v != 0) then
      let t1 : I32 ← SInt.sub n_v (1 : I32)
      let t2 : I32 ← Ping_c.within_a fuel t1
      t4 := t2
    else
      let t3 : I32 ← Pong_c.pong_second fuel n_v
      t4 := t3
    return t4
termination_by structural fuel

/-- C function `within_a`, ping.c:16.
-/
def within_a (fuel : Nat) (n : I32) : M I32 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut n_v : I32 := n
    let mut t3 : I32 := default
    if (n_v != 0) then
      let t1 : I32 ← SInt.sub n_v (1 : I32)
      let t2 : I32 ← Ping_c.within_b fuel t1
      t3 := t2
    else
      t3 := (1 : I32)
    return t3
termination_by structural fuel

end

/-- C function `ping_recursive`, ping.c:17.
-/
def ping_recursive (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Ping_c.within_a fuel n_v
  return t1

end Fix.Ping_c
