import Achates
import Misc.Statics
import Misc.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Misc.Common.Common_c

/-- C function `mp_log2`, ../.mpv/common/common.c:400.
-/
def mp_log2 (fuel : Nat) (v : U32) : M U32 := do
  let mut v_v : U32 := v
  let mut t3 : I32 := default
  if (v_v != 0) then
    let t1 : I32 ← (if v_v == (0 : U32) then ub "__builtin_clz of 0" else pure (SInt.ofInt 32 (31 - (Nat.log2 v_v.toNat : Int))))
    let t2 : I32 ← SInt.sub (31 : I32) t1
    t3 := t2
  else
    t3 := (0 : I32)
  return (SInt.toU 32 t3)

/-- C function `mp_round_next_power_of_2`, ../.mpv/common/common.c:418.
-/
def mp_round_next_power_of_2 (fuel : Nat) (v : U32) : M U32 := do
  let mut v_v : U32 := v
  if (!(v_v != 0)) then
    return (SInt.toU 32 (1 : I32))
  if (!((UInt.band v_v (v_v - (SInt.toU 32 (1 : I32)))) != 0)) then
    return v_v
  let t1 : U32 ← Common.Common_c.mp_log2 fuel v_v
  let mut l_1 : I32 := (UInt.toS 32 (t1 + (SInt.toU 32 (1 : I32))))
  let mut t3 : U32 := default
  if (l_1 == (32 : I32)) then
    t3 := (SInt.toU 32 (0 : I32))
  else
    let t2 : U32 ← UInt.shl (SInt.toU 32 (1 : I32)) (SInt.toInt l_1)
    t3 := t2
  return t3

end Misc.Common.Common_c
