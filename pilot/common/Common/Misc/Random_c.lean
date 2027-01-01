import Achates
import Common.Statics
import Common.Externals
import Common.Common.Common_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Misc.Random_c

/-- C function `rotl_u64`, ../.mpv/misc/random.c:31.
-/
def rotl_u64 (fuel : Nat) (x : U64) (k : I32) : M U64 := do
  let mut x_v : U64 := x
  let mut k_v : I32 := k
  let t1 : U64 ← UInt.shl x_v (SInt.toInt k_v)
  let t2 : I32 ← SInt.sub (64 : I32) k_v
  let t3 : U64 ← UInt.shr x_v (SInt.toInt t2)
  return (UInt.bor t1 t3)

/-- C function `mp_rand_next`, ../.mpv/misc/random.c:67.
-/
def mp_rand_next (fuel : Nat) (s : Ptr) : M U64 := do
  let v_result_1 ← Mem.alloca 8 8
  let t_2 ← Mem.alloca 8 8
  let result : U64 ← (do
    let mut s_v : Ptr := s
    Mem.undefine v_result_1 8
    Mem.undefine t_2 8
    let mut state_3 : Ptr := s_v
    let t1 : Ptr ← Ptr.add state_3 8 (SInt.toInt (1 : I32))
    let t2 : U64 ← Mem.load U64 t1
    let t3 : U64 ← Misc.Random_c.rotl_u64 fuel (t2 * (SInt.toU 64 (5 : I32))) (7 : I32)
    let t4 : U64 := (t3 * (SInt.toU 64 (9 : I32)))
    Mem.store v_result_1 t4
    let t5 : Ptr ← Ptr.add state_3 8 (SInt.toInt (1 : I32))
    let t6 : U64 ← Mem.load U64 t5
    let t7 : U64 ← UInt.shl t6 (SInt.toInt (17 : I32))
    Mem.store t_2 t7
    let t8 : Ptr ← Ptr.add state_3 8 (SInt.toInt (2 : I32))
    let t9 : U64 ← Mem.load U64 t8
    let t10 : Ptr ← Ptr.add state_3 8 (SInt.toInt (0 : I32))
    let t11 : U64 ← Mem.load U64 t10
    let t12 : U64 := (UInt.bxor t9 t11)
    Mem.store t8 t12
    let t13 : Ptr ← Ptr.add state_3 8 (SInt.toInt (3 : I32))
    let t14 : U64 ← Mem.load U64 t13
    let t15 : Ptr ← Ptr.add state_3 8 (SInt.toInt (1 : I32))
    let t16 : U64 ← Mem.load U64 t15
    let t17 : U64 := (UInt.bxor t14 t16)
    Mem.store t13 t17
    let t18 : Ptr ← Ptr.add state_3 8 (SInt.toInt (1 : I32))
    let t19 : U64 ← Mem.load U64 t18
    let t20 : Ptr ← Ptr.add state_3 8 (SInt.toInt (2 : I32))
    let t21 : U64 ← Mem.load U64 t20
    let t22 : U64 := (UInt.bxor t19 t21)
    Mem.store t18 t22
    let t23 : Ptr ← Ptr.add state_3 8 (SInt.toInt (0 : I32))
    let t24 : U64 ← Mem.load U64 t23
    let t25 : Ptr ← Ptr.add state_3 8 (SInt.toInt (3 : I32))
    let t26 : U64 ← Mem.load U64 t25
    let t27 : U64 := (UInt.bxor t24 t26)
    Mem.store t23 t27
    let t28 : Ptr ← Ptr.add state_3 8 (SInt.toInt (2 : I32))
    let t29 : U64 ← Mem.load U64 t28
    let t30 : U64 ← Mem.load U64 t_2
    let t31 : U64 := (UInt.bxor t29 t30)
    Mem.store t28 t31
    let t32 : Ptr ← Ptr.add state_3 8 (SInt.toInt (3 : I32))
    let t33 : Ptr ← Ptr.add state_3 8 (SInt.toInt (3 : I32))
    let t34 : U64 ← Mem.load U64 t33
    let t35 : U64 ← Misc.Random_c.rotl_u64 fuel t34 (45 : I32)
    Mem.store t32 t35
    let t36 : U64 ← Mem.load U64 v_result_1
    return t36
    : M U64)
  Mem.popFrame [v_result_1, t_2]
  pure result

/-- C function `mp_rand_in_range32`, ../.mpv/misc/random.c:92.
-/
def mp_rand_in_range32 (fuel : Nat) (s : Ptr) (min : U32) (max : U32) : M U32 := do
  let ret_3 ← Mem.alloca 4 4
  let result : U32 ← (do
    let mut s_v : Ptr := s
    let mut min_v : U32 := min
    let mut max_v : U32 := max
    let mut t1 : Unit := default
    if (decide (min_v < max_v)) then
      t1 := ()
    else
      Libc.«__assert_fail» Statics.str_401 Statics.str_402 (SInt.toU 32 (94 : I32)) Statics.str_403
      t1 := ()
    let mut range_1 : U32 := (max_v - min_v)
    let t2 : U32 ← Common.Common_c.mp_round_next_power_of_2 fuel range_1
    let mut mask_2 : U32 := (t2 - (SInt.toU 32 (1 : I32)))
    Mem.undefine ret_3 4
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t3 : U64 ← Misc.Random_c.mp_rand_next fuel s_v
        let t4 : U32 := (UInt.toU 32 (UInt.band t3 (UInt.toU 64 mask_2)))
        Mem.store ret_3 t4
      let t5 : U32 ← Mem.load U32 ret_3
      if !(decide (t5 ≥ range_1)) then break
    let t6 : U32 ← Mem.load U32 ret_3
    return (min_v + t6)
    : M U32)
  Mem.popFrame [ret_3]
  pure result

end Common.Misc.Random_c
