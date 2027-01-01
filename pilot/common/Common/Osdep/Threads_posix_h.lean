import Achates
import Common.Statics
import Common.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Osdep.Threads_posix_h

/-- C function `mp_mutex_init`, ../.mpv/osdep/threads-posix.h:112.
-/
def mp_mutex_init [Ext.pthread_mutex_init] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] (fuel : Nat) (mutex : Ptr) : M I32 := do
  let attr_3 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut mutex_v : Ptr := mutex
    let mut mutex_type_1 : I32 := (2 : I32)
    let mut ret_2 : I32 := (0 : I32)
    Mem.undefine attr_3 4
    let t1 : I32 ← Ext.pthread_mutexattr_init.call attr_3
    ret_2 := t1
    if (ret_2 != (0 : I32)) then
      return ret_2
    let t2 : I32 ← Ext.pthread_mutexattr_settype.call attr_3 mutex_type_1
    let t3 : I32 ← Ext.pthread_mutex_init.call mutex_v attr_3
    ret_2 := t3
    let t4 : I32 ← Ext.pthread_mutexattr_destroy.call attr_3
    let mut t5 : Unit := default
    if (!(ret_2 != 0)) then
      t5 := ()
    else
      Libc.«__assert_fail» Statics.str_194 Statics.str_195 (SInt.toU 32 (129 : I32)) Statics.str_196
      t5 := ()
    return ret_2
    : M I32)
  Mem.popFrame [attr_3]
  pure result

/-- C function `mp_cond_broadcast`, ../.mpv/osdep/threads-posix.h:165.
-/
def mp_cond_broadcast [Ext.pthread_cond_broadcast] (fuel : Nat) (cond : Ptr) : M I32 := do
  let mut cond_v : Ptr := cond
  let mut t1 : Unit := default
  if (cond_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_261 Statics.str_195 (SInt.toU 32 (167 : I32)) Statics.str_262
    t1 := ()
  let t2 : I32 ← Ext.pthread_cond_broadcast.call cond_v
  return t2

/-- C function `mp_cond_destroy`, ../.mpv/osdep/threads-posix.h:159.
-/
def mp_cond_destroy [Ext.pthread_cond_destroy] (fuel : Nat) (cond : Ptr) : M I32 := do
  let mut cond_v : Ptr := cond
  let mut t1 : Unit := default
  if (cond_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_261 Statics.str_195 (SInt.toU 32 (161 : I32)) Statics.str_263
    t1 := ()
  let t2 : I32 ← Ext.pthread_cond_destroy.call cond_v
  return t2

/-- C function `mp_cond_init`, ../.mpv/osdep/threads-posix.h:138.
-/
def mp_cond_init [Ext.pthread_cond_init] [Ext.pthread_condattr_destroy] [Ext.pthread_condattr_init] [Ext.pthread_condattr_setclock] (fuel : Nat) (cond : Ptr) : M I32 := do
  let attr_2 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut cond_v : Ptr := cond
    let mut t1 : Unit := default
    if (cond_v != Ptr.null) then
      t1 := ()
    else
      Libc.«__assert_fail» Statics.str_261 Statics.str_195 (SInt.toU 32 (140 : I32)) Statics.str_264
      t1 := ()
    let mut ret_1 : I32 := (0 : I32)
    Mem.undefine attr_2 4
    let t2 : I32 ← Ext.pthread_condattr_init.call attr_2
    ret_1 := t2
    if (ret_1 != 0) then
      return ret_1
    let t3 : Ptr ← Ptr.add cond_v 1 48
    let t4 : I32 := (0 : I32)
    Mem.store t3 t4
    let t5 : I32 ← Ext.pthread_condattr_setclock.call attr_2 (1 : I32)
    if (!(t5 != 0)) then
      let t6 : Ptr ← Ptr.add cond_v 1 48
      let t7 : I32 := (1 : I32)
      Mem.store t6 t7
    let t8 : I32 ← Ext.pthread_cond_init.call cond_v attr_2
    ret_1 := t8
    let t9 : I32 ← Ext.pthread_condattr_destroy.call attr_2
    return ret_1
    : M I32)
  Mem.popFrame [attr_2]
  pure result

/-- C function `mp_cond_wait`, ../.mpv/osdep/threads-posix.h:177.
-/
def mp_cond_wait [Ext.pthread_cond_wait] (fuel : Nat) (cond : Ptr) (mutex : Ptr) : M I32 := do
  let mut cond_v : Ptr := cond
  let mut mutex_v : Ptr := mutex
  let mut t1 : Unit := default
  if (cond_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_261 Statics.str_195 (SInt.toU 32 (179 : I32)) Statics.str_265
    t1 := ()
  let t2 : I32 ← Ext.pthread_cond_wait.call cond_v mutex_v
  return t2

/-- C function `mp_thread_set_name`, ../.mpv/osdep/threads-posix.h:221.
-/
def mp_thread_set_name [Ext.pthread_self] [Ext.pthread_setname_np] [Ext.strncpy] (fuel : Nat) (name : Ptr) : M Unit := do
  let tname_1 ← Mem.alloca 16 1
  let result : Unit ← (do
    let mut name_v : Ptr := name
    let t1 : U64 ← Ext.pthread_self.call
    let t2 : I32 ← Ext.pthread_setname_np.call t1 name_v
    if (t2 == (34 : I32)) then
      Mem.storeList tname_1 [(SInt.toS 8 (0 : I32))]
      let t3 : Ptr ← Ptr.add tname_1 1 1
      Mem.zero t3 15
      let t4 : Ptr ← Ext.strncpy.call tname_1 name_v ((16 : U64) - (SInt.toU 64 (1 : I32)))
      let t5 : U64 ← Ext.pthread_self.call
      let t6 : I32 ← Ext.pthread_setname_np.call t5 tname_1
      pure ()
    pure ()
    : M Unit)
  Mem.popFrame [tname_1]
  pure result

/-- C function `mp_thread_cpu_time_ns`, ../.mpv/osdep/threads-posix.h:243.
-/
def mp_thread_cpu_time_ns [Ext.clock_gettime] [Ext.pthread_getcpuclockid] (fuel : Nat) (thread : U64) : M I64 := do
  let v_id_1 ← Mem.alloca 4 4
  let ts_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    let mut thread_v : U64 := thread
    Mem.undefine v_id_1 4
    Mem.undefine ts_2 16
    let t1 : I32 ← Ext.pthread_getcpuclockid.call thread_v v_id_1
    let mut t4 : Bool := false
    if (t1 == (0 : I32)) then
      let t2 : I32 ← Mem.load I32 v_id_1
      let t3 : I32 ← Ext.clock_gettime.call t2 ts_2
      t4 := (t3 == (0 : I32))
    if t4 then
      let t5 : I64 ← Mem.load I64 ts_2
      let t6 : I64 ← SInt.mul t5 (1000000000 : I64)
      let t7 : Ptr ← Ptr.add ts_2 1 8
      let t8 : I64 ← Mem.load I64 t7
      let t9 : I64 ← SInt.add t6 t8
      return t9
    return (SInt.toS 64 (SInt.ofInt 32 (-1)))
    : M I64)
  Mem.popFrame [v_id_1, ts_2]
  pure result

end Common.Osdep.Threads_posix_h
