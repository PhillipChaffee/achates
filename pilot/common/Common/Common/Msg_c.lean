import Achates
import Common.Statics
import Common.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Msg_c

/-- C function `term_msg_fileno`, ../.mpv/common/msg.c:196.
-/
def term_msg_fileno (fuel : Nat) (root : Ptr) (lev : I32) : M I32 := do
  let mut root_v : Ptr := root
  let mut lev_v : I32 := lev
  let t1 : Ptr ← Ptr.add root_v 1 177
  let t2 : Bool ← Mem.load Bool t1
  return (if ((SInt.ofBool 32 t2) != 0) then (2 : I32) else (1 : I32))

/-- C function `term_msg_fp`, ../.mpv/common/msg.c:201.
-/
def term_msg_fp (fuel : Nat) (root : Ptr) (lev : I32) : M Ptr := do
  let mut root_v : Ptr := root
  let mut lev_v : I32 := lev
  let t1 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v lev_v
  let mut t4 : Ptr := default
  if (t1 == (2 : I32)) then
    let t2 : Ptr ← Mem.load Ptr Statics.x_stderr
    t4 := t2
  else
    let t3 : Ptr ← Mem.load Ptr Statics.x_stdout
    t4 := t3
  return t4

/-- C function `is_status_output`, ../.mpv/common/msg.c:206.
-/
def is_status_output (fuel : Nat) (root : Ptr) (lev : I32) : M Bool := do
  let mut root_v : Ptr := root
  let mut lev_v : I32 := lev
  if (lev_v == (4 : I32)) then
    return ((1 : I32) != 0)
  let t1 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v lev_v
  let mut msg_out_1 : I32 := t1
  let t2 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v (4 : I32)
  let mut status_out_2 : I32 := t2
  let mut t9 : Bool := false
  if (msg_out_1 != status_out_2) then
    let t3 : Ptr ← Ptr.add root_v 1 167
    let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt msg_out_1)
    let t5 : Bool ← Mem.load Bool t4
    let t6 : Ptr ← Ptr.add root_v 1 167
    let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt status_out_2)
    let t8 : Bool ← Mem.load Bool t7
    t9 := ((SInt.ofBool 32 t5) != (SInt.ofBool 32 t8))
  if t9 then
    return ((0 : I32) != 0)
  return ((1 : I32) != 0)

/-- C function `mp_msg_set_term_title`, ../.mpv/common/msg.c:304.
-/
def mp_msg_set_term_title [Ext.fprintf] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] (fuel : Nat) (log : Ptr) (title : Ptr) : M Unit := do
  let mut log_v : Ptr := log
  let mut title_v : Ptr := title
  let t1 : Ptr ← Mem.load Ptr log_v
  if ((t1 != Ptr.null) && (title_v != Ptr.null)) then
    let t2 : Ptr ← Mem.load Ptr log_v
    let t3 : Ptr ← Ptr.add t2 1 8
    let t4 : I32 ← Ext.pthread_mutex_lock.call t3
    Ext.terminal_lock_output.call
    let t5 : Ptr ← Mem.load Ptr log_v
    let t6 : Ptr ← Common.Msg_c.term_msg_fp fuel t5 (4 : I32)
    let t7 : I32 ← Ext.fprintf.call t6 Statics.str_209 [(VArg.ptr "const char" title_v)]
    Ext.terminal_unlock_output.call
    let t8 : Ptr ← Mem.load Ptr log_v
    let t9 : Ptr ← Ptr.add t8 1 8
    let t10 : I32 ← Ext.pthread_mutex_unlock.call t9
    pure ()
  pure ()

/-- C function `mp_msg_has_status_line`, ../.mpv/common/msg.c:316.
-/
def mp_msg_has_status_line [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (global : Ptr) : M Bool := do
  let mut global_v : Ptr := global
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add root_1 1 8
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Ptr.add root_1 1 160
  let t6 : I32 ← Mem.load I32 t5
  let mut r_2 : Bool := ((SInt.ofBool 32 (decide (t6 > (0 : I32)))) != 0)
  let t7 : Ptr ← Ptr.add root_1 1 8
  let t8 : I32 ← Ext.pthread_mutex_unlock.call t7
  return r_2

/-- C function `test_terminal_level`, ../.mpv/common/msg.c:378.
-/
def test_terminal_level [Ext.terminal_in_background] (fuel : Nat) (log : Ptr) (lev : I32) : M Bool := do
  let mut log_v : Ptr := log
  let mut lev_v : I32 := lev
  let t1 : Ptr ← Ptr.add log_v 1 32
  let t2 : I32 ← Mem.load I32 t1
  let mut t6 : Bool := false
  if (decide (lev_v ≤ t2)) then
    let t3 : Ptr ← Mem.load Ptr log_v
    let t4 : Ptr ← Ptr.add t3 1 152
    let t5 : Bool ← Mem.load Bool t4
    t6 := ((SInt.ofBool 32 t5) != 0)
  let mut t9 : Bool := false
  if t6 then
    let mut t8 : Bool := false
    if (lev_v == (4 : I32)) then
      let t7 : Bool ← Ext.terminal_in_background.call
      t8 := ((SInt.ofBool 32 t7) != 0)
    t9 := (!t8)
  return ((SInt.ofBool 32 t9) != 0)

/-- C function `log_buffer_read`, ../.mpv/common/msg.c:441.
-/
def log_buffer_read (fuel : Nat) (buffer : Ptr) : M Ptr := do
  let mut buffer_v : Ptr := buffer
  let t1 : Ptr ← Ptr.add buffer_v 1 64
  let t2 : I32 ← Mem.load I32 t1
  let mut t3 : Unit := default
  if (t2 != 0) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_219 Statics.str_205 (SInt.toU 32 (443 : I32)) Statics.str_220
    t3 := ()
  let t4 : Ptr ← Ptr.add buffer_v 1 48
  let t5 : Ptr ← Mem.load Ptr t4
  let t6 : Ptr ← Ptr.add buffer_v 1 60
  let t7 : I32 ← Mem.load I32 t6
  let t8 : Ptr ← Ptr.add t5 8 (SInt.toInt t7)
  let t9 : Ptr ← Mem.load Ptr t8
  let mut res_1 : Ptr := t9
  let t10 : Ptr ← Ptr.add buffer_v 1 60
  let t11 : Ptr ← Ptr.add buffer_v 1 60
  let t12 : I32 ← Mem.load I32 t11
  let t13 : I32 ← SInt.add t12 (1 : I32)
  let t14 : Ptr ← Ptr.add buffer_v 1 56
  let t15 : I32 ← Mem.load I32 t14
  let t16 : I32 ← SInt.rem t13 t15
  Mem.store t10 t16
  let t17 : Ptr ← Ptr.add buffer_v 1 64
  let t18 : I32 ← Mem.load I32 t17
  let t19 : I32 ← SInt.sub t18 (1 : I32)
  Mem.store t17 t19
  return res_1

/-- C function `log_buffer_full`, ../.mpv/common/msg.c:450.
-/
def log_buffer_full [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (buffer : Ptr) : M Bool := do
  let mut buffer_v : Ptr := buffer
  let t1 : Ptr ← Ptr.add buffer_v 1 8
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add buffer_v 1 64
  let t4 : I32 ← Mem.load I32 t3
  let t5 : Ptr ← Ptr.add buffer_v 1 56
  let t6 : I32 ← Mem.load I32 t5
  let mut full_1 : Bool := ((SInt.ofBool 32 (t4 == t6)) != 0)
  let t7 : Ptr ← Ptr.add buffer_v 1 8
  let t8 : I32 ← Ext.pthread_mutex_unlock.call t7
  return full_1

/-- C function `dump_stats`, ../.mpv/common/msg.c:510.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def dump_stats [Ext.fprintf] [Ext.mp_time_ns] (fuel : Nat) (log : Ptr) (lev : I32) (text : Agg) : M Unit := do
  let text_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    Mem.storeAgg text_p text 8
    let t1 : Ptr ← Mem.load Ptr log_v
    let mut root_1 : Ptr := t1
    let mut t4 : Bool := false
    if (lev_v == (8 : I32)) then
      let t2 : Ptr ← Ptr.add root_1 1 216
      let t3 : Ptr ← Mem.load Ptr t2
      t4 := (t3 != Ptr.null)
    if t4 then
      let t5 : Ptr ← Ptr.add root_1 1 216
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : I64 ← Ext.mp_time_ns.call
      let t8 : Ptr ← Ptr.add text_p 1 8
      let t9 : U64 ← Mem.load U64 t8
      let t10 : Ptr ← Mem.load Ptr text_p
      let mut t12 : Ptr := default
      if (t10 != Ptr.null) then
        let t11 : Ptr ← Mem.load Ptr text_p
        t12 := t11
      else
        t12 := Statics.str_50
      let t13 : I32 ← Ext.fprintf.call t6 Statics.str_222 [(VArg.sint "long" t7), (VArg.sint "int" (UInt.toS 32 t9)), (VArg.ptr "char" t12)]
      pure ()
    pure ()
    : M Unit)
  Mem.popFrame [text_p]
  pure result

/-- C function `utf8_tail_start`, ../.mpv/common/msg.c:643.
-/
def utf8_tail_start (fuel : Nat) (str : Agg) : M U64 := do
  let str_p ← Mem.alloca 16 8
  let result : U64 ← (do
    Mem.storeAgg str_p str 8
    let mut n_1 : U64 := (SInt.toU 64 (1 : I32))
    for _ in Fuel.mk fuel do
      let mut t3 : Bool := false
      if (decide (n_1 ≤ (SInt.toU 64 (4 : I32)))) then
        let t1 : Ptr ← Ptr.add str_p 1 8
        let t2 : U64 ← Mem.load U64 t1
        t3 := (decide (n_1 ≤ t2))
      if !t3 then break
      for _ in Once.mk do
        let t4 : Ptr ← Mem.load Ptr str_p
        let t5 : Ptr ← Ptr.add str_p 1 8
        let t6 : U64 ← Mem.load U64 t5
        let t7 : Ptr ← Ptr.add t4 1 (UInt.toInt (t6 - n_1))
        let t8 : U8 ← Mem.load U8 t7
        let mut ch_2 : U8 := t8
        if ((SInt.band (UInt.toS 32 ch_2) (192 : I32)) != (128 : I32)) then
          let mut t13 : U64 := default
          if (decide ((UInt.toS 32 ch_2) ≥ (192 : I32))) then
            let t9 : Ptr ← Ptr.add str_p 1 8
            let t10 : U64 ← Mem.load U64 t9
            t13 := (t10 - n_1)
          else
            let t11 : Ptr ← Ptr.add str_p 1 8
            let t12 : U64 ← Mem.load U64 t11
            t13 := t12
          return t13
      let t14 : U64 := n_1
      let t15 : U64 := (t14 + 1)
      n_1 := t15
    let t16 : Ptr ← Ptr.add str_p 1 8
    let t17 : U64 ← Mem.load U64 t16
    return t17
    : M U64)
  Mem.popFrame [str_p]
  pure result

/-- C function `destroy_log`, ../.mpv/common/msg.c:717.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def destroy_log (fuel : Nat) (ptr : Ptr) : M Unit := do
  let mut ptr_v : Ptr := ptr
  let mut log_1 : Ptr := ptr_v
  let mut lvl_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (lvl_2 ≤ (8 : I32))) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add log_1 1 48
      let t2 : Ptr ← Ptr.add t1 16 (SInt.toInt lvl_2)
      let t3 : Ptr ← Mem.load Ptr t2
      Talloc.ta_free t3
    let t4 : I32 ← SInt.add lvl_2 1
    lvl_2 := t4
  pure ()

/-- C function `mp_msg_force_stderr`, ../.mpv/common/msg.c:973.
-/
def mp_msg_force_stderr [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (global : Ptr) (force_stderr : Bool) : M Unit := do
  let mut global_v : Ptr := global
  let mut force_stderr_v : Bool := force_stderr
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add root_1 1 8
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Ptr.add root_1 1 177
  Mem.store t5 force_stderr_v
  let t6 : Ptr ← Ptr.add root_1 1 8
  let t7 : I32 ← Ext.pthread_mutex_unlock.call t6
  pure ()

/-- C function `mp_msg_has_log_file`, ../.mpv/common/msg.c:983.
-/
def mp_msg_has_log_file (fuel : Nat) (global : Ptr) : M Bool := do
  let mut global_v : Ptr := global
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add root_1 1 344
  let t4 : Ptr ← Mem.load Ptr t3
  return ((SInt.ofBool 32 (!(!(t4 != Ptr.null)))) != 0)

/-- C function `mp_msg_log_buffer_set_silent`, ../.mpv/common/msg.c:1153.
-/
def mp_msg_log_buffer_set_silent [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (buffer : Ptr) (silent : Bool) : M Unit := do
  let mut buffer_v : Ptr := buffer
  let mut silent_v : Bool := silent
  let t1 : Ptr ← Ptr.add buffer_v 1 8
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add buffer_v 1 80
  Mem.store t3 silent_v
  let t4 : Ptr ← Ptr.add buffer_v 1 8
  let t5 : I32 ← Ext.pthread_mutex_unlock.call t4
  pure ()

/-- C function `mp_msg_log_buffer_destroy`, ../.mpv/common/msg.c:1160.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_log_buffer_destroy [Adjacency] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (buffer : Ptr) : M Unit := do
  let root_1 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut buffer_v : Ptr := buffer
    for _ in Once.mk do
      if (!(buffer_v != Ptr.null)) then
        return ()
      let t1 : Ptr ← Mem.load Ptr buffer_v
      Mem.store root_1 t1
      let t2 : Ptr ← Mem.load Ptr root_1
      let t3 : Ptr ← Ptr.add t2 1 8
      let t4 : I32 ← Ext.pthread_mutex_lock.call t3
      let mut n_2 : I32 := (0 : I32)
      let mut j35 := false
      for _ in Fuel.mk fuel do
        let t5 : Ptr ← Mem.load Ptr root_1
        let t6 : Ptr ← Ptr.add t5 1 192
        let t7 : I32 ← Mem.load I32 t6
        if !(decide (n_2 < t7)) then break
        for _ in Once.mk do
          let t8 : Ptr ← Mem.load Ptr root_1
          let t9 : Ptr ← Ptr.add t8 1 184
          let t10 : Ptr ← Mem.load Ptr t9
          let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt n_2)
          let t12 : Ptr ← Mem.load Ptr t11
          let t13 : Bool ← Ptr.eq t12 buffer_v
          if t13 then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let mut at__3 : U64 := (SInt.toU 64 n_2)
                let t14 : Ptr ← Mem.load Ptr root_1
                let t15 : Ptr ← Ptr.add t14 1 192
                let t16 : I32 ← Mem.load I32 t15
                let mut t17 : Unit := default
                if (decide (at__3 < (SInt.toU 64 t16))) then
                  t17 := ()
                else
                  Libc.«__assert_fail» Statics.str_253 Statics.str_205 (SInt.toU 32 (1171 : I32)) Statics.str_254
                  t17 := ()
                let t18 : Ptr ← Mem.load Ptr root_1
                let t19 : Ptr ← Ptr.add t18 1 184
                let t20 : Ptr ← Mem.load Ptr t19
                let t21 : Ptr ← Ptr.add t20 8 (UInt.toInt at__3)
                let t22 : Ptr ← Mem.load Ptr root_1
                let t23 : Ptr ← Ptr.add t22 1 184
                let t24 : Ptr ← Mem.load Ptr t23
                let t25 : Ptr ← Ptr.add t24 8 (UInt.toInt at__3)
                let t26 : Ptr ← Ptr.add t25 8 (SInt.toInt (1 : I32))
                let t27 : Ptr ← Mem.load Ptr root_1
                let t28 : Ptr ← Ptr.add t27 1 192
                let t29 : I32 ← Mem.load I32 t28
                let t30 : Ptr ← Libc.memmove t21 t26 ((((SInt.toU 64 t29) - at__3) - (SInt.toU 64 (1 : I32))) * (8 : U64))
                let t31 : Ptr ← Mem.load Ptr root_1
                let t32 : Ptr ← Ptr.add t31 1 192
                let t33 : I32 ← Mem.load I32 t32
                let t34 : I32 ← SInt.sub t33 1
                Mem.store t32 t34
              if !((0 : I32) != 0) then break
            j35 := true
            break
        if j35 then break
        let t36 : I32 := n_2
        let t37 : I32 ← SInt.add t36 1
        n_2 := t37
      if j35 then break
      let mut t38 : Unit := default
      if (!(Statics.str_255 != Ptr.null)) then
        t38 := ()
      else
        Libc.«__assert_fail» Statics.str_256 Statics.str_205 (SInt.toU 32 (1176 : I32)) Statics.str_254
        t38 := ()
      Libc.abort
    for _ in Fuel.mk fuel do
      let t39 : Ptr ← Ptr.add buffer_v 1 64
      let t40 : I32 ← Mem.load I32 t39
      if !(t40 != 0) then break
      let t41 : Ptr ← Common.Msg_c.log_buffer_read fuel buffer_v
      Talloc.ta_free t41
    let t42 : Ptr ← Ptr.add buffer_v 1 8
    let t43 : I32 ← Ext.pthread_mutex_destroy.call t42
    Talloc.ta_free buffer_v
    let t44 : Ptr ← Mem.load Ptr root_1
    let t45 : Ptr ← Ptr.add t44 1 312
    let t46 : U64 ← Mem.load U64 t45
    let t47 : U64 := (t46 + (SInt.toU 64 (1 : I32)))
    Mem.store t45 t47
    let t48 : Ptr ← Mem.load Ptr root_1
    let t49 : Ptr ← Ptr.add t48 1 8
    let t50 : I32 ← Ext.pthread_mutex_unlock.call t49
    pure ()
    : M Unit)
  Mem.popFrame [root_1]
  pure result

/-- C function `mp_msg_find_level`, ../.mpv/common/msg.c:1254.
-/
def mp_msg_find_level [Ext.strcasecmp] (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : U64 ← UInt.div (72 : U64) (8 : U64)
    if !(decide ((SInt.toU 64 n_1) < t1)) then break
    for _ in Once.mk do
      let t2 : Ptr ← Ptr.add Statics.g_mp_log_levels 8 (SInt.toInt n_1)
      let t3 : Ptr ← Mem.load Ptr t2
      let mut t7 : Bool := false
      if (t3 != Ptr.null) then
        let t4 : Ptr ← Ptr.add Statics.g_mp_log_levels 8 (SInt.toInt n_1)
        let t5 : Ptr ← Mem.load Ptr t4
        let t6 : I32 ← Ext.strcasecmp.call s_v t5
        t7 := (!(t6 != 0))
      if t7 then
        return n_1
    let t8 : I32 := n_1
    let t9 : I32 ← SInt.add t8 1
    n_1 := t9
  return (SInt.ofInt 32 (-1))

end Common.Common.Msg_c
