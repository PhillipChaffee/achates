import Achates
import Common.Statics
import Common.Externals
import Common.Common.Msg_c
import Common.Misc.Bstr_c
import Common.Misc.Bstr_h
import Common.Osdep.Threads_posix_h
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Msg_c

/-- C function `match_mod`, ../.mpv/common/msg.c:131.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def match_mod [Ext.bstr_eatstart] (fuel : Nat) (name : Ptr) (mod : Ptr) : M Bool := do
  let b_1 ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut name_v : Ptr := name
    let mut mod_v : Ptr := mod
    let t1 : I32 ← Libc.strcmp mod_v Statics.str_197
    if (!(t1 != 0)) then
      return ((1 : I32) != 0)
    let t2 : Agg ← Misc.Bstr_h.bstr0 fuel name_v
    Mem.storeAgg b_1 t2 8
    let t3 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_1 mod_v
    let mut t8 : Bool := false
    if ((SInt.ofBool 32 t3) != 0) then
      let t4 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_1 Statics.str_198
      let mut t7 : Bool := true
      if !((SInt.ofBool 32 t4) != 0) then
        let t5 : Ptr ← Ptr.add b_1 1 8
        let t6 : U64 ← Mem.load U64 t5
        t7 := (!(t6 != 0))
      t8 := t7
    return ((SInt.ofBool 32 t8) != 0)
    : M Bool)
  Mem.popFrame [b_1]
  pure result

/-- C function `update_loglevel`, ../.mpv/common/msg.c:140.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def update_loglevel [Ext.bstr_eatstart] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] (fuel : Nat) (log : Ptr) : M Unit := do
  let mut log_v : Ptr := log
  let t1 : Ptr ← Mem.load Ptr log_v
  let mut root_1 : Ptr := t1
  let t2 : Ptr ← Ptr.add root_1 1 8
  let t3 : I32 ← Ext.pthread_mutex_lock.call t2
  let t4 : Ptr ← Ptr.add root_1 1 172
  let t5 : I32 ← Mem.load I32 t4
  let t6 : I32 ← SInt.add (4 : I32) t5
  let mut level_2 : I32 := t6
  let t7 : Ptr ← Ptr.add root_1 1 176
  let t8 : Bool ← Mem.load Bool t7
  if t8 then
    let t9 : I32 := (SInt.ofInt 32 (-1))
    level_2 := t9
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t10 : Ptr ← Ptr.add root_1 1 144
    let t11 : Ptr ← Mem.load Ptr t10
    let mut t18 : Bool := false
    if (t11 != Ptr.null) then
      let t12 : Ptr ← Ptr.add root_1 1 144
      let t13 : Ptr ← Mem.load Ptr t12
      let t14 : I32 ← SInt.mul n_3 (2 : I32)
      let t15 : I32 ← SInt.add t14 (0 : I32)
      let t16 : Ptr ← Ptr.add t13 8 (SInt.toInt t15)
      let t17 : Ptr ← Mem.load Ptr t16
      t18 := (t17 != Ptr.null)
    if !t18 then break
    for _ in Once.mk do
      let t19 : Ptr ← Ptr.add log_v 1 16
      let t20 : Ptr ← Mem.load Ptr t19
      let t21 : Ptr ← Ptr.add root_1 1 144
      let t22 : Ptr ← Mem.load Ptr t21
      let t23 : I32 ← SInt.mul n_3 (2 : I32)
      let t24 : I32 ← SInt.add t23 (0 : I32)
      let t25 : Ptr ← Ptr.add t22 8 (SInt.toInt t24)
      let t26 : Ptr ← Mem.load Ptr t25
      let t27 : Bool ← Common.Msg_c.match_mod fuel t20 t26
      if t27 then
        let t28 : Ptr ← Ptr.add root_1 1 144
        let t29 : Ptr ← Mem.load Ptr t28
        let t30 : I32 ← SInt.mul n_3 (2 : I32)
        let t31 : I32 ← SInt.add t30 (1 : I32)
        let t32 : Ptr ← Ptr.add t29 8 (SInt.toInt t31)
        let t33 : Ptr ← Mem.load Ptr t32
        let t34 : I32 ← Common.Msg_c.mp_msg_find_level fuel t33
        level_2 := t34
    let t35 : I32 := n_3
    let t36 : I32 ← SInt.add t35 1
    n_3 := t36
  let t37 : Ptr ← Ptr.add log_v 1 32
  Mem.store t37 level_2
  let mut n_4 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t38 : Ptr ← Mem.load Ptr log_v
    let t39 : Ptr ← Ptr.add t38 1 192
    let t40 : I32 ← Mem.load I32 t39
    if !(decide (n_4 < t40)) then break
    for _ in Once.mk do
      let t41 : Ptr ← Mem.load Ptr log_v
      let t42 : Ptr ← Ptr.add t41 1 184
      let t43 : Ptr ← Mem.load Ptr t42
      let t44 : Ptr ← Ptr.add t43 8 (SInt.toInt n_4)
      let t45 : Ptr ← Mem.load Ptr t44
      let t46 : Ptr ← Ptr.add t45 1 104
      let t47 : I32 ← Mem.load I32 t46
      let mut buffer_level_5 : I32 := t47
      let t48 : I32 ← SInt.add (8 : I32) (2 : I32)
      if (buffer_level_5 == t48) then
        let t49 : I32 := (6 : I32)
        buffer_level_5 := t49
      let t50 : I32 ← SInt.add (8 : I32) (1 : I32)
      if (buffer_level_5 != t50) then
        let t51 : I32 := (if (decide (level_2 > buffer_level_5)) then level_2 else buffer_level_5)
        level_2 := t51
    let t52 : I32 := n_4
    let t53 : I32 ← SInt.add t52 1
    n_4 := t53
  let t54 : Ptr ← Mem.load Ptr log_v
  let t55 : Ptr ← Ptr.add t54 1 344
  let t56 : Ptr ← Mem.load Ptr t55
  if (t56 != Ptr.null) then
    let t57 : I32 := (if (decide (level_2 > (6 : I32))) then level_2 else (6 : I32))
    level_2 := t57
  let t58 : Ptr ← Mem.load Ptr log_v
  let t59 : Ptr ← Ptr.add t58 1 216
  let t60 : Ptr ← Mem.load Ptr t59
  if (t60 != Ptr.null) then
    let t61 : I32 := (if (decide (level_2 > (8 : I32))) then level_2 else (8 : I32))
    level_2 := t61
  let t62 : Ptr ← Ptr.add log_v 1 24
  let t63 : I32 ← Mem.load I32 t62
  let mut t66 : I32 := default
  if (decide (level_2 > t63)) then
    let t64 : Ptr ← Ptr.add log_v 1 24
    let t65 : I32 ← Mem.load I32 t64
    t66 := t65
  else
    t66 := level_2
  level_2 := t66
  let t67 : Ptr ← Ptr.add log_v 1 28
  Mem.store t67 level_2
  let t68 : Ptr ← Ptr.add log_v 1 40
  let t69 : Ptr ← Mem.load Ptr log_v
  let t70 : Ptr ← Ptr.add t69 1 312
  let t71 : U64 ← Mem.load U64 t70
  Mem.store t68 t71
  let t72 : Ptr ← Ptr.add root_1 1 8
  let t73 : I32 ← Ext.pthread_mutex_unlock.call t72
  pure ()

/-- C function `mp_msg_set_max_level`, ../.mpv/common/msg.c:171.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_msg_set_max_level [Ext.bstr_eatstart] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] (fuel : Nat) (log : Ptr) (lev : I32) : M Unit := do
  let mut log_v : Ptr := log
  let mut lev_v : I32 := lev
  let t1 : Ptr ← Mem.load Ptr log_v
  if (!(t1 != Ptr.null)) then
    return ()
  let t2 : Ptr ← Mem.load Ptr log_v
  let t3 : Ptr ← Ptr.add t2 1 8
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Ptr.add log_v 1 24
  let t6 : I32 := (if (decide (lev_v < (SInt.ofInt 32 (-1)))) then (SInt.ofInt 32 (-1)) else (if (decide (lev_v > (8 : I32))) then (8 : I32) else lev_v))
  Mem.store t5 t6
  let t7 : Ptr ← Mem.load Ptr log_v
  let t8 : Ptr ← Ptr.add t7 1 8
  let t9 : I32 ← Ext.pthread_mutex_unlock.call t8
  Common.Msg_c.update_loglevel fuel log_v
  pure ()

/-- C function `mp_msg_level`, ../.mpv/common/msg.c:183.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_msg_level [Ext.bstr_eatstart] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] (fuel : Nat) (log : Ptr) : M I32 := do
  let mut log_v : Ptr := log
  let t1 : Ptr ← Mem.load Ptr log_v
  let mut root_1 : Ptr := t1
  if (!(root_1 != Ptr.null)) then
    return (SInt.ofInt 32 (-1))
  let t2 : Ptr ← Ptr.add log_v 1 40
  let t3 : U64 ← Mem.load U64 t2
  let t4 : Ptr ← Ptr.add root_1 1 312
  let t5 : U64 ← Mem.load U64 t4
  if (t3 != t5) then
    Common.Msg_c.update_loglevel fuel log_v
  let t6 : Ptr ← Ptr.add log_v 1 28
  let t7 : I32 ← Mem.load I32 t6
  return t7

/-- C function `prepare_prefix`, ../.mpv/common/msg.c:220.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def prepare_prefix [Ext.abs] [Ext.vsnprintf] (fuel : Nat) (root : Ptr) (out : Ptr) (lev : I32) (term_lines : I32) : M Unit := do
  let up_clear_3 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut root_v : Ptr := root
    let mut out_v : Ptr := out
    let mut lev_v : I32 := lev
    let mut term_lines_v : I32 := term_lines
    let mut new_lines_1 : I32 := (if (lev_v == (4 : I32)) then term_lines_v else (0 : I32))
    let t1 : Ptr ← Ptr.add out_v 1 8
    let t2 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t1 t2
    let t3 : Bool ← Common.Msg_c.is_status_output fuel root_v lev_v
    if (!t3) then
      return ()
    let t4 : Ptr ← Ptr.add root_v 1 167
    let t5 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v lev_v
    let t6 : Ptr ← Ptr.add t4 1 (SInt.toInt t5)
    let t7 : Bool ← Mem.load Bool t6
    if (!t7) then
      let t8 : Ptr ← Ptr.add root_v 1 160
      let t9 : I32 ← Mem.load I32 t8
      if (t9 != 0) then
        let t10 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_73
        Misc.Bstr_c.bstr_xappend fuel root_v out_v t10
      let t11 : Ptr ← Ptr.add root_v 1 160
      Mem.store t11 new_lines_1
      return ()
    let mut t14 : Bool := false
    if (new_lines_1 != 0) then
      let t12 : Ptr ← Ptr.add root_v 1 160
      let t13 : I32 ← Mem.load I32 t12
      t14 := (!(t13 != 0))
    if t14 then
      let t15 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_200
      Misc.Bstr_c.bstr_xappend fuel root_v out_v t15
    else
      let mut t18 : Bool := false
      if (!(new_lines_1 != 0)) then
        let t16 : Ptr ← Ptr.add root_v 1 160
        let t17 : I32 ← Mem.load I32 t16
        t18 := (t17 != 0)
      if t18 then
        let t19 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_201
        Misc.Bstr_c.bstr_xappend fuel root_v out_v t19
    let mut line_skip_2 : I32 := (0 : I32)
    let t20 : Ptr ← Ptr.add root_v 1 160
    let t21 : I32 ← Mem.load I32 t20
    if (t21 != 0) then
      let t22 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_202
      Misc.Bstr_c.bstr_xappend fuel root_v out_v t22
      let t23 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_203
      Mem.storeAgg up_clear_3 t23 8
      let mut i_4 : I32 := (1 : I32)
      for _ in Fuel.mk fuel do
        let t24 : Ptr ← Ptr.add root_v 1 160
        let t25 : I32 ← Mem.load I32 t24
        if !(decide (i_4 < t25)) then break
        for _ in Once.mk do
          let t26 : Agg ← Mem.loadAgg up_clear_3 16 8
          Misc.Bstr_c.bstr_xappend fuel root_v out_v t26
        let t27 : I32 ← SInt.add i_4 1
        i_4 := t27
      let t28 : Ptr ← Ptr.add root_v 1 160
      let t29 : I32 ← Mem.load I32 t28
      let mut t34 : Bool := false
      if (decide (t29 > (0 : I32))) then
        let t30 : Ptr ← Ptr.add root_v 1 156
        let t31 : I32 ← Mem.load I32 t30
        let t32 : Ptr ← Ptr.add root_v 1 160
        let t33 : I32 ← Mem.load I32 t32
        t34 := (decide (t31 ≥ t33))
      let mut t35 : Unit := default
      if t34 then
        t35 := ()
      else
        Libc.«__assert_fail» Statics.str_204 Statics.str_205 (SInt.toU 32 (249 : I32)) Statics.str_206
        t35 := ()
      let t36 : Ptr ← Ptr.add root_v 1 156
      let t37 : I32 ← Mem.load I32 t36
      let t38 : Ptr ← Ptr.add root_v 1 160
      let t39 : I32 ← Mem.load I32 t38
      let t40 : I32 ← SInt.sub t37 t39
      line_skip_2 := t40
    if (new_lines_1 != 0) then
      let t41 : Ptr ← Ptr.add root_v 1 156
      let t42 : I32 ← Mem.load I32 t41
      let t43 : I32 ← SInt.sub t42 new_lines_1
      let mut t47 : I32 := default
      if (decide ((0 : I32) > t43)) then
        t47 := (0 : I32)
      else
        let t44 : Ptr ← Ptr.add root_v 1 156
        let t45 : I32 ← Mem.load I32 t44
        let t46 : I32 ← SInt.sub t45 new_lines_1
        t47 := t46
      let t48 : I32 ← SInt.sub line_skip_2 t47
      line_skip_2 := t48
    if (line_skip_2 != 0) then
      let t49 : I32 ← Ext.abs.call line_skip_2
      let t50 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel root_v out_v (if (decide (line_skip_2 > (0 : I32))) then Statics.str_207 else Statics.str_208) [(VArg.sint "int" t49)]
      pure ()
    let t51 : Ptr ← Ptr.add root_v 1 156
    let t52 : Ptr ← Ptr.add root_v 1 156
    let t53 : I32 ← Mem.load I32 t52
    let t54 : I32 ← SInt.sub t53 term_lines_v
    let mut t58 : I32 := default
    if (decide ((0 : I32) > t54)) then
      t58 := (0 : I32)
    else
      let t55 : Ptr ← Ptr.add root_v 1 156
      let t56 : I32 ← Mem.load I32 t55
      let t57 : I32 ← SInt.sub t56 term_lines_v
      t58 := t57
    Mem.store t51 t58
    let t59 : Ptr ← Ptr.add root_v 1 160
    Mem.store t59 new_lines_1
    let t60 : Ptr ← Ptr.add root_v 1 156
    let t61 : I32 ← Mem.load I32 t60
    let t62 : Ptr ← Ptr.add root_v 1 160
    let t63 : I32 ← Mem.load I32 t62
    let t64 : I32 ← SInt.add t61 t63
    Mem.store t60 t64
    pure ()
    : M Unit)
  Mem.popFrame [up_clear_3]
  pure result

/-- C function `msg_flush_status_line`, ../.mpv/common/msg.c:264.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def msg_flush_status_line [Ext.abs] [Ext.fprintf] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.vsnprintf] (fuel : Nat) (root : Ptr) (clear : Bool) : M Unit := do
  let fp_1 ← Mem.alloca 8 8
  let term_msg_2 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut root_v : Ptr := root
    let mut clear_v : Bool := clear
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add root_v 1 160
      let t2 : I32 ← Mem.load I32 t1
      if (!(t2 != 0)) then
        break
      let t3 : Ptr ← Common.Msg_c.term_msg_fp fuel root_v (4 : I32)
      Mem.store fp_1 t3
      if (!clear_v) then
        Ext.terminal_lock_output.call
        let t4 : Ptr ← Ptr.add root_v 1 167
        let t5 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v (4 : I32)
        let t6 : Ptr ← Ptr.add t4 1 (SInt.toInt t5)
        let t7 : Bool ← Mem.load Bool t6
        if t7 then
          let t8 : Ptr ← Mem.load Ptr fp_1
          let t9 : I32 ← Ext.fprintf.call t8 Statics.str_201 []
          pure ()
        let t10 : Ptr ← Mem.load Ptr fp_1
        let t11 : I32 ← Ext.fprintf.call t10 Statics.str_73 []
        Ext.terminal_unlock_output.call
        let t12 : Ptr ← Ptr.add root_v 1 156
        let t13 : I32 := (0 : I32)
        Mem.store t12 t13
        let t14 : Ptr ← Ptr.add root_v 1 160
        let t15 : I32 := (0 : I32)
        Mem.store t14 t15
        break
      Mem.store term_msg_2 Ptr.null
      let t16 : Ptr ← Ptr.add term_msg_2 1 8
      Mem.zero t16 8
      Common.Msg_c.prepare_prefix fuel root_v term_msg_2 (4 : I32) (0 : I32)
      let t17 : Ptr ← Ptr.add term_msg_2 1 8
      let t18 : U64 ← Mem.load U64 t17
      if (t18 != 0) then
        Ext.terminal_lock_output.call
        let t19 : Ptr ← Mem.load Ptr fp_1
        let t20 : Ptr ← Ptr.add term_msg_2 1 8
        let t21 : U64 ← Mem.load U64 t20
        let t22 : Ptr ← Mem.load Ptr term_msg_2
        let mut t24 : Ptr := default
        if (t22 != Ptr.null) then
          let t23 : Ptr ← Mem.load Ptr term_msg_2
          t24 := t23
        else
          t24 := Statics.str_50
        let t25 : I32 ← Ext.fprintf.call t19 Statics.str_59 [(VArg.sint "int" (UInt.toS 32 t21)), (VArg.ptr "char" t24)]
        Ext.terminal_unlock_output.call
        let t26 : Ptr ← Mem.load Ptr term_msg_2
        Talloc.ta_free t26
    let t27 : Ptr ← Ptr.add root_v 1 280
    let t28 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t27 t28
    pure ()
    : M Unit)
  Mem.popFrame [fp_1, term_msg_2]
  pure result

/-- C function `mp_msg_flush_status_line`, ../.mpv/common/msg.c:294.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_flush_status_line [Ext.abs] [Ext.fprintf] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (clear : Bool) : M Unit := do
  let mut log_v : Ptr := log
  let mut clear_v : Bool := clear
  let t1 : Ptr ← Mem.load Ptr log_v
  if (!(t1 != Ptr.null)) then
    return ()
  let t2 : Ptr ← Mem.load Ptr log_v
  let t3 : Ptr ← Ptr.add t2 1 8
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Mem.load Ptr log_v
  Common.Msg_c.msg_flush_status_line fuel t5 clear_v
  let t6 : Ptr ← Mem.load Ptr log_v
  let t7 : Ptr ← Ptr.add t6 1 8
  let t8 : I32 ← Ext.pthread_mutex_unlock.call t7
  pure ()

/-- C function `set_term_color`, ../.mpv/common/msg.c:325.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def set_term_color [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (text : Ptr) (c : I32) : M Unit := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut text_v : Ptr := text
  let mut c_v : I32 := c
  if (c_v == (SInt.ofInt 32 (-1))) then
    let t1 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_210
    Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v text_v t1
    return ()
  if (c_v == (0 : I32)) then
    let t2 : I32 ← SInt.add c_v (8 : I32)
    c_v := t2
  if (c_v == (15 : I32)) then
    let t3 : I32 ← SInt.sub c_v (8 : I32)
    c_v := t3
  let t4 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel talloc_ctx_v text_v Statics.str_211 [(VArg.sint "int" (if (decide (c_v ≥ (8 : I32))) then (9 : I32) else (3 : I32))), (VArg.sint "int" (SInt.band c_v (7 : I32)))]
  pure ()

/-- C function `set_msg_color`, ../.mpv/common/msg.c:340.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def set_msg_color [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (text : Ptr) (lev : I32) : M Unit := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut text_v : Ptr := text
  let mut lev_v : I32 := lev
  let t1 : Ptr ← Ptr.add Statics.s_Common_Msg_c_set_msg_color_v_colors 4 (SInt.toInt lev_v)
  let t2 : I32 ← Mem.load I32 t1
  Common.Msg_c.set_term_color fuel talloc_ctx_v text_v t2
  pure ()

/-- C function `pretty_print_module`, ../.mpv/common/msg.c:355.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def pretty_print_module [Ext.vsnprintf] (fuel : Nat) (root : Ptr) (text : Ptr) (v_prefix : Ptr) (lev : I32) : M Unit := do
  let mut root_v : Ptr := root
  let mut text_v : Ptr := text
  let mut v_prefix_v : Ptr := v_prefix
  let mut lev_v : I32 := lev
  let t1 : U64 ← Libc.strlen v_prefix_v
  let mut prefix_len_1 : U64 := t1
  let t2 : Ptr ← Ptr.add root_v 1 364
  let t3 : Ptr ← Ptr.add root_v 1 364
  let t4 : I32 ← Mem.load I32 t3
  let mut t7 : U64 := default
  if (decide ((SInt.toU 64 t4) > prefix_len_1)) then
    let t5 : Ptr ← Ptr.add root_v 1 364
    let t6 : I32 ← Mem.load I32 t5
    t7 := (SInt.toU 64 t6)
  else
    t7 := prefix_len_1
  let mut t13 : U64 := default
  if (decide ((SInt.toU 64 (10 : I32)) > t7)) then
    t13 := (SInt.toU 64 (10 : I32))
  else
    let t8 : Ptr ← Ptr.add root_v 1 364
    let t9 : I32 ← Mem.load I32 t8
    let mut t12 : U64 := default
    if (decide ((SInt.toU 64 t9) > prefix_len_1)) then
      let t10 : Ptr ← Ptr.add root_v 1 364
      let t11 : I32 ← Mem.load I32 t10
      t12 := (SInt.toU 64 t11)
    else
      t12 := prefix_len_1
    t13 := t12
  let t14 : I32 := (UInt.toS 32 t13)
  Mem.store t2 t14
  let t15 : Ptr ← Ptr.add root_v 1 164
  let t16 : I32 ← Common.Msg_c.term_msg_fileno fuel root_v lev_v
  let t17 : Ptr ← Ptr.add t15 1 (SInt.toInt t16)
  let t18 : Bool ← Mem.load Bool t17
  let mut color_2 : Bool := t18
  if color_2 then
    let mut mod_3 : U32 := (SInt.toU 32 (0 : I32))
    let mut i_4 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide ((SInt.toU 64 i_4) < prefix_len_1)) then break
      for _ in Once.mk do
        let t19 : Ptr ← Ptr.add v_prefix_v 1 (SInt.toInt i_4)
        let t20 : I8 ← Mem.load I8 t19
        let t21 : U32 := ((mod_3 * (SInt.toU 32 (33 : I32))) + (SInt.toU 32 t20))
        mod_3 := t21
      let t22 : I32 ← SInt.add i_4 1
      i_4 := t22
    let t23 : U32 ← UInt.rem (mod_3 + (SInt.toU 32 (1 : I32))) (SInt.toU 32 (15 : I32))
    Common.Msg_c.set_term_color fuel root_v text_v (UInt.toS 32 (t23 + (SInt.toU 32 (1 : I32))))
  let t24 : Ptr ← Ptr.add root_v 1 364
  let t25 : I32 ← Mem.load I32 t24
  let t26 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel root_v text_v Statics.str_213 [(VArg.sint "int" t25), (VArg.ptr "const char" v_prefix_v)]
  if color_2 then
    Common.Msg_c.set_term_color fuel root_v text_v (SInt.ofInt 32 (-1))
  let t27 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_214
  Misc.Bstr_c.bstr_xappend fuel root_v text_v t27
  if color_2 then
    Common.Msg_c.set_msg_color fuel root_v text_v lev_v
  pure ()

/-- C function `wakeup_log_file`, ../.mpv/common/msg.c:821.
-/
def wakeup_log_file [Ext.pthread_cond_broadcast] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (p : Ptr) : M Unit := do
  let mut p_v : Ptr := p
  let mut root_1 : Ptr := p_v
  let t1 : Ptr ← Ptr.add root_1 1 48
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add root_1 1 88
  let t4 : I32 ← Osdep.Threads_posix_h.mp_cond_broadcast fuel t3
  let t5 : Ptr ← Ptr.add root_1 1 48
  let t6 : I32 ← Ext.pthread_mutex_unlock.call t5
  pure ()

/-- C function `write_msg_to_buffers`, ../.mpv/common/msg.c:458.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def write_msg_to_buffers [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.«void(*)(void*)»] (fuel : Nat) (log : Ptr) (lev : I32) (text : Agg) : M Unit := do
  let text_p ← Mem.alloca 16 8
  let cl54 ← Mem.alloca 24 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    Mem.storeAgg text_p text 8
    let t1 : Ptr ← Mem.load Ptr log_v
    let mut root_1 : Ptr := t1
    let mut n_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t2 : Ptr ← Ptr.add root_1 1 192
      let t3 : I32 ← Mem.load I32 t2
      if !(decide (n_2 < t3)) then break
      for _ in Once.mk do
        let t4 : Ptr ← Ptr.add root_1 1 184
        let t5 : Ptr ← Mem.load Ptr t4
        let t6 : Ptr ← Ptr.add t5 8 (SInt.toInt n_2)
        let t7 : Ptr ← Mem.load Ptr t6
        let mut buffer_3 : Ptr := t7
        let mut wakeup_4 : Bool := ((0 : I32) != 0)
        let t8 : Ptr ← Ptr.add buffer_3 1 8
        let t9 : I32 ← Ext.pthread_mutex_lock.call t8
        let t10 : Ptr ← Ptr.add buffer_3 1 104
        let t11 : I32 ← Mem.load I32 t10
        let mut buffer_level_5 : I32 := t11
        let t12 : I32 ← SInt.add (8 : I32) (1 : I32)
        if (buffer_level_5 == t12) then
          let t13 : Ptr ← Ptr.add log_v 1 32
          let t14 : I32 ← Mem.load I32 t13
          buffer_level_5 := t14
        let t15 : I32 ← SInt.add (8 : I32) (2 : I32)
        if (buffer_level_5 == t15) then
          let t16 : Ptr ← Ptr.add log_v 1 32
          let t17 : I32 ← Mem.load I32 t16
          let mut t20 : I32 := default
          if (decide (t17 > (6 : I32))) then
            let t18 : Ptr ← Ptr.add log_v 1 32
            let t19 : I32 ← Mem.load I32 t18
            t20 := t19
          else
            t20 := (6 : I32)
          buffer_level_5 := t20
        if ((decide (lev_v ≤ buffer_level_5)) && (lev_v != (4 : I32))) then
          let t21 : Ptr ← Ptr.add buffer_3 1 104
          let t22 : I32 ← Mem.load I32 t21
          let t23 : I32 ← SInt.add (8 : I32) (2 : I32)
          if (t22 == t23) then
            let t24 : Ptr ← Ptr.add buffer_3 1 64
            let t25 : I32 ← Mem.load I32 t24
            let t26 : Ptr ← Ptr.add buffer_3 1 56
            let t27 : I32 ← Mem.load I32 t26
            if (t25 == t27) then
              let t28 : Ptr ← Ptr.add buffer_3 1 8
              let t29 : I32 ← Ext.pthread_mutex_unlock.call t28
              let t30 : Ptr ← Ptr.add root_1 1 48
              let t31 : I32 ← Ext.pthread_mutex_lock.call t30
              for _ in Fuel.mk fuel do
                let t32 : Ptr ← Ptr.add root_1 1 360
                let t33 : Bool ← Mem.load Bool t32
                let mut t35 : Bool := false
                if ((SInt.ofBool 32 t33) != 0) then
                  let t34 : Bool ← Common.Msg_c.log_buffer_full fuel buffer_3
                  t35 := ((SInt.ofBool 32 t34) != 0)
                if !t35 then break
                let t36 : Ptr ← Ptr.add root_1 1 88
                let t37 : Ptr ← Ptr.add root_1 1 48
                let t38 : I32 ← Osdep.Threads_posix_h.mp_cond_wait fuel t36 t37
                pure ()
              let t39 : Ptr ← Ptr.add root_1 1 48
              let t40 : I32 ← Ext.pthread_mutex_unlock.call t39
              let t41 : Ptr ← Ptr.add buffer_3 1 8
              let t42 : I32 ← Ext.pthread_mutex_lock.call t41
              pure ()
          let t43 : Ptr ← Ptr.add buffer_3 1 64
          let t44 : I32 ← Mem.load I32 t43
          let t45 : Ptr ← Ptr.add buffer_3 1 56
          let t46 : I32 ← Mem.load I32 t45
          if (t44 == t46) then
            let t47 : Ptr ← Common.Msg_c.log_buffer_read fuel buffer_3
            let mut skip_6 : Ptr := t47
            Talloc.ta_free skip_6
            let t48 : Ptr ← Ptr.add buffer_3 1 72
            let t49 : U64 ← Mem.load U64 t48
            let t50 : U64 := (t49 + (SInt.toU 64 (1 : I32)))
            Mem.store t48 t50
          let t51 : Ptr ← Talloc.ta_alloc_size Ptr.null (24 : U64)
          let t52 : Ptr ← Talloc.ta_dbg_set_loc t51 Statics.str_221
          let t53 : Ptr ← Ta.Ta_h.ta_oom_p fuel t52
          let mut entry_7 : Ptr := t53
          Mem.undefine cl54 24
          let t55 : Ptr ← Ptr.add log_v 1 16
          let t56 : Ptr ← Mem.load Ptr t55
          let t57 : Ptr ← Talloc.ta_xstrdup entry_7 t56
          Mem.store cl54 t57
          let t58 : Ptr ← Ptr.add cl54 1 8
          Mem.store t58 lev_v
          let t59 : Agg ← Mem.loadAgg text_p 16 8
          let t60 : Ptr ← Misc.Bstr_h.bstrdup0 fuel entry_7 t59
          let t61 : Ptr ← Ptr.add cl54 1 16
          Mem.store t61 t60
          let t62 : Agg ← Mem.loadAgg cl54 24 8
          Mem.storeAgg entry_7 t62 8
          let t63 : Ptr ← Ptr.add buffer_3 1 60
          let t64 : I32 ← Mem.load I32 t63
          let t65 : Ptr ← Ptr.add buffer_3 1 64
          let t66 : I32 ← Mem.load I32 t65
          let t67 : I32 ← SInt.add t64 t66
          let t68 : Ptr ← Ptr.add buffer_3 1 56
          let t69 : I32 ← Mem.load I32 t68
          let t70 : I32 ← SInt.rem t67 t69
          let mut pos_8 : I32 := t70
          let t71 : Ptr ← Ptr.add buffer_3 1 48
          let t72 : Ptr ← Mem.load Ptr t71
          let t73 : Ptr ← Ptr.add t72 8 (SInt.toInt pos_8)
          Mem.store t73 entry_7
          let t74 : Ptr ← Ptr.add buffer_3 1 64
          let t75 : I32 ← Mem.load I32 t74
          let t76 : I32 ← SInt.add t75 (1 : I32)
          Mem.store t74 t76
          let t77 : Ptr ← Ptr.add buffer_3 1 88
          let t78 : Ptr ← Mem.load Ptr t77
          let mut t81 : Bool := false
          if (t78 != Ptr.null) then
            let t79 : Ptr ← Ptr.add buffer_3 1 80
            let t80 : Bool ← Mem.load Bool t79
            t81 := (!t80)
          if t81 then
            let t82 : Bool := ((1 : I32) != 0)
            wakeup_4 := t82
        let t83 : Ptr ← Ptr.add buffer_3 1 8
        let t84 : I32 ← Ext.pthread_mutex_unlock.call t83
        if wakeup_4 then
          let t85 : Ptr ← Ptr.add buffer_3 1 88
          let t86 : Ptr ← Mem.load Ptr t85
          let t87 : Ptr ← Ptr.add buffer_3 1 96
          let t88 : Ptr ← Mem.load Ptr t87
          (match t86 with
            | Ptr.fn "Common.Encode_lavc_c.encoder_destroy" => Ext.Common_Encode_lavc_c_encoder_destroy.call t88
            | Ptr.fn "Common.Msg_c.destroy_log" => Common.Msg_c.destroy_log fuel t88
            | Ptr.fn "Common.Msg_c.wakeup_log_file" => Common.Msg_c.wakeup_log_file fuel t88
            | Ptr.fn "Common.Stats_c.stats_ctx_destroy" => Ext.Common_Stats_c_stats_ctx_destroy.call t88
            | Ptr.fn "Common.Stats_c.stats_destroy" => Ext.Common_Stats_c_stats_destroy.call t88
            | Ptr.fn "Options.M_option_c.free_str_list" => Ext.Options_M_option_c_free_str_list.call t88
            | Ptr.null => ub "call through a null pointer"
            | _ => Ext.«void(*)(void*)».call t86 t88)
      let t89 : I32 := n_2
      let t90 : I32 ← SInt.add t89 1
      n_2 := t90
    pure ()
    : M Unit)
  Mem.popFrame [text_p, cl54]
  pure result

/-- C function `mp_log_new`, ../.mpv/common/msg.c:735.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_log_new [Ext.ta_asprintf] (fuel : Nat) (talloc_ctx : Ptr) (parent : Ptr) (name : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut parent_v : Ptr := parent
  let mut name_v : Ptr := name
  let mut t1 : Unit := default
  if (parent_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_227 Statics.str_205 (SInt.toU 32 (738 : I32)) Statics.str_228
    t1 := ()
  let t2 : Ptr ← Talloc.ta_zalloc_size talloc_ctx_v (192 : U64)
  let t3 : Ptr ← Talloc.ta_dbg_set_loc t2 Statics.str_229
  let t4 : Ptr ← Ta.Ta_h.ta_oom_p fuel t3
  let mut log_1 : Ptr := t4
  let t5 : Ptr ← Mem.load Ptr parent_v
  if (!(t5 != Ptr.null)) then
    return log_1
  Talloc.ta_set_destructor log_1 (Ptr.fn "Common.Msg_c.destroy_log")
  let t6 : Ptr ← Mem.load Ptr parent_v
  Mem.store log_1 t6
  let t7 : Ptr ← Ptr.add log_1 1 24
  let t8 : I32 := (8 : I32)
  Mem.store t7 t8
  if (name_v != Ptr.null) then
    let t9 : Ptr ← Ptr.add name_v 1 (SInt.toInt (0 : I32))
    let t10 : I8 ← Mem.load I8 t9
    if ((SInt.toS 32 t10) == (33 : I32)) then
      let t11 : Ptr ← Ptr.add name_v 1 (SInt.toInt (1 : I32))
      name_v := t11
    else
      let t12 : Ptr ← Ptr.add name_v 1 (SInt.toInt (0 : I32))
      let t13 : I8 ← Mem.load I8 t12
      if ((SInt.toS 32 t13) == (47 : I32)) then
        let t14 : Ptr ← Ptr.add name_v 1 (SInt.toInt (1 : I32))
        name_v := t14
        let t15 : Ptr ← Ptr.add log_1 1 8
        let t16 : Ptr ← Talloc.ta_xstrdup log_1 name_v
        Mem.store t15 t16
      else
        let t17 : Ptr ← Ptr.add log_1 1 8
        let t18 : Ptr ← Ptr.add parent_v 1 8
        let t19 : Ptr ← Mem.load Ptr t18
        let mut t25 : Ptr := default
        if (t19 != Ptr.null) then
          let t20 : Ptr ← Ptr.add parent_v 1 8
          let t21 : Ptr ← Mem.load Ptr t20
          let t22 : Ptr ← Ext.ta_asprintf.call log_1 Statics.str_230 [(VArg.ptr "const char" t21), (VArg.ptr "const char" name_v)]
          let t23 : Ptr ← Ta.Ta_h.ta_oom_s fuel t22
          t25 := t23
        else
          let t24 : Ptr ← Talloc.ta_xstrdup log_1 name_v
          t25 := t24
        Mem.store t17 t25
    let t26 : Ptr ← Ptr.add log_1 1 16
    let t27 : Ptr ← Ptr.add parent_v 1 8
    let t28 : Ptr ← Mem.load Ptr t27
    let mut t34 : Ptr := default
    if (t28 != Ptr.null) then
      let t29 : Ptr ← Ptr.add parent_v 1 8
      let t30 : Ptr ← Mem.load Ptr t29
      let t31 : Ptr ← Ext.ta_asprintf.call log_1 Statics.str_230 [(VArg.ptr "const char" t30), (VArg.ptr "const char" name_v)]
      let t32 : Ptr ← Ta.Ta_h.ta_oom_s fuel t31
      t34 := t32
    else
      let t33 : Ptr ← Talloc.ta_xstrdup log_1 name_v
      t34 := t33
    Mem.store t26 t34
    let t35 : Ptr ← Ptr.add log_1 1 8
    let t36 : Ptr ← Mem.load Ptr t35
    let mut t41 : Bool := false
    if (t36 != Ptr.null) then
      let t37 : Ptr ← Ptr.add log_1 1 8
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Ptr ← Ptr.add t38 1 (SInt.toInt (0 : I32))
      let t40 : I8 ← Mem.load I8 t39
      t41 := (!(t40 != 0))
    if t41 then
      let t42 : Ptr ← Ptr.add log_1 1 8
      let t43 : Ptr := Ptr.null
      Mem.store t42 t43
    let t44 : Ptr ← Ptr.add log_1 1 16
    let t45 : Ptr ← Mem.load Ptr t44
    let t46 : Ptr ← Ptr.add t45 1 (SInt.toInt (0 : I32))
    let t47 : I8 ← Mem.load I8 t46
    if (!(t47 != 0)) then
      let t48 : Ptr ← Ptr.add log_1 1 16
      let t49 : Ptr := Statics.str_231
      Mem.store t48 t49
  else
    let t50 : Ptr ← Ptr.add log_1 1 8
    let t51 : Ptr ← Ptr.add parent_v 1 8
    let t52 : Ptr ← Mem.load Ptr t51
    let t53 : Ptr ← Talloc.ta_xstrdup log_1 t52
    Mem.store t50 t53
    let t54 : Ptr ← Ptr.add log_1 1 16
    let t55 : Ptr ← Ptr.add parent_v 1 16
    let t56 : Ptr ← Mem.load Ptr t55
    let t57 : Ptr ← Talloc.ta_xstrdup log_1 t56
    Mem.store t54 t57
  return log_1

/-- C function `mp_msg_init`, ../.mpv/common/msg.c:770.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_init [Ext.pthread_cond_init] [Ext.pthread_condattr_destroy] [Ext.pthread_condattr_init] [Ext.pthread_condattr_setclock] [Ext.pthread_mutex_init] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] [Ext.ta_asprintf] (fuel : Nat) (global : Ptr) : M Unit := do
  let dummy_2 ← Mem.alloca 192 8
  let cl6 ← Mem.alloca 368 8
  let result : Unit ← (do
    let mut global_v : Ptr := global
    let t1 : Ptr ← Mem.load Ptr global_v
    let mut t2 : Unit := default
    if (!(t1 != Ptr.null)) then
      t2 := ()
    else
      Libc.«__assert_fail» Statics.str_232 Statics.str_205 (SInt.toU 32 (772 : I32)) Statics.str_233
      t2 := ()
    let t3 : Ptr ← Talloc.ta_zalloc_size Ptr.null (368 : U64)
    let t4 : Ptr ← Talloc.ta_dbg_set_loc t3 Statics.str_234
    let t5 : Ptr ← Ta.Ta_h.ta_oom_p fuel t4
    let mut root_1 : Ptr := t5
    Mem.undefine cl6 368
    Mem.store cl6 global_v
    let t7 : Ptr ← Ptr.add cl6 1 8
    Mem.zero t7 40
    let t8 : Ptr ← Ptr.add cl6 1 48
    Mem.zero t8 40
    let t9 : Ptr ← Ptr.add cl6 1 88
    Mem.zero t9 56
    let t10 : Ptr ← Ptr.add cl6 1 144
    Mem.zero t10 8
    let t11 : Ptr ← Ptr.add cl6 1 152
    Mem.zero t11 1
    let t12 : Ptr ← Ptr.add cl6 1 153
    Mem.zero t12 1
    let t13 : Ptr ← Ptr.add cl6 1 154
    Mem.zero t13 1
    let t14 : Ptr ← Ptr.add cl6 1 156
    Mem.zero t14 4
    let t15 : Ptr ← Ptr.add cl6 1 160
    Mem.zero t15 4
    let t16 : Ptr ← Ptr.add cl6 1 164
    Mem.zero t16 3
    let t17 : Ptr ← Ptr.add cl6 1 167
    Mem.zero t17 3
    let t18 : Ptr ← Ptr.add cl6 1 172
    Mem.zero t18 4
    let t19 : Ptr ← Ptr.add cl6 1 176
    Mem.zero t19 1
    let t20 : Ptr ← Ptr.add cl6 1 177
    Mem.zero t20 1
    let t21 : Ptr ← Ptr.add cl6 1 184
    Mem.zero t21 8
    let t22 : Ptr ← Ptr.add cl6 1 192
    Mem.zero t22 4
    let t23 : Ptr ← Ptr.add cl6 1 200
    Mem.zero t23 8
    let t24 : Ptr ← Ptr.add cl6 1 208
    Mem.zero t24 8
    let t25 : Ptr ← Ptr.add cl6 1 216
    Mem.zero t25 8
    let t26 : Ptr ← Ptr.add cl6 1 224
    Mem.zero t26 16
    let t27 : Ptr ← Ptr.add cl6 1 240
    Mem.zero t27 16
    let t28 : Ptr ← Ptr.add cl6 1 256
    Mem.zero t28 16
    let t29 : Ptr ← Ptr.add cl6 1 272
    Mem.zero t29 16
    let t30 : Ptr ← Ptr.add cl6 1 288
    Mem.zero t30 8
    let t31 : Ptr ← Ptr.add cl6 1 296
    Mem.zero t31 16
    let t32 : Ptr ← Ptr.add cl6 1 312
    Mem.store t32 (SInt.toU 64 (1 : I32))
    let t33 : Ptr ← Ptr.add cl6 1 320
    Mem.zero t33 8
    let t34 : Ptr ← Ptr.add cl6 1 328
    Mem.zero t34 8
    let t35 : Ptr ← Ptr.add cl6 1 336
    Mem.zero t35 8
    let t36 : Ptr ← Ptr.add cl6 1 344
    Mem.zero t36 8
    let t37 : Ptr ← Ptr.add cl6 1 352
    Mem.zero t37 8
    let t38 : Ptr ← Ptr.add cl6 1 360
    Mem.zero t38 1
    let t39 : Ptr ← Ptr.add cl6 1 364
    Mem.zero t39 4
    let t40 : Agg ← Mem.loadAgg cl6 368 8
    Mem.storeAgg root_1 t40 8
    let t41 : Ptr ← Ptr.add root_1 1 8
    let t42 : I32 ← Osdep.Threads_posix_h.mp_mutex_init fuel t41
    let t43 : Ptr ← Ptr.add root_1 1 48
    let t44 : I32 ← Osdep.Threads_posix_h.mp_mutex_init fuel t43
    let t45 : Ptr ← Ptr.add root_1 1 88
    let t46 : I32 ← Osdep.Threads_posix_h.mp_cond_init fuel t45
    Mem.store dummy_2 root_1
    let t47 : Ptr ← Ptr.add dummy_2 1 8
    Mem.zero t47 8
    let t48 : Ptr ← Ptr.add dummy_2 1 16
    Mem.zero t48 8
    let t49 : Ptr ← Ptr.add dummy_2 1 24
    Mem.zero t49 4
    let t50 : Ptr ← Ptr.add dummy_2 1 28
    Mem.zero t50 4
    let t51 : Ptr ← Ptr.add dummy_2 1 32
    Mem.zero t51 4
    let t52 : Ptr ← Ptr.add dummy_2 1 40
    Mem.zero t52 8
    let t53 : Ptr ← Ptr.add dummy_2 1 48
    Mem.zero t53 144
    let t54 : Ptr ← Common.Msg_c.mp_log_new fuel root_1 dummy_2 Statics.str_50
    let mut log_3 : Ptr := t54
    Mem.store global_v log_3
    pure ()
    : M Unit)
  Mem.popFrame [dummy_2, cl6]
  pure result

/-- C function `mp_msg_log_buffer_read`, ../.mpv/common/msg.c:1192.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_log_buffer_read [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.ta_asprintf] (fuel : Nat) (buffer : Ptr) : M Ptr := do
  let cl13 ← Mem.alloca 24 8
  let result : Ptr ← (do
    let mut buffer_v : Ptr := buffer
    let mut res_1 : Ptr := Ptr.null
    let t1 : Ptr ← Ptr.add buffer_v 1 8
    let t2 : I32 ← Ext.pthread_mutex_lock.call t1
    let t3 : Ptr ← Ptr.add buffer_v 1 80
    let t4 : Bool ← Mem.load Bool t3
    let mut t7 : Bool := false
    if (!t4) then
      let t5 : Ptr ← Ptr.add buffer_v 1 64
      let t6 : I32 ← Mem.load I32 t5
      t7 := (t6 != 0)
    if t7 then
      let t8 : Ptr ← Ptr.add buffer_v 1 72
      let t9 : U64 ← Mem.load U64 t8
      if (t9 != 0) then
        let t10 : Ptr ← Talloc.ta_alloc_size Ptr.null (24 : U64)
        let t11 : Ptr ← Talloc.ta_dbg_set_loc t10 Statics.str_257
        let t12 : Ptr ← Ta.Ta_h.ta_oom_p fuel t11
        res_1 := t12
        Mem.undefine cl13 24
        Mem.store cl13 Statics.str_258
        let t14 : Ptr ← Ptr.add cl13 1 8
        Mem.store t14 (0 : I32)
        let t15 : Ptr ← Ptr.add buffer_v 1 72
        let t16 : U64 ← Mem.load U64 t15
        let t17 : Ptr ← Ext.ta_asprintf.call res_1 Statics.str_259 [(VArg.uint "long" t16)]
        let t18 : Ptr ← Ta.Ta_h.ta_oom_s fuel t17
        let t19 : Ptr ← Ptr.add cl13 1 16
        Mem.store t19 t18
        let t20 : Agg ← Mem.loadAgg cl13 24 8
        Mem.storeAgg res_1 t20 8
        let t21 : Ptr ← Ptr.add buffer_v 1 72
        let t22 : U64 := (SInt.toU 64 (0 : I32))
        Mem.store t21 t22
      else
        let t23 : Ptr ← Common.Msg_c.log_buffer_read fuel buffer_v
        res_1 := t23
    let t24 : Ptr ← Ptr.add buffer_v 1 8
    let t25 : I32 ← Ext.pthread_mutex_unlock.call t24
    return res_1
    : M Ptr)
  Mem.popFrame [cl13]
  pure result

/-- C function `log_file_thread`, ../.mpv/common/msg.c:790.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def log_file_thread [Ext.fflush] [Ext.fprintf] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_self] [Ext.pthread_setname_np] [Ext.strncpy] [Ext.ta_asprintf] (fuel : Nat) (p : Ptr) : M Ptr := do
  let mut p_v : Ptr := p
  let mut root_1 : Ptr := p_v
  Osdep.Threads_posix_h.mp_thread_set_name fuel Statics.str_235
  let t1 : Ptr ← Ptr.add root_1 1 48
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add root_1 1 360
    let t4 : Bool ← Mem.load Bool t3
    if !t4 then break
    let t5 : Ptr ← Ptr.add root_1 1 352
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Ptr ← Common.Msg_c.mp_msg_log_buffer_read fuel t6
    let mut e_2 : Ptr := t7
    if (e_2 != Ptr.null) then
      let t8 : Ptr ← Ptr.add root_1 1 48
      let t9 : I32 ← Ext.pthread_mutex_unlock.call t8
      let t10 : Ptr ← Ptr.add root_1 1 344
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : F64 ← Ext.mp_time_sec.call
      let t13 : Ptr ← Ptr.add e_2 1 8
      let t14 : I32 ← Mem.load I32 t13
      let t15 : Ptr ← Ptr.add Statics.g_mp_log_levels 8 (SInt.toInt t14)
      let t16 : Ptr ← Mem.load Ptr t15
      let t17 : Ptr ← Ptr.add t16 1 (SInt.toInt (0 : I32))
      let t18 : I8 ← Mem.load I8 t17
      let t19 : Ptr ← Mem.load Ptr e_2
      let t20 : Ptr ← Ptr.add e_2 1 16
      let t21 : Ptr ← Mem.load Ptr t20
      let t22 : I32 ← Ext.fprintf.call t11 Statics.str_236 [(VArg.f64 t12), (VArg.sint "int" (SInt.toS 32 t18)), (VArg.ptr "char" t19), (VArg.ptr "char" t21)]
      let t23 : Ptr ← Ptr.add root_1 1 344
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : I32 ← Ext.fflush.call t24
      let t26 : Ptr ← Ptr.add root_1 1 48
      let t27 : I32 ← Ext.pthread_mutex_lock.call t26
      Talloc.ta_free e_2
      let t28 : Ptr ← Ptr.add root_1 1 88
      let t29 : I32 ← Osdep.Threads_posix_h.mp_cond_broadcast fuel t28
      pure ()
    else
      let t30 : Ptr ← Ptr.add root_1 1 88
      let t31 : Ptr ← Ptr.add root_1 1 48
      let t32 : I32 ← Osdep.Threads_posix_h.mp_cond_wait fuel t30 t31
      pure ()
  let t33 : Ptr ← Ptr.add root_1 1 48
  let t34 : I32 ← Ext.pthread_mutex_unlock.call t33
  return Ptr.null

/-- C function `terminate_log_file_thread`, ../.mpv/common/msg.c:831.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def terminate_log_file_thread [Adjacency] [Ext.fclose] [Ext.pthread_cond_broadcast] [Ext.pthread_join] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (root : Ptr) : M Unit := do
  let mut root_v : Ptr := root
  let mut wait_terminate_1 : Bool := ((0 : I32) != 0)
  let t1 : Ptr ← Ptr.add root_v 1 48
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add root_v 1 360
  let t4 : Bool ← Mem.load Bool t3
  if t4 then
    let t5 : Ptr ← Ptr.add root_v 1 360
    let t6 : Bool := ((0 : I32) != 0)
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add root_v 1 88
    let t8 : I32 ← Osdep.Threads_posix_h.mp_cond_broadcast fuel t7
    let t9 : Bool := ((1 : I32) != 0)
    wait_terminate_1 := t9
  let t10 : Ptr ← Ptr.add root_v 1 48
  let t11 : I32 ← Ext.pthread_mutex_unlock.call t10
  if wait_terminate_1 then
    let t12 : Ptr ← Ptr.add root_v 1 336
    let t13 : U64 ← Mem.load U64 t12
    let t14 : I32 ← Ext.pthread_join.call t13 Ptr.null
    pure ()
  let t15 : Ptr ← Ptr.add root_v 1 352
  let t16 : Ptr ← Mem.load Ptr t15
  Common.Msg_c.mp_msg_log_buffer_destroy fuel t16
  let t17 : Ptr ← Ptr.add root_v 1 352
  let t18 : Ptr := Ptr.null
  Mem.store t17 t18
  let t19 : Ptr ← Ptr.add root_v 1 344
  let t20 : Ptr ← Mem.load Ptr t19
  if (t20 != Ptr.null) then
    let t21 : Ptr ← Ptr.add root_v 1 344
    let t22 : Ptr ← Mem.load Ptr t21
    let t23 : I32 ← Ext.fclose.call t22
    pure ()
  let t24 : Ptr ← Ptr.add root_v 1 344
  let t25 : Ptr := Ptr.null
  Mem.store t24 t25
  pure ()

/-- C function `check_new_path`, ../.mpv/common/msg.c:856.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def check_new_path [Ext.mp_get_user_path] (fuel : Nat) (global : Ptr) (opt : Ptr) (current_path : Ptr) : M Bool := do
  let mut global_v : Ptr := global
  let mut opt_v : Ptr := opt
  let mut current_path_v : Ptr := current_path
  let t1 : Ptr ← Talloc.ta_new_context Ptr.null
  let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
  let mut tmp_1 : Ptr := t2
  let mut res_2 : Bool := ((0 : I32) != 0)
  let t3 : Ptr ← Ext.mp_get_user_path.call tmp_1 global_v opt_v
  let mut new_path_3 : Ptr := t3
  if (!(new_path_3 != Ptr.null)) then
    let t4 : Ptr := Statics.str_50
    new_path_3 := t4
  let t5 : Ptr ← Mem.load Ptr current_path_v
  let mut t7 : Ptr := default
  if (t5 != Ptr.null) then
    let t6 : Ptr ← Mem.load Ptr current_path_v
    t7 := t6
  else
    t7 := Statics.str_50
  let mut old_path_4 : Ptr := t7
  let t8 : I32 ← Libc.strcmp old_path_4 new_path_3
  if (t8 != (0 : I32)) then
    let t9 : Ptr ← Mem.load Ptr current_path_v
    Talloc.ta_free t9
    let t10 : Ptr := Ptr.null
    Mem.store current_path_v t10
    let t11 : Ptr ← Ptr.add new_path_3 1 (SInt.toInt (0 : I32))
    let t12 : I8 ← Mem.load I8 t11
    if (t12 != 0) then
      let t13 : Ptr ← Talloc.ta_xstrdup Ptr.null new_path_3
      Mem.store current_path_v t13
    let t14 : Bool := ((1 : I32) != 0)
    res_2 := t14
  Talloc.ta_free tmp_1
  return res_2

/-- C function `mp_msg_uninit`, ../.mpv/common/msg.c:990.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_uninit [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.fclose] [Ext.fprintf] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_destroy] [Ext.pthread_join] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (global : Ptr) : M Unit := do
  let mut global_v : Ptr := global
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr global_v
  Common.Msg_c.mp_msg_flush_status_line fuel t3 ((1 : I32) != 0)
  let t4 : Ptr ← Ptr.add root_1 1 176
  let t5 : Bool ← Mem.load Bool t4
  let mut t10 : Bool := false
  if ((SInt.ofBool 32 t5) != 0) then
    let t6 : Ptr ← Ptr.add root_1 1 167
    let t7 : I32 ← Common.Msg_c.term_msg_fileno fuel root_1 (4 : I32)
    let t8 : Ptr ← Ptr.add t6 1 (SInt.toInt t7)
    let t9 : Bool ← Mem.load Bool t8
    t10 := ((SInt.ofBool 32 t9) != 0)
  if t10 then
    Ext.terminal_lock_output.call
    let t11 : Ptr ← Common.Msg_c.term_msg_fp fuel root_1 (4 : I32)
    let t12 : I32 ← Ext.fprintf.call t11 Statics.str_201 []
    Ext.terminal_unlock_output.call
  Common.Msg_c.terminate_log_file_thread fuel root_1
  let t13 : Ptr ← Ptr.add root_1 1 200
  let t14 : Ptr ← Mem.load Ptr t13
  Common.Msg_c.mp_msg_log_buffer_destroy fuel t14
  let t15 : Ptr ← Ptr.add root_1 1 208
  let t16 : Ptr ← Mem.load Ptr t15
  Common.Msg_c.mp_msg_log_buffer_destroy fuel t16
  let t17 : Ptr ← Ptr.add root_1 1 192
  let t18 : I32 ← Mem.load I32 t17
  let mut t19 : Unit := default
  if (t18 == (0 : I32)) then
    t19 := ()
  else
    Libc.«__assert_fail» Statics.str_241 Statics.str_205 (SInt.toU 32 (1002 : I32)) Statics.str_242
    t19 := ()
  let t20 : Ptr ← Ptr.add root_1 1 216
  let t21 : Ptr ← Mem.load Ptr t20
  if (t21 != Ptr.null) then
    let t22 : Ptr ← Ptr.add root_1 1 216
    let t23 : Ptr ← Mem.load Ptr t22
    let t24 : I32 ← Ext.fclose.call t23
    pure ()
  let t25 : Ptr ← Ptr.add root_1 1 328
  let t26 : Ptr ← Mem.load Ptr t25
  Talloc.ta_free t26
  let t27 : Ptr ← Ptr.add root_1 1 320
  let t28 : Ptr ← Mem.load Ptr t27
  Talloc.ta_free t28
  let t29 : Ptr ← Ptr.add Statics.g_m_option_type_msglevels 1 48
  let t30 : Ptr ← Mem.load Ptr t29
  let t31 : Ptr ← Ptr.add root_1 1 144
  (match t30 with
    | Ptr.fn "Common.Encode_lavc_c.encoder_destroy" => Ext.Common_Encode_lavc_c_encoder_destroy.call t31
    | Ptr.fn "Common.Msg_c.destroy_log" => Common.Msg_c.destroy_log fuel t31
    | Ptr.fn "Common.Msg_c.wakeup_log_file" => Common.Msg_c.wakeup_log_file fuel t31
    | Ptr.fn "Common.Stats_c.stats_ctx_destroy" => Ext.Common_Stats_c_stats_ctx_destroy.call t31
    | Ptr.fn "Common.Stats_c.stats_destroy" => Ext.Common_Stats_c_stats_destroy.call t31
    | Ptr.fn "Options.M_option_c.free_str_list" => Ext.Options_M_option_c_free_str_list.call t31
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«void(*)(void*)».call t30 t31)
  let t32 : Ptr ← Ptr.add root_1 1 8
  let t33 : I32 ← Ext.pthread_mutex_destroy.call t32
  let t34 : Ptr ← Ptr.add root_1 1 48
  let t35 : I32 ← Ext.pthread_mutex_destroy.call t34
  let t36 : Ptr ← Ptr.add root_1 1 88
  let t37 : I32 ← Osdep.Threads_posix_h.mp_cond_destroy fuel t36
  Talloc.ta_free root_1
  let t38 : Ptr := Ptr.null
  Mem.store global_v t38
  pure ()

/-- C function `mp_msg_log_buffer_resize`, ../.mpv/common/msg.c:1119.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_log_buffer_resize [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (buffer : Ptr) (size : I32) : M Unit := do
  let mut buffer_v : Ptr := buffer
  let mut size_v : I32 := size
  let t1 : Ptr ← Ptr.add buffer_v 1 8
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let mut t3 : Unit := default
  if (decide (size_v > (0 : I32))) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_245 Statics.str_205 (SInt.toU 32 (1123 : I32)) Statics.str_250
    t3 := ()
  let t4 : Ptr ← Ptr.add buffer_v 1 56
  let t5 : I32 ← Mem.load I32 t4
  let mut t13 : Bool := false
  if (decide (t5 < size_v)) then
    let t6 : Ptr ← Ptr.add buffer_v 1 60
    let t7 : I32 ← Mem.load I32 t6
    let t8 : Ptr ← Ptr.add buffer_v 1 64
    let t9 : I32 ← Mem.load I32 t8
    let t10 : I32 ← SInt.add t7 t9
    let t11 : Ptr ← Ptr.add buffer_v 1 56
    let t12 : I32 ← Mem.load I32 t11
    t13 := (decide (t10 ≤ t12))
  if t13 then
    let t14 : Ptr ← Ptr.add buffer_v 1 48
    let t15 : Ptr ← Ptr.add buffer_v 1 48
    let t16 : Ptr ← Mem.load Ptr t15
    let t17 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 size_v)
    let t18 : Ptr ← Talloc.ta_xrealloc_size buffer_v t16 t17
    let t19 : Ptr ← Talloc.ta_dbg_set_loc t18 Statics.str_251
    Mem.store t14 t19
  else
    let t20 : Ptr ← Ptr.add buffer_v 1 56
    let t21 : I32 ← Mem.load I32 t20
    if (t21 != size_v) then
      let t22 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 size_v)
      let t23 : Ptr ← Talloc.ta_alloc_size buffer_v t22
      let t24 : Ptr ← Talloc.ta_dbg_set_loc t23 Statics.str_252
      let t25 : Ptr ← Ta.Ta_h.ta_oom_p fuel t24
      let mut entries_1 : Ptr := t25
      let mut num_entries_2 : I32 := (0 : I32)
      let t26 : Ptr ← Ptr.add buffer_v 1 64
      let t27 : I32 ← Mem.load I32 t26
      let t28 : I32 ← SInt.sub t27 (1 : I32)
      let mut i_3 : I32 := t28
      for _ in Fuel.mk fuel do
        if !(decide (i_3 ≥ (0 : I32))) then break
        for _ in Once.mk do
          let t29 : Ptr ← Ptr.add buffer_v 1 60
          let t30 : I32 ← Mem.load I32 t29
          let t31 : I32 ← SInt.add t30 i_3
          let t32 : Ptr ← Ptr.add buffer_v 1 64
          let t33 : I32 ← Mem.load I32 t32
          let t34 : I32 ← SInt.rem t31 t33
          let mut entry_4 : I32 := t34
          let t35 : Ptr ← Ptr.add buffer_v 1 48
          let t36 : Ptr ← Mem.load Ptr t35
          let t37 : Ptr ← Ptr.add t36 8 (SInt.toInt entry_4)
          let t38 : Ptr ← Mem.load Ptr t37
          let mut res_5 : Ptr := t38
          if (decide (num_entries_2 < size_v)) then
            let t39 : I32 := num_entries_2
            let t40 : I32 ← SInt.add t39 1
            num_entries_2 := t40
            let t41 : Ptr ← Ptr.add entries_1 8 (SInt.toInt t39)
            Mem.store t41 res_5
          else
            Talloc.ta_free res_5
            let t42 : Ptr ← Ptr.add buffer_v 1 72
            let t43 : U64 ← Mem.load U64 t42
            let t44 : U64 := (t43 + (SInt.toU 64 (1 : I32)))
            Mem.store t42 t44
        let t45 : I32 := i_3
        let t46 : I32 ← SInt.sub t45 1
        i_3 := t46
      let t47 : Ptr ← Ptr.add buffer_v 1 48
      let t48 : Ptr ← Mem.load Ptr t47
      Talloc.ta_free t48
      let t49 : Ptr ← Ptr.add buffer_v 1 48
      Mem.store t49 entries_1
      let t50 : Ptr ← Ptr.add buffer_v 1 60
      let t51 : I32 := (0 : I32)
      Mem.store t50 t51
      let t52 : Ptr ← Ptr.add buffer_v 1 64
      Mem.store t52 num_entries_2
  let t53 : Ptr ← Ptr.add buffer_v 1 56
  Mem.store t53 size_v
  let t54 : Ptr ← Ptr.add buffer_v 1 8
  let t55 : I32 ← Ext.pthread_mutex_unlock.call t54
  pure ()

/-- C function `mp_msg_log_buffer_new`, ../.mpv/common/msg.c:1072.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_log_buffer_new [Ext.pthread_mutex_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] (fuel : Nat) (global : Ptr) (size : I32) (level : I32) (wakeup_cb : Ptr) (wakeup_cb_ctx : Ptr) : M Ptr := do
  let cl20 ← Mem.alloca 112 8
  let result : Ptr ← (do
    let mut global_v : Ptr := global
    let mut size_v : I32 := size
    let mut level_v : I32 := level
    let mut wakeup_cb_v : Ptr := wakeup_cb
    let mut wakeup_cb_ctx_v : Ptr := wakeup_cb_ctx
    let t1 : Ptr ← Mem.load Ptr global_v
    let t2 : Ptr ← Mem.load Ptr t1
    let mut root_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add root_1 1 8
    let t4 : I32 ← Ext.pthread_mutex_lock.call t3
    let t5 : I32 ← SInt.add (8 : I32) (1 : I32)
    if (level_v == t5) then
      let t6 : Ptr ← Ptr.add root_1 1 200
      let t7 : Ptr ← Mem.load Ptr t6
      if (t7 != Ptr.null) then
        let t8 : Ptr ← Ptr.add root_1 1 200
        let t9 : Ptr ← Mem.load Ptr t8
        let mut buffer_2 : Ptr := t9
        let t10 : Ptr ← Ptr.add root_1 1 200
        let t11 : Ptr := Ptr.null
        Mem.store t10 t11
        Common.Msg_c.mp_msg_log_buffer_resize fuel buffer_2 size_v
        let t12 : Ptr ← Ptr.add buffer_2 1 88
        Mem.store t12 wakeup_cb_v
        let t13 : Ptr ← Ptr.add buffer_2 1 96
        Mem.store t13 wakeup_cb_ctx_v
        let t14 : Ptr ← Ptr.add root_1 1 8
        let t15 : I32 ← Ext.pthread_mutex_unlock.call t14
        return buffer_2
    let mut t16 : Unit := default
    if (decide (size_v > (0 : I32))) then
      t16 := ()
    else
      Libc.«__assert_fail» Statics.str_245 Statics.str_205 (SInt.toU 32 (1097 : I32)) Statics.str_246
      t16 := ()
    let t17 : Ptr ← Talloc.ta_alloc_size Ptr.null (112 : U64)
    let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_247
    let t19 : Ptr ← Ta.Ta_h.ta_oom_p fuel t18
    let mut buffer_3 : Ptr := t19
    Mem.undefine cl20 112
    Mem.store cl20 root_1
    let t21 : Ptr ← Ptr.add cl20 1 8
    Mem.zero t21 40
    let t22 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 size_v)
    let t23 : Ptr ← Talloc.ta_alloc_size buffer_3 t22
    let t24 : Ptr ← Talloc.ta_dbg_set_loc t23 Statics.str_248
    let t25 : Ptr ← Ta.Ta_h.ta_oom_p fuel t24
    let t26 : Ptr ← Ptr.add cl20 1 48
    Mem.store t26 t25
    let t27 : Ptr ← Ptr.add cl20 1 56
    Mem.store t27 size_v
    let t28 : Ptr ← Ptr.add cl20 1 60
    Mem.zero t28 4
    let t29 : Ptr ← Ptr.add cl20 1 64
    Mem.zero t29 4
    let t30 : Ptr ← Ptr.add cl20 1 72
    Mem.zero t30 8
    let t31 : Ptr ← Ptr.add cl20 1 80
    Mem.zero t31 1
    let t32 : Ptr ← Ptr.add cl20 1 88
    Mem.store t32 wakeup_cb_v
    let t33 : Ptr ← Ptr.add cl20 1 96
    Mem.store t33 wakeup_cb_ctx_v
    let t34 : Ptr ← Ptr.add cl20 1 104
    Mem.store t34 level_v
    let t35 : Agg ← Mem.loadAgg cl20 112 8
    Mem.storeAgg buffer_3 t35 8
    let t36 : Ptr ← Ptr.add buffer_3 1 8
    let t37 : I32 ← Osdep.Threads_posix_h.mp_mutex_init fuel t36
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let t38 : Ptr ← Ptr.add root_1 1 192
            let t39 : I32 ← Mem.load I32 t38
            let mut nextidx__4 : U64 := (SInt.toU 64 t39)
            let t40 : Ptr ← Ptr.add root_1 1 184
            let t41 : Ptr ← Mem.load Ptr t40
            let t42 : U64 ← Talloc.ta_get_size t41
            let t43 : U64 ← UInt.div t42 (8 : U64)
            if (decide (nextidx__4 ≥ t43)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t44 : Ptr ← Ptr.add root_1 1 184
                  let t45 : Ptr ← Ptr.add root_1 1 184
                  let t46 : Ptr ← Mem.load Ptr t45
                  let t47 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__4
                  let t48 : U64 ← Talloc.ta_calc_array_size (8 : U64) t47
                  let t49 : Ptr ← Talloc.ta_xrealloc_size root_1 t46 t48
                  let t50 : Ptr ← Talloc.ta_dbg_set_loc t49 Statics.str_249
                  Mem.store t44 t50
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t51 : Ptr ← Ptr.add root_1 1 184
        let t52 : Ptr ← Mem.load Ptr t51
        let t53 : Ptr ← Ptr.add root_1 1 192
        let t54 : I32 ← Mem.load I32 t53
        let t55 : Ptr ← Ptr.add t52 8 (SInt.toInt t54)
        Mem.store t55 buffer_3
        let t56 : Ptr ← Ptr.add root_1 1 192
        let t57 : I32 ← Mem.load I32 t56
        let t58 : I32 ← SInt.add t57 1
        Mem.store t56 t58
      if !((0 : I32) != 0) then break
    let t59 : Ptr ← Ptr.add root_1 1 312
    let t60 : U64 ← Mem.load U64 t59
    let t61 : U64 := (t60 + (SInt.toU 64 (1 : I32)))
    Mem.store t59 t61
    let t62 : Ptr ← Ptr.add root_1 1 8
    let t63 : I32 ← Ext.pthread_mutex_unlock.call t62
    return buffer_3
    : M Ptr)
  Mem.popFrame [cl20]
  pure result

/-- C function `mp_msg_set_early_logging_raw`, ../.mpv/common/msg.c:1033.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_set_early_logging_raw [Adjacency] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] (fuel : Nat) (global : Ptr) (enable : Bool) (root_logbuf : Ptr) (size : I32) (level : I32) : M Unit := do
  let mut global_v : Ptr := global
  let mut enable_v : Bool := enable
  let mut root_logbuf_v : Ptr := root_logbuf
  let mut size_v : I32 := size
  let mut level_v : I32 := level
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add root_1 1 8
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Mem.load Ptr root_logbuf_v
  if ((SInt.ofBool 32 enable_v) != (SInt.ofBool 32 (!(!(t5 != Ptr.null))))) then
    if enable_v then
      let t6 : Ptr ← Ptr.add root_1 1 8
      let t7 : I32 ← Ext.pthread_mutex_unlock.call t6
      let t8 : Ptr ← Common.Msg_c.mp_msg_log_buffer_new fuel global_v size_v level_v Ptr.null Ptr.null
      let mut buf_2 : Ptr := t8
      let t9 : Ptr ← Ptr.add root_1 1 8
      let t10 : I32 ← Ext.pthread_mutex_lock.call t9
      let t11 : Ptr ← Mem.load Ptr root_logbuf_v
      let mut t12 : Unit := default
      if (!(t11 != Ptr.null)) then
        t12 := ()
      else
        Libc.«__assert_fail» Statics.str_243 Statics.str_205 (SInt.toU 32 (1046 : I32)) Statics.str_244
        t12 := ()
      Mem.store root_logbuf_v buf_2
    else
      let t13 : Ptr ← Mem.load Ptr root_logbuf_v
      let mut buf_3 : Ptr := t13
      let t14 : Ptr := Ptr.null
      Mem.store root_logbuf_v t14
      let t15 : Ptr ← Ptr.add root_1 1 8
      let t16 : I32 ← Ext.pthread_mutex_unlock.call t15
      Common.Msg_c.mp_msg_log_buffer_destroy fuel buf_3
      return ()
  let t17 : Ptr ← Ptr.add root_1 1 8
  let t18 : I32 ← Ext.pthread_mutex_unlock.call t17
  pure ()

/-- C function `mp_msg_set_early_logging`, ../.mpv/common/msg.c:1060.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_set_early_logging [Adjacency] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] (fuel : Nat) (global : Ptr) (enable : Bool) : M Unit := do
  let mut global_v : Ptr := global
  let mut enable_v : Bool := enable
  let t1 : Ptr ← Mem.load Ptr global_v
  let t2 : Ptr ← Mem.load Ptr t1
  let mut root_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add root_1 1 200
  let t4 : I32 ← SInt.add (8 : I32) (1 : I32)
  Common.Msg_c.mp_msg_set_early_logging_raw fuel global_v enable_v t3 (100 : I32) t4
  let t5 : Ptr ← Ptr.add root_1 1 208
  let t6 : I32 ← SInt.add (8 : I32) (2 : I32)
  Common.Msg_c.mp_msg_set_early_logging_raw fuel global_v enable_v t5 (5000 : I32) t6
  pure ()

end Common.Common.Msg_c
