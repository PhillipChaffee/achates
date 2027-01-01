import Achates
import Achates.Destructor
import Common.Statics
import Common.Externals
import Common.Common.Av_common_c
import Common.Common.Msg_c
import Common.Common.Msg_c.Part2
import Common.Common.Msg_c.Part4
import Common.Common.Tags_c
import Common.Osdep.Threads_posix_h
import Common.Sys.Timestamp_h
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Encode_lavc_c

/-- C function `encode_lavc_discontinuity`, ../.mpv/common/encode_lavc.c:435.
-/
def encode_lavc_discontinuity [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (ctx : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  if (!(ctx_v != Ptr.null)) then
    return ()
  let t1 : Ptr ← Ptr.add ctx_v 1 48
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add ctx_v 1 96
  let t4 : F64 := (-(Float.ofBits 0x43e0000000000000))
  Mem.store t3 t4
  let t5 : Ptr ← Ptr.add ctx_v 1 48
  let t6 : I32 ← Ext.pthread_mutex_unlock.call t5
  pure ()

/-- C function `encode_lavc_free`, ../.mpv/common/encode_lavc.c:188.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_free [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_write_trailer] [Ext.avformat_free_context] [Ext.avio_closep] [Ext.avio_size] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) : M Bool := do
  let mut ctx_v : Ptr := ctx
  let mut res_1 : Bool := ((1 : I32) != 0)
  if (!(ctx_v != Ptr.null)) then
    return res_1
  let t1 : Ptr ← Ptr.add ctx_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_2 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_2 1 8
  let t4 : Bool ← Mem.load Bool t3
  let mut t7 : Bool := false
  if (!t4) then
    let t5 : Ptr ← Ptr.add p_2 1 32
    let t6 : Bool ← Mem.load Bool t5
    t7 := (!t6)
  if t7 then
    let t8 : Ptr ← Mem.load Ptr p_2
    Common.Msg_c.mp_msg fuel t8 (0 : I32) Statics.str_117 []
    let t9 : Ptr ← Ptr.add p_2 1 8
    let t10 : Bool := ((1 : I32) != 0)
    Mem.store t9 t10
  let t11 : Ptr ← Ptr.add p_2 1 8
  let t12 : Bool ← Mem.load Bool t11
  let mut t15 : Bool := false
  if (!t12) then
    let t13 : Ptr ← Ptr.add p_2 1 32
    let t14 : Bool ← Mem.load Bool t13
    t15 := ((SInt.ofBool 32 t14) != 0)
  if t15 then
    let t16 : Ptr ← Ptr.add p_2 1 24
    let t17 : Ptr ← Mem.load Ptr t16
    let t18 : I32 ← Ext.av_write_trailer.call t17
    if (decide (t18 < (0 : I32))) then
      let t19 : Ptr ← Mem.load Ptr p_2
      Common.Msg_c.mp_msg fuel t19 (1 : I32) Statics.str_118 []
    let t20 : Ptr ← Mem.load Ptr p_2
    let t21 : Ptr ← Ptr.add p_2 1 72
    let t22 : I64 ← Mem.load I64 t21
    Common.Msg_c.mp_msg fuel t20 (3 : I32) Statics.str_119 [(VArg.sint "long long" t22)]
    let t23 : Ptr ← Mem.load Ptr p_2
    let t24 : Ptr ← Ptr.add p_2 1 64
    let t25 : I64 ← Mem.load I64 t24
    Common.Msg_c.mp_msg fuel t23 (3 : I32) Statics.str_120 [(VArg.sint "long long" t25)]
    let t26 : Ptr ← Mem.load Ptr p_2
    let t27 : Ptr ← Ptr.add p_2 1 24
    let t28 : Ptr ← Mem.load Ptr t27
    let t29 : Ptr ← Ptr.add t28 1 32
    let t30 : Ptr ← Mem.load Ptr t29
    let t31 : I64 ← Ext.avio_size.call t30
    let t32 : Ptr ← Ptr.add p_2 1 72
    let t33 : I64 ← Mem.load I64 t32
    let t34 : I64 ← SInt.sub (SInt.toS 64 t31) t33
    let t35 : Ptr ← Ptr.add p_2 1 64
    let t36 : I64 ← Mem.load I64 t35
    let t37 : I64 ← SInt.sub t34 t36
    Common.Msg_c.mp_msg fuel t26 (3 : I32) Statics.str_121 [(VArg.sint "long long" t37)]
  let t38 : Ptr ← Ptr.add p_2 1 24
  let t39 : Ptr ← Mem.load Ptr t38
  let t40 : Ptr ← Ptr.add t39 1 32
  let t41 : I32 ← Ext.avio_closep.call t40
  let mut t44 : Bool := false
  if (decide (t41 < (0 : I32))) then
    let t42 : Ptr ← Ptr.add p_2 1 8
    let t43 : Bool ← Mem.load Bool t42
    t44 := (!t43)
  if t44 then
    let t45 : Ptr ← Mem.load Ptr p_2
    Common.Msg_c.mp_msg fuel t45 (1 : I32) Statics.str_122 []
    let t46 : Ptr ← Ptr.add p_2 1 8
    let t47 : Bool := ((1 : I32) != 0)
    Mem.store t46 t47
  let t48 : Ptr ← Ptr.add p_2 1 24
  let t49 : Ptr ← Mem.load Ptr t48
  Ext.avformat_free_context.call t49
  let t50 : Ptr ← Ptr.add p_2 1 8
  let t51 : Bool ← Mem.load Bool t50
  let t52 : Bool := ((SInt.ofBool 32 (!t51)) != 0)
  res_1 := t52
  let t53 : Ptr ← Ptr.add ctx_v 1 48
  let t54 : I32 ← Ext.pthread_mutex_destroy.call t53
  Talloc.ta_free ctx_v
  return res_1

/-- C function `encode_lavc_init`, ../.mpv/common/encode_lavc.c:97.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-makes: ta_asprintf and av_packet_alloc, taken as parameters, write only the object they make, as mpv's talloc and FFmpeg document them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_init [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_guess_format] [Ext.av_strdup] [Ext.av_write_trailer] [Ext.avformat_alloc_context] [Ext.avformat_free_context] [Ext.avio_closep] [Ext.avio_size] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_get_config_group] [Ext.mp_get_user_path] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (global : Ptr) : M Ptr := do
  let ctx_1 ← Mem.alloca 8 8
  let p_2 ← Mem.alloca 8 8
  let filename_3 ← Mem.alloca 8 8
  let path_5 ← Mem.alloca 8 8
  let cl5 ← Mem.alloca 104 8
  let result : Ptr ← (do
    let mut global_v : Ptr := global
    for _ in Once.mk do
      let t1 : Ptr ← Talloc.ta_alloc_size Ptr.null (104 : U64)
      let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_109
      let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
      Mem.store ctx_1 t3
      let t4 : Ptr ← Mem.load Ptr ctx_1
      Mem.undefine cl5 104
      Mem.store cl5 global_v
      let t6 : Ptr ← Mem.load Ptr ctx_1
      let t7 : Ptr ← Ext.mp_get_config_group.call t6 global_v Statics.g_encode_config
      let t8 : Ptr ← Ptr.add cl5 1 8
      Mem.store t8 t7
      let t9 : Ptr ← Mem.load Ptr ctx_1
      let t10 : Ptr ← Mem.load Ptr global_v
      let t11 : Ptr ← Common.Msg_c.mp_log_new fuel t9 t10 Statics.str_110
      let t12 : Ptr ← Ptr.add cl5 1 16
      Mem.store t12 t11
      let t13 : Ptr ← Mem.load Ptr ctx_1
      let t14 : Ptr ← Talloc.ta_zalloc_size t13 (96 : U64)
      let t15 : Ptr ← Talloc.ta_dbg_set_loc t14 Statics.str_111
      let t16 : Ptr ← Ta.Ta_h.ta_oom_p fuel t15
      let t17 : Ptr ← Ptr.add cl5 1 24
      Mem.store t17 t16
      let t18 : Ptr ← Ptr.add cl5 1 32
      Mem.zero t18 8
      let t19 : Ptr ← Ptr.add cl5 1 40
      Mem.zero t19 8
      let t20 : Ptr ← Ptr.add cl5 1 48
      Mem.zero t20 40
      let t21 : Ptr ← Ptr.add cl5 1 88
      Mem.zero t21 8
      let t22 : Ptr ← Ptr.add cl5 1 96
      Mem.zero t22 8
      let t23 : Agg ← Mem.loadAgg cl5 104 8
      Mem.storeAgg t4 t23 8
      let t24 : Ptr ← Mem.load Ptr ctx_1
      let t25 : Ptr ← Ptr.add t24 1 48
      let t26 : I32 ← Osdep.Threads_posix_h.mp_mutex_init fuel t25
      let t27 : Ptr ← Mem.load Ptr ctx_1
      let t28 : Ptr ← Ptr.add t27 1 24
      let t29 : Ptr ← Mem.load Ptr t28
      Mem.store p_2 t29
      let t30 : Ptr ← Mem.load Ptr p_2
      let t31 : Ptr ← Mem.load Ptr ctx_1
      let t32 : Ptr ← Ptr.add t31 1 16
      let t33 : Ptr ← Mem.load Ptr t32
      Mem.store t30 t33
      let t34 : Ptr ← Mem.load Ptr ctx_1
      let t35 : Ptr ← Ptr.add t34 1 8
      let t36 : Ptr ← Mem.load Ptr t35
      let t37 : Ptr ← Mem.load Ptr t36
      Mem.store filename_3 t37
      let t38 : Ptr ← Mem.load Ptr filename_3
      let t39 : I32 ← Libc.strcmp t38 Statics.str_82
      if (!(t39 != 0)) then
        let t40 : Ptr := Statics.str_112
        Mem.store filename_3 t40
      let t41 : Ptr ← Mem.load Ptr ctx_1
      Common.Encode_lavc_c.encode_lavc_discontinuity fuel t41
      let t42 : Ptr ← Mem.load Ptr p_2
      let t43 : Ptr ← Ptr.add t42 1 24
      let t44 : Ptr ← Ext.avformat_alloc_context.call
      Mem.store t43 t44
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t45 : Ptr ← Mem.load Ptr p_2
          let t46 : Ptr ← Ptr.add t45 1 24
          let t47 : Ptr ← Mem.load Ptr t46
          let mut oom_p__4 : Ptr := t47
          if (!(oom_p__4 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t48 : Ptr ← Mem.load Ptr ctx_1
      let t49 : Ptr ← Ptr.add t48 1 8
      let t50 : Ptr ← Mem.load Ptr t49
      let t51 : Ptr ← Ptr.add t50 1 8
      let t52 : Ptr ← Mem.load Ptr t51
      let mut t60 : Bool := false
      if (t52 != Ptr.null) then
        let t53 : Ptr ← Mem.load Ptr ctx_1
        let t54 : Ptr ← Ptr.add t53 1 8
        let t55 : Ptr ← Mem.load Ptr t54
        let t56 : Ptr ← Ptr.add t55 1 8
        let t57 : Ptr ← Mem.load Ptr t56
        let t58 : Ptr ← Ptr.add t57 1 (SInt.toInt (0 : I32))
        let t59 : I8 ← Mem.load I8 t58
        t60 := ((SInt.toS 32 t59) != 0)
      if t60 then
        let t61 : Ptr ← Mem.load Ptr ctx_1
        let t62 : Ptr ← Ptr.add t61 1 32
        let t63 : Ptr ← Mem.load Ptr ctx_1
        let t64 : Ptr ← Ptr.add t63 1 8
        let t65 : Ptr ← Mem.load Ptr t64
        let t66 : Ptr ← Ptr.add t65 1 8
        let t67 : Ptr ← Mem.load Ptr t66
        let t68 : Ptr ← Mem.load Ptr filename_3
        let t69 : Ptr ← Ext.av_guess_format.call t67 t68 Ptr.null
        Mem.store t62 t69
      else
        let t70 : Ptr ← Mem.load Ptr ctx_1
        let t71 : Ptr ← Ptr.add t70 1 32
        let t72 : Ptr ← Mem.load Ptr filename_3
        let t73 : Ptr ← Ext.av_guess_format.call Ptr.null t72 Ptr.null
        Mem.store t71 t73
      let t74 : Ptr ← Mem.load Ptr ctx_1
      let t75 : Ptr ← Ptr.add t74 1 32
      let t76 : Ptr ← Mem.load Ptr t75
      if (!(t76 != Ptr.null)) then
        let t77 : Ptr ← Mem.load Ptr ctx_1
        let t78 : Ptr ← Ptr.add t77 1 16
        let t79 : Ptr ← Mem.load Ptr t78
        Common.Msg_c.mp_msg fuel t79 (0 : I32) Statics.str_113 []
        break
      let t80 : Ptr ← Mem.load Ptr p_2
      let t81 : Ptr ← Ptr.add t80 1 24
      let t82 : Ptr ← Mem.load Ptr t81
      let t83 : Ptr ← Ptr.add t82 1 16
      let t84 : Ptr ← Mem.load Ptr ctx_1
      let t85 : Ptr ← Ptr.add t84 1 32
      let t86 : Ptr ← Mem.load Ptr t85
      Mem.store t83 t86
      let t87 : Ptr ← Mem.load Ptr filename_3
      let t88 : Ptr ← Ext.mp_get_user_path.call Ptr.null global_v t87
      Mem.store path_5 t88
      let t89 : Ptr ← Mem.load Ptr p_2
      let t90 : Ptr ← Ptr.add t89 1 24
      let t91 : Ptr ← Mem.load Ptr t90
      let t92 : Ptr ← Ptr.add t91 1 56
      let t93 : Ptr ← Mem.load Ptr path_5
      let t94 : Ptr ← Ext.av_strdup.call t93
      Mem.store t92 t94
      let t95 : Ptr ← Mem.load Ptr path_5
      Talloc.ta_free t95
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t96 : Ptr ← Mem.load Ptr p_2
          let t97 : Ptr ← Ptr.add t96 1 24
          let t98 : Ptr ← Mem.load Ptr t97
          let t99 : Ptr ← Ptr.add t98 1 56
          let t100 : Ptr ← Mem.load Ptr t99
          let mut oom_p__6 : Ptr := t100
          if (!(oom_p__6 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t101 : Ptr ← Mem.load Ptr ctx_1
      return t101
    let t102 : Ptr ← Mem.load Ptr p_2
    let t103 : Ptr ← Ptr.add t102 1 8
    let t104 : Bool := ((1 : I32) != 0)
    Mem.store t103 t104
    let t105 : Ptr ← Mem.load Ptr ctx_1
    let t106 : Bool ← Common.Encode_lavc_c.encode_lavc_free fuel t105
    return Ptr.null
    : M Ptr)
  Mem.popFrame [ctx_1, p_2, filename_3, path_5, cl5]
  pure result

/-- C function `encode_lavc_set_metadata`, ../.mpv/common/encode_lavc.c:153.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_set_metadata [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.bstrcasecmp] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (metadata : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut metadata_v : Ptr := metadata
  let t1 : Ptr ← Ptr.add ctx_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add ctx_v 1 48
  let t4 : I32 ← Ext.pthread_mutex_lock.call t3
  let t5 : Ptr ← Ptr.add ctx_v 1 8
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : Ptr ← Ptr.add t6 1 57
  let t8 : Bool ← Mem.load Bool t7
  if t8 then
    let t9 : Ptr ← Ptr.add p_1 1 16
    let t10 : Ptr ← Common.Tags_c.mp_tags_dup fuel ctx_v metadata_v
    Mem.store t9 t10
  else
    let t11 : Ptr ← Ptr.add p_1 1 16
    let t12 : Ptr ← Talloc.ta_zalloc_size ctx_v (24 : U64)
    let t13 : Ptr ← Talloc.ta_dbg_set_loc t12 Statics.str_114
    let t14 : Ptr ← Ta.Ta_h.ta_oom_p fuel t13
    Mem.store t11 t14
  let t15 : Ptr ← Ptr.add ctx_v 1 8
  let t16 : Ptr ← Mem.load Ptr t15
  let t17 : Ptr ← Ptr.add t16 1 64
  let t18 : Ptr ← Mem.load Ptr t17
  if (t18 != Ptr.null) then
    let t19 : Ptr ← Ptr.add ctx_v 1 8
    let t20 : Ptr ← Mem.load Ptr t19
    let t21 : Ptr ← Ptr.add t20 1 64
    let t22 : Ptr ← Mem.load Ptr t21
    let mut kv_2 : Ptr := t22
    let mut n_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t23 : I32 ← SInt.mul n_3 (2 : I32)
      let t24 : Ptr ← Ptr.add kv_2 8 (SInt.toInt t23)
      let t25 : Ptr ← Mem.load Ptr t24
      if !(t25 != Ptr.null) then break
      for _ in Once.mk do
        let t26 : Ptr ← Ptr.add ctx_v 1 16
        let t27 : Ptr ← Mem.load Ptr t26
        let t28 : I32 ← SInt.mul n_3 (2 : I32)
        let t29 : I32 ← SInt.add t28 (0 : I32)
        let t30 : Ptr ← Ptr.add kv_2 8 (SInt.toInt t29)
        let t31 : Ptr ← Mem.load Ptr t30
        let t32 : I32 ← SInt.mul n_3 (2 : I32)
        let t33 : I32 ← SInt.add t32 (1 : I32)
        let t34 : Ptr ← Ptr.add kv_2 8 (SInt.toInt t33)
        let t35 : Ptr ← Mem.load Ptr t34
        Common.Msg_c.mp_msg fuel t27 (5 : I32) Statics.str_115 [(VArg.ptr "char" t31), (VArg.ptr "char" t35)]
        let t36 : Ptr ← Ptr.add p_1 1 16
        let t37 : Ptr ← Mem.load Ptr t36
        let t38 : I32 ← SInt.mul n_3 (2 : I32)
        let t39 : I32 ← SInt.add t38 (0 : I32)
        let t40 : Ptr ← Ptr.add kv_2 8 (SInt.toInt t39)
        let t41 : Ptr ← Mem.load Ptr t40
        let t42 : I32 ← SInt.mul n_3 (2 : I32)
        let t43 : I32 ← SInt.add t42 (1 : I32)
        let t44 : Ptr ← Ptr.add kv_2 8 (SInt.toInt t43)
        let t45 : Ptr ← Mem.load Ptr t44
        Common.Tags_c.mp_tags_set_str fuel t37 t41 t45
      let t46 : I32 := n_3
      let t47 : I32 ← SInt.add t46 1
      n_3 := t47
  let t48 : Ptr ← Ptr.add ctx_v 1 8
  let t49 : Ptr ← Mem.load Ptr t48
  let t50 : Ptr ← Ptr.add t49 1 72
  let t51 : Ptr ← Mem.load Ptr t50
  if (t51 != Ptr.null) then
    let t52 : Ptr ← Ptr.add ctx_v 1 8
    let t53 : Ptr ← Mem.load Ptr t52
    let t54 : Ptr ← Ptr.add t53 1 72
    let t55 : Ptr ← Mem.load Ptr t54
    let mut k_4 : Ptr := t55
    let mut n_5 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t56 : Ptr ← Ptr.add k_4 8 (SInt.toInt n_5)
      let t57 : Ptr ← Mem.load Ptr t56
      if !(t57 != Ptr.null) then break
      for _ in Once.mk do
        let t58 : Ptr ← Ptr.add ctx_v 1 16
        let t59 : Ptr ← Mem.load Ptr t58
        let t60 : Ptr ← Ptr.add k_4 8 (SInt.toInt n_5)
        let t61 : Ptr ← Mem.load Ptr t60
        Common.Msg_c.mp_msg fuel t59 (5 : I32) Statics.str_116 [(VArg.ptr "char" t61)]
        let t62 : Ptr ← Ptr.add p_1 1 16
        let t63 : Ptr ← Mem.load Ptr t62
        let t64 : Ptr ← Ptr.add k_4 8 (SInt.toInt n_5)
        let t65 : Ptr ← Mem.load Ptr t64
        Common.Tags_c.mp_tags_remove_str fuel t63 t65
      let t66 : I32 := n_5
      let t67 : I32 ← SInt.add t66 1
      n_5 := t67
  let t68 : Ptr ← Ptr.add ctx_v 1 48
  let t69 : I32 ← Ext.pthread_mutex_unlock.call t68
  pure ()

/-- C function `maybe_init_muxer`, ../.mpv/common/encode_lavc.c:228.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def maybe_init_muxer [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_dict_free] [Ext.av_dict_get] [Ext.av_dict_set] [Ext.avformat_write_header] [Ext.avio_open] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) : M Unit := do
  let p_1 ← Mem.alloca 8 8
  let opts_4 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut ctx_v : Ptr := ctx
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add ctx_v 1 24
      let t2 : Ptr ← Mem.load Ptr t1
      Mem.store p_1 t2
      let t3 : Ptr ← Mem.load Ptr p_1
      let t4 : Ptr ← Ptr.add t3 1 32
      let t5 : Bool ← Mem.load Bool t4
      let mut t9 : Bool := true
      if !((SInt.ofBool 32 t5) != 0) then
        let t6 : Ptr ← Mem.load Ptr p_1
        let t7 : Ptr ← Ptr.add t6 1 8
        let t8 : Bool ← Mem.load Bool t7
        t9 := ((SInt.ofBool 32 t8) != 0)
      if t9 then
        return ()
      let mut n_2 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t10 : Ptr ← Mem.load Ptr p_1
        let t11 : Ptr ← Ptr.add t10 1 48
        let t12 : I32 ← Mem.load I32 t11
        if !(decide (n_2 < t12)) then break
        for _ in Once.mk do
          let t13 : Ptr ← Mem.load Ptr p_1
          let t14 : Ptr ← Ptr.add t13 1 40
          let t15 : Ptr ← Mem.load Ptr t14
          let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt n_2)
          let t17 : Ptr ← Mem.load Ptr t16
          let t18 : Ptr ← Ptr.add t17 1 112
          let t19 : Ptr ← Mem.load Ptr t18
          if (!(t19 != Ptr.null)) then
            return ()
        let t20 : I32 := n_2
        let t21 : I32 ← SInt.add t20 1
        n_2 := t21
      let t22 : Ptr ← Mem.load Ptr p_1
      let t23 : Ptr ← Ptr.add t22 1 24
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : Ptr ← Ptr.add t24 1 16
      let t26 : Ptr ← Mem.load Ptr t25
      let t27 : Ptr ← Ptr.add t26 1 44
      let t28 : I32 ← Mem.load I32 t27
      if (!((SInt.band t28 (1 : I32)) != 0)) then
        let t29 : Ptr ← Mem.load Ptr p_1
        let t30 : Ptr ← Mem.load Ptr t29
        let t31 : Ptr ← Mem.load Ptr p_1
        let t32 : Ptr ← Ptr.add t31 1 24
        let t33 : Ptr ← Mem.load Ptr t32
        let t34 : Ptr ← Ptr.add t33 1 56
        let t35 : Ptr ← Mem.load Ptr t34
        Common.Msg_c.mp_msg fuel t30 (3 : I32) Statics.str_123 [(VArg.ptr "char" t35)]
        let t36 : Ptr ← Mem.load Ptr p_1
        let t37 : Ptr ← Ptr.add t36 1 24
        let t38 : Ptr ← Mem.load Ptr t37
        let t39 : Ptr ← Ptr.add t38 1 32
        let t40 : Ptr ← Mem.load Ptr p_1
        let t41 : Ptr ← Ptr.add t40 1 24
        let t42 : Ptr ← Mem.load Ptr t41
        let t43 : Ptr ← Ptr.add t42 1 56
        let t44 : Ptr ← Mem.load Ptr t43
        let t45 : I32 ← Ext.avio_open.call t39 t44 (2 : I32)
        if (decide (t45 < (0 : I32))) then
          let t46 : Ptr ← Mem.load Ptr p_1
          let t47 : Ptr ← Mem.load Ptr t46
          let t48 : Ptr ← Mem.load Ptr p_1
          let t49 : Ptr ← Ptr.add t48 1 24
          let t50 : Ptr ← Mem.load Ptr t49
          let t51 : Ptr ← Ptr.add t50 1 56
          let t52 : Ptr ← Mem.load Ptr t51
          Common.Msg_c.mp_msg fuel t47 (0 : I32) Statics.str_124 [(VArg.ptr "char" t52)]
          break
      let t53 : Ptr ← Mem.load Ptr p_1
      let t54 : Ptr ← Ptr.add t53 1 56
      let t55 : F64 ← Ext.mp_time_sec.call
      Mem.store t54 t55
      let t56 : Ptr ← Mem.load Ptr p_1
      let t57 : Ptr ← Mem.load Ptr t56
      let t58 : Ptr ← Mem.load Ptr p_1
      let t59 : Ptr ← Ptr.add t58 1 24
      let t60 : Ptr ← Mem.load Ptr t59
      let t61 : Ptr ← Ptr.add t60 1 16
      let t62 : Ptr ← Mem.load Ptr t61
      let t63 : Ptr ← Ptr.add t62 1 8
      let t64 : Ptr ← Mem.load Ptr t63
      let t65 : Ptr ← Mem.load Ptr p_1
      let t66 : Ptr ← Ptr.add t65 1 24
      let t67 : Ptr ← Mem.load Ptr t66
      let t68 : Ptr ← Ptr.add t67 1 16
      let t69 : Ptr ← Mem.load Ptr t68
      let t70 : Ptr ← Mem.load Ptr t69
      Common.Msg_c.mp_msg fuel t57 (3 : I32) Statics.str_125 [(VArg.ptr "const char" t64), (VArg.ptr "const char" t70)]
      let t71 : Ptr ← Mem.load Ptr p_1
      let t72 : Ptr ← Ptr.add t71 1 16
      let t73 : Ptr ← Mem.load Ptr t72
      if (t73 != Ptr.null) then
        let mut i_3 : I32 := (0 : I32)
        for _ in Fuel.mk fuel do
          let t74 : Ptr ← Mem.load Ptr p_1
          let t75 : Ptr ← Ptr.add t74 1 16
          let t76 : Ptr ← Mem.load Ptr t75
          let t77 : Ptr ← Ptr.add t76 1 16
          let t78 : I32 ← Mem.load I32 t77
          if !(decide (i_3 < t78)) then break
          for _ in Once.mk do
            let t79 : Ptr ← Mem.load Ptr p_1
            let t80 : Ptr ← Ptr.add t79 1 24
            let t81 : Ptr ← Mem.load Ptr t80
            let t82 : Ptr ← Ptr.add t81 1 176
            let t83 : Ptr ← Mem.load Ptr p_1
            let t84 : Ptr ← Ptr.add t83 1 16
            let t85 : Ptr ← Mem.load Ptr t84
            let t86 : Ptr ← Mem.load Ptr t85
            let t87 : Ptr ← Ptr.add t86 8 (SInt.toInt i_3)
            let t88 : Ptr ← Mem.load Ptr t87
            let t89 : Ptr ← Mem.load Ptr p_1
            let t90 : Ptr ← Ptr.add t89 1 16
            let t91 : Ptr ← Mem.load Ptr t90
            let t92 : Ptr ← Ptr.add t91 1 8
            let t93 : Ptr ← Mem.load Ptr t92
            let t94 : Ptr ← Ptr.add t93 8 (SInt.toInt i_3)
            let t95 : Ptr ← Mem.load Ptr t94
            let t96 : I32 ← Ext.av_dict_set.call t82 t88 t95 (0 : I32)
            pure ()
          let t97 : I32 := i_3
          let t98 : I32 ← SInt.add t97 1
          i_3 := t98
      Mem.store opts_4 Ptr.null
      let t99 : Ptr ← Ptr.add ctx_v 1 8
      let t100 : Ptr ← Mem.load Ptr t99
      let t101 : Ptr ← Ptr.add t100 1 16
      let t102 : Ptr ← Mem.load Ptr t101
      Common.Av_common_c.mp_set_avdict fuel opts_4 t102
      let t103 : Ptr ← Mem.load Ptr p_1
      let t104 : Ptr ← Ptr.add t103 1 24
      let t105 : Ptr ← Mem.load Ptr t104
      let t106 : I32 ← Ext.avformat_write_header.call t105 opts_4
      if (decide (t106 < (0 : I32))) then
        let t107 : Ptr ← Mem.load Ptr p_1
        let t108 : Ptr ← Mem.load Ptr t107
        Common.Msg_c.mp_msg fuel t108 (0 : I32) Statics.str_126 []
        let t109 : Ptr ← Mem.load Ptr p_1
        let t110 : Ptr ← Ptr.add t109 1 8
        let t111 : Bool := ((1 : I32) != 0)
        Mem.store t110 t111
      else
        let t112 : Ptr ← Mem.load Ptr p_1
        let t113 : Ptr ← Mem.load Ptr t112
        let t114 : Ptr ← Mem.load Ptr opts_4
        Common.Av_common_c.mp_avdict_print_unset fuel t113 (2 : I32) t114
      Ext.av_dict_free.call opts_4
      let t115 : Ptr ← Mem.load Ptr p_1
      let t116 : Ptr ← Ptr.add t115 1 8
      let t117 : Bool ← Mem.load Bool t116
      if t117 then
        break
      let t118 : Ptr ← Mem.load Ptr p_1
      let t119 : Ptr ← Ptr.add t118 1 32
      let t120 : Bool := ((1 : I32) != 0)
      Mem.store t119 t120
      return ()
    let t121 : Ptr ← Mem.load Ptr p_1
    let t122 : Ptr ← Ptr.add t121 1 8
    let t123 : Bool := ((1 : I32) != 0)
    Mem.store t122 t123
    pure ()
    : M Unit)
  Mem.popFrame [p_1, opts_4]
  pure result

/-- C function `find_mux_stream`, ../.mpv/common/encode_lavc.c:288.
-/
def find_mux_stream (fuel : Nat) (ctx : Ptr) (codec_type : I32) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let mut codec_type_v : I32 := codec_type
  let t1 : Ptr ← Ptr.add ctx_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add p_1 1 48
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (n_2 < t4)) then break
    for _ in Once.mk do
      let t5 : Ptr ← Ptr.add p_1 1 40
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Ptr.add t6 8 (SInt.toInt n_2)
      let t8 : Ptr ← Mem.load Ptr t7
      let mut s_3 : Ptr := t8
      let t9 : Ptr ← Ptr.add s_3 1 96
      let t10 : I32 ← Mem.load I32 t9
      if (t10 == codec_type_v) then
        return s_3
    let t11 : I32 := n_2
    let t12 : I32 ← SInt.add t11 1
    n_2 := t12
  return Ptr.null

/-- C function `encode_lavc_expect_stream`, ../.mpv/common/encode_lavc.c:302.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_expect_stream [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.stream_type_name] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (type : U32) : M Unit := do
  let p_1 ← Mem.alloca 8 8
  let codec_type_2 ← Mem.alloca 4 4
  let dst_3 ← Mem.alloca 8 8
  let cl21 ← Mem.alloca 120 8
  let result : Unit ← (do
    let mut ctx_v : Ptr := ctx
    let mut type_v : U32 := type
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add ctx_v 1 24
      let t2 : Ptr ← Mem.load Ptr t1
      Mem.store p_1 t2
      let t3 : Ptr ← Ptr.add ctx_v 1 48
      let t4 : I32 ← Ext.pthread_mutex_lock.call t3
      let t5 : I32 ← Common.Av_common_c.mp_to_av_stream_type fuel (UInt.toS 32 type_v)
      Mem.store codec_type_2 t5
      let t6 : I32 ← Mem.load I32 codec_type_2
      let t7 : Ptr ← Common.Encode_lavc_c.find_mux_stream fuel ctx_v t6
      if (t7 != Ptr.null) then
        break
      let t8 : Ptr ← Mem.load Ptr p_1
      let t9 : Ptr ← Ptr.add t8 1 32
      let t10 : Bool ← Mem.load Bool t9
      if t10 then
        let t11 : Ptr ← Mem.load Ptr p_1
        let t12 : Ptr ← Mem.load Ptr t11
        Common.Msg_c.mp_msg fuel t12 (1 : I32) Statics.str_127 []
        let t13 : Ptr ← Mem.load Ptr p_1
        let t14 : Ptr ← Ptr.add t13 1 8
        let t15 : Bool := ((1 : I32) != 0)
        Mem.store t14 t15
        break
      let t16 : Ptr ← Mem.load Ptr p_1
      let t17 : Ptr ← Talloc.ta_alloc_size t16 (120 : U64)
      let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_128
      let t19 : Ptr ← Ta.Ta_h.ta_oom_p fuel t18
      Mem.store dst_3 t19
      let t20 : Ptr ← Mem.load Ptr dst_3
      Mem.undefine cl21 120
      let t22 : Ptr ← Mem.load Ptr p_1
      let t23 : Ptr ← Ptr.add t22 1 48
      let t24 : I32 ← Mem.load I32 t23
      Mem.store cl21 t24
      let t25 : Ptr ← Ptr.add cl21 1 4
      Mem.zero t25 80
      let t26 : Ptr ← Ptr.add cl21 1 88
      Mem.store t26 ctx_v
      let t27 : I32 ← Common.Av_common_c.mp_to_av_stream_type fuel (UInt.toS 32 type_v)
      let t28 : Ptr ← Ptr.add cl21 1 96
      Mem.store t28 t27
      let t29 : Ptr ← Ptr.add cl21 1 100
      Mem.zero t29 8
      let t30 : Ptr ← Ptr.add cl21 1 112
      Mem.zero t30 8
      let t31 : Agg ← Mem.loadAgg cl21 120 8
      Mem.storeAgg t20 t31 8
      let t32 : Ptr ← Mem.load Ptr dst_3
      let t33 : Ptr ← Ptr.add t32 1 4
      let t34 : Ptr ← Ext.stream_type_name.call type_v
      let t35 : I32 ← Ext.snprintf.call t33 (80 : U64) Statics.str_94 [(VArg.ptr "const char" t34)]
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let t36 : Ptr ← Mem.load Ptr p_1
              let t37 : Ptr ← Ptr.add t36 1 48
              let t38 : I32 ← Mem.load I32 t37
              let mut nextidx__4 : U64 := (SInt.toU 64 t38)
              let t39 : Ptr ← Mem.load Ptr p_1
              let t40 : Ptr ← Ptr.add t39 1 40
              let t41 : Ptr ← Mem.load Ptr t40
              let t42 : U64 ← Talloc.ta_get_size t41
              let t43 : U64 ← UInt.div t42 (8 : U64)
              if (decide (nextidx__4 ≥ t43)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t44 : Ptr ← Mem.load Ptr p_1
                    let t45 : Ptr ← Ptr.add t44 1 40
                    let t46 : Ptr ← Mem.load Ptr p_1
                    let t47 : Ptr ← Mem.load Ptr p_1
                    let t48 : Ptr ← Ptr.add t47 1 40
                    let t49 : Ptr ← Mem.load Ptr t48
                    let t50 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__4
                    let t51 : U64 ← Talloc.ta_calc_array_size (8 : U64) t50
                    let t52 : Ptr ← Talloc.ta_xrealloc_size t46 t49 t51
                    let t53 : Ptr ← Talloc.ta_dbg_set_loc t52 Statics.str_129
                    Mem.store t45 t53
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t54 : Ptr ← Mem.load Ptr p_1
          let t55 : Ptr ← Ptr.add t54 1 40
          let t56 : Ptr ← Mem.load Ptr t55
          let t57 : Ptr ← Mem.load Ptr p_1
          let t58 : Ptr ← Ptr.add t57 1 48
          let t59 : I32 ← Mem.load I32 t58
          let t60 : Ptr ← Ptr.add t56 8 (SInt.toInt t59)
          let t61 : Ptr ← Mem.load Ptr dst_3
          Mem.store t60 t61
          let t62 : Ptr ← Mem.load Ptr p_1
          let t63 : Ptr ← Ptr.add t62 1 48
          let t64 : I32 ← Mem.load I32 t63
          let t65 : I32 ← SInt.add t64 1
          Mem.store t63 t65
        if !((0 : I32) != 0) then break
    let t66 : Ptr ← Ptr.add ctx_v 1 48
    let t67 : I32 ← Ext.pthread_mutex_unlock.call t66
    pure ()
    : M Unit)
  Mem.popFrame [p_1, codec_type_2, dst_3, cl21]
  pure result

/-- C function `encode_lavc_add_stream`, ../.mpv/common/encode_lavc.c:337.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_add_stream [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_dict_free] [Ext.av_dict_get] [Ext.av_dict_set] [Ext.avcodec_parameters_copy] [Ext.avformat_new_stream] [Ext.avformat_write_header] [Ext.avio_open] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (enc : Ptr) (ctx : Ptr) (info : Ptr) : M Unit := do
  let p_1 ← Mem.alloca 8 8
  let dst_2 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut enc_v : Ptr := enc
    let mut ctx_v : Ptr := ctx
    let mut info_v : Ptr := info
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add ctx_v 1 24
      let t2 : Ptr ← Mem.load Ptr t1
      Mem.store p_1 t2
      let t3 : Ptr ← Ptr.add ctx_v 1 48
      let t4 : I32 ← Ext.pthread_mutex_lock.call t3
      let t5 : Ptr ← Ptr.add info_v 1 8
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : I32 ← Mem.load I32 t6
      let t8 : Ptr ← Common.Encode_lavc_c.find_mux_stream fuel ctx_v t7
      Mem.store dst_2 t8
      let t9 : Ptr ← Mem.load Ptr dst_2
      if (!(t9 != Ptr.null)) then
        let t10 : Ptr ← Mem.load Ptr p_1
        let t11 : Ptr ← Mem.load Ptr t10
        Common.Msg_c.mp_msg fuel t11 (1 : I32) Statics.str_130 []
        let t12 : Ptr ← Mem.load Ptr p_1
        let t13 : Ptr ← Ptr.add t12 1 8
        let t14 : Bool := ((1 : I32) != 0)
        Mem.store t13 t14
        break
      let t15 : Ptr ← Mem.load Ptr dst_2
      let t16 : Ptr ← Ptr.add t15 1 112
      let t17 : Ptr ← Mem.load Ptr t16
      if (t17 != Ptr.null) then
        let t18 : Ptr ← Mem.load Ptr p_1
        let t19 : Ptr ← Mem.load Ptr t18
        Common.Msg_c.mp_msg fuel t19 (1 : I32) Statics.str_131 []
        let t20 : Ptr ← Mem.load Ptr p_1
        let t21 : Ptr ← Ptr.add t20 1 8
        let t22 : Bool := ((1 : I32) != 0)
        Mem.store t21 t22
        let t23 : Ptr := Ptr.null
        Mem.store dst_2 t23
        break
      let t24 : Ptr ← Mem.load Ptr dst_2
      let t25 : Ptr ← Ptr.add t24 1 112
      let t26 : Ptr ← Mem.load Ptr p_1
      let t27 : Ptr ← Ptr.add t26 1 24
      let t28 : Ptr ← Mem.load Ptr t27
      let t29 : Ptr ← Ext.avformat_new_stream.call t28 Ptr.null
      Mem.store t25 t29
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t30 : Ptr ← Mem.load Ptr dst_2
          let t31 : Ptr ← Ptr.add t30 1 112
          let t32 : Ptr ← Mem.load Ptr t31
          let mut oom_p__3 : Ptr := t32
          if (!(oom_p__3 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t33 : Ptr ← Mem.load Ptr dst_2
      let t34 : Ptr ← Ptr.add t33 1 100
      let t35 : Agg ← Mem.loadAgg info_v 8 4
      Mem.storeAgg t34 t35 4
      let t36 : Ptr ← Mem.load Ptr dst_2
      let t37 : Ptr ← Ptr.add t36 1 112
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Ptr ← Ptr.add t38 1 32
      let t40 : Agg ← Mem.loadAgg info_v 8 4
      Mem.storeAgg t39 t40 4
      let t41 : Ptr ← Ptr.add info_v 1 8
      let t42 : Ptr ← Mem.load Ptr t41
      let t43 : I32 ← Mem.load I32 t42
      if (t43 == (0 : I32)) then
        let t44 : Ptr ← Mem.load Ptr dst_2
        let t45 : Ptr ← Ptr.add t44 1 112
        let t46 : Ptr ← Mem.load Ptr t45
        let t47 : Ptr ← Ptr.add t46 1 72
        let t48 : Ptr ← Ptr.add info_v 1 8
        let t49 : Ptr ← Mem.load Ptr t48
        let t50 : Ptr ← Ptr.add t49 1 64
        let t51 : Agg ← Mem.loadAgg t50 8 4
        Mem.storeAgg t47 t51 4
      let t52 : Ptr ← Mem.load Ptr dst_2
      let t53 : Ptr ← Ptr.add t52 1 112
      let t54 : Ptr ← Mem.load Ptr t53
      let t55 : Ptr ← Ptr.add t54 1 16
      let t56 : Ptr ← Mem.load Ptr t55
      let t57 : Ptr ← Ptr.add info_v 1 8
      let t58 : Ptr ← Mem.load Ptr t57
      let t59 : I32 ← Ext.avcodec_parameters_copy.call t56 t58
      if (decide (t59 < (0 : I32))) then
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let mut oom_p__4 : Ptr := Ptr.null
            if (!(oom_p__4 != Ptr.null)) then
              Libc.abort
          if !((0 : I32) != 0) then break
      let t60 : Ptr ← Ptr.add enc_v 1 72
      let t61 : Ptr ← Mem.load Ptr dst_2
      Mem.store t60 t61
      Common.Encode_lavc_c.maybe_init_muxer fuel ctx_v
    let t62 : Ptr ← Ptr.add ctx_v 1 48
    let t63 : I32 ← Ext.pthread_mutex_unlock.call t62
    pure ()
    : M Unit)
  Mem.popFrame [p_1, dst_2]
  pure result

/-- C function `encode_lavc_add_packet`, ../.mpv/common/encode_lavc.c:381.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_add_packet [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_rescale_ts] [Ext.av_packet_unref] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (dst : Ptr) (pkt : Ptr) : M Unit := do
  let ctx_1 ← Mem.alloca 8 8
  let p_2 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut dst_v : Ptr := dst
    let mut pkt_v : Ptr := pkt
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add dst_v 1 88
      let t2 : Ptr ← Mem.load Ptr t1
      Mem.store ctx_1 t2
      let t3 : Ptr ← Mem.load Ptr ctx_1
      let t4 : Ptr ← Ptr.add t3 1 24
      let t5 : Ptr ← Mem.load Ptr t4
      Mem.store p_2 t5
      let t6 : Ptr ← Ptr.add dst_v 1 112
      let t7 : Ptr ← Mem.load Ptr t6
      let mut t8 : Unit := default
      if (t7 != Ptr.null) then
        t8 := ()
      else
        Libc.«__assert_fail» Statics.str_132 Statics.str_133 (SInt.toU 32 (386 : I32)) Statics.str_134
        t8 := ()
      let t9 : Ptr ← Mem.load Ptr ctx_1
      let t10 : Ptr ← Ptr.add t9 1 48
      let t11 : I32 ← Ext.pthread_mutex_lock.call t10
      let t12 : Ptr ← Mem.load Ptr p_2
      let t13 : Ptr ← Ptr.add t12 1 8
      let t14 : Bool ← Mem.load Bool t13
      if t14 then
        break
      let t15 : Ptr ← Mem.load Ptr p_2
      let t16 : Ptr ← Ptr.add t15 1 32
      let t17 : Bool ← Mem.load Bool t16
      if (!t17) then
        let t18 : Ptr ← Mem.load Ptr p_2
        let t19 : Ptr ← Mem.load Ptr t18
        Common.Msg_c.mp_msg fuel t19 (1 : I32) Statics.str_135 []
        let t20 : Ptr ← Mem.load Ptr p_2
        let t21 : Ptr ← Ptr.add t20 1 8
        let t22 : Bool := ((1 : I32) != 0)
        Mem.store t21 t22
        break
      let t23 : Ptr ← Ptr.add pkt_v 1 36
      let t24 : Ptr ← Ptr.add dst_v 1 112
      let t25 : Ptr ← Mem.load Ptr t24
      let t26 : Ptr ← Ptr.add t25 1 8
      let t27 : I32 ← Mem.load I32 t26
      Mem.store t23 t27
      let t28 : Ptr ← Ptr.add dst_v 1 112
      let t29 : Ptr ← Mem.load Ptr t28
      let t30 : Ptr ← Mem.load Ptr p_2
      let t31 : Ptr ← Ptr.add t30 1 24
      let t32 : Ptr ← Mem.load Ptr t31
      let t33 : Ptr ← Ptr.add t32 1 48
      let t34 : Ptr ← Mem.load Ptr t33
      let t35 : Ptr ← Ptr.add pkt_v 1 36
      let t36 : I32 ← Mem.load I32 t35
      let t37 : Ptr ← Ptr.add t34 8 (SInt.toInt t36)
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Bool ← Ptr.eq t29 t38
      let mut t40 : Unit := default
      if t39 then
        t40 := ()
      else
        Libc.«__assert_fail» Statics.str_136 Statics.str_133 (SInt.toU 32 (400 : I32)) Statics.str_134
        t40 := ()
      let t41 : Ptr ← Ptr.add dst_v 1 100
      let t42 : Agg ← Mem.loadAgg t41 8 4
      let t43 : Ptr ← Ptr.add dst_v 1 112
      let t44 : Ptr ← Mem.load Ptr t43
      let t45 : Ptr ← Ptr.add t44 1 32
      let t46 : Agg ← Mem.loadAgg t45 8 4
      Ext.av_packet_rescale_ts.call pkt_v t42 t46
      let t47 : Ptr ← Ptr.add dst_v 1 112
      let t48 : Ptr ← Mem.load Ptr t47
      let t49 : Ptr ← Ptr.add t48 1 16
      let t50 : Ptr ← Mem.load Ptr t49
      let t51 : I32 ← Mem.load I32 t50
      let t52 := t51
      let t53 : Nat := if t52 == (0 : I32) then 0 else if t52 == (1 : I32) then 1 else 2
      for _ in Once.mk do
        if t53 ≤ 0 then
          let t54 : Ptr ← Mem.load Ptr p_2
          let t55 : Ptr ← Ptr.add t54 1 72
          let t56 : I64 ← Mem.load I64 t55
          let t57 : Ptr ← Ptr.add pkt_v 1 32
          let t58 : I32 ← Mem.load I32 t57
          let t59 : I64 ← SInt.add t56 (SInt.toS 64 t58)
          Mem.store t55 t59
          let t60 : Ptr ← Mem.load Ptr p_2
          let t61 : Ptr ← Ptr.add t60 1 80
          let t62 : U32 ← Mem.load U32 t61
          let t63 : U32 := (t62 + (SInt.toU 32 (1 : I32)))
          Mem.store t61 t63
          break
        if t53 ≤ 1 then
          let t64 : Ptr ← Mem.load Ptr p_2
          let t65 : Ptr ← Ptr.add t64 1 64
          let t66 : I64 ← Mem.load I64 t65
          let t67 : Ptr ← Ptr.add pkt_v 1 32
          let t68 : I32 ← Mem.load I32 t67
          let t69 : I64 ← SInt.add t66 (SInt.toS 64 t68)
          Mem.store t65 t69
          let t70 : Ptr ← Mem.load Ptr p_2
          let t71 : Ptr ← Ptr.add t70 1 88
          let t72 : F64 ← Mem.load F64 t71
          let t73 : Ptr ← Ptr.add pkt_v 1 64
          let t74 : I64 ← Mem.load I64 t73
          let t75 : F64 ← F64.ofS t74
          let t76 : Ptr ← Ptr.add dst_v 1 112
          let t77 : Ptr ← Mem.load Ptr t76
          let t78 : Ptr ← Ptr.add t77 1 32
          let t79 : I32 ← Mem.load I32 t78
          let t80 : F64 ← F64.ofS t79
          let t81 : Ptr ← Ptr.add dst_v 1 112
          let t82 : Ptr ← Mem.load Ptr t81
          let t83 : Ptr ← Ptr.add t82 1 36
          let t84 : I32 ← Mem.load I32 t83
          let t85 : F64 ← F64.ofS t84
          let t86 : F64 := (t72 + ((t75 * t80) / t85))
          Mem.store t71 t86
          break
      let t87 : Ptr ← Mem.load Ptr p_2
      let t88 : Ptr ← Ptr.add t87 1 24
      let t89 : Ptr ← Mem.load Ptr t88
      let t90 : I32 ← Ext.av_interleaved_write_frame.call t89 pkt_v
      if (decide (t90 < (0 : I32))) then
        let t91 : Ptr ← Mem.load Ptr p_2
        let t92 : Ptr ← Mem.load Ptr t91
        Common.Msg_c.mp_msg fuel t92 (1 : I32) Statics.str_137 []
        let t93 : Ptr ← Mem.load Ptr p_2
        let t94 : Ptr ← Ptr.add t93 1 8
        let t95 : Bool := ((1 : I32) != 0)
        Mem.store t94 t95
      let t96 : Ptr := Ptr.null
      pkt_v := t96
    let t97 : Ptr ← Mem.load Ptr ctx_1
    let t98 : Ptr ← Ptr.add t97 1 48
    let t99 : I32 ← Ext.pthread_mutex_unlock.call t98
    if (pkt_v != Ptr.null) then
      Ext.av_packet_unref.call pkt_v
    pure ()
    : M Unit)
  Mem.popFrame [ctx_1, p_2]
  pure result

/-- C function `mp_encoder_get_mux_timebase_unlocked`, ../.mpv/common/encode_lavc.c:430.
-/
def mp_encoder_get_mux_timebase_unlocked (fuel : Nat) (p : Ptr) : M Agg := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 1 72
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Ptr.add t2 1 112
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : Ptr ← Ptr.add t4 1 32
  let t6 : Agg ← Mem.loadAgg t5 8 4
  return t6

/-- C function `encode_lavc_printoptions`, ../.mpv/common/encode_lavc.c:445.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_printoptions [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_opt_next] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (obj : Ptr) (indent : Ptr) (subindent : Ptr) (unit : Ptr) (filter_and : I32) (filter_eq : I32) : M Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let optbuf_2 ← Mem.alloca 32 1
    let result : Unit ← (do
      let mut log_v : Ptr := log
      let mut obj_v : Ptr := obj
      let mut indent_v : Ptr := indent
      let mut subindent_v : Ptr := subindent
      let mut unit_v : Ptr := unit
      let mut filter_and_v : I32 := filter_and
      let mut filter_eq_v : I32 := filter_eq
      let mut opt_1 : Ptr := Ptr.null
      Mem.undefine optbuf_2 32
      for _ in Fuel.mk fuel do
        let t1 : Ptr ← Ext.av_opt_next.call obj_v opt_1
        opt_1 := t1
        if !(opt_1 != Ptr.null) then break
        let t2 : Ptr ← Ptr.add opt_1 1 48
        let t3 : I32 ← Mem.load I32 t2
        if (t3 != 0) then
          let t4 : Ptr ← Ptr.add opt_1 1 48
          let t5 : I32 ← Mem.load I32 t4
          if ((SInt.band t5 filter_and_v) != filter_eq_v) then
            continue
        let mut t8 : Bool := false
        if (!(unit_v != Ptr.null)) then
          let t6 : Ptr ← Ptr.add opt_1 1 20
          let t7 : U32 ← Mem.load U32 t6
          t8 := (t7 == (SInt.toU 32 (10 : I32)))
        if t8 then
          continue
        else
          let mut t11 : Bool := false
          if (unit_v != Ptr.null) then
            let t9 : Ptr ← Ptr.add opt_1 1 20
            let t10 : U32 ← Mem.load U32 t9
            t11 := (t10 != (SInt.toU 32 (10 : I32)))
          if t11 then
            continue
          else
            let mut t14 : Bool := false
            if (unit_v != Ptr.null) then
              let t12 : Ptr ← Ptr.add opt_1 1 20
              let t13 : U32 ← Mem.load U32 t12
              t14 := (t13 == (SInt.toU 32 (10 : I32)))
            let mut t18 : Bool := false
            if t14 then
              let t15 : Ptr ← Ptr.add opt_1 1 56
              let t16 : Ptr ← Mem.load Ptr t15
              let t17 : I32 ← Libc.strcmp unit_v t16
              t18 := (t17 != 0)
            if t18 then
              continue
            else
              let mut t21 : Bool := false
              if (unit_v != Ptr.null) then
                let t19 : Ptr ← Ptr.add opt_1 1 20
                let t20 : U32 ← Mem.load U32 t19
                t21 := (t20 == (SInt.toU 32 (10 : I32)))
              if t21 then
                Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_94 [(VArg.ptr "const char" subindent_v)]
              else
                Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_94 [(VArg.ptr "const char" indent_v)]
        let t22 : Ptr ← Ptr.add opt_1 1 20
        let t23 : U32 ← Mem.load U32 t22
        let t24 := t23
        let t25 : Nat := if t24 == (SInt.toU 32 (0 : I32)) then 0 else if t24 == (SInt.toU 32 (1 : I32)) then 1 else if t24 == (SInt.toU 32 (2 : I32)) then 2 else if t24 == (SInt.toU 32 (3 : I32)) then 3 else if t24 == (SInt.toU 32 (4 : I32)) then 4 else if t24 == (SInt.toU 32 (5 : I32)) then 5 else if t24 == (SInt.toU 32 (6 : I32)) then 6 else if t24 == (SInt.toU 32 (7 : I32)) then 7 else if t24 == (SInt.toU 32 (10 : I32)) then 8 else 9
        for _ in Once.mk do
          if t25 ≤ 0 then
            let t26 : Ptr ← Mem.load Ptr opt_1
            let t27 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_138 [(VArg.ptr "const char" t26)]
            break
          if t25 ≤ 1 then
            let t28 : Ptr ← Mem.load Ptr opt_1
            let t29 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_139 [(VArg.ptr "const char" t28)]
            break
          if t25 ≤ 2 then
            let t30 : Ptr ← Mem.load Ptr opt_1
            let t31 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_140 [(VArg.ptr "const char" t30)]
            break
          if t25 ≤ 3 then
            let t32 : Ptr ← Mem.load Ptr opt_1
            let t33 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_141 [(VArg.ptr "const char" t32)]
            break
          if t25 ≤ 4 then
            let t34 : Ptr ← Mem.load Ptr opt_1
            let t35 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_142 [(VArg.ptr "const char" t34)]
            break
          if t25 ≤ 5 then
            let t36 : Ptr ← Mem.load Ptr opt_1
            let t37 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_143 [(VArg.ptr "const char" t36)]
            break
          if t25 ≤ 6 then
            let t38 : Ptr ← Mem.load Ptr opt_1
            let t39 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_144 [(VArg.ptr "const char" t38)]
            break
          if t25 ≤ 7 then
            let t40 : Ptr ← Mem.load Ptr opt_1
            let t41 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_145 [(VArg.ptr "const char" t40)]
            break
          if t25 ≤ 8 then
            let t42 : Ptr ← Mem.load Ptr opt_1
            let t43 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_146 [(VArg.ptr "const char" t42)]
            break
          if t25 ≤ 9 then
            let t44 : Ptr ← Mem.load Ptr opt_1
            let t45 : I32 ← Ext.snprintf.call optbuf_2 (32 : U64) Statics.str_94 [(VArg.ptr "const char" t44)]
            break
        let t46 : Ptr ← Ptr.add optbuf_2 1 (UInt.toInt ((32 : U64) - (SInt.toU 64 (1 : I32))))
        let t47 : I8 := (SInt.toS 8 (0 : I32))
        Mem.store t46 t47
        Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_147 [(VArg.ptr "char" optbuf_2)]
        let t48 : Ptr ← Ptr.add opt_1 1 8
        let t49 : Ptr ← Mem.load Ptr t48
        if (t49 != Ptr.null) then
          let t50 : Ptr ← Ptr.add opt_1 1 8
          let t51 : Ptr ← Mem.load Ptr t50
          Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_148 [(VArg.ptr "const char" t51)]
        Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_73 []
        let t52 : Ptr ← Ptr.add opt_1 1 56
        let t53 : Ptr ← Mem.load Ptr t52
        let mut t56 : Bool := false
        if (t53 != Ptr.null) then
          let t54 : Ptr ← Ptr.add opt_1 1 20
          let t55 : U32 ← Mem.load U32 t54
          t56 := (t55 != (SInt.toU 32 (10 : I32)))
        if t56 then
          let t57 : Ptr ← Ptr.add opt_1 1 56
          let t58 : Ptr ← Mem.load Ptr t57
          Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v obj_v indent_v subindent_v t58 filter_and_v filter_eq_v
      pure ()
      : M Unit)
    Mem.popFrame [optbuf_2]
    pure result
termination_by structural fuel

/-- C function `encode_lavc_showhelp`, ../.mpv/common/encode_lavc.c:519.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_showhelp [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_codec_is_encoder] [Ext.av_codec_iterate] [Ext.av_free] [Ext.av_muxer_iterate] [Ext.av_opt_next] [Ext.avcodec_alloc_context3] [Ext.avformat_alloc_context] [Ext.avformat_free_context] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (opts : Ptr) : M Bool := do
  let iter_3 ← Mem.alloca 8 8
  let iter_6 ← Mem.alloca 8 8
  let iter_9 ← Mem.alloca 8 8
  let iter_12 ← Mem.alloca 8 8
  let iter_14 ← Mem.alloca 8 8
  let iter_16 ← Mem.alloca 8 8
  let result : Bool ← (do
    let mut log_v : Ptr := log
    let mut opts_v : Ptr := opts
    let mut help_output_1 : Bool := ((0 : I32) != 0)
    let t1 : Ptr ← Ptr.add opts_v 1 8
    let t2 : Ptr ← Mem.load Ptr t1
    let mut t6 : Bool := false
    if (t2 != Ptr.null) then
      let t3 : Ptr ← Ptr.add opts_v 1 8
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : I32 ← Libc.strcmp t4 Statics.str_149
      t6 := (t5 == (0 : I32))
    let mut t8 : I32 := default
    if t6 then
      let t7 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t7
      t8 := (SInt.ofBool 32 help_output_1)
    else
      t8 := (0 : I32)
    if (t8 != 0) then
      let mut c_2 : Ptr := Ptr.null
      Mem.store iter_3 Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_150 []
      for _ in Fuel.mk fuel do
        let t9 : Ptr ← Ext.av_muxer_iterate.call iter_3
        c_2 := t9
        if !(c_2 != Ptr.null) then break
        let t10 : Ptr ← Mem.load Ptr c_2
        let t11 : Ptr ← Ptr.add c_2 1 8
        let t12 : Ptr ← Mem.load Ptr t11
        let mut t15 : Ptr := default
        if (t12 != Ptr.null) then
          let t13 : Ptr ← Ptr.add c_2 1 8
          let t14 : Ptr ← Mem.load Ptr t13
          t15 := t14
        else
          t15 := Statics.str_50
        Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_151 [(VArg.ptr "const char" t10), (VArg.ptr "const char" t15)]
    let t16 : Ptr ← Ptr.add opts_v 1 16
    let t17 : Ptr ← Mem.load Ptr t16
    let mut t22 : Bool := false
    if (t17 != Ptr.null) then
      let t18 : Ptr ← Ptr.add opts_v 1 16
      let t19 : Ptr ← Mem.load Ptr t18
      let t20 : Ptr ← Ptr.add t19 8 (SInt.toInt (0 : I32))
      let t21 : Ptr ← Mem.load Ptr t20
      t22 := (t21 != Ptr.null)
    let mut t28 : Bool := false
    if t22 then
      let t23 : Ptr ← Ptr.add opts_v 1 16
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : Ptr ← Ptr.add t24 8 (SInt.toInt (0 : I32))
      let t26 : Ptr ← Mem.load Ptr t25
      let t27 : I32 ← Libc.strcmp t26 Statics.str_149
      t28 := (t27 == (0 : I32))
    let mut t30 : I32 := default
    if t28 then
      let t29 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t29
      t30 := (SInt.ofBool 32 help_output_1)
    else
      t30 := (0 : I32)
    if (t30 != 0) then
      let t31 : Ptr ← Ext.avformat_alloc_context.call
      let mut c_4 : Ptr := t31
      let mut format_5 : Ptr := Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_152 []
      Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v c_4 Statics.str_153 Statics.str_154 Ptr.null (1 : I32) (1 : I32)
      Ext.avformat_free_context.call c_4
      Mem.store iter_6 Ptr.null
      for _ in Fuel.mk fuel do
        let t32 : Ptr ← Ext.av_muxer_iterate.call iter_6
        format_5 := t32
        if !(format_5 != Ptr.null) then break
        let t33 : Ptr ← Ptr.add format_5 1 56
        let t34 : Ptr ← Mem.load Ptr t33
        if (t34 != Ptr.null) then
          let t35 : Ptr ← Mem.load Ptr format_5
          Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_155 [(VArg.ptr "const char" t35)]
          let t36 : Ptr ← Ptr.add format_5 1 56
          Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v t36 Statics.str_153 Statics.str_154 Ptr.null (1 : I32) (1 : I32)
    let t37 : Ptr ← Ptr.add opts_v 1 32
    let t38 : Ptr ← Mem.load Ptr t37
    let mut t43 : Bool := false
    if (t38 != Ptr.null) then
      let t39 : Ptr ← Ptr.add opts_v 1 32
      let t40 : Ptr ← Mem.load Ptr t39
      let t41 : Ptr ← Ptr.add t40 8 (SInt.toInt (0 : I32))
      let t42 : Ptr ← Mem.load Ptr t41
      t43 := (t42 != Ptr.null)
    let mut t49 : Bool := false
    if t43 then
      let t44 : Ptr ← Ptr.add opts_v 1 32
      let t45 : Ptr ← Mem.load Ptr t44
      let t46 : Ptr ← Ptr.add t45 8 (SInt.toInt (0 : I32))
      let t47 : Ptr ← Mem.load Ptr t46
      let t48 : I32 ← Libc.strcmp t47 Statics.str_149
      t49 := (t48 == (0 : I32))
    let mut t51 : I32 := default
    if t49 then
      let t50 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t50
      t51 := (SInt.ofBool 32 help_output_1)
    else
      t51 := (0 : I32)
    if (t51 != 0) then
      let t52 : Ptr ← Ext.avcodec_alloc_context3.call Ptr.null
      let mut c_7 : Ptr := t52
      let mut codec_8 : Ptr := Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_156 []
      Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v c_7 Statics.str_157 Statics.str_158 Ptr.null (SInt.bor (1 : I32) (16 : I32)) (SInt.bor (1 : I32) (16 : I32))
      Ext.av_free.call c_7
      Mem.store iter_9 Ptr.null
      for _ in Fuel.mk fuel do
        let t53 : Ptr ← Ext.av_codec_iterate.call iter_9
        codec_8 := t53
        if !(codec_8 != Ptr.null) then break
        let t54 : I32 ← Ext.av_codec_is_encoder.call codec_8
        if (!(t54 != 0)) then
          continue
        let t55 : Ptr ← Ptr.add codec_8 1 16
        let t56 : I32 ← Mem.load I32 t55
        if (t56 != (0 : I32)) then
          continue
        let t57 : Ptr ← Ptr.add opts_v 1 24
        let t58 : Ptr ← Mem.load Ptr t57
        let mut t63 : Bool := false
        if (t58 != Ptr.null) then
          let t59 : Ptr ← Ptr.add opts_v 1 24
          let t60 : Ptr ← Mem.load Ptr t59
          let t61 : Ptr ← Ptr.add t60 1 (SInt.toInt (0 : I32))
          let t62 : I8 ← Mem.load I8 t61
          t63 := ((SInt.toS 32 t62) != 0)
        let mut t68 : Bool := false
        if t63 then
          let t64 : Ptr ← Ptr.add opts_v 1 24
          let t65 : Ptr ← Mem.load Ptr t64
          let t66 : Ptr ← Mem.load Ptr codec_8
          let t67 : I32 ← Libc.strcmp t65 t66
          t68 := (t67 != (0 : I32))
        if t68 then
          continue
        let t69 : Ptr ← Ptr.add codec_8 1 72
        let t70 : Ptr ← Mem.load Ptr t69
        if (t70 != Ptr.null) then
          let t71 : Ptr ← Mem.load Ptr codec_8
          Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_159 [(VArg.ptr "const char" t71)]
          let t72 : Ptr ← Ptr.add codec_8 1 72
          Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v t72 Statics.str_157 Statics.str_158 Ptr.null (SInt.bor (1 : I32) (16 : I32)) (SInt.bor (1 : I32) (16 : I32))
    let t73 : Ptr ← Ptr.add opts_v 1 48
    let t74 : Ptr ← Mem.load Ptr t73
    let mut t79 : Bool := false
    if (t74 != Ptr.null) then
      let t75 : Ptr ← Ptr.add opts_v 1 48
      let t76 : Ptr ← Mem.load Ptr t75
      let t77 : Ptr ← Ptr.add t76 8 (SInt.toInt (0 : I32))
      let t78 : Ptr ← Mem.load Ptr t77
      t79 := (t78 != Ptr.null)
    let mut t85 : Bool := false
    if t79 then
      let t80 : Ptr ← Ptr.add opts_v 1 48
      let t81 : Ptr ← Mem.load Ptr t80
      let t82 : Ptr ← Ptr.add t81 8 (SInt.toInt (0 : I32))
      let t83 : Ptr ← Mem.load Ptr t82
      let t84 : I32 ← Libc.strcmp t83 Statics.str_149
      t85 := (t84 == (0 : I32))
    let mut t87 : I32 := default
    if t85 then
      let t86 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t86
      t87 := (SInt.ofBool 32 help_output_1)
    else
      t87 := (0 : I32)
    if (t87 != 0) then
      let t88 : Ptr ← Ext.avcodec_alloc_context3.call Ptr.null
      let mut c_10 : Ptr := t88
      let mut codec_11 : Ptr := Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_160 []
      Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v c_10 Statics.str_161 Statics.str_158 Ptr.null (SInt.bor (1 : I32) (8 : I32)) (SInt.bor (1 : I32) (8 : I32))
      Ext.av_free.call c_10
      Mem.store iter_12 Ptr.null
      for _ in Fuel.mk fuel do
        let t89 : Ptr ← Ext.av_codec_iterate.call iter_12
        codec_11 := t89
        if !(codec_11 != Ptr.null) then break
        let t90 : I32 ← Ext.av_codec_is_encoder.call codec_11
        if (!(t90 != 0)) then
          continue
        let t91 : Ptr ← Ptr.add codec_11 1 16
        let t92 : I32 ← Mem.load I32 t91
        if (t92 != (1 : I32)) then
          continue
        let t93 : Ptr ← Ptr.add opts_v 1 40
        let t94 : Ptr ← Mem.load Ptr t93
        let mut t99 : Bool := false
        if (t94 != Ptr.null) then
          let t95 : Ptr ← Ptr.add opts_v 1 40
          let t96 : Ptr ← Mem.load Ptr t95
          let t97 : Ptr ← Ptr.add t96 1 (SInt.toInt (0 : I32))
          let t98 : I8 ← Mem.load I8 t97
          t99 := ((SInt.toS 32 t98) != 0)
        let mut t104 : Bool := false
        if t99 then
          let t100 : Ptr ← Ptr.add opts_v 1 40
          let t101 : Ptr ← Mem.load Ptr t100
          let t102 : Ptr ← Mem.load Ptr codec_11
          let t103 : I32 ← Libc.strcmp t101 t102
          t104 := (t103 != (0 : I32))
        if t104 then
          continue
        let t105 : Ptr ← Ptr.add codec_11 1 72
        let t106 : Ptr ← Mem.load Ptr t105
        if (t106 != Ptr.null) then
          let t107 : Ptr ← Mem.load Ptr codec_11
          Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_162 [(VArg.ptr "const char" t107)]
          let t108 : Ptr ← Ptr.add codec_11 1 72
          Common.Encode_lavc_c.encode_lavc_printoptions fuel log_v t108 Statics.str_161 Statics.str_154 Ptr.null (SInt.bor (1 : I32) (8 : I32)) (SInt.bor (1 : I32) (8 : I32))
    let t109 : Ptr ← Ptr.add opts_v 1 24
    let t110 : Ptr ← Mem.load Ptr t109
    let mut t114 : Bool := false
    if (t110 != Ptr.null) then
      let t111 : Ptr ← Ptr.add opts_v 1 24
      let t112 : Ptr ← Mem.load Ptr t111
      let t113 : I32 ← Libc.strcmp t112 Statics.str_149
      t114 := (t113 == (0 : I32))
    let mut t116 : I32 := default
    if t114 then
      let t115 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t115
      t116 := (SInt.ofBool 32 help_output_1)
    else
      t116 := (0 : I32)
    if (t116 != 0) then
      let mut c_13 : Ptr := Ptr.null
      Mem.store iter_14 Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_163 []
      for _ in Fuel.mk fuel do
        let t117 : Ptr ← Ext.av_codec_iterate.call iter_14
        c_13 := t117
        if !(c_13 != Ptr.null) then break
        let t118 : I32 ← Ext.av_codec_is_encoder.call c_13
        if (!(t118 != 0)) then
          continue
        let t119 : Ptr ← Ptr.add c_13 1 16
        let t120 : I32 ← Mem.load I32 t119
        if (t120 != (0 : I32)) then
          continue
        let t121 : Ptr ← Mem.load Ptr c_13
        let t122 : Ptr ← Ptr.add c_13 1 8
        let t123 : Ptr ← Mem.load Ptr t122
        let mut t126 : Ptr := default
        if (t123 != Ptr.null) then
          let t124 : Ptr ← Ptr.add c_13 1 8
          let t125 : Ptr ← Mem.load Ptr t124
          t126 := t125
        else
          t126 := Statics.str_50
        Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_164 [(VArg.ptr "const char" t121), (VArg.ptr "const char" t126)]
    let t127 : Ptr ← Ptr.add opts_v 1 40
    let t128 : Ptr ← Mem.load Ptr t127
    let mut t132 : Bool := false
    if (t128 != Ptr.null) then
      let t129 : Ptr ← Ptr.add opts_v 1 40
      let t130 : Ptr ← Mem.load Ptr t129
      let t131 : I32 ← Libc.strcmp t130 Statics.str_149
      t132 := (t131 == (0 : I32))
    let mut t134 : I32 := default
    if t132 then
      let t133 : Bool := ((SInt.bor (SInt.ofBool 32 help_output_1) (1 : I32)) != 0)
      help_output_1 := t133
      t134 := (SInt.ofBool 32 help_output_1)
    else
      t134 := (0 : I32)
    if (t134 != 0) then
      let mut c_15 : Ptr := Ptr.null
      Mem.store iter_16 Ptr.null
      Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_165 []
      for _ in Fuel.mk fuel do
        let t135 : Ptr ← Ext.av_codec_iterate.call iter_16
        c_15 := t135
        if !(c_15 != Ptr.null) then break
        let t136 : I32 ← Ext.av_codec_is_encoder.call c_15
        if (!(t136 != 0)) then
          continue
        let t137 : Ptr ← Ptr.add c_15 1 16
        let t138 : I32 ← Mem.load I32 t137
        if (t138 != (1 : I32)) then
          continue
        let t139 : Ptr ← Mem.load Ptr c_15
        let t140 : Ptr ← Ptr.add c_15 1 8
        let t141 : Ptr ← Mem.load Ptr t140
        let mut t144 : Ptr := default
        if (t141 != Ptr.null) then
          let t142 : Ptr ← Ptr.add c_15 1 8
          let t143 : Ptr ← Mem.load Ptr t142
          t144 := t143
        else
          t144 := Statics.str_50
        Common.Msg_c.mp_msg fuel log_v (3 : I32) Statics.str_166 [(VArg.ptr "const char" t139), (VArg.ptr "const char" t144)]
    return help_output_1
    : M Bool)
  Mem.popFrame [iter_3, iter_6, iter_9, iter_12, iter_14, iter_16]
  pure result

/-- C function `encode_lavc_getstatus`, ../.mpv/common/encode_lavc.c:650.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def encode_lavc_getstatus [Ext.avio_size] [Ext.mp_time_sec] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] (fuel : Nat) (ctx : Ptr) (buf : Ptr) (bufsize : I32) (relative_position : F32) : M I32 := do
  let p_1 ← Mem.alloca 8 8
  let now_2 ← Mem.alloca 8 8
  let minutes_3 ← Mem.alloca 4 4
  let megabytes_4 ← Mem.alloca 4 4
  let fps_5 ← Mem.alloca 4 4
  let x_6 ← Mem.alloca 4 4
  let f_7 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut ctx_v : Ptr := ctx
    let mut buf_v : Ptr := buf
    let mut bufsize_v : I32 := bufsize
    let mut relative_position_v : F32 := relative_position
    for _ in Once.mk do
      if (!(ctx_v != Ptr.null)) then
        return (SInt.ofInt 32 (-1))
      let t1 : Ptr ← Ptr.add ctx_v 1 24
      let t2 : Ptr ← Mem.load Ptr t1
      Mem.store p_1 t2
      let t3 : F64 ← Ext.mp_time_sec.call
      Mem.store now_2 t3
      Mem.undefine minutes_3 4
      Mem.undefine megabytes_4 4
      Mem.undefine fps_5 4
      Mem.undefine x_6 4
      Mem.store f_7 (Float.toFloat32 (if (decide ((Float.ofBits 0x3f1a36e2eb1c432d) > (Float32.toFloat relative_position_v))) then (Float.ofBits 0x3f1a36e2eb1c432d) else (Float32.toFloat relative_position_v)))
      let t4 : Ptr ← Ptr.add ctx_v 1 48
      let t5 : I32 ← Ext.pthread_mutex_lock.call t4
      let t6 : Ptr ← Mem.load Ptr p_1
      let t7 : Ptr ← Ptr.add t6 1 8
      let t8 : Bool ← Mem.load Bool t7
      if t8 then
        let t9 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 bufsize_v) Statics.str_167 []
        break
      let t10 : F64 ← Mem.load F64 now_2
      let t11 : Ptr ← Mem.load Ptr p_1
      let t12 : Ptr ← Ptr.add t11 1 56
      let t13 : F64 ← Mem.load F64 t12
      let t14 : F32 ← F32.ofS (1 : I32)
      let t15 : F32 ← Mem.load F32 f_7
      let t16 : F32 ← Mem.load F32 f_7
      let t17 : F32 := (Float.toFloat32 ((((t10 - t13) / (Float.ofBits 0x404e000000000000)) * (Float32.toFloat (t14 - t15))) / (Float32.toFloat t16)))
      Mem.store minutes_3 t17
      let t18 : Ptr ← Mem.load Ptr p_1
      let t19 : Ptr ← Ptr.add t18 1 24
      let t20 : Ptr ← Mem.load Ptr t19
      let t21 : Ptr ← Ptr.add t20 1 32
      let t22 : Ptr ← Mem.load Ptr t21
      let mut t32 : F64 := default
      if (t22 != Ptr.null) then
        let t23 : Ptr ← Mem.load Ptr p_1
        let t24 : Ptr ← Ptr.add t23 1 24
        let t25 : Ptr ← Mem.load Ptr t24
        let t26 : Ptr ← Ptr.add t25 1 32
        let t27 : Ptr ← Mem.load Ptr t26
        let t28 : I64 ← Ext.avio_size.call t27
        let t29 : F64 ← F64.ofS t28
        let t30 : F32 ← Mem.load F32 f_7
        t32 := ((t29 / (Float.ofBits 0x4130000000000000)) / (Float32.toFloat t30))
      else
        let t31 : F64 ← F64.ofS (0 : I32)
        t32 := t31
      let t33 : F32 := (Float.toFloat32 t32)
      Mem.store megabytes_4 t33
      let t34 : Ptr ← Mem.load Ptr p_1
      let t35 : Ptr ← Ptr.add t34 1 80
      let t36 : U32 ← Mem.load U32 t35
      let t37 : F64 ← F64.ofU t36
      let t38 : F64 ← Mem.load F64 now_2
      let t39 : Ptr ← Mem.load Ptr p_1
      let t40 : Ptr ← Ptr.add t39 1 56
      let t41 : F64 ← Mem.load F64 t40
      let t42 : F32 := (Float.toFloat32 (t37 / (t38 - t41)))
      Mem.store fps_5 t42
      let t43 : Ptr ← Mem.load Ptr p_1
      let t44 : Ptr ← Ptr.add t43 1 88
      let t45 : F64 ← Mem.load F64 t44
      let t46 : F64 ← Mem.load F64 now_2
      let t47 : Ptr ← Mem.load Ptr p_1
      let t48 : Ptr ← Ptr.add t47 1 56
      let t49 : F64 ← Mem.load F64 t48
      let t50 : F32 := (Float.toFloat32 (t45 / (t46 - t49)))
      Mem.store x_6 t50
      let t51 : Ptr ← Mem.load Ptr p_1
      let t52 : Ptr ← Ptr.add t51 1 80
      let t53 : U32 ← Mem.load U32 t52
      if (t53 != 0) then
        let t54 : F32 ← Mem.load F32 minutes_3
        let t55 : F32 ← Mem.load F32 fps_5
        let t56 : F32 ← Mem.load F32 megabytes_4
        let t57 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 bufsize_v) Statics.str_168 [(VArg.f64 (Float32.toFloat t54)), (VArg.f64 (Float32.toFloat t55)), (VArg.f64 (Float32.toFloat t56))]
        pure ()
      else
        let t58 : Ptr ← Mem.load Ptr p_1
        let t59 : Ptr ← Ptr.add t58 1 88
        let t60 : F64 ← Mem.load F64 t59
        if (t60 != 0) then
          let t61 : F32 ← Mem.load F32 minutes_3
          let t62 : F32 ← Mem.load F32 x_6
          let t63 : F32 ← Mem.load F32 megabytes_4
          let t64 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 bufsize_v) Statics.str_169 [(VArg.f64 (Float32.toFloat t61)), (VArg.f64 (Float32.toFloat t62)), (VArg.f64 (Float32.toFloat t63))]
          pure ()
        else
          let t65 : F32 ← Mem.load F32 minutes_3
          let t66 : F32 ← Mem.load F32 megabytes_4
          let t67 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 bufsize_v) Statics.str_170 [(VArg.f64 (Float32.toFloat t65)), (VArg.f64 (Float32.toFloat t66))]
          pure ()
      let t68 : I32 ← SInt.sub bufsize_v (1 : I32)
      let t69 : Ptr ← Ptr.add buf_v 1 (SInt.toInt t68)
      let t70 : I8 := (SInt.toS 8 (0 : I32))
      Mem.store t69 t70
    let t71 : Ptr ← Ptr.add ctx_v 1 48
    let t72 : I32 ← Ext.pthread_mutex_unlock.call t71
    return (0 : I32)
    : M I32)
  Mem.popFrame [p_1, now_2, minutes_3, megabytes_4, fps_5, x_6, f_7]
  pure result

/-- C function `encode_lavc_didfail`, ../.mpv/common/encode_lavc.c:691.
-/
def encode_lavc_didfail [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (ctx : Ptr) : M Bool := do
  let mut ctx_v : Ptr := ctx
  if (!(ctx_v != Ptr.null)) then
    return ((0 : I32) != 0)
  let t1 : Ptr ← Ptr.add ctx_v 1 48
  let t2 : I32 ← Ext.pthread_mutex_lock.call t1
  let t3 : Ptr ← Ptr.add ctx_v 1 24
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : Ptr ← Ptr.add t4 1 8
  let t6 : Bool ← Mem.load Bool t5
  let mut fail_1 : Bool := t6
  let t7 : Ptr ← Ptr.add ctx_v 1 48
  let t8 : I32 ← Ext.pthread_mutex_unlock.call t7
  return fail_1

/-- C function `encoder_destroy`, ../.mpv/common/encode_lavc.c:701.
-/
def encoder_destroy [Ext.av_packet_free] [Ext.avcodec_free_context] [Ext.avcodec_parameters_free] [Ext.free_stream] (fuel : Nat) (ptr : Ptr) : M Unit := do
  let mut ptr_v : Ptr := ptr
  let mut p_1 : Ptr := ptr_v
  let t1 : Ptr ← Ptr.add p_1 1 88
  Ext.av_packet_free.call t1
  let t2 : Ptr ← Ptr.add p_1 1 56
  Ext.avcodec_parameters_free.call t2
  let t3 : Ptr ← Ptr.add p_1 1 64
  Ext.avcodec_free_context.call t3
  let t4 : Ptr ← Ptr.add p_1 1 80
  let t5 : Ptr ← Mem.load Ptr t4
  Ext.free_stream.call t5
  pure ()

/-- C function `find_codec_for`, ../.mpv/common/encode_lavc.c:711.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def find_codec_for [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_guess_codec] [Ext.avcodec_find_encoder] [Ext.avcodec_find_encoder_by_name] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.stream_type_name] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (type : U32) (used_auto : Ptr) : M Ptr := do
  let codec_4 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut ctx_v : Ptr := ctx
    let mut type_v : U32 := type
    let mut used_auto_v : Ptr := used_auto
    let mut t9 : Ptr := default
    if (type_v == (SInt.toU 32 (0 : I32))) then
      let t1 : Ptr ← Ptr.add ctx_v 1 8
      let t2 : Ptr ← Mem.load Ptr t1
      let t3 : Ptr ← Ptr.add t2 1 24
      let t4 : Ptr ← Mem.load Ptr t3
      t9 := t4
    else
      let t5 : Ptr ← Ptr.add ctx_v 1 8
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Ptr.add t6 1 40
      let t8 : Ptr ← Mem.load Ptr t7
      t9 := t8
    let mut codec_name_1 : Ptr := t9
    let t10 : I32 ← Common.Av_common_c.mp_to_av_stream_type fuel (UInt.toS 32 type_v)
    let mut codec_type_2 : I32 := t10
    let t11 : Ptr ← Ext.stream_type_name.call type_v
    let mut tname_3 : Ptr := t11
    let mut t14 : Bool := false
    if (codec_name_1 != Ptr.null) then
      let t12 : Ptr ← Ptr.add codec_name_1 1 (SInt.toInt (0 : I32))
      let t13 : I8 ← Mem.load I8 t12
      t14 := ((SInt.toS 32 t13) != 0)
    let t15 : Bool := ((SInt.ofBool 32 (!t14)) != 0)
    Mem.store used_auto_v t15
    Mem.undefine codec_4 8
    let t16 : Bool ← Mem.load Bool used_auto_v
    if t16 then
      let t17 : Ptr ← Ptr.add ctx_v 1 32
      let t18 : Ptr ← Mem.load Ptr t17
      let t19 : Ptr ← Ptr.add ctx_v 1 8
      let t20 : Ptr ← Mem.load Ptr t19
      let t21 : Ptr ← Mem.load Ptr t20
      let t22 : U32 ← Ext.av_guess_codec.call t18 Ptr.null t21 Ptr.null codec_type_2
      let t23 : Ptr ← Ext.avcodec_find_encoder.call t22
      Mem.store codec_4 t23
    else
      let t24 : Ptr ← Ext.avcodec_find_encoder_by_name.call codec_name_1
      Mem.store codec_4 t24
      let t25 : Ptr ← Mem.load Ptr codec_4
      if (!(t25 != Ptr.null)) then
        let t26 : Ptr ← Ptr.add ctx_v 1 16
        let t27 : Ptr ← Mem.load Ptr t26
        Common.Msg_c.mp_msg fuel t27 (0 : I32) Statics.str_171 [(VArg.ptr "char" codec_name_1)]
    let t28 : Ptr ← Mem.load Ptr codec_4
    let mut t32 : Bool := false
    if (t28 != Ptr.null) then
      let t29 : Ptr ← Mem.load Ptr codec_4
      let t30 : Ptr ← Ptr.add t29 1 16
      let t31 : I32 ← Mem.load I32 t30
      t32 := (t31 != codec_type_2)
    if t32 then
      let t33 : Ptr ← Ptr.add ctx_v 1 16
      let t34 : Ptr ← Mem.load Ptr t33
      Common.Msg_c.mp_msg fuel t34 (0 : I32) Statics.str_172 [(VArg.ptr "const char" tname_3)]
      let t35 : Ptr := Ptr.null
      Mem.store codec_4 t35
    let t36 : Ptr ← Mem.load Ptr codec_4
    return t36
    : M Ptr)
  Mem.popFrame [codec_4]
  pure result

/-- C function `encode_lavc_stream_type_ok`, ../.mpv/common/encode_lavc.c:742.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encode_lavc_stream_type_ok [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_guess_codec] [Ext.avcodec_find_encoder] [Ext.avcodec_find_encoder_by_name] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.stream_type_name] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (type : U32) : M Bool := do
  let auto_codec_1 ← Mem.alloca 1 1
  let result : Bool ← (do
    let mut ctx_v : Ptr := ctx
    let mut type_v : U32 := type
    Mem.undefine auto_codec_1 1
    let t1 : Ptr ← Common.Encode_lavc_c.find_codec_for fuel ctx_v type_v auto_codec_1
    let mut t3 : Bool := true
    if !(!(!(t1 != Ptr.null))) then
      let t2 : Bool ← Mem.load Bool auto_codec_1
      t3 := (!t2)
    return ((SInt.ofBool 32 t3) != 0)
    : M Bool)
  Mem.popFrame [auto_codec_1]
  pure result

/-- C function `mp_encoder_context_alloc`, ../.mpv/common/encode_lavc.c:752.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_encoder_context_alloc [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_guess_codec] [Ext.av_packet_free] [Ext.avcodec_alloc_context3] [Ext.avcodec_find_encoder] [Ext.avcodec_find_encoder_by_name] [Ext.avcodec_free_context] [Ext.avcodec_parameters_free] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.free_stream] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.stream_type_name] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (type : U32) (log : Ptr) : M Ptr := do
  let p_1 ← Mem.alloca 8 8
  let auto_codec_2 ← Mem.alloca 1 1
  let codec_3 ← Mem.alloca 8 8
  let tname_4 ← Mem.alloca 8 8
  let cl6 ← Mem.alloca 96 8
  let result : Ptr ← (do
    let mut ctx_v : Ptr := ctx
    let mut type_v : U32 := type
    let mut log_v : Ptr := log
    for _ in Once.mk do
      if (!(ctx_v != Ptr.null)) then
        Common.Msg_c.mp_msg fuel log_v (1 : I32) Statics.str_173 []
        return Ptr.null
      let t1 : Ptr ← Talloc.ta_alloc_size Ptr.null (96 : U64)
      let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_174
      let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
      Mem.store p_1 t3
      let t4 : Ptr ← Mem.load Ptr p_1
      Talloc.ta_set_destructor t4 (Ptr.fn "Common.Encode_lavc_c.encoder_destroy")
      let t5 : Ptr ← Mem.load Ptr p_1
      Mem.undefine cl6 96
      let t7 : Ptr ← Mem.load Ptr ctx_v
      Mem.store cl6 t7
      let t8 : Ptr ← Ptr.add ctx_v 1 8
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Ptr ← Ptr.add cl6 1 8
      Mem.store t10 t9
      let t11 : Ptr ← Ptr.add cl6 1 16
      Mem.store t11 log_v
      let t12 : Ptr ← Ptr.add ctx_v 1 32
      let t13 : Ptr ← Mem.load Ptr t12
      let t14 : Ptr ← Ptr.add cl6 1 24
      Mem.store t14 t13
      let t15 : Ptr ← Ptr.add cl6 1 32
      Mem.store t15 ctx_v
      let t16 : Ptr ← Ptr.add cl6 1 40
      Mem.store t16 type_v
      let t17 : Ptr ← Ptr.add cl6 1 48
      Mem.zero t17 16
      let t18 : Ptr ← Ptr.add cl6 1 64
      Mem.zero t18 8
      let t19 : Ptr ← Ptr.add cl6 1 72
      Mem.zero t19 8
      let t20 : Ptr ← Ptr.add cl6 1 80
      Mem.zero t20 8
      let t21 : Ptr ← Ptr.add cl6 1 88
      Mem.zero t21 8
      let t22 : Agg ← Mem.loadAgg cl6 96 8
      Mem.storeAgg t5 t22 8
      Mem.undefine auto_codec_2 1
      let t23 : Ptr ← Common.Encode_lavc_c.find_codec_for fuel ctx_v type_v auto_codec_2
      Mem.store codec_3 t23
      let t24 : Ptr ← Ext.stream_type_name.call type_v
      Mem.store tname_4 t24
      let t25 : Ptr ← Mem.load Ptr codec_3
      if (!(t25 != Ptr.null)) then
        let t26 : Bool ← Mem.load Bool auto_codec_2
        if t26 then
          let t27 : Ptr ← Mem.load Ptr p_1
          let t28 : Ptr ← Ptr.add t27 1 16
          let t29 : Ptr ← Mem.load Ptr t28
          let t30 : Ptr ← Mem.load Ptr tname_4
          Common.Msg_c.mp_msg fuel t29 (0 : I32) Statics.str_175 [(VArg.ptr "const char" t30)]
        break
      let t31 : Ptr ← Mem.load Ptr p_1
      let t32 : Ptr ← Ptr.add t31 1 64
      let t33 : Ptr ← Mem.load Ptr codec_3
      let t34 : Ptr ← Ext.avcodec_alloc_context3.call t33
      Mem.store t32 t34
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t35 : Ptr ← Mem.load Ptr p_1
          let t36 : Ptr ← Ptr.add t35 1 64
          let t37 : Ptr ← Mem.load Ptr t36
          let mut oom_p__5 : Ptr := t37
          if (!(oom_p__5 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t38 : Ptr ← Mem.load Ptr p_1
      return t38
    let t39 : Ptr ← Mem.load Ptr p_1
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Common.Encode_lavc_c.encoder_destroy" => Common.Encode_lavc_c.encoder_destroy fuel p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") t39
    return Ptr.null
    : M Ptr)
  Mem.popFrame [p_1, auto_codec_2, codec_3, tname_4, cl6]
  pure result

/-- C function `encoder_2pass_prepare`, ../.mpv/common/encode_lavc.c:792.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def encoder_2pass_prepare [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.free_stream] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.open_output_stream] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.stream_create] [Ext.stream_read_complete] [Ext.stream_type_name] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (p : Ptr) : M Unit := do
  let content_3 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut p_v : Ptr := p
    let t1 : Ptr ← Ptr.add p_v 1 8
    let t2 : Ptr ← Mem.load Ptr t1
    let t3 : Ptr ← Mem.load Ptr t2
    let t4 : Ptr ← Ptr.add p_v 1 40
    let t5 : U32 ← Mem.load U32 t4
    let t6 : Ptr ← Ext.stream_type_name.call t5
    let t7 : Ptr ← Ext.ta_asprintf.call Ptr.null Statics.str_176 [(VArg.ptr "char" t3), (VArg.ptr "const char" t6)]
    let t8 : Ptr ← Ta.Ta_h.ta_oom_s fuel t7
    let mut filename_1 : Ptr := t8
    let t9 : Ptr ← Ptr.add p_v 1 64
    let t10 : Ptr ← Mem.load Ptr t9
    let t11 : Ptr ← Ptr.add t10 1 76
    let t12 : I32 ← Mem.load I32 t11
    let t13 : I32 ← SInt.shl (1 : I32) (SInt.toInt (10 : I32))
    if ((SInt.band t12 t13) != 0) then
      let t14 : Ptr ← Ptr.add p_v 1 16
      let t15 : Ptr ← Mem.load Ptr t14
      Common.Msg_c.mp_msg fuel t15 (3 : I32) Statics.str_177 [(VArg.ptr "char" filename_1)]
      let t16 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
      let t17 : Ptr ← Mem.load Ptr p_v
      let t18 : Ptr ← Ext.stream_create.call filename_1 (SInt.bor t16 (0 : I32)) Ptr.null t17
      let mut s_2 : Ptr := t18
      if (s_2 != Ptr.null) then
        let t19 : Agg ← Ext.stream_read_complete.call s_2 p_v (1000000000 : I32)
        Mem.storeAgg content_3 t19 8
        let t20 : Ptr ← Mem.load Ptr content_3
        if (t20 != Ptr.null) then
          let t21 : Ptr ← Ptr.add p_v 1 64
          let t22 : Ptr ← Mem.load Ptr t21
          let t23 : Ptr ← Ptr.add t22 1 496
          let t24 : Ptr ← Mem.load Ptr content_3
          Mem.store t23 t24
        else
          let t25 : Ptr ← Ptr.add p_v 1 16
          let t26 : Ptr ← Mem.load Ptr t25
          Common.Msg_c.mp_msg fuel t26 (2 : I32) Statics.str_178 [(VArg.ptr "char" filename_1)]
        Ext.free_stream.call s_2
      else
        let t27 : Ptr ← Ptr.add p_v 1 16
        let t28 : Ptr ← Mem.load Ptr t27
        Common.Msg_c.mp_msg fuel t28 (2 : I32) Statics.str_179 [(VArg.ptr "char" filename_1)]
        let t29 : Ptr ← Ptr.add p_v 1 64
        let t30 : Ptr ← Mem.load Ptr t29
        let t31 : Ptr ← Ptr.add t30 1 76
        let t32 : I32 ← Mem.load I32 t31
        let t33 : I32 ← SInt.shl (1 : I32) (SInt.toInt (10 : I32))
        let t34 : I32 := (UInt.toS 32 (UInt.band (SInt.toU 32 t32) (UInt.bnot (SInt.toU 32 t33))))
        Mem.store t31 t34
    let t35 : Ptr ← Ptr.add p_v 1 64
    let t36 : Ptr ← Mem.load Ptr t35
    let t37 : Ptr ← Ptr.add t36 1 76
    let t38 : I32 ← Mem.load I32 t37
    let t39 : I32 ← SInt.shl (1 : I32) (SInt.toInt (9 : I32))
    if ((SInt.band t38 t39) != 0) then
      let t40 : Ptr ← Ptr.add p_v 1 16
      let t41 : Ptr ← Mem.load Ptr t40
      Common.Msg_c.mp_msg fuel t41 (3 : I32) Statics.str_180 [(VArg.ptr "char" filename_1)]
      let t42 : Ptr ← Ptr.add p_v 1 80
      let t43 : Ptr ← Mem.load Ptr p_v
      let t44 : Ptr ← Ext.open_output_stream.call filename_1 t43
      Mem.store t42 t44
      let t45 : Ptr ← Ptr.add p_v 1 80
      let t46 : Ptr ← Mem.load Ptr t45
      if (!(t46 != Ptr.null)) then
        let t47 : Ptr ← Ptr.add p_v 1 16
        let t48 : Ptr ← Mem.load Ptr t47
        Common.Msg_c.mp_msg fuel t48 (2 : I32) Statics.str_181 [(VArg.ptr "char" filename_1)]
        let t49 : Ptr ← Ptr.add p_v 1 64
        let t50 : Ptr ← Mem.load Ptr t49
        let t51 : Ptr ← Ptr.add t50 1 76
        let t52 : I32 ← Mem.load I32 t51
        let t53 : I32 ← SInt.shl (1 : I32) (SInt.toInt (9 : I32))
        let t54 : I32 := (UInt.toS 32 (UInt.band (SInt.toU 32 t52) (UInt.bnot (SInt.toU 32 t53))))
        Mem.store t51 t54
    Talloc.ta_free filename_1
    pure ()
    : M Unit)
  Mem.popFrame [content_3]
  pure result

/-- C function `mp_encoder_init_codec_and_muxer`, ../.mpv/common/encode_lavc.c:832.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_encoder_init_codec_and_muxer [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_dict_free] [Ext.av_dict_get] [Ext.av_dict_set] [Ext.av_opt_next] [Ext.av_opt_set] [Ext.av_packet_alloc] [Ext.av_strerror] [Ext.avcodec_free_context] [Ext.avcodec_is_open] [Ext.avcodec_open2] [Ext.avcodec_parameters_alloc] [Ext.avcodec_parameters_copy] [Ext.avcodec_parameters_from_context] [Ext.avformat_new_stream] [Ext.avformat_write_header] [Ext.avio_open] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.free_stream] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.open_output_stream] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.stream_create] [Ext.stream_read_complete] [Ext.stream_type_name] [Ext.strtol] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (p : Ptr) : M Bool := do
  let copts_1 ← Mem.alloca 8 8
  let result : Bool ← (do
    let mut p_v : Ptr := p
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add p_v 1 64
      let t2 : Ptr ← Mem.load Ptr t1
      let t3 : I32 ← Ext.avcodec_is_open.call t2
      let mut t4 : Unit := default
      if (!(t3 != 0)) then
        t4 := ()
      else
        Libc.«__assert_fail» Statics.str_182 Statics.str_133 (SInt.toU 32 (834 : I32)) Statics.str_183
        t4 := ()
      let t5 : Ptr ← Ptr.add p_v 1 40
      let t6 : U32 ← Mem.load U32 t5
      let mut t15 : Ptr := default
      if (t6 == (SInt.toU 32 (0 : I32))) then
        let t7 : Ptr ← Ptr.add p_v 1 8
        let t8 : Ptr ← Mem.load Ptr t7
        let t9 : Ptr ← Ptr.add t8 1 32
        let t10 : Ptr ← Mem.load Ptr t9
        t15 := t10
      else
        let t11 : Ptr ← Ptr.add p_v 1 8
        let t12 : Ptr ← Mem.load Ptr t11
        let t13 : Ptr ← Ptr.add t12 1 48
        let t14 : Ptr ← Mem.load Ptr t13
        t15 := t14
      Mem.store copts_1 t15
      let t16 : Ptr ← Ptr.add p_v 1 16
      let t17 : Ptr ← Mem.load Ptr t16
      let t18 : Ptr ← Ptr.add p_v 1 64
      let t19 : Ptr ← Mem.load Ptr t18
      let t20 : Ptr ← Mem.load Ptr copts_1
      let t21 : I32 ← Common.Av_common_c.mp_set_avopts fuel t17 t19 t20
      Common.Encode_lavc_c.encoder_2pass_prepare fuel p_v
      let t22 : Ptr ← Ptr.add p_v 1 24
      let t23 : Ptr ← Mem.load Ptr t22
      let t24 : Ptr ← Ptr.add t23 1 44
      let t25 : I32 ← Mem.load I32 t24
      if ((SInt.band t25 (64 : I32)) != 0) then
        let t26 : Ptr ← Ptr.add p_v 1 64
        let t27 : Ptr ← Mem.load Ptr t26
        let t28 : Ptr ← Ptr.add t27 1 76
        let t29 : I32 ← Mem.load I32 t28
        let t30 : I32 ← SInt.shl (1 : I32) (SInt.toInt (22 : I32))
        let t31 : I32 := (SInt.bor t29 t30)
        Mem.store t28 t31
      let t32 : Ptr ← Ptr.add p_v 1 16
      let t33 : Ptr ← Mem.load Ptr t32
      let t34 : Ptr ← Ptr.add p_v 1 64
      let t35 : Ptr ← Mem.load Ptr t34
      let t36 : Ptr ← Ptr.add t35 1 16
      let t37 : Ptr ← Mem.load Ptr t36
      let t38 : Ptr ← Ptr.add t37 1 8
      let t39 : Ptr ← Mem.load Ptr t38
      let t40 : Ptr ← Ptr.add p_v 1 64
      let t41 : Ptr ← Mem.load Ptr t40
      let t42 : Ptr ← Ptr.add t41 1 16
      let t43 : Ptr ← Mem.load Ptr t42
      let t44 : Ptr ← Mem.load Ptr t43
      Common.Msg_c.mp_msg fuel t33 (3 : I32) Statics.str_184 [(VArg.ptr "const char" t39), (VArg.ptr "const char" t44)]
      let t45 : Ptr ← Ptr.add p_v 1 64
      let t46 : Ptr ← Mem.load Ptr t45
      let t47 : Ptr ← Ptr.add t46 1 16
      let t48 : Ptr ← Mem.load Ptr t47
      let t49 : Ptr ← Ptr.add t48 1 24
      let t50 : I32 ← Mem.load I32 t49
      let t51 : I32 ← SInt.shl (1 : I32) (SInt.toInt (9 : I32))
      if ((SInt.band t50 t51) != 0) then
        let t52 : Ptr ← Ptr.add p_v 1 64
        let t53 : Ptr ← Mem.load Ptr t52
        let t54 : Ptr ← Ptr.add t53 1 508
        let t55 : I32 := (SInt.ofInt 32 (-2))
        Mem.store t54 t55
        let t56 : Ptr ← Ptr.add p_v 1 16
        let t57 : Ptr ← Mem.load Ptr t56
        let t58 : Ptr ← Ptr.add p_v 1 64
        let t59 : Ptr ← Mem.load Ptr t58
        let t60 : Ptr ← Ptr.add t59 1 16
        let t61 : Ptr ← Mem.load Ptr t60
        let t62 : Ptr ← Mem.load Ptr t61
        Common.Msg_c.mp_msg fuel t57 (2 : I32) Statics.str_185 [(VArg.ptr "const char" t62)]
      let t63 : Ptr ← Ptr.add p_v 1 64
      let t64 : Ptr ← Mem.load Ptr t63
      let t65 : Ptr ← Ptr.add p_v 1 64
      let t66 : Ptr ← Mem.load Ptr t65
      let t67 : Ptr ← Ptr.add t66 1 16
      let t68 : Ptr ← Mem.load Ptr t67
      let t69 : I32 ← Ext.avcodec_open2.call t64 t68 Ptr.null
      if (decide (t69 < (0 : I32))) then
        let t70 : Ptr ← Ptr.add p_v 1 16
        let t71 : Ptr ← Mem.load Ptr t70
        Common.Msg_c.mp_msg fuel t71 (0 : I32) Statics.str_186 []
        break
      let t72 : Ptr ← Ptr.add p_v 1 48
      let t73 : Ptr ← Ptr.add p_v 1 64
      let t74 : Ptr ← Mem.load Ptr t73
      let t75 : Ptr ← Ptr.add t74 1 100
      let t76 : Agg ← Mem.loadAgg t75 8 4
      Mem.storeAgg t72 t76 4
      let t77 : Ptr ← Ptr.add p_v 1 56
      let t78 : Ptr ← Ext.avcodec_parameters_alloc.call
      Mem.store t77 t78
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t79 : Ptr ← Ptr.add p_v 1 56
          let t80 : Ptr ← Mem.load Ptr t79
          let mut oom_p__2 : Ptr := t80
          if (!(oom_p__2 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t81 : Ptr ← Ptr.add p_v 1 56
      let t82 : Ptr ← Mem.load Ptr t81
      let t83 : Ptr ← Ptr.add p_v 1 64
      let t84 : Ptr ← Mem.load Ptr t83
      let t85 : I32 ← Ext.avcodec_parameters_from_context.call t82 t84
      if (decide (t85 < (0 : I32))) then
        break
      let t86 : Ptr ← Ptr.add p_v 1 88
      let t87 : Ptr ← Ext.av_packet_alloc.call
      Mem.store t86 t87
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t88 : Ptr ← Ptr.add p_v 1 88
          let t89 : Ptr ← Mem.load Ptr t88
          let mut oom_p__3 : Ptr := t89
          if (!(oom_p__3 != Ptr.null)) then
            Libc.abort
        if !((0 : I32) != 0) then break
      let t90 : Ptr ← Ptr.add p_v 1 32
      let t91 : Ptr ← Mem.load Ptr t90
      let t92 : Ptr ← Ptr.add p_v 1 48
      Common.Encode_lavc_c.encode_lavc_add_stream fuel p_v t91 t92
      let t93 : Ptr ← Ptr.add p_v 1 72
      let t94 : Ptr ← Mem.load Ptr t93
      if (!(t94 != Ptr.null)) then
        break
      return ((1 : I32) != 0)
    let t95 : Ptr ← Ptr.add p_v 1 64
    Ext.avcodec_free_context.call t95
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [copts_1]
  pure result

/-- C function `mp_encoder_encode`, ../.mpv/common/encode_lavc.c:899.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_encoder_encode [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_rescale_ts] [Ext.av_packet_unref] [Ext.avcodec_receive_packet] [Ext.avcodec_send_frame] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.stream_write_buffer] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (p : Ptr) (frame : Ptr) : M Bool := do
  let status_1 ← Mem.alloca 4 4
  let packet_2 ← Mem.alloca 8 8
  let cl59 ← Mem.alloca 32 1
  let result : Bool ← (do
    let mut p_v : Ptr := p
    let mut frame_v : Ptr := frame
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add p_v 1 64
      let t2 : Ptr ← Mem.load Ptr t1
      let t3 : I32 ← Ext.avcodec_send_frame.call t2 frame_v
      Mem.store status_1 t3
      let t4 : I32 ← Mem.load I32 status_1
      if (decide (t4 < (0 : I32))) then
        let mut t10 : Bool := false
        if (frame_v != Ptr.null) then
          let t5 : I32 ← Mem.load I32 status_1
          let t6 : I32 ← SInt.shl (79 : I32) (SInt.toInt (8 : I32))
          let t7 : I32 ← SInt.shl (70 : I32) (SInt.toInt (16 : I32))
          let t8 : U32 ← UInt.shl (SInt.toU 32 (32 : I32)) (SInt.toInt (24 : I32))
          let t9 : I32 ← SInt.neg (UInt.toS 32 (UInt.bor (SInt.toU 32 (SInt.bor (SInt.bor (69 : I32) t6) t7)) t8))
          t10 := (t5 == t9)
        if t10 then
          let t11 : Ptr ← Ptr.add p_v 1 16
          let t12 : Ptr ← Mem.load Ptr t11
          Common.Msg_c.mp_msg fuel t12 (1 : I32) Statics.str_187 []
        break
      let t13 : Ptr ← Ptr.add p_v 1 88
      let t14 : Ptr ← Mem.load Ptr t13
      Mem.store packet_2 t14
      let mut j27 := false
      for _ in Fuel.mk fuel do
        let t15 : Ptr ← Ptr.add p_v 1 64
        let t16 : Ptr ← Mem.load Ptr t15
        let t17 : Ptr ← Mem.load Ptr packet_2
        let t18 : I32 ← Ext.avcodec_receive_packet.call t16 t17
        Mem.store status_1 t18
        let t19 : I32 ← Mem.load I32 status_1
        if (t19 == (SInt.ofInt 32 (-11))) then
          break
        let t20 : I32 ← Mem.load I32 status_1
        let mut t26 : Bool := false
        if (decide (t20 < (0 : I32))) then
          let t21 : I32 ← Mem.load I32 status_1
          let t22 : I32 ← SInt.shl (79 : I32) (SInt.toInt (8 : I32))
          let t23 : I32 ← SInt.shl (70 : I32) (SInt.toInt (16 : I32))
          let t24 : U32 ← UInt.shl (SInt.toU 32 (32 : I32)) (SInt.toInt (24 : I32))
          let t25 : I32 ← SInt.neg (UInt.toS 32 (UInt.bor (SInt.toU 32 (SInt.bor (SInt.bor (69 : I32) t22) t23)) t24))
          t26 := (t21 != t25)
        if t26 then
          j27 := true
          break
        let t28 : Ptr ← Ptr.add p_v 1 80
        let t29 : Ptr ← Mem.load Ptr t28
        let mut t34 : Bool := false
        if (t29 != Ptr.null) then
          let t30 : Ptr ← Ptr.add p_v 1 64
          let t31 : Ptr ← Mem.load Ptr t30
          let t32 : Ptr ← Ptr.add t31 1 488
          let t33 : Ptr ← Mem.load Ptr t32
          t34 := (t33 != Ptr.null)
        if t34 then
          let t35 : Ptr ← Ptr.add p_v 1 80
          let t36 : Ptr ← Mem.load Ptr t35
          let t37 : Ptr ← Ptr.add p_v 1 64
          let t38 : Ptr ← Mem.load Ptr t37
          let t39 : Ptr ← Ptr.add t38 1 488
          let t40 : Ptr ← Mem.load Ptr t39
          let t41 : Ptr ← Ptr.add p_v 1 64
          let t42 : Ptr ← Mem.load Ptr t41
          let t43 : Ptr ← Ptr.add t42 1 488
          let t44 : Ptr ← Mem.load Ptr t43
          let t45 : U64 ← Libc.strlen t44
          let t46 : I32 ← Ext.stream_write_buffer.call t36 t40 (UInt.toS 32 t45)
          pure ()
        let t47 : I32 ← Mem.load I32 status_1
        let t48 : I32 ← SInt.shl (79 : I32) (SInt.toInt (8 : I32))
        let t49 : I32 ← SInt.shl (70 : I32) (SInt.toInt (16 : I32))
        let t50 : U32 ← UInt.shl (SInt.toU 32 (32 : I32)) (SInt.toInt (24 : I32))
        let t51 : I32 ← SInt.neg (UInt.toS 32 (UInt.bor (SInt.toU 32 (SInt.bor (SInt.bor (69 : I32) t48) t49)) t50))
        if (t47 == t51) then
          break
        let t52 : Ptr ← Ptr.add p_v 1 72
        let t53 : Ptr ← Mem.load Ptr t52
        let t54 : Ptr ← Mem.load Ptr packet_2
        Common.Encode_lavc_c.encode_lavc_add_packet fuel t53 t54
      if j27 then break
      return ((1 : I32) != 0)
    let t55 : Ptr ← Ptr.add p_v 1 16
    let t56 : Ptr ← Mem.load Ptr t55
    let t57 : Ptr ← Ptr.add p_v 1 16
    let t58 : Ptr ← Mem.load Ptr t57
    let mut t67 : Ptr := default
    if (frame_v != Ptr.null) then
      Mem.undefine cl59 32
      Mem.storeList cl59 [(SInt.toS 8 (0 : I32))]
      let t60 : Ptr ← Ptr.add cl59 1 1
      Mem.zero t60 31
      let t61 : Ptr ← Ptr.add frame_v 1 136
      let t62 : I64 ← Mem.load I64 t61
      let t63 : Ptr ← Ptr.add p_v 1 64
      let t64 : Ptr ← Mem.load Ptr t63
      let t65 : Ptr ← Ptr.add t64 1 100
      let t66 : Ptr ← Sys.Timestamp_h.av_ts_make_time_string fuel cl59 t62 t65
      t67 := t66
    else
      t67 := Statics.str_189
    let t68 : Ptr ← Ptr.add p_v 1 16
    let t69 : Ptr ← Mem.load Ptr t68
    if t69 != t56 then unsupported "operands C does not sequence: a call changed what another operand reads"
    Common.Msg_c.mp_msg fuel t58 (1 : I32) Statics.str_188 [(VArg.ptr "char" t67)]
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [status_1, packet_2, cl59]
  pure result

/-- C function `mp_encoder_update_log`, ../.mpv/common/encode_lavc.c:935.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_encoder_update_log [Ext.mp_get_config_group] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (global : Ptr) : M Unit := do
  let mut global_v : Ptr := global
  let t1 : Ptr ← Ext.mp_get_config_group.call Ptr.null global_v Statics.g_encode_config
  let mut options_1 : Ptr := t1
  let t2 : Ptr ← Mem.load Ptr options_1
  let mut t14 : Bool := false
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Mem.load Ptr options_1
    let t4 : I32 ← Libc.strcmp t3 Statics.str_82
    let mut t7 : Bool := true
    if !(!(t4 != 0)) then
      let t5 : Ptr ← Mem.load Ptr options_1
      let t6 : I32 ← Libc.strcmp t5 Statics.str_190
      t7 := (!(t6 != 0))
    let mut t10 : Bool := true
    if !t7 then
      let t8 : Ptr ← Mem.load Ptr options_1
      let t9 : I32 ← Libc.strcmp t8 Statics.str_191
      t10 := (!(t9 != 0))
    let mut t13 : Bool := true
    if !t10 then
      let t11 : Ptr ← Mem.load Ptr options_1
      let t12 : I32 ← Libc.strcmp t11 Statics.str_112
      t13 := (!(t12 != 0))
    t14 := t13
  if t14 then
    Common.Msg_c.mp_msg_force_stderr fuel global_v ((1 : I32) != 0)
  Talloc.ta_free options_1
  pure ()

end Common.Common.Encode_lavc_c
