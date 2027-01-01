import Achates
import Achates.Destructor
import Common.Statics
import Common.Externals
import Common.Common.Msg_c
import Common.Common.Msg_c.Part2
import Common.Common.Msg_c.Part4
import Common.Common.Msg_h
import Common.Misc.Bstr_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Av_log_c

/-- C function `av_log_level_to_mp_level`, ../.mpv/common/av_log.c:62.
-/
def av_log_level_to_mp_level (fuel : Nat) (av_level : I32) : M I32 := do
  let mut av_level_v : I32 := av_level
  if (decide (av_level_v > (40 : I32))) then
    return (7 : I32)
  if (decide (av_level_v > (32 : I32))) then
    return (6 : I32)
  if (decide (av_level_v > (24 : I32))) then
    return (5 : I32)
  if (decide (av_level_v > (16 : I32))) then
    return (2 : I32)
  if (decide (av_level_v > (8 : I32))) then
    return (1 : I32)
  return (0 : I32)

/-- C function `get_av_log`, ../.mpv/common/av_log.c:77.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def get_av_log [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_codec_is_decoder] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ptr : Ptr) : M Ptr := do
  let mut ptr_v : Ptr := ptr
  if (!(ptr_v != Ptr.null)) then
    let t1 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
    return t1
  let t2 : Ptr ← Mem.load Ptr ptr_v
  let mut avc_1 : Ptr := t2
  if (!(avc_1 != Ptr.null)) then
    let t3 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
    Common.Msg_c.mp_msg fuel t3 (2 : I32) Statics.str_54 []
    let t4 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
    return t4
  let t5 : Ptr ← Mem.load Ptr avc_1
  let t6 : I32 ← Libc.strcmp t5 Statics.str_55
  if (!(t6 != 0)) then
    let mut s_2 : Ptr := ptr_v
    let t7 : Ptr ← Ptr.add s_2 1 16
    let t8 : Ptr ← Mem.load Ptr t7
    if (t8 != Ptr.null) then
      let t9 : Ptr ← Ptr.add s_2 1 16
      let t10 : Ptr ← Mem.load Ptr t9
      let t11 : Ptr ← Ptr.add t10 1 16
      let t12 : I32 ← Mem.load I32 t11
      if (t12 == (1 : I32)) then
        let t13 : Ptr ← Ptr.add s_2 1 16
        let t14 : Ptr ← Mem.load Ptr t13
        let t15 : I32 ← Ext.av_codec_is_decoder.call t14
        if (t15 != 0) then
          let t16 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_decaudio
          return t16
      else
        let t17 : Ptr ← Ptr.add s_2 1 16
        let t18 : Ptr ← Mem.load Ptr t17
        let t19 : Ptr ← Ptr.add t18 1 16
        let t20 : I32 ← Mem.load I32 t19
        if (t20 == (0 : I32)) then
          let t21 : Ptr ← Ptr.add s_2 1 16
          let t22 : Ptr ← Mem.load Ptr t21
          let t23 : I32 ← Ext.av_codec_is_decoder.call t22
          if (t23 != 0) then
            let t24 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_decvideo
            return t24
  let t25 : Ptr ← Mem.load Ptr avc_1
  let t26 : I32 ← Libc.strcmp t25 Statics.str_56
  if (!(t26 != 0)) then
    let mut s_3 : Ptr := ptr_v
    let t27 : Ptr ← Ptr.add s_3 1 8
    let t28 : Ptr ← Mem.load Ptr t27
    if (t28 != Ptr.null) then
      let t29 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_demuxer
      return t29
  let t30 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
  return t30

/-- C function `avclass_item_name`, ../.mpv/common/av_log.c:112.
-/
def avclass_item_name [Ext.av_default_item_name] [Ext.«const_char*(*)(void*)»] (fuel : Nat) (obj : Ptr) (avc : Ptr) : M Ptr := do
  let mut obj_v : Ptr := obj
  let mut avc_v : Ptr := avc
  let t1 : Ptr ← Ptr.add avc_v 1 8
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t5 : Ptr := default
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add avc_v 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    t5 := t4
  else
    t5 := (Ptr.fn "av_default_item_name")
  let t6 : Ptr ← (match t5 with
    | Ptr.fn "av_default_item_name" => Ext.av_default_item_name.call obj_v
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«const_char*(*)(void*)».call t5 obj_v)
  return t6

/-- C function `mp_msg_av_log_callback`, ../.mpv/common/av_log.c:117.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_av_log_callback [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_codec_is_decoder] [Ext.av_default_item_name] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.«const_char*(*)(void*)»] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.vfprintf] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ptr : Ptr) (level : I32) (fmt : Ptr) (vl : Ptr) : M Unit := do
  let avc_1 ← Mem.alloca 8 8
  let mp_level_2 ← Mem.alloca 4 4
  let log_3 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut ptr_v : Ptr := ptr
    let mut level_v : I32 := level
    let mut fmt_v : Ptr := fmt
    let mut vl_v : Ptr := vl
    for _ in Once.mk do
      let mut t2 : Ptr := default
      if (ptr_v != Ptr.null) then
        let t1 : Ptr ← Mem.load Ptr ptr_v
        t2 := t1
      else
        t2 := Ptr.null
      Mem.store avc_1 t2
      let t3 : I32 ← Common.Av_log_c.av_log_level_to_mp_level fuel level_v
      Mem.store mp_level_2 t3
      let t4 : I32 ← Ext.pthread_mutex_lock.call Statics.g_Common_Av_log_c_log_lock
      let t5 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_mpv_instance
      if (!(t5 != Ptr.null)) then
        let t6 : I32 ← Ext.pthread_mutex_unlock.call Statics.g_Common_Av_log_c_log_lock
        let t7 : Ptr ← Mem.load Ptr Statics.x_stderr
        let t8 : I32 ← VaList.passing vl_v (Ext.vfprintf.call t7 fmt_v vl_v)
        return ()
      let t9 : Ptr ← Common.Av_log_c.get_av_log fuel ptr_v
      Mem.store log_3 t9
      let t10 : Ptr ← Mem.load Ptr log_3
      let t11 : I32 ← Mem.load I32 mp_level_2
      let t12 : Bool ← Common.Msg_h.mp_msg_test fuel t10 t11
      if t12 then
        let t13 : Ptr ← Ptr.add Statics.g_Common_Av_log_c_log_buffer 1 8
        let t14 : U64 := (SInt.toU 64 (0 : I32))
        Mem.store t13 t14
        let t15 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
        let t16 : I32 ← VaList.passing vl_v (Misc.Bstr_c.bstr_xappend_vasprintf fuel t15 Statics.g_Common_Av_log_c_log_buffer fmt_v vl_v)
        let t17 : Ptr ← Ptr.add Statics.g_Common_Av_log_c_log_buffer 1 8
        let t18 : U64 ← Mem.load U64 t17
        if (!(t18 != 0)) then
          break
        let t19 : Ptr ← Mem.load Ptr avc_1
        let mut t22 : Ptr := default
        if (t19 != Ptr.null) then
          let t20 : Ptr ← Mem.load Ptr avc_1
          let t21 : Ptr ← Common.Av_log_c.avclass_item_name fuel ptr_v t20
          t22 := t21
        else
          t22 := Ptr.null
        let mut v_prefix_4 : Ptr := t22
        let t23 : Bool ← Mem.load Bool Statics.g_Common_Av_log_c_log_print_prefix
        if (((SInt.ofBool 32 t23) != 0) && (v_prefix_4 != Ptr.null)) then
          let t24 : Ptr ← Mem.load Ptr log_3
          let t25 : I32 ← Mem.load I32 mp_level_2
          let t26 : Ptr ← Ptr.add Statics.g_Common_Av_log_c_log_buffer 1 8
          let t27 : U64 ← Mem.load U64 t26
          let t28 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_buffer
          let mut t30 : Ptr := default
          if (t28 != Ptr.null) then
            let t29 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_buffer
            t30 := t29
          else
            t30 := Statics.str_50
          Common.Msg_c.mp_msg fuel t24 t25 Statics.str_58 [(VArg.ptr "const char" v_prefix_4), (VArg.sint "int" (UInt.toS 32 t27)), (VArg.ptr "char" t30)]
        else
          let t31 : Ptr ← Mem.load Ptr log_3
          let t32 : I32 ← Mem.load I32 mp_level_2
          let t33 : Ptr ← Ptr.add Statics.g_Common_Av_log_c_log_buffer 1 8
          let t34 : U64 ← Mem.load U64 t33
          let t35 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_buffer
          let mut t37 : Ptr := default
          if (t35 != Ptr.null) then
            let t36 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_buffer
            t37 := t36
          else
            t37 := Statics.str_50
          Common.Msg_c.mp_msg fuel t31 t32 Statics.str_59 [(VArg.sint "int" (UInt.toS 32 t34)), (VArg.ptr "char" t37)]
        let t38 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_buffer
        let t39 : Ptr ← Ptr.add Statics.g_Common_Av_log_c_log_buffer 1 8
        let t40 : U64 ← Mem.load U64 t39
        let t41 : Ptr ← Ptr.add t38 1 (UInt.toInt (t40 - (SInt.toU 64 (1 : I32))))
        let t42 : U8 ← Mem.load U8 t41
        let t43 : Bool := ((SInt.ofBool 32 ((UInt.toS 32 t42) == (10 : I32))) != 0)
        Mem.store Statics.g_Common_Av_log_c_log_print_prefix t43
    let t44 : I32 ← Ext.pthread_mutex_unlock.call Statics.g_Common_Av_log_c_log_lock
    pure ()
    : M Unit)
  Mem.popFrame [avc_1, mp_level_2, log_3]
  pure result

/-- C function `init_libav`, ../.mpv/common/av_log.c:153.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def init_libav [Ext.av_log_set_callback] [Ext.avformat_network_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.ta_asprintf] (fuel : Nat) (global : Ptr) : M Unit := do
  let cl14 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut global_v : Ptr := global
    let t1 : I32 ← Ext.pthread_mutex_lock.call Statics.g_Common_Av_log_c_log_lock
    let t2 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_mpv_instance
    if (!(t2 != Ptr.null)) then
      Mem.store Statics.g_Common_Av_log_c_log_mpv_instance global_v
      let t3 : Ptr ← Mem.load Ptr global_v
      let t4 : Ptr ← Common.Msg_c.mp_log_new fuel Ptr.null t3 Statics.str_60
      Mem.store Statics.g_Common_Av_log_c_log_root t4
      let t5 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t6 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t7 : Ptr ← Common.Msg_c.mp_log_new fuel t5 t6 Statics.str_61
      Mem.store Statics.g_Common_Av_log_c_log_decaudio t7
      let t8 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t9 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t10 : Ptr ← Common.Msg_c.mp_log_new fuel t8 t9 Statics.str_62
      Mem.store Statics.g_Common_Av_log_c_log_decvideo t10
      let t11 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t12 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
      let t13 : Ptr ← Common.Msg_c.mp_log_new fuel t11 t12 Statics.str_63
      Mem.store Statics.g_Common_Av_log_c_log_demuxer t13
      Mem.undefine cl14 16
      Mem.store cl14 Ptr.null
      let t15 : Ptr ← Ptr.add cl14 1 8
      Mem.zero t15 8
      let t16 : Agg ← Mem.loadAgg cl14 16 8
      Mem.storeAgg Statics.g_Common_Av_log_c_log_buffer t16 8
      Ext.av_log_set_callback.call (Ptr.fn "Common.Av_log_c.mp_msg_av_log_callback")
    let t17 : I32 ← Ext.pthread_mutex_unlock.call Statics.g_Common_Av_log_c_log_lock
    let t18 : I32 ← Ext.avformat_network_init.call
    pure ()
    : M Unit)
  Mem.popFrame [cl14]
  pure result

/-- C function `uninit_libav`, ../.mpv/common/av_log.c:174.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def uninit_libav [Adjacency] [Ext.av_log_set_callback] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (global : Ptr) : M Unit := do
  let mut global_v : Ptr := global
  let t1 : I32 ← Ext.pthread_mutex_lock.call Statics.g_Common_Av_log_c_log_lock
  let t2 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_mpv_instance
  let t3 : Bool ← Ptr.eq t2 global_v
  if t3 then
    Ext.av_log_set_callback.call (Ptr.fn "av_log_default_callback")
    let t4 : Ptr := Ptr.null
    Mem.store Statics.g_Common_Av_log_c_log_mpv_instance t4
    let t5 : Ptr ← Mem.load Ptr Statics.g_Common_Av_log_c_log_root
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Common.Msg_c.destroy_log" => Common.Msg_c.destroy_log fuel p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") t5
  let t6 : I32 ← Ext.pthread_mutex_unlock.call Statics.g_Common_Av_log_c_log_lock
  pure ()

/-- C function `check_library_versions`, ../.mpv/common/av_log.c:195.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-constant: avcodec_version, avfilter_version, avformat_version, avutil_version, swresample_version and swscale_version, taken as parameters, each return one number for a whole run and write no memory, as FFmpeg documents them; where C leaves the order of two of them open, the definition relies on this.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def check_library_versions [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_version_info] [Ext.avcodec_version] [Ext.avfilter_version] [Ext.avformat_version] [Ext.avutil_version] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.exit] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.swresample_version] [Ext.swscale_version] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (v : I32) : M Unit := do
  let libs_1 ← Mem.alloca 96 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut v_v : I32 := v
    Mem.store libs_1 Statics.str_64
    let t1 : I32 ← SInt.shl (60 : I32) (SInt.toInt (16 : I32))
    let t2 : I32 ← SInt.shl (31 : I32) (SInt.toInt (8 : I32))
    let t3 : Ptr ← Ptr.add libs_1 1 8
    Mem.store t3 (SInt.toU 32 (SInt.bor (SInt.bor t1 t2) (102 : I32)))
    let t4 : U32 ← Ext.avcodec_version.call
    let t5 : Ptr ← Ptr.add libs_1 1 12
    Mem.store t5 t4
    let t6 : Ptr ← Ptr.add libs_1 1 16
    Mem.store t6 Statics.str_65
    let t7 : I32 ← SInt.shl (9 : I32) (SInt.toInt (16 : I32))
    let t8 : I32 ← SInt.shl (12 : I32) (SInt.toInt (8 : I32))
    let t9 : Ptr ← Ptr.add libs_1 1 24
    Mem.store t9 (SInt.toU 32 (SInt.bor (SInt.bor t7 t8) (100 : I32)))
    let t10 : U32 ← Ext.avfilter_version.call
    let t11 : Ptr ← Ptr.add libs_1 1 28
    Mem.store t11 t10
    let t12 : Ptr ← Ptr.add libs_1 1 32
    Mem.store t12 Statics.str_66
    let t13 : I32 ← SInt.shl (60 : I32) (SInt.toInt (16 : I32))
    let t14 : I32 ← SInt.shl (16 : I32) (SInt.toInt (8 : I32))
    let t15 : Ptr ← Ptr.add libs_1 1 40
    Mem.store t15 (SInt.toU 32 (SInt.bor (SInt.bor t13 t14) (100 : I32)))
    let t16 : U32 ← Ext.avformat_version.call
    let t17 : Ptr ← Ptr.add libs_1 1 44
    Mem.store t17 t16
    let t18 : Ptr ← Ptr.add libs_1 1 48
    Mem.store t18 Statics.str_67
    let t19 : I32 ← SInt.shl (58 : I32) (SInt.toInt (16 : I32))
    let t20 : I32 ← SInt.shl (29 : I32) (SInt.toInt (8 : I32))
    let t21 : Ptr ← Ptr.add libs_1 1 56
    Mem.store t21 (SInt.toU 32 (SInt.bor (SInt.bor t19 t20) (100 : I32)))
    let t22 : U32 ← Ext.avutil_version.call
    let t23 : Ptr ← Ptr.add libs_1 1 60
    Mem.store t23 t22
    let t24 : Ptr ← Ptr.add libs_1 1 64
    Mem.store t24 Statics.str_68
    let t25 : I32 ← SInt.shl (4 : I32) (SInt.toInt (16 : I32))
    let t26 : I32 ← SInt.shl (12 : I32) (SInt.toInt (8 : I32))
    let t27 : Ptr ← Ptr.add libs_1 1 72
    Mem.store t27 (SInt.toU 32 (SInt.bor (SInt.bor t25 t26) (100 : I32)))
    let t28 : U32 ← Ext.swresample_version.call
    let t29 : Ptr ← Ptr.add libs_1 1 76
    Mem.store t29 t28
    let t30 : Ptr ← Ptr.add libs_1 1 80
    Mem.store t30 Statics.str_69
    let t31 : I32 ← SInt.shl (7 : I32) (SInt.toInt (16 : I32))
    let t32 : I32 ← SInt.shl (5 : I32) (SInt.toInt (8 : I32))
    let t33 : Ptr ← Ptr.add libs_1 1 88
    Mem.store t33 (SInt.toU 32 (SInt.bor (SInt.bor t31 t32) (100 : I32)))
    let t34 : U32 ← Ext.swscale_version.call
    let t35 : Ptr ← Ptr.add libs_1 1 92
    Mem.store t35 t34
    let t36 : Ptr ← Ext.av_version_info.call
    let mut runtime_version_2 : Ptr := t36
    Common.Msg_c.mp_msg fuel log_v v_v Statics.str_70 [(VArg.ptr "char" Statics.str_71)]
    let t37 : I32 ← Libc.strcmp runtime_version_2 Statics.str_71
    if (t37 != 0) then
      Common.Msg_c.mp_msg fuel log_v v_v Statics.str_72 [(VArg.ptr "const char" runtime_version_2)]
    Common.Msg_c.mp_msg fuel log_v v_v Statics.str_73 []
    Common.Msg_c.mp_msg fuel log_v v_v Statics.str_74 []
    let mut n_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t38 : U64 ← UInt.div (96 : U64) (16 : U64)
      if !(decide ((SInt.toU 64 n_3) < t38)) then break
      for _ in Once.mk do
        let t39 : Ptr ← Ptr.add libs_1 16 (SInt.toInt n_3)
        let mut l_4 : Ptr := t39
        let t40 : Ptr ← Mem.load Ptr l_4
        let t41 : Ptr ← Ptr.add l_4 1 8
        let t42 : U32 ← Mem.load U32 t41
        let t43 : U32 ← UInt.shr t42 (SInt.toInt (16 : I32))
        let t44 : Ptr ← Ptr.add l_4 1 8
        let t45 : U32 ← Mem.load U32 t44
        let t46 : U32 ← UInt.shr (UInt.band t45 (SInt.toU 32 (65280 : I32))) (SInt.toInt (8 : I32))
        let t47 : Ptr ← Ptr.add l_4 1 8
        let t48 : U32 ← Mem.load U32 t47
        Common.Msg_c.mp_msg fuel log_v v_v Statics.str_75 [(VArg.ptr "const char" t40), (VArg.uint "int" t43), (VArg.uint "int" t46), (VArg.uint "int" (UInt.band t48 (SInt.toU 32 (255 : I32))))]
        let t49 : Ptr ← Ptr.add l_4 1 8
        let t50 : U32 ← Mem.load U32 t49
        let t51 : Ptr ← Ptr.add l_4 1 12
        let t52 : U32 ← Mem.load U32 t51
        if (t50 != t52) then
          let t53 : Ptr ← Ptr.add l_4 1 12
          let t54 : U32 ← Mem.load U32 t53
          let t55 : U32 ← UInt.shr t54 (SInt.toInt (16 : I32))
          let t56 : Ptr ← Ptr.add l_4 1 12
          let t57 : U32 ← Mem.load U32 t56
          let t58 : U32 ← UInt.shr (UInt.band t57 (SInt.toU 32 (65280 : I32))) (SInt.toInt (8 : I32))
          let t59 : Ptr ← Ptr.add l_4 1 12
          let t60 : U32 ← Mem.load U32 t59
          Common.Msg_c.mp_msg fuel log_v v_v Statics.str_76 [(VArg.uint "int" t55), (VArg.uint "int" t58), (VArg.uint "int" (UInt.band t60 (SInt.toU 32 (255 : I32))))]
        Common.Msg_c.mp_msg fuel log_v v_v Statics.str_73 []
        let t61 : Ptr ← Ptr.add l_4 1 8
        let t62 : U32 ← Mem.load U32 t61
        let t63 : Ptr ← Ptr.add l_4 1 12
        let t64 : U32 ← Mem.load U32 t63
        let mut t71 : Bool := true
        if !(decide (t62 > t64)) then
          let t65 : Ptr ← Ptr.add l_4 1 8
          let t66 : U32 ← Mem.load U32 t65
          let t67 : U32 ← UInt.shr t66 (SInt.toInt (16 : I32))
          let t68 : Ptr ← Ptr.add l_4 1 12
          let t69 : U32 ← Mem.load U32 t68
          let t70 : U32 ← UInt.shr t69 (SInt.toInt (16 : I32))
          t71 := (t67 != t70)
        if t71 then
          let t72 : Ptr ← Mem.load Ptr l_4
          let t73 : Ptr ← Ptr.add l_4 1 8
          let t74 : U32 ← Mem.load U32 t73
          let t75 : U32 ← UInt.shr t74 (SInt.toInt (16 : I32))
          let t76 : Ptr ← Ptr.add l_4 1 8
          let t77 : U32 ← Mem.load U32 t76
          let t78 : U32 ← UInt.shr (UInt.band t77 (SInt.toU 32 (65280 : I32))) (SInt.toInt (8 : I32))
          let t79 : Ptr ← Ptr.add l_4 1 8
          let t80 : U32 ← Mem.load U32 t79
          let t81 : Ptr ← Ptr.add l_4 1 12
          let t82 : U32 ← Mem.load U32 t81
          let t83 : U32 ← UInt.shr t82 (SInt.toInt (16 : I32))
          let t84 : Ptr ← Ptr.add l_4 1 12
          let t85 : U32 ← Mem.load U32 t84
          let t86 : U32 ← UInt.shr (UInt.band t85 (SInt.toU 32 (65280 : I32))) (SInt.toInt (8 : I32))
          let t87 : Ptr ← Ptr.add l_4 1 12
          let t88 : U32 ← Mem.load U32 t87
          Common.Msg_c.mp_msg fuel log_v (0 : I32) Statics.str_77 [(VArg.ptr "const char" t72), (VArg.uint "int" t75), (VArg.uint "int" t78), (VArg.uint "int" (UInt.band t80 (SInt.toU 32 (255 : I32)))), (VArg.uint "int" t83), (VArg.uint "int" t86), (VArg.uint "int" (UInt.band t88 (SInt.toU 32 (255 : I32))))]
          Ext.exit.call (1 : I32)
      let t89 : I32 := n_3
      let t90 : I32 ← SInt.add t89 1
      n_3 := t90
    pure ()
    : M Unit)
  Mem.popFrame [libs_1]
  pure result

end Common.Common.Av_log_c
