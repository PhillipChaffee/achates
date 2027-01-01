import Achates
import Common.Statics
import Common.Externals
import Common.Common.Msg_c.Part4
import Common.Misc.Bstr_h
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Codecs_c

/-- C function `mp_add_decoder`, ../.mpv/common/codecs.c:24.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_add_decoder (fuel : Nat) (list : Ptr) (codec : Ptr) (decoder : Ptr) (desc : Ptr) : M Unit := do
  let entry_1 ← Mem.alloca 24 8
  let result : Unit ← (do
    let mut list_v : Ptr := list
    let mut codec_v : Ptr := codec
    let mut decoder_v : Ptr := decoder
    let mut desc_v : Ptr := desc
    let t1 : Ptr ← Talloc.ta_xstrdup list_v codec_v
    Mem.store entry_1 t1
    let t2 : Ptr ← Talloc.ta_xstrdup list_v decoder_v
    let t3 : Ptr ← Ptr.add entry_1 1 8
    Mem.store t3 t2
    let t4 : Ptr ← Talloc.ta_xstrdup list_v desc_v
    let t5 : Ptr ← Ptr.add entry_1 1 16
    Mem.store t5 t4
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let t6 : Ptr ← Ptr.add list_v 1 8
            let t7 : I32 ← Mem.load I32 t6
            let mut nextidx__2 : U64 := (SInt.toU 64 t7)
            let t8 : Ptr ← Mem.load Ptr list_v
            let t9 : U64 ← Talloc.ta_get_size t8
            let t10 : U64 ← UInt.div t9 (24 : U64)
            if (decide (nextidx__2 ≥ t10)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t11 : Ptr ← Mem.load Ptr list_v
                  let t12 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__2
                  let t13 : U64 ← Talloc.ta_calc_array_size (24 : U64) t12
                  let t14 : Ptr ← Talloc.ta_xrealloc_size list_v t11 t13
                  let t15 : Ptr ← Talloc.ta_dbg_set_loc t14 Statics.str_78
                  Mem.store list_v t15
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t16 : Ptr ← Mem.load Ptr list_v
        let t17 : Ptr ← Ptr.add list_v 1 8
        let t18 : I32 ← Mem.load I32 t17
        let t19 : Ptr ← Ptr.add t16 24 (SInt.toInt t18)
        let t20 : Agg ← Mem.loadAgg entry_1 24 8
        Mem.storeAgg t19 t20 8
        let t21 : Ptr ← Ptr.add list_v 1 8
        let t22 : I32 ← Mem.load I32 t21
        let t23 : I32 ← SInt.add t22 1
        Mem.store t21 t23
      if !((0 : I32) != 0) then break
    pure ()
    : M Unit)
  Mem.popFrame [entry_1]
  pure result

/-- C function `add_new`, ../.mpv/common/codecs.c:37.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def add_new (fuel : Nat) (to : Ptr) (entry : Ptr) (codec : Ptr) : M Unit := do
  let mut to_v : Ptr := to
  let mut entry_v : Ptr := entry
  let mut codec_v : Ptr := codec
  let mut t4 : Bool := true
  if !(!(entry_v != Ptr.null)) then
    let mut t3 : Bool := false
    if (codec_v != Ptr.null) then
      let t1 : Ptr ← Mem.load Ptr entry_v
      let t2 : I32 ← Libc.strcmp t1 codec_v
      t3 := (t2 != (0 : I32))
    t4 := t3
  if t4 then
    return ()
  let t5 : Ptr ← Mem.load Ptr entry_v
  let t6 : Ptr ← Ptr.add entry_v 1 8
  let t7 : Ptr ← Mem.load Ptr t6
  let t8 : Ptr ← Ptr.add entry_v 1 16
  let t9 : Ptr ← Mem.load Ptr t8
  Common.Codecs_c.mp_add_decoder fuel to_v t5 t7 t9
  pure ()

/-- C function `mp_select_decoders`, ../.mpv/common/codecs.c:56.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_select_decoders [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_split_tok] [Ext.bstr_splitchar] [Ext.bstrcmp] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (v_all : Ptr) (codec : Ptr) (selection : Ptr) : M Ptr := do
  let sel_3 ← Mem.alloca 16 8
  let entry_4 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut log_v : Ptr := log
    let mut v_all_v : Ptr := v_all
    let mut codec_v : Ptr := codec
    let mut selection_v : Ptr := selection
    let t1 : Ptr ← Talloc.ta_zalloc_size Ptr.null (16 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_79
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut list_1 : Ptr := t3
    if (!(codec_v != Ptr.null)) then
      let t4 : Ptr := Statics.str_80
      codec_v := t4
    let mut stop_2 : Bool := ((0 : I32) != 0)
    let t5 : Agg ← Misc.Bstr_h.bstr0 fuel selection_v
    Mem.storeAgg sel_3 t5 8
    for _ in Fuel.mk fuel do
      let t6 : Ptr ← Ptr.add sel_3 1 8
      let t7 : U64 ← Mem.load U64 t6
      if !(t7 != 0) then break
      Mem.undefine entry_4 16
      let t8 : Agg ← Mem.loadAgg sel_3 16 8
      let t9 : Bool ← Ext.bstr_split_tok.call t8 Statics.str_81 entry_4 sel_3
      let t10 : Agg ← Mem.loadAgg entry_4 16 8
      let t11 : Bool ← Misc.Bstr_h.bstr_equals0 fuel t10 Statics.str_82
      if t11 then
        Common.Msg_c.mp_msg fuel log_v (2 : I32) Statics.str_83 []
        let t12 : Bool := ((1 : I32) != 0)
        stop_2 := t12
        break
      let mut n_5 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t13 : Ptr ← Ptr.add v_all_v 1 8
        let t14 : I32 ← Mem.load I32 t13
        if !(decide (n_5 < t14)) then break
        for _ in Once.mk do
          let t15 : Ptr ← Mem.load Ptr v_all_v
          let t16 : Ptr ← Ptr.add t15 24 (SInt.toInt n_5)
          let mut cur_6 : Ptr := t16
          let t17 : Agg ← Mem.loadAgg entry_4 16 8
          let t18 : Ptr ← Ptr.add cur_6 1 8
          let t19 : Ptr ← Mem.load Ptr t18
          let t20 : Bool ← Misc.Bstr_h.bstr_equals0 fuel t17 t19
          if t20 then
            Common.Codecs_c.add_new fuel list_1 cur_6 codec_v
        let t21 : I32 := n_5
        let t22 : I32 ← SInt.add t21 1
        n_5 := t22
    if (!stop_2) then
      let mut n_7 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t23 : Ptr ← Ptr.add v_all_v 1 8
        let t24 : I32 ← Mem.load I32 t23
        if !(decide (n_7 < t24)) then break
        for _ in Once.mk do
          let t25 : Ptr ← Mem.load Ptr v_all_v
          let t26 : Ptr ← Ptr.add t25 24 (SInt.toInt n_7)
          Common.Codecs_c.add_new fuel list_1 t26 codec_v
        let t27 : I32 := n_7
        let t28 : I32 ← SInt.add t27 1
        n_7 := t28
    return list_1
    : M Ptr)
  Mem.popFrame [sel_3, entry_4]
  pure result

/-- C function `mp_append_decoders`, ../.mpv/common/codecs.c:88.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_append_decoders (fuel : Nat) (list : Ptr) (a : Ptr) : M Unit := do
  let mut list_v : Ptr := list
  let mut a_v : Ptr := a
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add a_v 1 8
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr a_v
      let t4 : Ptr ← Ptr.add t3 24 (SInt.toInt n_1)
      Common.Codecs_c.add_new fuel list_v t4 Ptr.null
    let t5 : I32 := n_1
    let t6 : I32 ← SInt.add t5 1
    n_1 := t6
  pure ()

/-- C function `mp_print_decoders`, ../.mpv/common/codecs.c:94.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_print_decoders [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (msgl : I32) (header : Ptr) (list : Ptr) : M Unit := do
  let mut log_v : Ptr := log
  let mut msgl_v : I32 := msgl
  let mut header_v : Ptr := header
  let mut list_v : Ptr := list
  Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_84 [(VArg.ptr "const char" header_v)]
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add list_v 1 8
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr list_v
      let t4 : Ptr ← Ptr.add t3 24 (SInt.toInt n_1)
      let mut entry_2 : Ptr := t4
      let t5 : Ptr ← Ptr.add entry_2 1 8
      let t6 : Ptr ← Mem.load Ptr t5
      Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_85 [(VArg.ptr "const char" t6)]
      let t7 : Ptr ← Ptr.add entry_2 1 8
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : Ptr ← Mem.load Ptr entry_2
      let t10 : I32 ← Libc.strcmp t8 t9
      if (t10 != (0 : I32)) then
        let t11 : Ptr ← Mem.load Ptr entry_2
        Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_86 [(VArg.ptr "const char" t11)]
      let t12 : Ptr ← Ptr.add entry_2 1 16
      let t13 : Ptr ← Mem.load Ptr t12
      Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_87 [(VArg.ptr "const char" t13)]
    let t14 : I32 := n_1
    let t15 : I32 ← SInt.add t14 1
    n_1 := t15
  let t16 : Ptr ← Ptr.add list_v 1 8
  let t17 : I32 ← Mem.load I32 t16
  if (t17 == (0 : I32)) then
    Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_88 []
  pure ()

end Common.Common.Codecs_c
