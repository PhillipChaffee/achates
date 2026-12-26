import Achates
import Stream.Statics
import Stream.Externals
import Stream.Common.Tags_c
import Stream.Misc.Bstr_c
import Stream.Misc.Bstr_c.Part2
import Stream.Misc.Bstr_h
import Stream.Misc.Charset_conv_c
import Stream.Stream.Stream_c
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Network_c

/-- C function `mp_icy_new`, ../.mpv/stream/network.c:76.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_icy_new (fuel : Nat) (ta_parent : Ptr) : M Ptr := do
  let mut ta_parent_v : Ptr := ta_parent
  let t1 : Ptr ← Talloc.ta_zalloc_size ta_parent_v (4168 : U64)
  let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_139
  let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
  return t3

/-- C function `mp_icy_reset`, ../.mpv/stream/network.c:81.
-/
def mp_icy_reset (fuel : Nat) (i : Ptr) : M Unit := do
  let mut i_v : Ptr := i
  let t1 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store i_v t1
  let t2 : Ptr ← Ptr.add i_v 1 8
  let t3 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store t2 t3
  let t4 : Ptr ← Ptr.add i_v 1 16
  let t5 : U32 := (SInt.toU 32 (0 : I32))
  Mem.store t4 t5
  let t6 : Ptr ← Ptr.add i_v 1 24
  let t7 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store t6 t7
  let t8 : Ptr ← Ptr.add i_v 1 32
  let t9 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store t8 t9
  let t10 : Ptr ← Ptr.add i_v 1 4136
  let t11 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store t10 t11
  let t12 : Ptr ← Ptr.add i_v 1 4152
  let t13 : U64 := (SInt.toU 64 (0 : I32))
  Mem.store t12 t13
  let t14 : Ptr ← Ptr.add i_v 1 4160
  let t15 : Bool := ((0 : I32) != 0)
  Mem.store t14 t15
  pure ()

/-- C function `mp_icy_add_header`, ../.mpv/stream/network.c:93.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_icy_add_header [Ext.bstr_case_startswith] [Ext.bstr_split_tok] [Ext.bstr_strip] [Ext.bstrcasecmp] [Ext.bstrtoll] [Ext.vsnprintf] (fuel : Nat) (i : Ptr) (line : Agg) : M Unit := do
  let line_p ← Mem.alloca 16 8
  let name_1 ← Mem.alloca 16 8
  let val_2 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut i_v : Ptr := i
    Mem.storeAgg line_p line 8
    Mem.undefine name_1 16
    Mem.undefine val_2 16
    let t1 : Agg ← Mem.loadAgg line_p 16 8
    let t2 : Bool ← Ext.bstr_split_tok.call t1 Statics.str_140 name_1 val_2
    if (!t2) then
      return ()
    let t3 : Agg ← Mem.loadAgg name_1 16 8
    let t4 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_141
    let t5 : Bool ← Ext.bstr_case_startswith.call t3 t4
    if (!t5) then
      return ()
    let t6 : Agg ← Mem.loadAgg val_2 16 8
    let t7 : Agg ← Ext.bstr_strip.call t6
    Mem.storeAgg val_2 t7 8
    let t8 : Agg ← Mem.loadAgg name_1 16 8
    let t9 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t8 Statics.str_142
    if (t9 == (0 : I32)) then
      let t10 : Agg ← Mem.loadAgg val_2 16 8
      let t11 : I64 ← Ext.bstrtoll.call t10 Ptr.null (10 : I32)
      let mut mi_3 : I64 := t11
      if (decide (mi_3 > (SInt.toS 64 (0 : I32)))) then
        let t12 : U64 := (SInt.toU 64 mi_3)
        Mem.store i_v t12
      return ()
    let t13 : Ptr ← Ptr.add i_v 1 4128
    let t14 : Ptr ← Ptr.add name_1 1 8
    let t15 : U64 ← Mem.load U64 t14
    let t16 : Ptr ← Mem.load Ptr name_1
    let mut t18 : Ptr := default
    if (t16 != Ptr.null) then
      let t17 : Ptr ← Mem.load Ptr name_1
      t18 := t17
    else
      t18 := Statics.str_62
    let t19 : Ptr ← Ptr.add val_2 1 8
    let t20 : U64 ← Mem.load U64 t19
    let t21 : Ptr ← Mem.load Ptr val_2
    let mut t23 : Ptr := default
    if (t21 != Ptr.null) then
      let t22 : Ptr ← Mem.load Ptr val_2
      t23 := t22
    else
      t23 := Statics.str_62
    let t24 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel i_v t13 Statics.str_143 [(VArg.sint "int" (UInt.toS 32 t15)), (VArg.ptr "char" t18), (VArg.sint "int" (UInt.toS 32 t20)), (VArg.ptr "char" t23)]
    let t25 : Ptr ← Ptr.add i_v 1 4160
    let t26 : Bool := ((1 : I32) != 0)
    Mem.store t25 t26
    pure ()
    : M Unit)
  Mem.popFrame [line_p, name_1, val_2]
  pure result

/-- C function `mp_icy_active`, ../.mpv/stream/network.c:114.
-/
def mp_icy_active (fuel : Nat) (i : Ptr) : M Bool := do
  let mut i_v : Ptr := i
  let t1 : U64 ← Mem.load U64 i_v
  return ((SInt.ofBool 32 (decide (t1 > (SInt.toU 64 (0 : I32))))) != 0)

/-- C function `mp_icy_process`, ../.mpv/stream/network.c:119.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_icy_process [Ext.«void(*)(void*,const_char*,unsigned_long)»] [Ext.vsnprintf] (fuel : Nat) (i : Ptr) (buf : Ptr) (len : U64) (write_cb : Ptr) (ctx : Ptr) : M Unit := do
  let mut i_v : Ptr := i
  let mut buf_v : Ptr := buf
  let mut len_v : U64 := len
  let mut write_cb_v : Ptr := write_cb
  let mut ctx_v : Ptr := ctx
  let t1 : Bool ← Stream.Network_c.mp_icy_active fuel i_v
  if (!t1) then
    if (len_v != 0) then
      (match write_cb_v with
        | Ptr.null => ub "call through a null pointer"
        | _ => Ext.«void(*)(void*,const_char*,unsigned_long)».call write_cb_v ctx_v buf_v len_v)
    return ()
  let mut pos_1 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    if !(decide (pos_1 < len_v)) then break
    let t2 : Ptr ← Ptr.add i_v 1 16
    let t3 : U32 ← Mem.load U32 t2
    let t4 := t3
    let t5 : Nat := if t4 == (SInt.toU 32 (0 : I32)) then 0 else if t4 == (SInt.toU 32 (1 : I32)) then 1 else if t4 == (SInt.toU 32 (2 : I32)) then 2 else 3
    for _ in Once.mk do
      if t5 ≤ 0 then
        let t6 : U64 ← Mem.load U64 i_v
        let t7 : Ptr ← Ptr.add i_v 1 8
        let t8 : U64 ← Mem.load U64 t7
        let mut budget_2 : U64 := (t6 - t8)
        let mut take_3 : U64 := (if (decide ((len_v - pos_1) > budget_2)) then budget_2 else (len_v - pos_1))
        let t9 : Ptr ← Ptr.add buf_v 1 (UInt.toInt pos_1)
        (match write_cb_v with
          | Ptr.null => ub "call through a null pointer"
          | _ => Ext.«void(*)(void*,const_char*,unsigned_long)».call write_cb_v ctx_v t9 take_3)
        let t10 : U64 := (pos_1 + take_3)
        pos_1 := t10
        let t11 : Ptr ← Ptr.add i_v 1 8
        let t12 : U64 ← Mem.load U64 t11
        let t13 : U64 := (t12 + take_3)
        Mem.store t11 t13
        let t14 : Ptr ← Ptr.add i_v 1 8
        let t15 : U64 ← Mem.load U64 t14
        let t16 : U64 ← Mem.load U64 i_v
        if (t15 == t16) then
          let t17 : Ptr ← Ptr.add i_v 1 16
          let t18 : U32 := (SInt.toU 32 (1 : I32))
          Mem.store t17 t18
        break
      if t5 ≤ 1 then
        let t19 : U64 := pos_1
        let t20 : U64 := (t19 + 1)
        pos_1 := t20
        let t21 : Ptr ← Ptr.add buf_v 1 (UInt.toInt t19)
        let t22 : I8 ← Mem.load I8 t21
        let mut n_4 : U8 := (SInt.toU 8 t22)
        if ((UInt.toS 32 n_4) == (0 : I32)) then
          let t23 : Ptr ← Ptr.add i_v 1 16
          let t24 : U32 := (SInt.toU 32 (0 : I32))
          Mem.store t23 t24
          let t25 : Ptr ← Ptr.add i_v 1 8
          let t26 : U64 := (SInt.toU 64 (0 : I32))
          Mem.store t25 t26
        else
          let t27 : Ptr ← Ptr.add i_v 1 24
          let t28 : U64 := ((UInt.toU 64 n_4) * (SInt.toU 64 (16 : I32)))
          Mem.store t27 t28
          let t29 : Ptr ← Ptr.add i_v 1 32
          let t30 : U64 := (SInt.toU 64 (0 : I32))
          Mem.store t29 t30
          let t31 : Ptr ← Ptr.add i_v 1 16
          let t32 : U32 := (SInt.toU 32 (2 : I32))
          Mem.store t31 t32
        break
      if t5 ≤ 2 then
        let t33 : Ptr ← Ptr.add i_v 1 24
        let t34 : U64 ← Mem.load U64 t33
        let mut t37 : U64 := default
        if (decide ((len_v - pos_1) > t34)) then
          let t35 : Ptr ← Ptr.add i_v 1 24
          let t36 : U64 ← Mem.load U64 t35
          t37 := t36
        else
          t37 := (len_v - pos_1)
        let mut take_5 : U64 := t37
        let t38 : Ptr ← Ptr.add i_v 1 40
        let t39 : Ptr ← Ptr.add i_v 1 32
        let t40 : U64 ← Mem.load U64 t39
        let t41 : Ptr ← Ptr.add t38 1 (UInt.toInt t40)
        let t42 : Ptr ← Ptr.add buf_v 1 (UInt.toInt pos_1)
        let t43 : Ptr ← Libc.memcpy t41 t42 take_5
        let t44 : Ptr ← Ptr.add i_v 1 32
        let t45 : U64 ← Mem.load U64 t44
        let t46 : U64 := (t45 + take_5)
        Mem.store t44 t46
        let t47 : Ptr ← Ptr.add i_v 1 24
        let t48 : U64 ← Mem.load U64 t47
        let t49 : U64 := (t48 - take_5)
        Mem.store t47 t49
        let t50 : U64 := (pos_1 + take_5)
        pos_1 := t50
        let t51 : Ptr ← Ptr.add i_v 1 24
        let t52 : U64 ← Mem.load U64 t51
        if (t52 == (SInt.toU 64 (0 : I32))) then
          let t53 : Ptr ← Ptr.add i_v 1 40
          let t54 : Ptr ← Ptr.add i_v 1 32
          let t55 : U64 ← Mem.load U64 t54
          let t56 : Ptr ← Ptr.add t53 1 (UInt.toInt t55)
          let t57 : I8 := (SInt.toS 8 (0 : I32))
          Mem.store t56 t57
          let t58 : Ptr ← Ptr.add i_v 1 4152
          let t59 : U64 := (SInt.toU 64 (0 : I32))
          Mem.store t58 t59
          let t60 : Ptr ← Ptr.add i_v 1 4144
          let t61 : Ptr ← Ptr.add i_v 1 40
          let t62 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel i_v t60 Statics.str_144 [(VArg.ptr "char" t61)]
          let t63 : Ptr ← Ptr.add i_v 1 4160
          let t64 : Bool := ((1 : I32) != 0)
          Mem.store t63 t64
          let t65 : Ptr ← Ptr.add i_v 1 16
          let t66 : U32 := (SInt.toU 32 (0 : I32))
          Mem.store t65 t66
          let t67 : Ptr ← Ptr.add i_v 1 8
          let t68 : U64 := (SInt.toU 64 (0 : I32))
          Mem.store t67 t68
        break
  pure ()

/-- C function `mp_parse_icy_metadata`, ../.mpv/stream/network.c:180.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_parse_icy_metadata [Adjacency] [Ext.av_log2] [Ext.bstr_split_tok] [Ext.bstr_splitchar] [Ext.bstr_validate_utf8] [Ext.bstrcasecmp] [Ext.mp_get_config_group] [Ext.mp_log2] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (s : Ptr) (headers : Agg) (packet : Agg) : M Ptr := do
  let headers_p ← Mem.alloca 16 8
  let packet_p ← Mem.alloca 16 8
  let line_2 ← Mem.alloca 16 8
  let name_3 ← Mem.alloca 16 8
  let val_4 ← Mem.alloca 16 8
  let head_5 ← Mem.alloca 16 8
  let conv_11 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut s_v : Ptr := s
    Mem.storeAgg headers_p headers 8
    Mem.storeAgg packet_p packet 8
    let t1 : Ptr ← Ptr.add headers_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let mut t5 : Bool := false
    if (!(t2 != 0)) then
      let t3 : Ptr ← Ptr.add packet_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      t5 := (!(t4 != 0))
    if t5 then
      return Ptr.null
    let t6 : Ptr ← Talloc.ta_zalloc_size Ptr.null (24 : U64)
    let t7 : Ptr ← Talloc.ta_dbg_set_loc t6 Statics.str_145
    let t8 : Ptr ← Ta.Ta_h.ta_oom_p fuel t7
    let mut res_1 : Ptr := t8
    for _ in Fuel.mk fuel do
      let t9 : Ptr ← Ptr.add headers_p 1 8
      let t10 : U64 ← Mem.load U64 t9
      if !(t10 != 0) then break
      let t11 : Agg ← Mem.loadAgg headers_p 16 8
      let t12 : Agg ← Misc.Bstr_h.bstr_getline fuel t11 headers_p
      let t13 : Agg ← Misc.Bstr_c.bstr_strip_linebreaks fuel t12
      Mem.storeAgg line_2 t13 8
      Mem.undefine name_3 16
      Mem.undefine val_4 16
      let t14 : Agg ← Mem.loadAgg line_2 16 8
      let t15 : Bool ← Ext.bstr_split_tok.call t14 Statics.str_146 name_3 val_4
      if t15 then
        let t16 : Agg ← Mem.loadAgg name_3 16 8
        let t17 : Agg ← Mem.loadAgg val_4 16 8
        Common.Tags_c.mp_tags_set_bstr fuel res_1 t16 t17
    let t18 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_147
    Mem.storeAgg head_5 t18 8
    let t19 : Agg ← Mem.loadAgg packet_p 16 8
    let t20 : Agg ← Mem.loadAgg head_5 16 8
    let t21 : I32 ← Misc.Bstr_c.bstr_find fuel t19 t20
    let mut i_6 : I32 := t21
    if (decide (i_6 ≥ (0 : I32))) then
      let t22 : Agg ← Mem.loadAgg packet_p 16 8
      let t23 : Ptr ← Ptr.add head_5 1 8
      let t24 : U64 ← Mem.load U64 t23
      let t25 : Agg ← Misc.Bstr_h.bstr_cut fuel t22 (UInt.toS 32 ((SInt.toU 64 i_6) + t24))
      Mem.storeAgg packet_p t25 8
      let t26 : Agg ← Mem.loadAgg packet_p 16 8
      let t27 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_148
      let t28 : I32 ← Misc.Bstr_c.bstr_find fuel t26 t27
      let mut v_end_7 : I32 := t28
      if (decide (v_end_7 ≥ (0 : I32))) then
        let t29 : Agg ← Mem.loadAgg packet_p 16 8
        let t30 : Agg ← Misc.Bstr_c.bstr_splice fuel t29 (0 : I32) v_end_7
        Mem.storeAgg packet_p t30 8
      let mut allocated_8 : Bool := ((0 : I32) != 0)
      let t31 : Ptr ← Ptr.add s_v 1 160
      let t32 : Ptr ← Mem.load Ptr t31
      let t33 : Ptr ← Ext.mp_get_config_group.call Ptr.null t32 Statics.x_demux_conf
      let mut opts_9 : Ptr := t33
      let t34 : Ptr ← Ptr.add s_v 1 152
      let t35 : Ptr ← Mem.load Ptr t34
      let t36 : Agg ← Mem.loadAgg packet_p 16 8
      let t37 : Ptr ← Ptr.add opts_9 1 152
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Ptr ← Misc.Charset_conv_c.mp_charset_guess fuel s_v t35 t36 t38 (0 : I32)
      let mut charset_10 : Ptr := t39
      let mut t41 : Bool := false
      if (charset_10 != Ptr.null) then
        let t40 : Bool ← Misc.Charset_conv_c.mp_charset_is_utf8 fuel charset_10
        t41 := (!t40)
      if t41 then
        let t42 : Ptr ← Ptr.add s_v 1 152
        let t43 : Ptr ← Mem.load Ptr t42
        let t44 : Agg ← Mem.loadAgg packet_p 16 8
        let t45 : Agg ← Misc.Charset_conv_c.mp_iconv_to_utf8 fuel t43 t44 charset_10 (0 : I32)
        Mem.storeAgg conv_11 t45 8
        let t46 : Ptr ← Mem.load Ptr conv_11
        let mut t50 : Bool := false
        if (t46 != Ptr.null) then
          let t47 : Ptr ← Mem.load Ptr conv_11
          let t48 : Ptr ← Mem.load Ptr packet_p
          let t49 : Bool ← Ptr.ne t47 t48
          t50 := t49
        if t50 then
          let t51 : Bool := ((1 : I32) != 0)
          allocated_8 := t51
          let t52 : Agg ← Mem.loadAgg conv_11 16 8
          Mem.storeAgg packet_p t52 8
      let t53 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_150
      let t54 : Agg ← Mem.loadAgg packet_p 16 8
      Common.Tags_c.mp_tags_set_bstr fuel res_1 t53 t54
      Talloc.ta_free opts_9
      if allocated_8 then
        let t55 : Ptr ← Mem.load Ptr packet_p
        Talloc.ta_free t55
    return res_1
    : M Ptr)
  Mem.popFrame [headers_p, packet_p, line_2, name_3, val_4, head_5, conv_11]
  pure result

/-- C function `mp_icy_get_metadata`, ../.mpv/stream/network.c:172.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_icy_get_metadata [Adjacency] [Ext.av_log2] [Ext.bstr_split_tok] [Ext.bstr_splitchar] [Ext.bstr_validate_utf8] [Ext.bstrcasecmp] [Ext.mp_get_config_group] [Ext.mp_log2] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (i : Ptr) (s : Ptr) : M Ptr := do
  let mut i_v : Ptr := i
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add i_v 1 4160
  let t2 : Bool ← Mem.load Bool t1
  if (!t2) then
    return Ptr.null
  let t3 : Ptr ← Ptr.add i_v 1 4160
  let t4 : Bool := ((0 : I32) != 0)
  Mem.store t3 t4
  let t5 : Ptr ← Ptr.add i_v 1 4128
  let t6 : Agg ← Mem.loadAgg t5 16 8
  let t7 : Ptr ← Ptr.add i_v 1 4144
  let t8 : Agg ← Mem.loadAgg t7 16 8
  let t9 : Ptr ← Stream.Network_c.mp_parse_icy_metadata fuel s_v t6 t8
  return t9

/-- C function `header_to_utf8`, ../.mpv/stream/network.c:221.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def header_to_utf8 [Adjacency] [Ext.av_log2] [Ext.bstr_validate_utf8] [Ext.mp_log2] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (tmp : Ptr) (s : Ptr) (text : Agg) (cp : Ptr) : M Agg := do
  let text_p ← Mem.alloca 16 8
  let conv_2 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut tmp_v : Ptr := tmp
    let mut s_v : Ptr := s
    Mem.storeAgg text_p text 8
    let mut cp_v : Ptr := cp
    let t1 : Ptr ← Ptr.add s_v 1 152
    let t2 : Ptr ← Mem.load Ptr t1
    let t3 : Agg ← Mem.loadAgg text_p 16 8
    let t4 : Ptr ← Misc.Charset_conv_c.mp_charset_guess fuel tmp_v t2 t3 cp_v (0 : I32)
    let mut charset_1 : Ptr := t4
    let t5 : Ptr ← Ptr.add s_v 1 152
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Agg ← Mem.loadAgg text_p 16 8
    let t8 : Agg ← Misc.Charset_conv_c.mp_iconv_to_utf8 fuel t6 t7 charset_1 (0 : I32)
    Mem.storeAgg conv_2 t8 8
    let t9 : Ptr ← Mem.load Ptr conv_2
    let t10 : Ptr ← Mem.load Ptr text_p
    let t11 : Bool ← Ptr.ne t9 t10
    if t11 then
      let t12 : Ptr ← Mem.load Ptr conv_2
      let t13 : Ptr ← Talloc.ta_steal_ tmp_v t12
      pure ()
    let t14 : Agg ← Mem.loadAgg conv_2 16 8
    return t14
    : M Agg)
  Mem.popFrame [text_p, conv_2]
  pure result

/-- C function `mp_parse_content_disposition`, ../.mpv/stream/network.c:230.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-reads: strncasecmp, strcasecmp and memrchr, taken as parameters, write no memory, as POSIX and glibc specify them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_parse_content_disposition [Adjacency] [Ext.av_log2] [Ext.bstr_eatstart] [Ext.bstr_lstrip] [Ext.bstr_split_tok] [Ext.bstr_strip] [Ext.bstr_validate_utf8] [Ext.bstrcasecmp] [Ext.bstrchr] [Ext.memrchr] [Ext.mp_get_config_group] [Ext.mp_log2] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (value : Agg) : M Ptr := do
  let value_p ← Mem.alloca 16 8
  let plain_2 ← Mem.alloca 16 8
  let ext_3 ← Mem.alloca 16 8
  let name_6 ← Mem.alloca 16 8
  let val_7 ← Mem.alloca 16 8
  let name_9 ← Mem.alloca 16 8
  let charset_10 ← Mem.alloca 16 8
  let rest_11 ← Mem.alloca 16 8
  let decoded_12 ← Mem.alloca 16 8
  let cl41 ← Mem.alloca 16 8
  let cl58 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    Mem.storeAgg value_p value 8
    let t1 : Ptr ← Talloc.ta_new_context Ptr.null
    let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
    let mut tmp_1 : Ptr := t2
    Mem.store plain_2 Ptr.null
    let t3 : Ptr ← Ptr.add plain_2 1 8
    Mem.zero t3 8
    Mem.store ext_3 Ptr.null
    let t4 : Ptr ← Ptr.add ext_3 1 8
    Mem.zero t4 8
    for _ in Fuel.mk fuel do
      let t5 : Ptr ← Ptr.add value_p 1 8
      let t6 : U64 ← Mem.load U64 t5
      if !(t6 != 0) then break
      let t7 : Agg ← Mem.loadAgg value_p 16 8
      let t8 : I32 ← Ext.bstrchr.call t7 (61 : I32)
      let mut eq_4 : I32 := t8
      let t9 : Agg ← Mem.loadAgg value_p 16 8
      let t10 : I32 ← Ext.bstrchr.call t9 (59 : I32)
      let mut semi_5 : I32 := t10
      if ((decide (eq_4 < (0 : I32))) || ((decide (semi_5 ≥ (0 : I32))) && (decide (semi_5 < eq_4)))) then
        if (decide (semi_5 < (0 : I32))) then
          break
        let t11 : Agg ← Mem.loadAgg value_p 16 8
        let t12 : I32 ← SInt.add semi_5 (1 : I32)
        let t13 : Agg ← Misc.Bstr_h.bstr_cut fuel t11 t12
        Mem.storeAgg value_p t13 8
        continue
      let t14 : Agg ← Mem.loadAgg value_p 16 8
      let t15 : Agg ← Misc.Bstr_c.bstr_splice fuel t14 (0 : I32) eq_4
      let t16 : Agg ← Ext.bstr_strip.call t15
      Mem.storeAgg name_6 t16 8
      let t17 : Agg ← Mem.loadAgg value_p 16 8
      let t18 : I32 ← SInt.add eq_4 (1 : I32)
      let t19 : Agg ← Misc.Bstr_h.bstr_cut fuel t17 t18
      let t20 : Agg ← Ext.bstr_lstrip.call t19
      Mem.storeAgg value_p t20 8
      Mem.undefine val_7 16
      let t21 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel value_p Statics.str_151
      if t21 then
        let t22 : Agg ← Mem.loadAgg value_p 16 8
        let t23 : I32 ← Ext.bstrchr.call t22 (34 : I32)
        let mut v_end_8 : I32 := t23
        let mut t27 : Agg := default
        if (decide (v_end_8 < (0 : I32))) then
          let t24 : Agg ← Mem.loadAgg value_p 16 8
          t27 := t24
        else
          let t25 : Agg ← Mem.loadAgg value_p 16 8
          let t26 : Agg ← Misc.Bstr_c.bstr_splice fuel t25 (0 : I32) v_end_8
          t27 := t26
        Mem.storeAgg val_7 t27 8
        let t28 : Agg ← Mem.loadAgg value_p 16 8
        let t29 : Ptr ← Ptr.add val_7 1 8
        let t30 : U64 ← Mem.load U64 t29
        let t31 : Agg ← Misc.Bstr_h.bstr_cut fuel t28 (UInt.toS 32 t30)
        Mem.storeAgg value_p t31 8
        let t32 : Agg ← Mem.loadAgg value_p 16 8
        let t33 : I32 ← Ext.bstrchr.call t32 (59 : I32)
        semi_5 := t33
      else
        let t34 : Agg ← Mem.loadAgg value_p 16 8
        let t35 : I32 ← Ext.bstrchr.call t34 (59 : I32)
        semi_5 := t35
        let mut t39 : Agg := default
        if (decide (semi_5 < (0 : I32))) then
          let t36 : Agg ← Mem.loadAgg value_p 16 8
          t39 := t36
        else
          let t37 : Agg ← Mem.loadAgg value_p 16 8
          let t38 : Agg ← Misc.Bstr_c.bstr_splice fuel t37 (0 : I32) semi_5
          t39 := t38
        let t40 : Agg ← Ext.bstr_strip.call t39
        Mem.storeAgg val_7 t40 8
      let mut t47 : Agg := default
      if (decide (semi_5 < (0 : I32))) then
        Mem.undefine cl41 16
        Mem.store cl41 Ptr.null
        let t42 : Ptr ← Ptr.add cl41 1 8
        Mem.zero t42 8
        let t43 : Agg ← Mem.loadAgg cl41 16 8
        t47 := t43
      else
        let t44 : Agg ← Mem.loadAgg value_p 16 8
        let t45 : I32 ← SInt.add semi_5 (1 : I32)
        let t46 : Agg ← Misc.Bstr_h.bstr_cut fuel t44 t45
        t47 := t46
      Mem.storeAgg value_p t47 8
      let t48 : Agg ← Mem.loadAgg name_6 16 8
      let t49 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t48 Statics.str_152
      if (t49 == (0 : I32)) then
        let t50 : Agg ← Mem.loadAgg val_7 16 8
        Mem.storeAgg ext_3 t50 8
      else
        let t51 : Agg ← Mem.loadAgg name_6 16 8
        let t52 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t51 Statics.str_153
        if (t52 == (0 : I32)) then
          let t53 : Agg ← Mem.loadAgg val_7 16 8
          Mem.storeAgg plain_2 t53 8
    Mem.store name_9 Ptr.null
    let t54 : Ptr ← Ptr.add name_9 1 8
    Mem.zero t54 8
    Mem.undefine charset_10 16
    Mem.undefine rest_11 16
    let t55 : Agg ← Mem.loadAgg ext_3 16 8
    let t56 : Bool ← Ext.bstr_split_tok.call t55 Statics.str_154 charset_10 rest_11
    let mut t61 : Bool := false
    if ((SInt.ofBool 32 t56) != 0) then
      let t57 : Agg ← Mem.loadAgg rest_11 16 8
      Mem.undefine cl58 16
      Mem.store cl58 Ptr.null
      let t59 : Ptr ← Ptr.add cl58 1 8
      Mem.zero t59 8
      let t60 : Bool ← Ext.bstr_split_tok.call t57 Statics.str_154 cl58 rest_11
      t61 := ((SInt.ofBool 32 t60) != 0)
    if t61 then
      let t62 : Agg ← Mem.loadAgg rest_11 16 8
      let t63 : Ptr ← Misc.Bstr_h.bstrto0 fuel tmp_1 t62
      let t64 : Ptr ← Stream.Stream_c.mp_url_unescape fuel tmp_1 t63
      let t65 : Agg ← Misc.Bstr_h.bstr0 fuel t64
      Mem.storeAgg decoded_12 t65 8
      let t66 : Agg ← Mem.loadAgg decoded_12 16 8
      let t67 : Agg ← Mem.loadAgg charset_10 16 8
      let t68 : Ptr ← Misc.Bstr_h.bstrto0 fuel tmp_1 t67
      let t69 : Agg ← Stream.Network_c.header_to_utf8 fuel tmp_1 s_v t66 t68
      Mem.storeAgg name_9 t69 8
    let t70 : Ptr ← Ptr.add name_9 1 8
    let t71 : U64 ← Mem.load U64 t70
    let mut t74 : Bool := false
    if (!(t71 != 0)) then
      let t72 : Ptr ← Ptr.add plain_2 1 8
      let t73 : U64 ← Mem.load U64 t72
      t74 := (t73 != 0)
    if t74 then
      let t75 : Ptr ← Ptr.add s_v 1 160
      let t76 : Ptr ← Mem.load Ptr t75
      let t77 : Ptr ← Ext.mp_get_config_group.call tmp_1 t76 Statics.x_demux_conf
      let mut opts_13 : Ptr := t77
      let t78 : Agg ← Mem.loadAgg plain_2 16 8
      let t79 : Ptr ← Ptr.add opts_13 1 152
      let t80 : Ptr ← Mem.load Ptr t79
      let t81 : Agg ← Stream.Network_c.header_to_utf8 fuel tmp_1 s_v t78 t80
      Mem.storeAgg name_9 t81 8
    let t82 : Agg ← Mem.loadAgg name_9 16 8
    let t83 : I32 ← Misc.Bstr_c.bstrrchr fuel t82 (47 : I32)
    let t84 : Agg ← Mem.loadAgg name_9 16 8
    let t85 : I32 ← Misc.Bstr_c.bstrrchr fuel t84 (92 : I32)
    let mut t90 : I32 := default
    if (decide (t83 > t85)) then
      let t86 : Agg ← Mem.loadAgg name_9 16 8
      let t87 : I32 ← Misc.Bstr_c.bstrrchr fuel t86 (47 : I32)
      t90 := t87
    else
      let t88 : Agg ← Mem.loadAgg name_9 16 8
      let t89 : I32 ← Misc.Bstr_c.bstrrchr fuel t88 (92 : I32)
      t90 := t89
    let mut sep_14 : I32 := t90
    let t91 : Agg ← Mem.loadAgg name_9 16 8
    let t92 : I32 ← SInt.add sep_14 (1 : I32)
    let t93 : Agg ← Misc.Bstr_h.bstr_cut fuel t91 t92
    let t94 : Agg ← Ext.bstr_strip.call t93
    Mem.storeAgg name_9 t94 8
    let t95 : Ptr ← Ptr.add name_9 1 8
    let t96 : U64 ← Mem.load U64 t95
    let mut t99 : Ptr := default
    if (t96 != 0) then
      let t97 : Agg ← Mem.loadAgg name_9 16 8
      let t98 : Ptr ← Misc.Bstr_h.bstrto0 fuel talloc_ctx_v t97
      t99 := t98
    else
      t99 := Ptr.null
    let mut res_15 : Ptr := t99
    Talloc.ta_free tmp_1
    return res_15
    : M Ptr)
  Mem.popFrame [value_p, plain_2, ext_3, name_6, val_7, name_9, charset_10, rest_11, decoded_12, cl41, cl58]
  pure result

end Stream.Stream.Network_c
