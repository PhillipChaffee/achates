import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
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
  let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_133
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
-/
def mp_icy_add_header [Ext.bstr_case_startswith] [Ext.bstr_split_tok] [Ext.bstr_strip] [Ext.bstr_xappend_asprintf] [Ext.bstrcasecmp] [Ext.bstrtoll] (fuel : Nat) (i : Ptr) (line : Agg) : M Unit := do
  let line_p ← Mem.alloca 16 8
  let name_1 ← Mem.alloca 16 8
  let val_2 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut i_v : Ptr := i
    Mem.storeAgg line_p line 8
    Mem.undefine name_1 16
    Mem.undefine val_2 16
    let t1 : Agg ← Mem.loadAgg line_p 16 8
    let t2 : Bool ← Ext.bstr_split_tok.call t1 Statics.str_134 name_1 val_2
    if (!t2) then
      return ()
    let t3 : Agg ← Mem.loadAgg name_1 16 8
    let t4 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_135
    let t5 : Bool ← Ext.bstr_case_startswith.call t3 t4
    if (!t5) then
      return ()
    let t6 : Agg ← Mem.loadAgg val_2 16 8
    let t7 : Agg ← Ext.bstr_strip.call t6
    Mem.storeAgg val_2 t7 8
    let t8 : Agg ← Mem.loadAgg name_1 16 8
    let t9 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t8 Statics.str_136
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
      t18 := Statics.str_57
    let t19 : Ptr ← Ptr.add val_2 1 8
    let t20 : U64 ← Mem.load U64 t19
    let t21 : Ptr ← Mem.load Ptr val_2
    let mut t23 : Ptr := default
    if (t21 != Ptr.null) then
      let t22 : Ptr ← Mem.load Ptr val_2
      t23 := t22
    else
      t23 := Statics.str_57
    let t24 : I32 ← Ext.bstr_xappend_asprintf.call i_v t13 Statics.str_137 [(VArg.sint "int" (UInt.toS 32 t15)), (VArg.ptr "char" t18), (VArg.sint "int" (UInt.toS 32 t20)), (VArg.ptr "char" t23)]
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
-/
def mp_icy_process [Ext.bstr_xappend_asprintf] (fuel : Nat) (i : Ptr) (buf : Ptr) (len : U64) (write_cb : Ptr) (ctx : Ptr) : M Unit := do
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
        | _ => unsupported "call through a pointer to a function the selection does not know with this type")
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
          | _ => unsupported "call through a pointer to a function the selection does not know with this type")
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
          let t62 : I32 ← Ext.bstr_xappend_asprintf.call i_v t60 Statics.str_138 [(VArg.ptr "char" t61)]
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

/-- C function `mp_icy_get_metadata`, ../.mpv/stream/network.c:172.
-/
def mp_icy_get_metadata [Adjacency] [Ext.mp_parse_icy_metadata] (fuel : Nat) (i : Ptr) (s : Ptr) : M Ptr := do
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
  let t9 : Ptr ← Ext.mp_parse_icy_metadata.call s_v t6 t8
  return t9

/-- C function `header_to_utf8`, ../.mpv/stream/network.c:221.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def header_to_utf8 [Adjacency] [Ext.mp_charset_guess] [Ext.mp_iconv_to_utf8] (fuel : Nat) (tmp : Ptr) (s : Ptr) (text : Agg) (cp : Ptr) : M Agg := do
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
    let t4 : Ptr ← Ext.mp_charset_guess.call tmp_v t2 t3 cp_v (0 : I32)
    let mut charset_1 : Ptr := t4
    let t5 : Ptr ← Ptr.add s_v 1 152
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Agg ← Mem.loadAgg text_p 16 8
    let t8 : Agg ← Ext.mp_iconv_to_utf8.call t6 t7 charset_1 (0 : I32)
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

end Stream.Stream.Network_c
