import Achates
import Common.Statics
import Common.Externals
import Common.Common.Common_c
import Common.Misc.Bstr_c
import Common.Misc.Bstr_h
import Common.Misc.Ctype_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Common_c

/-- C function `mp_format_double`, ../.mpv/common/common.c:97.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_format_double [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (val : F64) (precision : I32) (plus_sign : Bool) (percent_sign : Bool) (trim : Bool) : M Ptr := do
  let str_1 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut val_v : F64 := val
    let mut precision_v : I32 := precision
    let mut plus_sign_v : Bool := plus_sign
    let mut percent_sign_v : Bool := percent_sign
    let mut trim_v : Bool := trim
    Mem.store str_1 Ptr.null
    let t1 : Ptr ← Ptr.add str_1 1 8
    Mem.zero t1 8
    let mut fmt_2 : Ptr := (if ((SInt.ofBool 32 plus_sign_v) != 0) then Statics.str_99 else Statics.str_100)
    let t2 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel talloc_ctx_v str_1 fmt_2 [(VArg.sint "int" precision_v), (VArg.f64 val_v)]
    let t3 : Ptr ← Ptr.add str_1 1 8
    let t4 : U64 ← Mem.load U64 t3
    let mut pos_3 : U64 := t4
    if trim_v then
      for _ in Fuel.mk fuel do
        let t5 : U64 := (pos_3 - 1)
        pos_3 := t5
        let mut t9 : Bool := false
        if (pos_3 != 0) then
          let t6 : Ptr ← Mem.load Ptr str_1
          let t7 : Ptr ← Ptr.add t6 1 (UInt.toInt pos_3)
          let t8 : U8 ← Mem.load U8 t7
          t9 := ((UInt.toS 32 t8) == (48 : I32))
        if !t9 then break
        let t10 : Ptr ← Ptr.add str_1 1 8
        let t11 : U64 ← Mem.load U64 t10
        let t12 : U64 := (t11 - 1)
        Mem.store t10 t12
      let t13 : Ptr ← Mem.load Ptr str_1
      let t14 : Ptr ← Ptr.add t13 1 (UInt.toInt pos_3)
      let t15 : U8 ← Mem.load U8 t14
      if ((UInt.toS 32 t15) == (46 : I32)) then
        let t16 : Ptr ← Ptr.add str_1 1 8
        let t17 : U64 ← Mem.load U64 t16
        let t18 : U64 := (t17 - 1)
        Mem.store t16 t18
    if percent_sign_v then
      let t19 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_95
      Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v str_1 t19
    let t20 : Ptr ← Mem.load Ptr str_1
    let t21 : Ptr ← Ptr.add str_1 1 8
    let t22 : U64 ← Mem.load U64 t21
    let t23 : Ptr ← Ptr.add t20 1 (UInt.toInt t22)
    let t24 : U8 := (SInt.toU 8 (0 : I32))
    Mem.store t23 t24
    let t25 : Ptr ← Mem.load Ptr str_1
    return t25
    : M Ptr)
  Mem.popFrame [str_1]
  pure result

/-- C function `mp_append_utf8_bstr`, ../.mpv/common/common.c:228.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_append_utf8_bstr [Ext.av_log2] (fuel : Nat) (talloc_ctx : Ptr) (buf : Ptr) (codepoint : U32) : M Unit := do
  let data_1 ← Mem.alloca 8 1
  let tmp_2 ← Mem.alloca 1 1
  let bytes_4 ← Mem.alloca 4 4
  let shift_5 ← Mem.alloca 4 4
  let cl32 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut buf_v : Ptr := buf
    let mut codepoint_v : U32 := codepoint
    Mem.undefine data_1 8
    Mem.undefine tmp_2 1
    let mut output_3 : Ptr := data_1
    Mem.undefine bytes_4 4
    Mem.undefine shift_5 4
    let mut v_in_6 : U32 := codepoint_v
    if (decide (v_in_6 < (SInt.toU 32 (128 : I32)))) then
      let t1 : U8 := (UInt.toU 8 v_in_6)
      Mem.store tmp_2 t1
      let t2 : Ptr := output_3
      let t3 : Ptr ← Ptr.add t2 1 1
      output_3 := t3
      let t4 : U8 ← Mem.load U8 tmp_2
      let t5 : I8 := (UInt.toS 8 t4)
      Mem.store t2 t5
    else
      let t6 : I32 ← Ext.av_log2.call v_in_6
      let t7 : I32 ← SInt.add t6 (4 : I32)
      let t8 : I32 ← SInt.div t7 (5 : I32)
      Mem.store bytes_4 t8
      let t9 : I32 ← Mem.load I32 bytes_4
      let t10 : I32 ← SInt.sub t9 (1 : I32)
      let t11 : I32 ← SInt.mul t10 (6 : I32)
      Mem.store shift_5 t11
      let t12 : I32 ← Mem.load I32 bytes_4
      let t13 : I32 ← SInt.shr (256 : I32) (SInt.toInt t12)
      let t14 : I32 ← SInt.sub (256 : I32) t13
      let t15 : I32 ← Mem.load I32 shift_5
      let t16 : U32 ← UInt.shr v_in_6 (SInt.toInt t15)
      let t17 : U8 := (UInt.toU 8 (UInt.bor (SInt.toU 32 t14) t16))
      Mem.store tmp_2 t17
      let t18 : Ptr := output_3
      let t19 : Ptr ← Ptr.add t18 1 1
      output_3 := t19
      let t20 : U8 ← Mem.load U8 tmp_2
      let t21 : I8 := (UInt.toS 8 t20)
      Mem.store t18 t21
      for _ in Fuel.mk fuel do
        let t22 : I32 ← Mem.load I32 shift_5
        if !(decide (t22 ≥ (6 : I32))) then break
        let t23 : I32 ← Mem.load I32 shift_5
        let t24 : I32 ← SInt.sub t23 (6 : I32)
        Mem.store shift_5 t24
        let t25 : I32 ← Mem.load I32 shift_5
        let t26 : U32 ← UInt.shr v_in_6 (SInt.toInt t25)
        let t27 : U8 := (UInt.toU 8 (UInt.bor (SInt.toU 32 (128 : I32)) (UInt.band t26 (SInt.toU 32 (63 : I32)))))
        Mem.store tmp_2 t27
        let t28 : Ptr := output_3
        let t29 : Ptr ← Ptr.add t28 1 1
        output_3 := t29
        let t30 : U8 ← Mem.load U8 tmp_2
        let t31 : I8 := (UInt.toS 8 t30)
        Mem.store t28 t31
    Mem.undefine cl32 16
    Mem.store cl32 data_1
    let t33 : I64 ← Ptr.diff output_3 data_1 1
    let t34 : Ptr ← Ptr.add cl32 1 8
    Mem.store t34 (SInt.toU 64 t33)
    let t35 : Agg ← Mem.loadAgg cl32 16 8
    Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v buf_v t35
    pure ()
    : M Unit)
  Mem.popFrame [data_1, tmp_2, bytes_4, shift_5, cl32]
  pure result

/-- C function `mp_parse_escape`, ../.mpv/common/common.c:242.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_parse_escape [Ext.av_log2] [Ext.bstrtoll] (fuel : Nat) (talloc_ctx : Ptr) (dst : Ptr) (code : Ptr) : M Bool := do
  let replace_1 ← Mem.alloca 1 1
  let num_2 ← Mem.alloca 16 8
  let c_3 ← Mem.alloca 1 1
  let num_4 ← Mem.alloca 16 8
  let num2_6 ← Mem.alloca 16 8
  let cl19 ← Mem.alloca 16 8
  let cl36 ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut dst_v : Ptr := dst
    let mut code_v : Ptr := code
    let t1 : Ptr ← Ptr.add code_v 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (decide (t2 < (SInt.toU 64 (1 : I32)))) then
      return ((0 : I32) != 0)
    Mem.store replace_1 (SInt.toS 8 (0 : I32))
    let t3 : Ptr ← Mem.load Ptr code_v
    let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt (0 : I32))
    let t5 : U8 ← Mem.load U8 t4
    let t6 := (UInt.toS 32 t5)
    let t7 : Nat := if t6 == (34 : I32) then 0 else if t6 == (92 : I32) then 1 else if t6 == (47 : I32) then 2 else if t6 == (98 : I32) then 3 else if t6 == (102 : I32) then 4 else if t6 == (110 : I32) then 5 else if t6 == (114 : I32) then 6 else if t6 == (116 : I32) then 7 else if t6 == (101 : I32) then 8 else if t6 == (39 : I32) then 9 else 10
    for _ in Once.mk do
      if t7 ≤ 0 then
        let t8 : I8 := (SInt.toS 8 (34 : I32))
        Mem.store replace_1 t8
        break
      if t7 ≤ 1 then
        let t9 : I8 := (SInt.toS 8 (92 : I32))
        Mem.store replace_1 t9
        break
      if t7 ≤ 2 then
        let t10 : I8 := (SInt.toS 8 (47 : I32))
        Mem.store replace_1 t10
        break
      if t7 ≤ 3 then
        let t11 : I8 := (SInt.toS 8 (8 : I32))
        Mem.store replace_1 t11
        break
      if t7 ≤ 4 then
        let t12 : I8 := (SInt.toS 8 (12 : I32))
        Mem.store replace_1 t12
        break
      if t7 ≤ 5 then
        let t13 : I8 := (SInt.toS 8 (10 : I32))
        Mem.store replace_1 t13
        break
      if t7 ≤ 6 then
        let t14 : I8 := (SInt.toS 8 (13 : I32))
        Mem.store replace_1 t14
        break
      if t7 ≤ 7 then
        let t15 : I8 := (SInt.toS 8 (9 : I32))
        Mem.store replace_1 t15
        break
      if t7 ≤ 8 then
        let t16 : I8 := (SInt.toS 8 (27 : I32))
        Mem.store replace_1 t16
        break
      if t7 ≤ 9 then
        let t17 : I8 := (SInt.toS 8 (39 : I32))
        Mem.store replace_1 t17
        break
    let t18 : I8 ← Mem.load I8 replace_1
    if (t18 != 0) then
      Mem.undefine cl19 16
      Mem.store cl19 replace_1
      let t20 : Ptr ← Ptr.add cl19 1 8
      Mem.store t20 (SInt.toU 64 (1 : I32))
      let t21 : Agg ← Mem.loadAgg cl19 16 8
      Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v dst_v t21
      let t22 : Agg ← Mem.loadAgg code_v 16 8
      let t23 : Agg ← Misc.Bstr_h.bstr_cut fuel t22 (1 : I32)
      Mem.storeAgg code_v t23 8
      return ((1 : I32) != 0)
    let t24 : Ptr ← Mem.load Ptr code_v
    let t25 : Ptr ← Ptr.add t24 1 (SInt.toInt (0 : I32))
    let t26 : U8 ← Mem.load U8 t25
    let mut t29 : Bool := false
    if ((UInt.toS 32 t26) == (120 : I32)) then
      let t27 : Ptr ← Ptr.add code_v 1 8
      let t28 : U64 ← Mem.load U64 t27
      t29 := (decide (t28 ≥ (SInt.toU 64 (3 : I32))))
    if t29 then
      let t30 : Agg ← Mem.loadAgg code_v 16 8
      let t31 : Agg ← Misc.Bstr_c.bstr_splice fuel t30 (1 : I32) (3 : I32)
      Mem.storeAgg num_2 t31 8
      let t32 : Agg ← Mem.loadAgg num_2 16 8
      let t33 : I64 ← Ext.bstrtoll.call t32 num_2 (16 : I32)
      Mem.store c_3 (SInt.toS 8 t33)
      let t34 : Ptr ← Ptr.add num_2 1 8
      let t35 : U64 ← Mem.load U64 t34
      if (t35 != 0) then
        return ((0 : I32) != 0)
      Mem.undefine cl36 16
      Mem.store cl36 c_3
      let t37 : Ptr ← Ptr.add cl36 1 8
      Mem.store t37 (SInt.toU 64 (1 : I32))
      let t38 : Agg ← Mem.loadAgg cl36 16 8
      Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v dst_v t38
      let t39 : Agg ← Mem.loadAgg code_v 16 8
      let t40 : Agg ← Misc.Bstr_h.bstr_cut fuel t39 (3 : I32)
      Mem.storeAgg code_v t40 8
      return ((1 : I32) != 0)
    let t41 : Ptr ← Mem.load Ptr code_v
    let t42 : Ptr ← Ptr.add t41 1 (SInt.toInt (0 : I32))
    let t43 : U8 ← Mem.load U8 t42
    let mut t46 : Bool := false
    if ((UInt.toS 32 t43) == (117 : I32)) then
      let t44 : Ptr ← Ptr.add code_v 1 8
      let t45 : U64 ← Mem.load U64 t44
      t46 := (decide (t45 ≥ (SInt.toU 64 (5 : I32))))
    if t46 then
      let t47 : Agg ← Mem.loadAgg code_v 16 8
      let t48 : Agg ← Misc.Bstr_c.bstr_splice fuel t47 (1 : I32) (5 : I32)
      Mem.storeAgg num_4 t48 8
      let t49 : Agg ← Mem.loadAgg num_4 16 8
      let t50 : I64 ← Ext.bstrtoll.call t49 num_4 (16 : I32)
      let mut c_5 : U32 := (SInt.toU 32 t50)
      let t51 : Ptr ← Ptr.add num_4 1 8
      let t52 : U64 ← Mem.load U64 t51
      if ((t52 != 0) || (decide (c_5 > (SInt.toU 32 (1114111 : I32))))) then
        return ((0 : I32) != 0)
      if ((decide (c_5 ≥ (SInt.toU 32 (55296 : I32)))) && (decide (c_5 ≤ (SInt.toU 32 (56319 : I32))))) then
        let t53 : Ptr ← Ptr.add code_v 1 8
        let t54 : U64 ← Mem.load U64 t53
        let t55 : I32 ← SInt.add (5 : I32) (6 : I32)
        let mut t59 : Bool := true
        if !(decide (t54 < (SInt.toU 64 t55))) then
          let t56 : Ptr ← Mem.load Ptr code_v
          let t57 : Ptr ← Ptr.add t56 1 (SInt.toInt (5 : I32))
          let t58 : U8 ← Mem.load U8 t57
          t59 := ((UInt.toS 32 t58) != (92 : I32))
        let mut t63 : Bool := true
        if !t59 then
          let t60 : Ptr ← Mem.load Ptr code_v
          let t61 : Ptr ← Ptr.add t60 1 (SInt.toInt (6 : I32))
          let t62 : U8 ← Mem.load U8 t61
          t63 := ((UInt.toS 32 t62) != (117 : I32))
        if t63 then
          return ((0 : I32) != 0)
        let t64 : Agg ← Mem.loadAgg code_v 16 8
        let t65 : I32 ← SInt.add (5 : I32) (1 : I32)
        let t66 : Agg ← Misc.Bstr_h.bstr_cut fuel t64 t65
        Mem.storeAgg code_v t66 8
        let t67 : Agg ← Mem.loadAgg code_v 16 8
        let t68 : Agg ← Misc.Bstr_c.bstr_splice fuel t67 (1 : I32) (5 : I32)
        Mem.storeAgg num2_6 t68 8
        let t69 : Agg ← Mem.loadAgg num2_6 16 8
        let t70 : I64 ← Ext.bstrtoll.call t69 num2_6 (16 : I32)
        let mut c2_7 : U32 := (SInt.toU 32 t70)
        let t71 : Ptr ← Ptr.add num2_6 1 8
        let t72 : U64 ← Mem.load U64 t71
        if (((t72 != 0) || (decide (c2_7 < (SInt.toU 32 (56320 : I32))))) || (decide (c2_7 > (SInt.toU 32 (57343 : I32))))) then
          return ((0 : I32) != 0)
        let t73 : U32 ← UInt.shl (c_5 - (SInt.toU 32 (55296 : I32))) (SInt.toInt (10 : I32))
        let t74 : U32 := ((t73 + (SInt.toU 32 (65536 : I32))) + (c2_7 - (SInt.toU 32 (56320 : I32))))
        c_5 := t74
      Common.Common_c.mp_append_utf8_bstr fuel talloc_ctx_v dst_v c_5
      let t75 : Agg ← Mem.loadAgg code_v 16 8
      let t76 : Agg ← Misc.Bstr_h.bstr_cut fuel t75 (5 : I32)
      Mem.storeAgg code_v t76 8
      return ((1 : I32) != 0)
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [replace_1, num_2, c_3, num_4, num2_6, cl19, cl36]
  pure result

/-- C function `mp_append_escaped_string_noalloc`, ../.mpv/common/common.c:299.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_append_escaped_string_noalloc [Ext.av_log2] [Ext.bstrtoll] (fuel : Nat) (talloc_ctx : Ptr) (dst : Ptr) (src : Ptr) : M Bool := do
  let t_1 ← Mem.alloca 16 8
  let cur_2 ← Mem.alloca 4 4
  let result : Bool ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut dst_v : Ptr := dst
    let mut src_v : Ptr := src
    for _ in Once.mk do
      let t1 : Agg ← Mem.loadAgg src_v 16 8
      Mem.storeAgg t_1 t1 8
      Mem.store cur_2 (0 : I32)
      let mut j33 := false
      for _ in Fuel.mk fuel do
        if !((1 : I32) != 0) then break
        let t2 : I32 ← Mem.load I32 cur_2
        let t3 : Ptr ← Ptr.add t_1 1 8
        let t4 : U64 ← Mem.load U64 t3
        let mut t9 : Bool := true
        if !(decide ((SInt.toU 64 t2) ≥ t4)) then
          let t5 : Ptr ← Mem.load Ptr t_1
          let t6 : I32 ← Mem.load I32 cur_2
          let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
          let t8 : U8 ← Mem.load U8 t7
          t9 := ((UInt.toS 32 t8) == (34 : I32))
        if t9 then
          let t10 : Agg ← Mem.loadAgg t_1 16 8
          let t11 : I32 ← Mem.load I32 cur_2
          let t12 : Agg ← Misc.Bstr_h.bstr_cut fuel t10 t11
          Mem.storeAgg src_v t12 8
          let t13 : Agg ← Mem.loadAgg t_1 16 8
          let t14 : I32 ← Mem.load I32 cur_2
          let t15 : Agg ← Misc.Bstr_c.bstr_splice fuel t13 (0 : I32) t14
          Mem.storeAgg t_1 t15 8
          let t16 : Ptr ← Mem.load Ptr dst_v
          let t17 : Bool ← Ptr.isNull t16
          if t17 then
            let t18 : Agg ← Mem.loadAgg t_1 16 8
            Mem.storeAgg dst_v t18 8
          else
            let t19 : Agg ← Mem.loadAgg t_1 16 8
            Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v dst_v t19
          return ((1 : I32) != 0)
        else
          let t20 : Ptr ← Mem.load Ptr t_1
          let t21 : I32 ← Mem.load I32 cur_2
          let t22 : Ptr ← Ptr.add t20 1 (SInt.toInt t21)
          let t23 : U8 ← Mem.load U8 t22
          if ((UInt.toS 32 t23) == (92 : I32)) then
            let t24 : Agg ← Mem.loadAgg t_1 16 8
            let t25 : I32 ← Mem.load I32 cur_2
            let t26 : Agg ← Misc.Bstr_c.bstr_splice fuel t24 (0 : I32) t25
            Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v dst_v t26
            let t27 : Agg ← Mem.loadAgg t_1 16 8
            let t28 : I32 ← Mem.load I32 cur_2
            let t29 : I32 ← SInt.add t28 (1 : I32)
            let t30 : Agg ← Misc.Bstr_h.bstr_cut fuel t27 t29
            Mem.storeAgg t_1 t30 8
            let t31 : I32 := (0 : I32)
            Mem.store cur_2 t31
            let t32 : Bool ← Common.Common_c.mp_parse_escape fuel talloc_ctx_v dst_v t_1
            if (!t32) then
              j33 := true
              break
          else
            let t34 : I32 ← Mem.load I32 cur_2
            let t35 : I32 ← SInt.add t34 1
            Mem.store cur_2 t35
      if j33 then break
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [t_1, cur_2]
  pure result

/-- C function `mp_append_escaped_string`, ../.mpv/common/common.c:337.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_append_escaped_string [Adjacency] [Ext.av_log2] [Ext.bstrtoll] (fuel : Nat) (talloc_ctx : Ptr) (dst : Ptr) (src : Ptr) : M Bool := do
  let res_1 ← Mem.alloca 16 8
  let cl8 ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut dst_v : Ptr := dst
    let mut src_v : Ptr := src
    let t1 : Bool ← Common.Common_c.mp_append_escaped_string_noalloc fuel talloc_ctx_v dst_v src_v
    if t1 then
      let t2 : Ptr ← Mem.load Ptr dst_v
      let mut t6 : Bool := true
      if !(!(t2 != Ptr.null)) then
        let t3 : Ptr ← Mem.load Ptr dst_v
        let t4 : Ptr ← Mem.load Ptr src_v
        let t5 : Bool ← Ptr.eq t3 t4
        t6 := t5
      if t6 then
        let t7 : Agg ← Mem.loadAgg dst_v 16 8
        Mem.storeAgg res_1 t7 8
        Mem.undefine cl8 16
        Mem.store cl8 Ptr.null
        let t9 : Ptr ← Ptr.add cl8 1 8
        Mem.zero t9 8
        let t10 : Agg ← Mem.loadAgg cl8 16 8
        Mem.storeAgg dst_v t10 8
        let t11 : Agg ← Mem.loadAgg res_1 16 8
        Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v dst_v t11
      return ((1 : I32) != 0)
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [res_1, cl8]
  pure result

/-- C function `mp_tag_str_buf`, ../.mpv/common/common.c:359.
-/
def mp_tag_str_buf [Ext.strnlen] [Ext.vsnprintf] (fuel : Nat) (buf : Ptr) (buf_size : U64) (tag : U32) : M Ptr := do
  let mut buf_v : Ptr := buf
  let mut buf_size_v : U64 := buf_size
  let mut tag_v : U32 := tag
  if (decide (buf_size_v < (SInt.toU 64 (1 : I32)))) then
    return buf_v
  let t1 : Ptr ← Ptr.add buf_v 1 (SInt.toInt (0 : I32))
  let t2 : I8 := (SInt.toS 8 (0 : I32))
  Mem.store t1 t2
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_1 < (4 : I32))) then break
    for _ in Once.mk do
      let t3 : I32 ← SInt.mul n_1 (8 : I32)
      let t4 : U32 ← UInt.shr tag_v (SInt.toInt t3)
      let mut val_2 : U8 := (UInt.toU 8 (UInt.band t4 (SInt.toU 32 (255 : I32))))
      let t5 : I32 ← Misc.Ctype_h.mp_isalnum fuel (UInt.toS 8 val_2)
      if (((t5 != 0) || ((UInt.toS 32 val_2) == (95 : I32))) || ((UInt.toS 32 val_2) == (32 : I32))) then
        let t6 : I32 ← Common.Common_c.mp_snprintf_cat fuel buf_v buf_size_v Statics.str_96 [(VArg.sint "int" (UInt.toS 32 val_2))]
        pure ()
      else
        let t7 : I32 ← Common.Common_c.mp_snprintf_cat fuel buf_v buf_size_v Statics.str_104 [(VArg.sint "int" (UInt.toS 32 val_2))]
        pure ()
    let t8 : I32 := n_1
    let t9 : I32 ← SInt.add t8 1
    n_1 := t9
  return buf_v

end Common.Common.Common_c
