import Achates
import Common.Statics
import Common.Externals
import Common.Common.Codecs_c
import Common.Common.Msg_c.Part4
import Common.Sys.Rational_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Av_common_c

/-- C function `mp_to_av_stream_type`, ../.mpv/common/av_common.c:43.
-/
def mp_to_av_stream_type (fuel : Nat) (type : I32) : M I32 := do
  let mut type_v : I32 := type
  let t1 := type_v
  let t2 : Nat := if t1 == (0 : I32) then 0 else if t1 == (1 : I32) then 1 else if t1 == (2 : I32) then 2 else 3
  for _ in Once.mk do
    if t2 ≤ 0 then
      return (0 : I32)
    if t2 ≤ 1 then
      return (1 : I32)
    if t2 ≤ 2 then
      return (3 : I32)
    if t2 ≤ 3 then
      return (SInt.ofInt 32 (-1))
  ub "control reached the end of a function that returns a value"

/-- C function `mp_codec_to_av_codec_id`, ../.mpv/common/av_common.c:280.
-/
def mp_codec_to_av_codec_id [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] (fuel : Nat) (codec : Ptr) : M I32 := do
  let mut codec_v : Ptr := codec
  let mut v_id_1 : I32 := (0 : I32)
  if (codec_v != Ptr.null) then
    let t1 : Ptr ← Ext.avcodec_descriptor_get_by_name.call codec_v
    let mut desc_2 : Ptr := t1
    if (desc_2 != Ptr.null) then
      let t2 : U32 ← Mem.load U32 desc_2
      let t3 : I32 := (UInt.toS 32 t2)
      v_id_1 := t3
    if (v_id_1 == (0 : I32)) then
      let t4 : Ptr ← Ext.avcodec_find_decoder_by_name.call codec_v
      let mut avcodec_3 : Ptr := t4
      if (avcodec_3 != Ptr.null) then
        let t5 : Ptr ← Ptr.add avcodec_3 1 20
        let t6 : U32 ← Mem.load U32 t5
        let t7 : I32 := (UInt.toS 32 t6)
        v_id_1 := t7
  return v_id_1

/-- C function `mp_codec_params_to_av`, ../.mpv/common/av_common.c:53.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_codec_params_to_av [Ext.av_mallocz] [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] [Ext.avcodec_parameters_alloc] [Ext.avcodec_parameters_copy] [Ext.avcodec_parameters_free] [Ext.mp_chmap_to_av_layout] (fuel : Nat) (c : Ptr) : M Ptr := do
  let avp_1 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut c_v : Ptr := c
    for _ in Once.mk do
      let t1 : Ptr ← Ext.avcodec_parameters_alloc.call
      Mem.store avp_1 t1
      let t2 : Ptr ← Mem.load Ptr avp_1
      if (!(t2 != Ptr.null)) then
        return Ptr.null
      let t3 : Ptr ← Ptr.add c_v 1 72
      let t4 : Ptr ← Mem.load Ptr t3
      if (t4 != Ptr.null) then
        let t5 : Ptr ← Mem.load Ptr avp_1
        let t6 : Ptr ← Ptr.add c_v 1 72
        let t7 : Ptr ← Mem.load Ptr t6
        let t8 : I32 ← Ext.avcodec_parameters_copy.call t5 t7
        if (decide (t8 < (0 : I32))) then
          break
        let t9 : Ptr ← Mem.load Ptr avp_1
        return t9
      let t10 : Ptr ← Mem.load Ptr avp_1
      let t11 : U32 ← Mem.load U32 c_v
      let t12 : I32 ← Common.Av_common_c.mp_to_av_stream_type fuel (UInt.toS 32 t11)
      Mem.store t10 t12
      let t13 : Ptr ← Mem.load Ptr avp_1
      let t14 : Ptr ← Ptr.add t13 1 4
      let t15 : Ptr ← Ptr.add c_v 1 8
      let t16 : Ptr ← Mem.load Ptr t15
      let t17 : I32 ← Common.Av_common_c.mp_codec_to_av_codec_id fuel t16
      let t18 : Ptr ← Mem.load Ptr avp_1
      let t19 : Ptr ← Ptr.add t18 1 4
      if t19 != t14 then unsupported "operands C does not sequence: a call changed what another operand reads"
      let t20 : U32 := (SInt.toU 32 t17)
      Mem.store t14 t20
      let t21 : Ptr ← Mem.load Ptr avp_1
      let t22 : Ptr ← Ptr.add t21 1 8
      let t23 : Ptr ← Ptr.add c_v 1 48
      let t24 : U32 ← Mem.load U32 t23
      Mem.store t22 t24
      let t25 : Ptr ← Ptr.add c_v 1 64
      let t26 : I32 ← Mem.load I32 t25
      if (t26 != 0) then
        let t27 : Ptr ← Ptr.add c_v 1 56
        let t28 : Ptr ← Mem.load Ptr t27
        let mut extradata_2 : Ptr := t28
        let t29 : Ptr ← Ptr.add c_v 1 64
        let t30 : I32 ← Mem.load I32 t29
        let mut size_3 : I32 := t30
        let t31 : Ptr ← Mem.load Ptr avp_1
        let t32 : Ptr ← Ptr.add t31 1 4
        let t33 : U32 ← Mem.load U32 t32
        if (t33 == (SInt.toU 32 (86028 : I32))) then
          let mut t37 : Bool := false
          if (decide (size_3 ≥ (8 : I32))) then
            let t34 : Ptr ← Ptr.add c_v 1 56
            let t35 : Ptr ← Mem.load Ptr t34
            let t36 : I32 ← Libc.memcmp t35 Statics.str_42 (SInt.toU 64 (4 : I32))
            t37 := (!(t36 != 0))
          if t37 then
            let t38 : Ptr ← Ptr.add extradata_2 1 (SInt.toInt (8 : I32))
            extradata_2 := t38
            let t39 : I32 ← SInt.sub size_3 (8 : I32)
            let mut t41 : I32 := default
            if (decide ((34 : I32) > t39)) then
              let t40 : I32 ← SInt.sub size_3 (8 : I32)
              t41 := t40
            else
              t41 := (34 : I32)
            size_3 := t41
        let t42 : Ptr ← Mem.load Ptr avp_1
        let t43 : Ptr ← Ptr.add t42 1 16
        let t44 : I32 ← SInt.add size_3 (64 : I32)
        let t45 : Ptr ← Ext.av_mallocz.call (SInt.toU 64 t44)
        Mem.store t43 t45
        let t46 : Ptr ← Mem.load Ptr avp_1
        let t47 : Ptr ← Ptr.add t46 1 16
        let t48 : Ptr ← Mem.load Ptr t47
        if (!(t48 != Ptr.null)) then
          break
        let t49 : Ptr ← Mem.load Ptr avp_1
        let t50 : Ptr ← Ptr.add t49 1 24
        Mem.store t50 size_3
        let t51 : Ptr ← Mem.load Ptr avp_1
        let t52 : Ptr ← Ptr.add t51 1 16
        let t53 : Ptr ← Mem.load Ptr t52
        let t54 : Ptr ← Libc.memcpy t53 extradata_2 (SInt.toU 64 size_3)
        pure ()
      let t55 : Ptr ← Mem.load Ptr avp_1
      let t56 : Ptr ← Ptr.add t55 1 40
      let t57 : Ptr ← Ptr.add c_v 1 440
      let t58 : I32 ← Mem.load I32 t57
      Mem.store t56 t58
      let t59 : Ptr ← Mem.load Ptr avp_1
      let t60 : Ptr ← Ptr.add t59 1 56
      let t61 : Ptr ← Ptr.add c_v 1 212
      let t62 : I32 ← Mem.load I32 t61
      Mem.store t60 t62
      let t63 : Ptr ← Mem.load Ptr avp_1
      let t64 : Ptr ← Ptr.add t63 1 60
      let t65 : Ptr ← Ptr.add c_v 1 216
      let t66 : I32 ← Mem.load I32 t65
      Mem.store t64 t66
      let t67 : Ptr ← Mem.load Ptr avp_1
      let t68 : Ptr ← Ptr.add t67 1 116
      let t69 : Ptr ← Ptr.add c_v 1 96
      let t70 : I32 ← Mem.load I32 t69
      Mem.store t68 t70
      let t71 : Ptr ← Mem.load Ptr avp_1
      let t72 : Ptr ← Ptr.add t71 1 32
      let t73 : Ptr ← Ptr.add c_v 1 456
      let t74 : I32 ← Mem.load I32 t73
      let t75 : I64 := (SInt.toS 64 t74)
      Mem.store t72 t75
      let t76 : Ptr ← Mem.load Ptr avp_1
      let t77 : Ptr ← Ptr.add t76 1 120
      let t78 : Ptr ← Ptr.add c_v 1 168
      let t79 : I32 ← Mem.load I32 t78
      Mem.store t77 t79
      let t80 : Ptr ← Mem.load Ptr avp_1
      let t81 : Ptr ← Ptr.add t80 1 144
      let t82 : Ptr ← Ptr.add c_v 1 100
      Ext.mp_chmap_to_av_layout.call t81 t82
      let t83 : Ptr ← Mem.load Ptr avp_1
      return t83
    Ext.avcodec_parameters_free.call avp_1
    return Ptr.null
    : M Ptr)
  Mem.popFrame [avp_1]
  pure result

/-- C function `mp_set_avctx_codec_headers`, ../.mpv/common/av_common.c:108.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_set_avctx_codec_headers [Ext.av_mallocz] [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] [Ext.avcodec_parameters_alloc] [Ext.avcodec_parameters_copy] [Ext.avcodec_parameters_free] [Ext.avcodec_parameters_to_context] [Ext.mp_chmap_to_av_layout] (fuel : Nat) (avctx : Ptr) (c : Ptr) : M I32 := do
  let avp_3 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut avctx_v : Ptr := avctx
    let mut c_v : Ptr := c
    let t1 : Ptr ← Ptr.add avctx_v 1 12
    let t2 : I32 ← Mem.load I32 t1
    let mut codec_type_1 : I32 := t2
    let t3 : Ptr ← Ptr.add avctx_v 1 24
    let t4 : U32 ← Mem.load U32 t3
    let mut codec_id_2 : U32 := t4
    let t5 : Ptr ← Common.Av_common_c.mp_codec_params_to_av fuel c_v
    Mem.store avp_3 t5
    let t6 : Ptr ← Mem.load Ptr avp_3
    if (!(t6 != Ptr.null)) then
      return (SInt.ofInt 32 (-1))
    let t7 : Ptr ← Mem.load Ptr avp_3
    let t8 : I32 ← Ext.avcodec_parameters_to_context.call avctx_v t7
    let mut r_4 : I32 := (if (decide (t8 < (0 : I32))) then (SInt.ofInt 32 (-1)) else (0 : I32))
    Ext.avcodec_parameters_free.call avp_3
    let t9 : Ptr ← Ptr.add avctx_v 1 12
    let t10 : I32 ← Mem.load I32 t9
    if (t10 != (SInt.ofInt 32 (-1))) then
      let t11 : Ptr ← Ptr.add avctx_v 1 12
      Mem.store t11 codec_type_1
    let t12 : Ptr ← Ptr.add avctx_v 1 24
    let t13 : U32 ← Mem.load U32 t12
    if (t13 != (SInt.toU 32 (0 : I32))) then
      let t14 : Ptr ← Ptr.add avctx_v 1 24
      Mem.store t14 codec_id_2
    return r_4
    : M I32)
  Mem.popFrame [avp_3]
  pure result

/-- C function `mp_get_codec_timebase`, ../.mpv/common/av_common.c:128.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def mp_get_codec_timebase [Ext.av_d2q] [Ext.av_reduce] (fuel : Nat) (c : Ptr) : M Agg := do
  let tb_1 ← Mem.alloca 8 4
  let cl20 ← Mem.alloca 8 4
  let cl42 ← Mem.alloca 8 4
  let result : Agg ← (do
    let mut c_v : Ptr := c
    let t1 : Ptr ← Ptr.add c_v 1 80
    let t2 : I32 ← Mem.load I32 t1
    Mem.store tb_1 t2
    let t3 : Ptr ← Ptr.add c_v 1 84
    let t4 : I32 ← Mem.load I32 t3
    let t5 : Ptr ← Ptr.add tb_1 1 4
    Mem.store t5 t4
    let t6 : I32 ← Mem.load I32 tb_1
    let mut t9 : Bool := true
    if !(decide (t6 < (1 : I32))) then
      let t7 : Ptr ← Ptr.add tb_1 1 4
      let t8 : I32 ← Mem.load I32 t7
      t9 := (decide (t8 < (1 : I32)))
    if t9 then
      let t10 : Ptr ← Ptr.add c_v 1 200
      let t11 : Bool ← Mem.load Bool t10
      if t11 then
        let t12 : Ptr ← Ptr.add c_v 1 192
        let t13 : F64 ← Mem.load F64 t12
        let t14 : Agg ← Ext.av_d2q.call t13 (1000000 : I32)
        let t15 : Agg ← Sys.Rational_h.av_inv_q fuel t14
        Mem.storeAgg tb_1 t15 4
      let t16 : I32 ← Mem.load I32 tb_1
      let mut t19 : Bool := true
      if !(decide (t16 < (1 : I32))) then
        let t17 : Ptr ← Ptr.add tb_1 1 4
        let t18 : I32 ← Mem.load I32 t17
        t19 := (decide (t18 < (1 : I32)))
      if t19 then
        Mem.undefine cl20 8
        Mem.store cl20 (1 : I32)
        let t21 : Ptr ← Ptr.add cl20 1 4
        Mem.store t21 (1000000 : I32)
        let t22 : Agg ← Mem.loadAgg cl20 8 4
        Mem.storeAgg tb_1 t22 4
    let t23 : Ptr ← Ptr.add tb_1 1 4
    let t24 : I32 ← Mem.load I32 t23
    let mut den_2 : I64 := (SInt.toS 64 t24)
    let t25 : Agg ← Mem.loadAgg tb_1 8 4
    let t26 : F64 ← Sys.Rational_h.av_q2d fuel t25
    if (decide (t26 > (Float.ofBits 0x3f50624dd2f1a9fc))) then
      let t27 : I32 ← Mem.load I32 tb_1
      let t28 : I64 ← SInt.mul (SInt.toS 64 t27) (1000 : I64)
      let mut scaling_num_3 : I64 := t28
      let t29 : Ptr ← Ptr.add tb_1 1 4
      let t30 : I32 ← Mem.load I32 t29
      let mut scaling_den_4 : I64 := (SInt.toS 64 t30)
      let t31 : I64 ← SInt.add scaling_num_3 scaling_den_4
      let t32 : I64 ← SInt.sub t31 (SInt.toS 64 (1 : I32))
      let t33 : I64 ← SInt.div t32 scaling_den_4
      let t34 : I64 ← SInt.mul den_2 t33
      den_2 := t34
    let t35 : Ptr ← Ptr.add tb_1 1 4
    let t36 : I32 ← Mem.load I32 tb_1
    let t37 : I32 ← Ext.av_reduce.call tb_1 t35 (SInt.toS 64 t36) den_2 (SInt.toS 64 (2147483647 : I32))
    let t38 : I32 ← Mem.load I32 tb_1
    let mut t41 : Bool := true
    if !(decide (t38 < (1 : I32))) then
      let t39 : Ptr ← Ptr.add tb_1 1 4
      let t40 : I32 ← Mem.load I32 t39
      t41 := (decide (t40 < (1 : I32)))
    if t41 then
      Mem.undefine cl42 8
      Mem.store cl42 (1 : I32)
      let t43 : Ptr ← Ptr.add cl42 1 4
      Mem.store t43 (1000000 : I32)
      let t44 : Agg ← Mem.loadAgg cl42 8 4
      Mem.storeAgg tb_1 t44 4
    let t45 : Agg ← Mem.loadAgg tb_1 8 4
    return t45
    : M Agg)
  Mem.popFrame [tb_1, cl20, cl42]
  pure result

/-- C function `get_def_tb`, ../.mpv/common/av_common.c:155.
-/
def get_def_tb (fuel : Nat) (tb : Ptr) : M Agg := do
  let cl7 ← Mem.alloca 8 4
  let result : Agg ← (do
    let mut tb_v : Ptr := tb
    let mut t2 : Bool := false
    if (tb_v != Ptr.null) then
      let t1 : I32 ← Mem.load I32 tb_v
      t2 := (decide (t1 > (0 : I32)))
    let mut t5 : Bool := false
    if t2 then
      let t3 : Ptr ← Ptr.add tb_v 1 4
      let t4 : I32 ← Mem.load I32 t3
      t5 := (decide (t4 > (0 : I32)))
    let mut t10 : Agg := default
    if t5 then
      let t6 : Agg ← Mem.loadAgg tb_v 8 4
      t10 := t6
    else
      Mem.undefine cl7 8
      Mem.store cl7 (1 : I32)
      let t8 : Ptr ← Ptr.add cl7 1 4
      Mem.store t8 (1000000 : I32)
      let t9 : Agg ← Mem.loadAgg cl7 8 4
      t10 := t9
    return t10
    : M Agg)
  Mem.popFrame [cl7]
  pure result

/-- C function `mp_pts_to_av`, ../.mpv/common/av_common.c:162.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def mp_pts_to_av [Ext.llrint] (fuel : Nat) (mp_pts : F64) (tb : Ptr) : M I64 := do
  let b_1 ← Mem.alloca 8 4
  let result : I64 ← (do
    let mut mp_pts_v : F64 := mp_pts
    let mut tb_v : Ptr := tb
    let t1 : Agg ← Common.Av_common_c.get_def_tb fuel tb_v
    Mem.storeAgg b_1 t1 4
    let mut t5 : I64 := default
    if (mp_pts_v == (-(Float.ofBits 0x43e0000000000000))) then
      t5 := (SInt.toS 64 (UInt.toS 64 (9223372036854775808 : U64)))
    else
      let t2 : Agg ← Mem.loadAgg b_1 8 4
      let t3 : F64 ← Sys.Rational_h.av_q2d fuel t2
      let t4 : I64 ← Ext.llrint.call (mp_pts_v / t3)
      t5 := t4
    return (SInt.toS 64 t5)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `mp_pts_from_av`, ../.mpv/common/av_common.c:169.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def mp_pts_from_av (fuel : Nat) (av_pts : I64) (tb : Ptr) : M F64 := do
  let b_1 ← Mem.alloca 8 4
  let result : F64 ← (do
    let mut av_pts_v : I64 := av_pts
    let mut tb_v : Ptr := tb
    let t1 : Agg ← Common.Av_common_c.get_def_tb fuel tb_v
    Mem.storeAgg b_1 t1 4
    let mut t5 : F64 := default
    if (av_pts_v == (UInt.toS 64 (9223372036854775808 : U64))) then
      t5 := (-(Float.ofBits 0x43e0000000000000))
    else
      let t2 : F64 ← F64.ofS av_pts_v
      let t3 : Agg ← Mem.loadAgg b_1 8 4
      let t4 : F64 ← Sys.Rational_h.av_q2d fuel t3
      t5 := (t2 * t4)
    return t5
    : M F64)
  Mem.popFrame [b_1]
  pure result

/-- C function `mp_set_av_packet`, ../.mpv/common/av_common.c:179.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def mp_set_av_packet [Adjacency] [Ext.av_packet_unref] [Ext.llrint] (fuel : Nat) (dst : Ptr) (mpkt : Ptr) (tb : Ptr) : M Unit := do
  let mut dst_v : Ptr := dst
  let mut mpkt_v : Ptr := mpkt
  let mut tb_v : Ptr := tb
  let t1 : Ptr ← Ptr.add dst_v 1 48
  let t2 : Ptr := Ptr.null
  Mem.store t1 t2
  let t3 : Ptr ← Ptr.add dst_v 1 56
  let t4 : I32 := (0 : I32)
  Mem.store t3 t4
  let t5 : Ptr := Ptr.null
  Mem.store dst_v t5
  Ext.av_packet_unref.call dst_v
  let t6 : Ptr ← Ptr.add dst_v 1 24
  let mut t9 : Ptr := default
  if (mpkt_v != Ptr.null) then
    let t7 : Ptr ← Ptr.add mpkt_v 1 32
    let t8 : Ptr ← Mem.load Ptr t7
    t9 := t8
  else
    t9 := Ptr.null
  Mem.store t6 t9
  let t10 : Ptr ← Ptr.add dst_v 1 32
  let mut t13 : U64 := default
  if (mpkt_v != Ptr.null) then
    let t11 : Ptr ← Ptr.add mpkt_v 1 40
    let t12 : U64 ← Mem.load U64 t11
    t13 := t12
  else
    t13 := (SInt.toU 64 (0 : I32))
  let t14 : I32 := (UInt.toS 32 t13)
  Mem.store t10 t14
  let mut t17 : Bool := false
  if (mpkt_v != Ptr.null) then
    let t15 : Ptr ← Ptr.add mpkt_v 1 52
    let t16 : Bool ← Mem.load Bool t15
    t17 := ((SInt.ofBool 32 t16) != 0)
  if t17 then
    let t18 : Ptr ← Ptr.add dst_v 1 40
    let t19 : I32 ← Mem.load I32 t18
    let t20 : I32 := (SInt.bor t19 (1 : I32))
    Mem.store t18 t20
  let mut t23 : Bool := false
  if (mpkt_v != Ptr.null) then
    let t21 : Ptr ← Ptr.add mpkt_v 1 112
    let t22 : Ptr ← Mem.load Ptr t21
    t23 := (t22 != Ptr.null)
  if t23 then
    let t24 : Ptr ← Ptr.add dst_v 1 48
    let t25 : Ptr ← Ptr.add mpkt_v 1 112
    let t26 : Ptr ← Mem.load Ptr t25
    let t27 : Ptr ← Ptr.add t26 1 48
    let t28 : Ptr ← Mem.load Ptr t27
    Mem.store t24 t28
    let t29 : Ptr ← Ptr.add dst_v 1 56
    let t30 : Ptr ← Ptr.add mpkt_v 1 112
    let t31 : Ptr ← Mem.load Ptr t30
    let t32 : Ptr ← Ptr.add t31 1 56
    let t33 : I32 ← Mem.load I32 t32
    Mem.store t29 t33
    let t34 : Ptr ← Ptr.add dst_v 1 24
    let t35 : Ptr ← Mem.load Ptr t34
    let t36 : Ptr ← Ptr.add mpkt_v 1 112
    let t37 : Ptr ← Mem.load Ptr t36
    let t38 : Ptr ← Ptr.add t37 1 24
    let t39 : Ptr ← Mem.load Ptr t38
    let t40 : Bool ← Ptr.eq t35 t39
    if t40 then
      let t41 : Ptr ← Ptr.add mpkt_v 1 112
      let t42 : Ptr ← Mem.load Ptr t41
      let t43 : Ptr ← Mem.load Ptr t42
      Mem.store dst_v t43
    let t44 : Ptr ← Ptr.add dst_v 1 40
    let t45 : I32 ← Mem.load I32 t44
    let t46 : Ptr ← Ptr.add mpkt_v 1 112
    let t47 : Ptr ← Mem.load Ptr t46
    let t48 : Ptr ← Ptr.add t47 1 40
    let t49 : I32 ← Mem.load I32 t48
    let t50 : I32 := (SInt.bor t45 t49)
    Mem.store t44 t50
  let mut t52 : Bool := false
  if ((mpkt_v != Ptr.null) && (tb_v != Ptr.null)) then
    let t51 : I32 ← Mem.load I32 tb_v
    t52 := (decide (t51 > (0 : I32)))
  let mut t55 : Bool := false
  if t52 then
    let t53 : Ptr ← Ptr.add tb_v 1 4
    let t54 : I32 ← Mem.load I32 t53
    t55 := (decide (t54 > (0 : I32)))
  if t55 then
    let t56 : Ptr ← Ptr.add dst_v 1 64
    let t57 : Ptr ← Ptr.add mpkt_v 1 16
    let t58 : F64 ← Mem.load F64 t57
    let t59 : Agg ← Mem.loadAgg tb_v 8 4
    let t60 : F64 ← Sys.Rational_h.av_q2d fuel t59
    let t61 : I64 ← F64.toS 64 (t58 / t60)
    Mem.store t56 t61
  let t62 : Ptr ← Ptr.add dst_v 1 8
  let mut t64 : F64 := default
  if (mpkt_v != Ptr.null) then
    let t63 : F64 ← Mem.load F64 mpkt_v
    t64 := t63
  else
    t64 := (-(Float.ofBits 0x43e0000000000000))
  let t65 : I64 ← Common.Av_common_c.mp_pts_to_av fuel t64 tb_v
  Mem.store t62 t65
  let t66 : Ptr ← Ptr.add dst_v 1 16
  let mut t69 : F64 := default
  if (mpkt_v != Ptr.null) then
    let t67 : Ptr ← Ptr.add mpkt_v 1 8
    let t68 : F64 ← Mem.load F64 t67
    t69 := t68
  else
    t69 := (-(Float.ofBits 0x43e0000000000000))
  let t70 : I64 ← Common.Av_common_c.mp_pts_to_av fuel t69 tb_v
  Mem.store t66 t70
  pure ()

/-- C function `mp_set_avcodec_threads`, ../.mpv/common/av_common.c:205.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_set_avcodec_threads [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_cpu_count] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (l : Ptr) (avctx : Ptr) (threads : I32) : M Unit := do
  let mut l_v : Ptr := l
  let mut avctx_v : Ptr := avctx
  let mut threads_v : I32 := threads
  if (threads_v == (0 : I32)) then
    let t1 : I32 ← Ext.av_cpu_count.call
    threads_v := t1
    if (decide (threads_v < (1 : I32))) then
      Common.Msg_c.mp_msg fuel l_v (2 : I32) Statics.str_43 []
      let t2 : I32 := (1 : I32)
      threads_v := t2
    else
      Common.Msg_c.mp_msg fuel l_v (5 : I32) Statics.str_44 [(VArg.sint "int" threads_v)]
      if (decide (threads_v > (1 : I32))) then
        let t3 : I32 ← SInt.add threads_v (1 : I32)
        threads_v := t3
    let t4 : I32 := (if (decide (threads_v > (16 : I32))) then (16 : I32) else threads_v)
    threads_v := t4
  Common.Msg_c.mp_msg fuel l_v (5 : I32) Statics.str_45 [(VArg.sint "int" threads_v)]
  let t5 : Ptr ← Ptr.add avctx_v 1 636
  Mem.store t5 threads_v
  pure ()

/-- C function `mp_codec_from_av_codec_id`, ../.mpv/common/av_common.c:296.
-/
def mp_codec_from_av_codec_id [Ext.avcodec_descriptor_get] [Ext.avcodec_find_decoder] (fuel : Nat) (codec_id : I32) : M Ptr := do
  let mut codec_id_v : I32 := codec_id
  let mut name_1 : Ptr := Ptr.null
  let t1 : Ptr ← Ext.avcodec_descriptor_get.call (SInt.toU 32 codec_id_v)
  let mut desc_2 : Ptr := t1
  if (desc_2 != Ptr.null) then
    let t2 : Ptr ← Ptr.add desc_2 1 8
    let t3 : Ptr ← Mem.load Ptr t2
    name_1 := t3
  if (!(name_1 != Ptr.null)) then
    let t4 : Ptr ← Ext.avcodec_find_decoder.call (SInt.toU 32 codec_id_v)
    let mut avcodec_3 : Ptr := t4
    if (avcodec_3 != Ptr.null) then
      let t5 : Ptr ← Mem.load Ptr avcodec_3
      name_1 := t5
  return name_1

/-- C function `add_codecs`, ../.mpv/common/av_common.c:225.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def add_codecs [Ext.av_codec_is_decoder] [Ext.av_codec_iterate] [Ext.avcodec_descriptor_get] [Ext.avcodec_find_decoder] (fuel : Nat) (list : Ptr) (type : I32) (decoders : Bool) : M Unit := do
  let iter_1 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut list_v : Ptr := list
    let mut type_v : I32 := type
    let mut decoders_v : Bool := decoders
    Mem.store iter_1 Ptr.null
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ext.av_codec_iterate.call iter_1
      let mut cur_2 : Ptr := t1
      if (!(cur_2 != Ptr.null)) then
        break
      let t2 : I32 ← Ext.av_codec_is_decoder.call cur_2
      let mut t6 : Bool := false
      if (t2 == (SInt.ofBool 32 decoders_v)) then
        let mut t5 : Bool := true
        if !(type_v == (SInt.ofInt 32 (-1))) then
          let t3 : Ptr ← Ptr.add cur_2 1 16
          let t4 : I32 ← Mem.load I32 t3
          t5 := (t4 == type_v)
        t6 := t5
      if t6 then
        let t7 : Ptr ← Mem.load Ptr cur_2
        let t8 : Ptr ← Ptr.add cur_2 1 8
        let t9 : Ptr ← Mem.load Ptr t8
        let t10 : Ptr ← Ptr.add cur_2 1 20
        let t11 : U32 ← Mem.load U32 t10
        let t12 : Ptr ← Common.Av_common_c.mp_codec_from_av_codec_id fuel (UInt.toS 32 t11)
        let t13 : Ptr ← Mem.load Ptr cur_2
        let t14 : Ptr ← Ptr.add cur_2 1 8
        let t15 : Ptr ← Mem.load Ptr t14
        let t16 : Ptr ← Mem.load Ptr cur_2
        if t16 != t7 then unsupported "operands C does not sequence: a call changed what another operand reads"
        let t17 : Ptr ← Ptr.add cur_2 1 8
        let t18 : Ptr ← Mem.load Ptr t17
        if t18 != t9 then unsupported "operands C does not sequence: a call changed what another operand reads"
        Common.Codecs_c.mp_add_decoder fuel list_v t12 t13 t15
    pure ()
    : M Unit)
  Mem.popFrame [iter_1]
  pure result

/-- C function `mp_add_lavc_decoders`, ../.mpv/common/av_common.c:242.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_add_lavc_decoders [Ext.av_codec_is_decoder] [Ext.av_codec_iterate] [Ext.avcodec_descriptor_get] [Ext.avcodec_find_decoder] (fuel : Nat) (list : Ptr) (type : I32) : M Unit := do
  let mut list_v : Ptr := list
  let mut type_v : I32 := type
  Common.Av_common_c.add_codecs fuel list_v type_v ((1 : I32) != 0)
  pure ()

/-- C function `mp_add_lavc_encoders`, ../.mpv/common/av_common.c:248.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_add_lavc_encoders [Ext.av_codec_is_decoder] [Ext.av_codec_iterate] [Ext.avcodec_descriptor_get] [Ext.avcodec_find_decoder] (fuel : Nat) (list : Ptr) : M Unit := do
  let mut list_v : Ptr := list
  Common.Av_common_c.add_codecs fuel list_v (SInt.ofInt 32 (-1)) ((0 : I32) != 0)
  pure ()

/-- C function `mp_get_lavf_demuxers`, ../.mpv/common/av_common.c:253.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_get_lavf_demuxers [Ext.av_demuxer_iterate] (fuel : Nat) : M Ptr := do
  let iter_2 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut list_1 : Ptr := Ptr.null
    Mem.store iter_2 Ptr.null
    let mut num_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ext.av_demuxer_iterate.call iter_2
      let mut cur_4 : Ptr := t1
      if (!(cur_4 != Ptr.null)) then
        break
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let mut nextidx__5 : U64 := (SInt.toU 64 num_3)
              let t2 : U64 ← Talloc.ta_get_size list_1
              let t3 : U64 ← UInt.div t2 (8 : U64)
              if (decide (nextidx__5 ≥ t3)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t4 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__5
                    let t5 : U64 ← Talloc.ta_calc_array_size (8 : U64) t4
                    let t6 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t5
                    let t7 : Ptr ← Talloc.ta_dbg_set_loc t6 Statics.str_46
                    list_1 := t7
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t8 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_3)
          let t9 : Ptr ← Mem.load Ptr cur_4
          let t10 : Ptr ← Talloc.ta_xstrdup list_1 t9
          Mem.store t8 t10
          let t11 : I32 := num_3
          let t12 : I32 ← SInt.add t11 1
          num_3 := t12
        if !((0 : I32) != 0) then break
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let mut nextidx__6 : U64 := (SInt.toU 64 num_3)
            let t13 : U64 ← Talloc.ta_get_size list_1
            let t14 : U64 ← UInt.div t13 (8 : U64)
            if (decide (nextidx__6 ≥ t14)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__6
                  let t16 : U64 ← Talloc.ta_calc_array_size (8 : U64) t15
                  let t17 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t16
                  let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_47
                  list_1 := t18
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t19 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_3)
        let t20 : Ptr := Ptr.null
        Mem.store t19 t20
        let t21 : I32 := num_3
        let t22 : I32 ← SInt.add t21 1
        num_3 := t22
      if !((0 : I32) != 0) then break
    return list_1
    : M Ptr)
  Mem.popFrame [iter_2]
  pure result

/-- C function `mp_get_lavf_protocols`, ../.mpv/common/av_common.c:268.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_get_lavf_protocols [Ext.avio_enum_protocols] (fuel : Nat) : M Ptr := do
  let v_opaque_3 ← Mem.alloca 8 8
  let name_4 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut list_1 : Ptr := Ptr.null
    let mut num_2 : I32 := (0 : I32)
    Mem.store v_opaque_3 Ptr.null
    Mem.undefine name_4 8
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ext.avio_enum_protocols.call v_opaque_3 (0 : I32)
      Mem.store name_4 t1
      if !(t1 != Ptr.null) then break
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let mut nextidx__5 : U64 := (SInt.toU 64 num_2)
              let t2 : U64 ← Talloc.ta_get_size list_1
              let t3 : U64 ← UInt.div t2 (8 : U64)
              if (decide (nextidx__5 ≥ t3)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t4 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__5
                    let t5 : U64 ← Talloc.ta_calc_array_size (8 : U64) t4
                    let t6 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t5
                    let t7 : Ptr ← Talloc.ta_dbg_set_loc t6 Statics.str_48
                    list_1 := t7
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t8 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_2)
          let t9 : Ptr ← Mem.load Ptr name_4
          let t10 : Ptr ← Talloc.ta_xstrdup list_1 t9
          Mem.store t8 t10
          let t11 : I32 := num_2
          let t12 : I32 ← SInt.add t11 1
          num_2 := t12
        if !((0 : I32) != 0) then break
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let mut nextidx__6 : U64 := (SInt.toU 64 num_2)
            let t13 : U64 ← Talloc.ta_get_size list_1
            let t14 : U64 ← UInt.div t13 (8 : U64)
            if (decide (nextidx__6 ≥ t14)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__6
                  let t16 : U64 ← Talloc.ta_calc_array_size (8 : U64) t15
                  let t17 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t16
                  let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_49
                  list_1 := t18
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t19 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_2)
        let t20 : Ptr := Ptr.null
        Mem.store t19 t20
        let t21 : I32 := num_2
        let t22 : I32 ← SInt.add t21 1
        num_2 := t22
      if !((0 : I32) != 0) then break
    return list_1
    : M Ptr)
  Mem.popFrame [v_opaque_3, name_4]
  pure result

/-- C function `mp_codec_is_lossless`, ../.mpv/common/av_common.c:310.
-/
def mp_codec_is_lossless [Ext.avcodec_descriptor_get] [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] (fuel : Nat) (codec : Ptr) : M Bool := do
  let mut codec_v : Ptr := codec
  let t1 : I32 ← Common.Av_common_c.mp_codec_to_av_codec_id fuel codec_v
  let t2 : Ptr ← Ext.avcodec_descriptor_get.call (SInt.toU 32 t1)
  let mut desc_1 : Ptr := t2
  let mut t6 : Bool := false
  if (desc_1 != Ptr.null) then
    let t3 : Ptr ← Ptr.add desc_1 1 24
    let t4 : I32 ← Mem.load I32 t3
    let t5 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
    t6 := ((SInt.band t4 t5) != 0)
  return ((SInt.ofBool 32 t6) != 0)

/-- C function `mp_set_avdict`, ../.mpv/common/av_common.c:319.
-/
def mp_set_avdict [Ext.av_dict_set] (fuel : Nat) (dict : Ptr) (kv : Ptr) : M Unit := do
  let mut dict_v : Ptr := dict
  let mut kv_v : Ptr := kv
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let mut t4 : Bool := false
    if (kv_v != Ptr.null) then
      let t1 : I32 ← SInt.mul n_1 (2 : I32)
      let t2 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t1)
      let t3 : Ptr ← Mem.load Ptr t2
      t4 := (t3 != Ptr.null)
    if !t4 then break
    for _ in Once.mk do
      let t5 : I32 ← SInt.mul n_1 (2 : I32)
      let t6 : I32 ← SInt.add t5 (0 : I32)
      let t7 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t6)
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : I32 ← SInt.mul n_1 (2 : I32)
      let t10 : I32 ← SInt.add t9 (1 : I32)
      let t11 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t10)
      let t12 : Ptr ← Mem.load Ptr t11
      let t13 : I32 ← Ext.av_dict_set.call dict_v t8 t12 (0 : I32)
      pure ()
    let t14 : I32 := n_1
    let t15 : I32 ← SInt.add t14 1
    n_1 := t15
  pure ()

/-- C function `mp_avdict_print_unset`, ../.mpv/common/av_common.c:327.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_avdict_print_unset [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_dict_get] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (msgl : I32) (dict : Ptr) : M Unit := do
  let mut log_v : Ptr := log
  let mut msgl_v : I32 := msgl
  let mut dict_v : Ptr := dict
  let mut t_1 : Ptr := Ptr.null
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ext.av_dict_get.call dict_v Statics.str_50 t_1 (2 : I32)
    t_1 := t1
    if !(t_1 != Ptr.null) then break
    let t2 : Ptr ← Mem.load Ptr t_1
    let t3 : Ptr ← Ptr.add t_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    Common.Msg_c.mp_msg fuel log_v msgl_v Statics.str_51 [(VArg.ptr "char" t2), (VArg.ptr "char" t4)]
  pure ()

/-- C function `resolve_positional_arg`, ../.mpv/common/av_common.c:336.
-/
def resolve_positional_arg [Ext.av_opt_next] [Ext.strtol] (fuel : Nat) (avobj : Ptr) (name : Ptr) : M Unit := do
  let v_end_1 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut avobj_v : Ptr := avobj
    let mut name_v : Ptr := name
    let t1 : Ptr ← Mem.load Ptr name_v
    let mut t5 : Bool := true
    if !(!(t1 != Ptr.null)) then
      let t2 : Ptr ← Mem.load Ptr name_v
      let t3 : Ptr ← Ptr.add t2 1 (SInt.toInt (0 : I32))
      let t4 : I8 ← Mem.load I8 t3
      t5 := ((SInt.toS 32 t4) != (64 : I32))
    if (t5 || (!(avobj_v != Ptr.null))) then
      return ()
    Mem.store v_end_1 Ptr.null
    let t6 : Ptr ← Mem.load Ptr name_v
    let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (1 : I32))
    let t8 : I64 ← Ext.strtol.call t7 v_end_1 (10 : I32)
    let mut pos_2 : I32 := (SInt.toS 32 t8)
    let t9 : Ptr ← Mem.load Ptr v_end_1
    let t10 : I8 ← Mem.load I8 t9
    if (((SInt.toS 32 t10) != 0) || (decide (pos_2 < (0 : I32)))) then
      return ()
    let mut opt_3 : Ptr := Ptr.null
    let mut offset_4 : I32 := (SInt.ofInt 32 (-1))
    for _ in Fuel.mk fuel do
      if !((1 : I32) != 0) then break
      let t11 : Ptr ← Ext.av_opt_next.call avobj_v opt_3
      opt_3 := t11
      if (!(opt_3 != Ptr.null)) then
        return ()
      let t12 : Ptr ← Ptr.add opt_3 1 16
      let t13 : I32 ← Mem.load I32 t12
      let mut t16 : Bool := false
      if (t13 != offset_4) then
        let t14 : Ptr ← Ptr.add opt_3 1 20
        let t15 : U32 ← Mem.load U32 t14
        t16 := (t15 != (SInt.toU 32 (10 : I32)))
      if t16 then
        let t17 : I32 := pos_2
        let t18 : I32 ← SInt.sub t17 1
        pos_2 := t18
      if (decide (pos_2 < (0 : I32))) then
        let t19 : Ptr ← Mem.load Ptr opt_3
        Mem.store name_v t19
        return ()
      let t20 : Ptr ← Ptr.add opt_3 1 16
      let t21 : I32 ← Mem.load I32 t20
      offset_4 := t21
    pure ()
    : M Unit)
  Mem.popFrame [v_end_1]
  pure result

/-- C function `mp_set_avopts_pos`, ../.mpv/common/av_common.c:375.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_set_avopts_pos [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_opt_next] [Ext.av_opt_set] [Ext.av_strerror] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.strtol] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (avobj : Ptr) (posargs : Ptr) (kv : Ptr) : M I32 := do
  let k_3 ← Mem.alloca 8 8
  let errstr_6 ← Mem.alloca 80 1
  let result : I32 ← (do
    let mut log_v : Ptr := log
    let mut avobj_v : Ptr := avobj
    let mut posargs_v : Ptr := posargs
    let mut kv_v : Ptr := kv
    let mut success_1 : I32 := (0 : I32)
    let mut n_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let mut t4 : Bool := false
      if (kv_v != Ptr.null) then
        let t1 : I32 ← SInt.mul n_2 (2 : I32)
        let t2 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t1)
        let t3 : Ptr ← Mem.load Ptr t2
        t4 := (t3 != Ptr.null)
      if !t4 then break
      for _ in Once.mk do
        let t5 : I32 ← SInt.mul n_2 (2 : I32)
        let t6 : I32 ← SInt.add t5 (0 : I32)
        let t7 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t6)
        let t8 : Ptr ← Mem.load Ptr t7
        Mem.store k_3 t8
        let t9 : I32 ← SInt.mul n_2 (2 : I32)
        let t10 : I32 ← SInt.add t9 (1 : I32)
        let t11 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t10)
        let t12 : Ptr ← Mem.load Ptr t11
        let mut v_4 : Ptr := t12
        Common.Av_common_c.resolve_positional_arg fuel posargs_v k_3
        let t13 : Ptr ← Mem.load Ptr k_3
        let t14 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
        let t15 : I32 ← Ext.av_opt_set.call avobj_v t13 v_4 t14
        let mut r_5 : I32 := t15
        let t16 : I32 ← SInt.shl (79 : I32) (SInt.toInt (8 : I32))
        let t17 : I32 ← SInt.shl (80 : I32) (SInt.toInt (16 : I32))
        let t18 : U32 ← UInt.shl (SInt.toU 32 (84 : I32)) (SInt.toInt (24 : I32))
        let t19 : I32 ← SInt.neg (UInt.toS 32 (UInt.bor (SInt.toU 32 (SInt.bor (SInt.bor (248 : I32) t16) t17)) t18))
        if (r_5 == t19) then
          let t20 : Ptr ← Mem.load Ptr k_3
          Common.Msg_c.mp_msg fuel log_v (1 : I32) Statics.str_52 [(VArg.ptr "char" t20)]
          let t21 : I32 := (SInt.ofInt 32 (-1))
          success_1 := t21
        else
          if (decide (r_5 < (0 : I32))) then
            Mem.undefine errstr_6 80
            let t22 : I32 ← Ext.av_strerror.call r_5 errstr_6 (80 : U64)
            let t23 : Ptr ← Mem.load Ptr k_3
            Common.Msg_c.mp_msg fuel log_v (1 : I32) Statics.str_53 [(VArg.ptr "char" t23), (VArg.ptr "char" v_4), (VArg.ptr "char" errstr_6)]
            let t24 : I32 := (SInt.ofInt 32 (-1))
            success_1 := t24
      let t25 : I32 := n_2
      let t26 : I32 ← SInt.add t25 1
      n_2 := t26
    return success_1
    : M I32)
  Mem.popFrame [k_3, errstr_6]
  pure result

/-- C function `mp_set_avopts`, ../.mpv/common/av_common.c:368.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_set_avopts [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_opt_next] [Ext.av_opt_set] [Ext.av_strerror] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.strtol] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (avobj : Ptr) (kv : Ptr) : M I32 := do
  let mut log_v : Ptr := log
  let mut avobj_v : Ptr := avobj
  let mut kv_v : Ptr := kv
  let t1 : I32 ← Common.Av_common_c.mp_set_avopts_pos fuel log_v avobj_v avobj_v kv_v
  return t1

/-- C function `mp_free_av_packet`, ../.mpv/common/av_common.c:404.
-/
def mp_free_av_packet [Ext.av_packet_free] (fuel : Nat) (pkt : Ptr) : M Unit := do
  let mut pkt_v : Ptr := pkt
  let t1 : Ptr ← Mem.load Ptr pkt_v
  if (t1 != Ptr.null) then
    let t2 : Ptr ← Mem.load Ptr pkt_v
    let t3 : Ptr ← Ptr.add t2 1 48
    let t4 : Ptr := Ptr.null
    Mem.store t3 t4
    let t5 : Ptr ← Mem.load Ptr pkt_v
    let t6 : Ptr ← Ptr.add t5 1 56
    let t7 : I32 := (0 : I32)
    Mem.store t6 t7
    let t8 : Ptr ← Mem.load Ptr pkt_v
    let t9 : Ptr := Ptr.null
    Mem.store t8 t9
  Ext.av_packet_free.call pkt_v
  pure ()

/-- C function `mp_codec_info_from_av`, ../.mpv/common/av_common.c:414.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_codec_info_from_av [Ext.av_get_profile_name] [Ext.avcodec_profile_name] (fuel : Nat) (avctx : Ptr) (c : Ptr) : M Unit := do
  let mut avctx_v : Ptr := avctx
  let mut c_v : Ptr := c
  let t1 : Ptr ← Ptr.add c_v 1 24
  let t2 : Ptr ← Ptr.add avctx_v 1 16
  let t3 : Ptr ← Mem.load Ptr t2
  let t4 : Ptr ← Ptr.add avctx_v 1 668
  let t5 : I32 ← Mem.load I32 t4
  let t6 : Ptr ← Ext.av_get_profile_name.call t3 t5
  Mem.store t1 t6
  let t7 : Ptr ← Ptr.add c_v 1 24
  let t8 : Ptr ← Mem.load Ptr t7
  if (!(t8 != Ptr.null)) then
    let t9 : Ptr ← Ptr.add c_v 1 24
    let t10 : Ptr ← Ptr.add avctx_v 1 24
    let t11 : U32 ← Mem.load U32 t10
    let t12 : Ptr ← Ptr.add avctx_v 1 668
    let t13 : I32 ← Mem.load I32 t12
    let t14 : Ptr ← Ext.avcodec_profile_name.call t11 t13
    Mem.store t9 t14
  let t15 : Ptr ← Ptr.add c_v 1 8
  let t16 : Ptr ← Ptr.add avctx_v 1 728
  let t17 : Ptr ← Mem.load Ptr t16
  let t18 : Ptr ← Ptr.add t17 1 8
  let t19 : Ptr ← Mem.load Ptr t18
  Mem.store t15 t19
  let t20 : Ptr ← Ptr.add c_v 1 16
  let t21 : Ptr ← Ptr.add avctx_v 1 728
  let t22 : Ptr ← Mem.load Ptr t21
  let t23 : Ptr ← Ptr.add t22 1 16
  let t24 : Ptr ← Mem.load Ptr t23
  Mem.store t20 t24
  let t25 : Ptr ← Ptr.add c_v 1 32
  let t26 : Ptr ← Ptr.add avctx_v 1 16
  let t27 : Ptr ← Mem.load Ptr t26
  let t28 : Ptr ← Mem.load Ptr t27
  Mem.store t25 t28
  let t29 : Ptr ← Ptr.add c_v 1 40
  let t30 : Ptr ← Ptr.add avctx_v 1 16
  let t31 : Ptr ← Mem.load Ptr t30
  let t32 : Ptr ← Ptr.add t31 1 8
  let t33 : Ptr ← Mem.load Ptr t32
  Mem.store t29 t33
  pure ()

/-- C function `mp_codec_info_from_avcodecpar`, ../.mpv/common/av_common.c:425.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_codec_info_from_avcodecpar [Ext.av_get_profile_name] [Ext.avcodec_descriptor_get] [Ext.avcodec_find_decoder] [Ext.avcodec_profile_name] (fuel : Nat) (avcodecpar : Ptr) (c : Ptr) : M Unit := do
  let mut avcodecpar_v : Ptr := avcodecpar
  let mut c_v : Ptr := c
  let t1 : Ptr ← Ptr.add avcodecpar_v 1 4
  let t2 : U32 ← Mem.load U32 t1
  let t3 : Ptr ← Ext.avcodec_find_decoder.call t2
  let mut codec_1 : Ptr := t3
  let t4 : Ptr ← Ptr.add avcodecpar_v 1 4
  let t5 : U32 ← Mem.load U32 t4
  let t6 : Ptr ← Ext.avcodec_descriptor_get.call t5
  let mut desc_2 : Ptr := t6
  let t7 : Ptr ← Ptr.add c_v 1 8
  let t8 : Ptr ← Ptr.add avcodecpar_v 1 4
  let t9 : U32 ← Mem.load U32 t8
  let t10 : Ptr ← Common.Av_common_c.mp_codec_from_av_codec_id fuel (UInt.toS 32 t9)
  Mem.store t7 t10
  if (desc_2 != Ptr.null) then
    let t11 : Ptr ← Ptr.add c_v 1 16
    let t12 : Ptr ← Ptr.add desc_2 1 16
    let t13 : Ptr ← Mem.load Ptr t12
    Mem.store t11 t13
  if (codec_1 != Ptr.null) then
    let t14 : Ptr ← Ptr.add c_v 1 32
    let t15 : Ptr ← Mem.load Ptr codec_1
    Mem.store t14 t15
    let t16 : Ptr ← Ptr.add c_v 1 40
    let t17 : Ptr ← Ptr.add codec_1 1 8
    let t18 : Ptr ← Mem.load Ptr t17
    Mem.store t16 t18
    let t19 : Ptr ← Ptr.add c_v 1 24
    let t20 : Ptr ← Ptr.add avcodecpar_v 1 48
    let t21 : I32 ← Mem.load I32 t20
    let t22 : Ptr ← Ext.av_get_profile_name.call codec_1 t21
    Mem.store t19 t22
  let t23 : Ptr ← Ptr.add c_v 1 24
  let t24 : Ptr ← Mem.load Ptr t23
  if (!(t24 != Ptr.null)) then
    let t25 : Ptr ← Ptr.add c_v 1 24
    let t26 : Ptr ← Ptr.add avcodecpar_v 1 4
    let t27 : U32 ← Mem.load U32 t26
    let t28 : Ptr ← Ptr.add avcodecpar_v 1 48
    let t29 : I32 ← Mem.load I32 t28
    let t30 : Ptr ← Ext.avcodec_profile_name.call t27 t29
    Mem.store t25 t30
  pure ()

end Common.Common.Av_common_c
