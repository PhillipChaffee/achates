import Achates
import Common.Statics
import Common.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Common_c

/-- C function `mp_format_time_fmt`, ../.mpv/common/common.c:45.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_format_time_fmt [Ext.fabs] [Ext.lrint] [Ext.ta_talloc_asprintf_append_buffer] (fuel : Nat) (fmt : Ptr) (time : F64) : M Ptr := do
  let sign_1 ← Mem.alloca 8 8
  let itime_2 ← Mem.alloca 8 8
  let h_3 ← Mem.alloca 8 8
  let m_4 ← Mem.alloca 8 8
  let tm_5 ← Mem.alloca 8 8
  let s_6 ← Mem.alloca 8 8
  let ms_7 ← Mem.alloca 4 4
  let res_8 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut fmt_v : Ptr := fmt
    let mut time_v : F64 := time
    for _ in Once.mk do
      let mut t2 : Bool := true
      if !(time_v == (-(Float.ofBits 0x43e0000000000000))) then
        let t1 : F64 ← Ext.fabs.call time_v
        t2 := (!(decide (t1 < (Float.ofBits 0x43e0000000000000))))
      if t2 then
        let t3 : Ptr ← Talloc.ta_xstrdup Ptr.null Statics.str_80
        return t3
      let t4 : F64 ← F64.ofS (0 : I32)
      Mem.store sign_1 (if (decide (time_v < t4)) then Statics.str_82 else Statics.str_50)
      let t5 : F64 ← F64.ofS (0 : I32)
      let t6 : F64 := (if (decide (time_v < t5)) then (-time_v) else time_v)
      time_v := t6
      let t7 : I64 ← F64.toS 64 time_v
      Mem.store itime_2 t7
      Mem.undefine h_3 8
      Mem.undefine m_4 8
      Mem.undefine tm_5 8
      Mem.undefine s_6 8
      let t8 : I64 ← Mem.load I64 itime_2
      let t9 : F64 ← F64.ofS t8
      let t10 : F64 ← F64.ofS (1000 : I32)
      let t11 : I64 ← Ext.lrint.call ((time_v - t9) * t10)
      Mem.store ms_7 (SInt.toS 32 t11)
      let t12 : I32 ← Mem.load I32 ms_7
      if (decide (t12 ≥ (1000 : I32))) then
        let t13 : I32 ← Mem.load I32 ms_7
        let t14 : I32 ← SInt.sub t13 (1000 : I32)
        Mem.store ms_7 t14
        let t15 : I64 ← Mem.load I64 itime_2
        let t16 : I64 ← SInt.add t15 (SInt.toS 64 (1 : I32))
        Mem.store itime_2 t16
      let t17 : I64 ← Mem.load I64 itime_2
      Mem.store s_6 t17
      let t18 : I64 ← Mem.load I64 s_6
      let t19 : I64 ← SInt.div t18 (SInt.toS 64 (60 : I32))
      Mem.store tm_5 t19
      let t20 : I64 ← Mem.load I64 s_6
      let t21 : I64 ← SInt.div t20 (SInt.toS 64 (3600 : I32))
      Mem.store h_3 t21
      let t22 : I64 ← Mem.load I64 s_6
      let t23 : I64 ← Mem.load I64 h_3
      let t24 : I64 ← SInt.mul t23 (SInt.toS 64 (3600 : I32))
      let t25 : I64 ← SInt.sub t22 t24
      Mem.store s_6 t25
      let t26 : I64 ← Mem.load I64 s_6
      let t27 : I64 ← SInt.div t26 (SInt.toS 64 (60 : I32))
      Mem.store m_4 t27
      let t28 : I64 ← Mem.load I64 s_6
      let t29 : I64 ← Mem.load I64 m_4
      let t30 : I64 ← SInt.mul t29 (SInt.toS 64 (60 : I32))
      let t31 : I64 ← SInt.sub t28 t30
      Mem.store s_6 t31
      let t32 : Ptr ← Talloc.ta_xstrdup Ptr.null Statics.str_50
      Mem.store res_8 t32
      let mut j71 := false
      for _ in Fuel.mk fuel do
        let t33 : I8 ← Mem.load I8 fmt_v
        if !(t33 != 0) then break
        let t34 : Ptr ← Ptr.add fmt_v 1 (SInt.toInt (0 : I32))
        let t35 : I8 ← Mem.load I8 t34
        if ((SInt.toS 32 t35) == (37 : I32)) then
          let t36 : Ptr := fmt_v
          let t37 : Ptr ← Ptr.add t36 1 1
          fmt_v := t37
          let t38 : Ptr ← Ptr.add fmt_v 1 (SInt.toInt (0 : I32))
          let t39 : I8 ← Mem.load I8 t38
          let t40 := (SInt.toS 32 t39)
          let t41 : Nat := if t40 == (104 : I32) then 0 else if t40 == (72 : I32) then 1 else if t40 == (109 : I32) then 2 else if t40 == (77 : I32) then 3 else if t40 == (115 : I32) then 4 else if t40 == (83 : I32) then 5 else if t40 == (84 : I32) then 6 else if t40 == (102 : I32) then 7 else if t40 == (37 : I32) then 8 else 9
          for _ in Once.mk do
            if t41 ≤ 0 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t42 : Ptr ← Mem.load Ptr res_8
                  let t43 : Ptr ← Mem.load Ptr sign_1
                  let t44 : I64 ← Mem.load I64 h_3
                  let t45 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t42 Statics.str_89 [(VArg.ptr "char" t43), (VArg.sint "long long" t44)]
                  Mem.store res_8 t45
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 1 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t46 : Ptr ← Mem.load Ptr res_8
                  let t47 : Ptr ← Mem.load Ptr sign_1
                  let t48 : I64 ← Mem.load I64 h_3
                  let t49 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t46 Statics.str_90 [(VArg.ptr "char" t47), (VArg.sint "long long" t48)]
                  Mem.store res_8 t49
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 2 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t50 : Ptr ← Mem.load Ptr res_8
                  let t51 : Ptr ← Mem.load Ptr sign_1
                  let t52 : I64 ← Mem.load I64 tm_5
                  let t53 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t50 Statics.str_89 [(VArg.ptr "char" t51), (VArg.sint "long long" t52)]
                  Mem.store res_8 t53
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 3 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t54 : Ptr ← Mem.load Ptr res_8
                  let t55 : I64 ← Mem.load I64 m_4
                  let t56 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t54 Statics.str_91 [(VArg.sint "long long" t55)]
                  Mem.store res_8 t56
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 4 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t57 : Ptr ← Mem.load Ptr res_8
                  let t58 : Ptr ← Mem.load Ptr sign_1
                  let t59 : I64 ← Mem.load I64 itime_2
                  let t60 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t57 Statics.str_89 [(VArg.ptr "char" t58), (VArg.sint "long long" t59)]
                  Mem.store res_8 t60
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 5 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t61 : Ptr ← Mem.load Ptr res_8
                  let t62 : I64 ← Mem.load I64 s_6
                  let t63 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t61 Statics.str_91 [(VArg.sint "long long" t62)]
                  Mem.store res_8 t63
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 6 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t64 : Ptr ← Mem.load Ptr res_8
                  let t65 : I32 ← Mem.load I32 ms_7
                  let t66 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t64 Statics.str_92 [(VArg.sint "int" t65)]
                  Mem.store res_8 t66
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 7 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t67 : Ptr ← Mem.load Ptr res_8
                  let t68 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t67 Statics.str_93 [(VArg.f64 time_v)]
                  Mem.store res_8 t68
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 8 then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t69 : Ptr ← Mem.load Ptr res_8
                  let t70 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t69 Statics.str_94 [(VArg.ptr "char" Statics.str_95)]
                  Mem.store res_8 t70
                if !((0 : I32) != 0) then break
              break
            if t41 ≤ 9 then
              j71 := true
              break
          if j71 then break
          let t72 : Ptr := fmt_v
          let t73 : Ptr ← Ptr.add t72 1 1
          fmt_v := t73
        else
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let t74 : Ptr ← Mem.load Ptr res_8
              let t75 : I8 ← Mem.load I8 fmt_v
              let t76 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call t74 Statics.str_96 [(VArg.sint "int" (SInt.toS 32 t75))]
              Mem.store res_8 t76
            if !((0 : I32) != 0) then break
          let t77 : Ptr := fmt_v
          let t78 : Ptr ← Ptr.add t77 1 1
          fmt_v := t78
      if j71 then break
      let t79 : Ptr ← Mem.load Ptr res_8
      return t79
    let t80 : Ptr ← Mem.load Ptr res_8
    Talloc.ta_free t80
    return Ptr.null
    : M Ptr)
  Mem.popFrame [sign_1, itime_2, h_3, m_4, tm_5, s_6, ms_7, res_8]
  pure result

/-- C function `mp_format_time`, ../.mpv/common/common.c:92.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_format_time [Ext.fabs] [Ext.lrint] [Ext.ta_talloc_asprintf_append_buffer] (fuel : Nat) (time : F64) (fractions : Bool) : M Ptr := do
  let mut time_v : F64 := time
  let mut fractions_v : Bool := fractions
  let t1 : Ptr ← Common.Common_c.mp_format_time_fmt fuel (if ((SInt.ofBool 32 fractions_v) != 0) then Statics.str_97 else Statics.str_98) time_v
  return t1

/-- C function `mp_rect_union`, ../.mpv/common/common.c:117.
-/
def mp_rect_union (fuel : Nat) (rc : Ptr) (rc2 : Ptr) : M Unit := do
  let mut rc_v : Ptr := rc
  let mut rc2_v : Ptr := rc2
  let t1 : I32 ← Mem.load I32 rc_v
  let t2 : I32 ← Mem.load I32 rc2_v
  let mut t5 : I32 := default
  if (decide (t1 > t2)) then
    let t3 : I32 ← Mem.load I32 rc2_v
    t5 := t3
  else
    let t4 : I32 ← Mem.load I32 rc_v
    t5 := t4
  Mem.store rc_v t5
  let t6 : Ptr ← Ptr.add rc_v 1 4
  let t7 : Ptr ← Ptr.add rc_v 1 4
  let t8 : I32 ← Mem.load I32 t7
  let t9 : Ptr ← Ptr.add rc2_v 1 4
  let t10 : I32 ← Mem.load I32 t9
  let mut t15 : I32 := default
  if (decide (t8 > t10)) then
    let t11 : Ptr ← Ptr.add rc2_v 1 4
    let t12 : I32 ← Mem.load I32 t11
    t15 := t12
  else
    let t13 : Ptr ← Ptr.add rc_v 1 4
    let t14 : I32 ← Mem.load I32 t13
    t15 := t14
  Mem.store t6 t15
  let t16 : Ptr ← Ptr.add rc_v 1 8
  let t17 : Ptr ← Ptr.add rc_v 1 8
  let t18 : I32 ← Mem.load I32 t17
  let t19 : Ptr ← Ptr.add rc2_v 1 8
  let t20 : I32 ← Mem.load I32 t19
  let mut t25 : I32 := default
  if (decide (t18 > t20)) then
    let t21 : Ptr ← Ptr.add rc_v 1 8
    let t22 : I32 ← Mem.load I32 t21
    t25 := t22
  else
    let t23 : Ptr ← Ptr.add rc2_v 1 8
    let t24 : I32 ← Mem.load I32 t23
    t25 := t24
  Mem.store t16 t25
  let t26 : Ptr ← Ptr.add rc_v 1 12
  let t27 : Ptr ← Ptr.add rc_v 1 12
  let t28 : I32 ← Mem.load I32 t27
  let t29 : Ptr ← Ptr.add rc2_v 1 12
  let t30 : I32 ← Mem.load I32 t29
  let mut t35 : I32 := default
  if (decide (t28 > t30)) then
    let t31 : Ptr ← Ptr.add rc_v 1 12
    let t32 : I32 ← Mem.load I32 t31
    t35 := t32
  else
    let t33 : Ptr ← Ptr.add rc2_v 1 12
    let t34 : I32 ← Mem.load I32 t33
    t35 := t34
  Mem.store t26 t35
  pure ()

/-- C function `mp_rect_contains`, ../.mpv/common/common.c:126.
-/
def mp_rect_contains (fuel : Nat) (rc : Ptr) (x : I32) (y : I32) : M Bool := do
  let mut rc_v : Ptr := rc
  let mut x_v : I32 := x
  let mut y_v : I32 := y
  let t1 : I32 ← Mem.load I32 rc_v
  let mut t4 : Bool := false
  if (decide (t1 ≤ x_v)) then
    let t2 : Ptr ← Ptr.add rc_v 1 8
    let t3 : I32 ← Mem.load I32 t2
    t4 := (decide (x_v < t3))
  let mut t7 : Bool := false
  if t4 then
    let t5 : Ptr ← Ptr.add rc_v 1 4
    let t6 : I32 ← Mem.load I32 t5
    t7 := (decide (t6 ≤ y_v))
  let mut t10 : Bool := false
  if t7 then
    let t8 : Ptr ← Ptr.add rc_v 1 12
    let t9 : I32 ← Mem.load I32 t8
    t10 := (decide (y_v < t9))
  return ((SInt.ofBool 32 t10) != 0)

/-- C function `mp_rect_intersection`, ../.mpv/common/common.c:133.
-/
def mp_rect_intersection (fuel : Nat) (rc : Ptr) (rc2 : Ptr) : M Bool := do
  let mut rc_v : Ptr := rc
  let mut rc2_v : Ptr := rc2
  let t1 : I32 ← Mem.load I32 rc_v
  let t2 : I32 ← Mem.load I32 rc2_v
  let mut t5 : I32 := default
  if (decide (t1 > t2)) then
    let t3 : I32 ← Mem.load I32 rc_v
    t5 := t3
  else
    let t4 : I32 ← Mem.load I32 rc2_v
    t5 := t4
  Mem.store rc_v t5
  let t6 : Ptr ← Ptr.add rc_v 1 4
  let t7 : Ptr ← Ptr.add rc_v 1 4
  let t8 : I32 ← Mem.load I32 t7
  let t9 : Ptr ← Ptr.add rc2_v 1 4
  let t10 : I32 ← Mem.load I32 t9
  let mut t15 : I32 := default
  if (decide (t8 > t10)) then
    let t11 : Ptr ← Ptr.add rc_v 1 4
    let t12 : I32 ← Mem.load I32 t11
    t15 := t12
  else
    let t13 : Ptr ← Ptr.add rc2_v 1 4
    let t14 : I32 ← Mem.load I32 t13
    t15 := t14
  Mem.store t6 t15
  let t16 : Ptr ← Ptr.add rc_v 1 8
  let t17 : Ptr ← Ptr.add rc_v 1 8
  let t18 : I32 ← Mem.load I32 t17
  let t19 : Ptr ← Ptr.add rc2_v 1 8
  let t20 : I32 ← Mem.load I32 t19
  let mut t25 : I32 := default
  if (decide (t18 > t20)) then
    let t21 : Ptr ← Ptr.add rc2_v 1 8
    let t22 : I32 ← Mem.load I32 t21
    t25 := t22
  else
    let t23 : Ptr ← Ptr.add rc_v 1 8
    let t24 : I32 ← Mem.load I32 t23
    t25 := t24
  Mem.store t16 t25
  let t26 : Ptr ← Ptr.add rc_v 1 12
  let t27 : Ptr ← Ptr.add rc_v 1 12
  let t28 : I32 ← Mem.load I32 t27
  let t29 : Ptr ← Ptr.add rc2_v 1 12
  let t30 : I32 ← Mem.load I32 t29
  let mut t35 : I32 := default
  if (decide (t28 > t30)) then
    let t31 : Ptr ← Ptr.add rc2_v 1 12
    let t32 : I32 ← Mem.load I32 t31
    t35 := t32
  else
    let t33 : Ptr ← Ptr.add rc_v 1 12
    let t34 : I32 ← Mem.load I32 t33
    t35 := t34
  Mem.store t26 t35
  let t36 : Ptr ← Ptr.add rc_v 1 8
  let t37 : I32 ← Mem.load I32 t36
  let t38 : I32 ← Mem.load I32 rc_v
  let mut t43 : Bool := false
  if (decide (t37 > t38)) then
    let t39 : Ptr ← Ptr.add rc_v 1 12
    let t40 : I32 ← Mem.load I32 t39
    let t41 : Ptr ← Ptr.add rc_v 1 4
    let t42 : I32 ← Mem.load I32 t41
    t43 := (decide (t40 > t42))
  return ((SInt.ofBool 32 t43) != 0)

/-- C function `mp_rect_equals`, ../.mpv/common/common.c:143.
-/
def mp_rect_equals (fuel : Nat) (rc1 : Ptr) (rc2 : Ptr) : M Bool := do
  let mut rc1_v : Ptr := rc1
  let mut rc2_v : Ptr := rc2
  let t1 : I32 ← Mem.load I32 rc1_v
  let t2 : I32 ← Mem.load I32 rc2_v
  let mut t7 : Bool := false
  if (t1 == t2) then
    let t3 : Ptr ← Ptr.add rc1_v 1 4
    let t4 : I32 ← Mem.load I32 t3
    let t5 : Ptr ← Ptr.add rc2_v 1 4
    let t6 : I32 ← Mem.load I32 t5
    t7 := (t4 == t6)
  let mut t12 : Bool := false
  if t7 then
    let t8 : Ptr ← Ptr.add rc1_v 1 8
    let t9 : I32 ← Mem.load I32 t8
    let t10 : Ptr ← Ptr.add rc2_v 1 8
    let t11 : I32 ← Mem.load I32 t10
    t12 := (t9 == t11)
  let mut t17 : Bool := false
  if t12 then
    let t13 : Ptr ← Ptr.add rc1_v 1 12
    let t14 : I32 ← Mem.load I32 t13
    let t15 : Ptr ← Ptr.add rc2_v 1 12
    let t16 : I32 ← Mem.load I32 t15
    t17 := (t14 == t16)
  return ((SInt.ofBool 32 t17) != 0)

/-- C function `mp_rect_rotate`, ../.mpv/common/common.c:150.
-/
def mp_rect_rotate (fuel : Nat) (rc : Ptr) (w : I32) (h : I32) (rotation : I32) : M Unit := do
  let cl13 ← Mem.alloca 16 4
  let result : Unit ← (do
    let mut rc_v : Ptr := rc
    let mut w_v : I32 := w
    let mut h_v : I32 := h
    let mut rotation_v : I32 := rotation
    let t1 : I32 ← SInt.rem rotation_v (360 : I32)
    rotation_v := t1
    if (decide (rotation_v ≥ (180 : I32))) then
      let t2 : I32 ← SInt.sub rotation_v (180 : I32)
      rotation_v := t2
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t3 : Ptr ← Ptr.add rc_v 1 8
          let t4 : I32 ← Mem.load I32 t3
          let mut v_SWAP_tmp_1 : I32 := t4
          let t5 : Ptr ← Ptr.add rc_v 1 8
          let t6 : I32 ← Mem.load I32 rc_v
          Mem.store t5 t6
          Mem.store rc_v v_SWAP_tmp_1
        if !((0 : I32) != 0) then break
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t7 : Ptr ← Ptr.add rc_v 1 12
          let t8 : I32 ← Mem.load I32 t7
          let mut v_SWAP_tmp_2 : I32 := t8
          let t9 : Ptr ← Ptr.add rc_v 1 12
          let t10 : Ptr ← Ptr.add rc_v 1 4
          let t11 : I32 ← Mem.load I32 t10
          Mem.store t9 t11
          let t12 : Ptr ← Ptr.add rc_v 1 4
          Mem.store t12 v_SWAP_tmp_2
        if !((0 : I32) != 0) then break
    if (rotation_v == (90 : I32)) then
      Mem.undefine cl13 16
      let t14 : Ptr ← Ptr.add rc_v 1 12
      let t15 : I32 ← Mem.load I32 t14
      Mem.store cl13 t15
      let t16 : I32 ← Mem.load I32 rc_v
      let t17 : Ptr ← Ptr.add cl13 1 4
      Mem.store t17 t16
      let t18 : Ptr ← Ptr.add rc_v 1 4
      let t19 : I32 ← Mem.load I32 t18
      let t20 : Ptr ← Ptr.add cl13 1 8
      Mem.store t20 t19
      let t21 : Ptr ← Ptr.add rc_v 1 8
      let t22 : I32 ← Mem.load I32 t21
      let t23 : Ptr ← Ptr.add cl13 1 12
      Mem.store t23 t22
      let t24 : Agg ← Mem.loadAgg cl13 16 4
      Mem.storeAgg rc_v t24 4
    let t25 : Ptr ← Ptr.add rc_v 1 8
    let t26 : I32 ← Mem.load I32 t25
    let t27 : I32 ← Mem.load I32 rc_v
    if (decide (t26 < t27)) then
      let t28 : I32 ← Mem.load I32 rc_v
      let t29 : I32 ← SInt.sub w_v t28
      Mem.store rc_v t29
      let t30 : Ptr ← Ptr.add rc_v 1 8
      let t31 : Ptr ← Ptr.add rc_v 1 8
      let t32 : I32 ← Mem.load I32 t31
      let t33 : I32 ← SInt.sub w_v t32
      Mem.store t30 t33
    let t34 : Ptr ← Ptr.add rc_v 1 12
    let t35 : I32 ← Mem.load I32 t34
    let t36 : Ptr ← Ptr.add rc_v 1 4
    let t37 : I32 ← Mem.load I32 t36
    if (decide (t35 < t37)) then
      let t38 : Ptr ← Ptr.add rc_v 1 4
      let t39 : Ptr ← Ptr.add rc_v 1 4
      let t40 : I32 ← Mem.load I32 t39
      let t41 : I32 ← SInt.sub h_v t40
      Mem.store t38 t41
      let t42 : Ptr ← Ptr.add rc_v 1 12
      let t43 : Ptr ← Ptr.add rc_v 1 12
      let t44 : I32 ← Mem.load I32 t43
      let t45 : I32 ← SInt.sub h_v t44
      Mem.store t42 t45
    pure ()
    : M Unit)
  Mem.popFrame [cl13]
  pure result

/-- C function `mp_rect_subtract`, ../.mpv/common/common.c:183.
-/
def mp_rect_subtract (fuel : Nat) (rc1 : Ptr) (rc2 : Ptr) (res : Ptr) : M I32 := do
  let rc_1 ← Mem.alloca 16 4
  let cl10 ← Mem.alloca 16 4
  let cl27 ← Mem.alloca 16 4
  let cl45 ← Mem.alloca 16 4
  let cl65 ← Mem.alloca 16 4
  let result : I32 ← (do
    let mut rc1_v : Ptr := rc1
    let mut rc2_v : Ptr := rc2
    let mut res_v : Ptr := res
    let t1 : Agg ← Mem.loadAgg rc1_v 16 4
    Mem.storeAgg rc_1 t1 4
    let t2 : Bool ← Common.Common_c.mp_rect_intersection fuel rc_1 rc2_v
    if (!t2) then
      return (0 : I32)
    let mut cnt_2 : I32 := (0 : I32)
    let t3 : Ptr ← Ptr.add rc1_v 1 4
    let t4 : I32 ← Mem.load I32 t3
    let t5 : Ptr ← Ptr.add rc_1 1 4
    let t6 : I32 ← Mem.load I32 t5
    if (decide (t4 < t6)) then
      let t7 : I32 := cnt_2
      let t8 : I32 ← SInt.add t7 1
      cnt_2 := t8
      let t9 : Ptr ← Ptr.add res_v 16 (SInt.toInt t7)
      Mem.undefine cl10 16
      let t11 : I32 ← Mem.load I32 rc1_v
      Mem.store cl10 t11
      let t12 : Ptr ← Ptr.add rc1_v 1 4
      let t13 : I32 ← Mem.load I32 t12
      let t14 : Ptr ← Ptr.add cl10 1 4
      Mem.store t14 t13
      let t15 : Ptr ← Ptr.add rc1_v 1 8
      let t16 : I32 ← Mem.load I32 t15
      let t17 : Ptr ← Ptr.add cl10 1 8
      Mem.store t17 t16
      let t18 : Ptr ← Ptr.add rc_1 1 4
      let t19 : I32 ← Mem.load I32 t18
      let t20 : Ptr ← Ptr.add cl10 1 12
      Mem.store t20 t19
      let t21 : Agg ← Mem.loadAgg cl10 16 4
      Mem.storeAgg t9 t21 4
    let t22 : I32 ← Mem.load I32 rc1_v
    let t23 : I32 ← Mem.load I32 rc_1
    if (decide (t22 < t23)) then
      let t24 : I32 := cnt_2
      let t25 : I32 ← SInt.add t24 1
      cnt_2 := t25
      let t26 : Ptr ← Ptr.add res_v 16 (SInt.toInt t24)
      Mem.undefine cl27 16
      let t28 : I32 ← Mem.load I32 rc1_v
      Mem.store cl27 t28
      let t29 : Ptr ← Ptr.add rc_1 1 4
      let t30 : I32 ← Mem.load I32 t29
      let t31 : Ptr ← Ptr.add cl27 1 4
      Mem.store t31 t30
      let t32 : I32 ← Mem.load I32 rc_1
      let t33 : Ptr ← Ptr.add cl27 1 8
      Mem.store t33 t32
      let t34 : Ptr ← Ptr.add rc_1 1 12
      let t35 : I32 ← Mem.load I32 t34
      let t36 : Ptr ← Ptr.add cl27 1 12
      Mem.store t36 t35
      let t37 : Agg ← Mem.loadAgg cl27 16 4
      Mem.storeAgg t26 t37 4
    let t38 : Ptr ← Ptr.add rc1_v 1 8
    let t39 : I32 ← Mem.load I32 t38
    let t40 : Ptr ← Ptr.add rc_1 1 8
    let t41 : I32 ← Mem.load I32 t40
    if (decide (t39 > t41)) then
      let t42 : I32 := cnt_2
      let t43 : I32 ← SInt.add t42 1
      cnt_2 := t43
      let t44 : Ptr ← Ptr.add res_v 16 (SInt.toInt t42)
      Mem.undefine cl45 16
      let t46 : Ptr ← Ptr.add rc_1 1 8
      let t47 : I32 ← Mem.load I32 t46
      Mem.store cl45 t47
      let t48 : Ptr ← Ptr.add rc_1 1 4
      let t49 : I32 ← Mem.load I32 t48
      let t50 : Ptr ← Ptr.add cl45 1 4
      Mem.store t50 t49
      let t51 : Ptr ← Ptr.add rc1_v 1 8
      let t52 : I32 ← Mem.load I32 t51
      let t53 : Ptr ← Ptr.add cl45 1 8
      Mem.store t53 t52
      let t54 : Ptr ← Ptr.add rc_1 1 12
      let t55 : I32 ← Mem.load I32 t54
      let t56 : Ptr ← Ptr.add cl45 1 12
      Mem.store t56 t55
      let t57 : Agg ← Mem.loadAgg cl45 16 4
      Mem.storeAgg t44 t57 4
    let t58 : Ptr ← Ptr.add rc1_v 1 12
    let t59 : I32 ← Mem.load I32 t58
    let t60 : Ptr ← Ptr.add rc_1 1 12
    let t61 : I32 ← Mem.load I32 t60
    if (decide (t59 > t61)) then
      let t62 : I32 := cnt_2
      let t63 : I32 ← SInt.add t62 1
      cnt_2 := t63
      let t64 : Ptr ← Ptr.add res_v 16 (SInt.toInt t62)
      Mem.undefine cl65 16
      let t66 : I32 ← Mem.load I32 rc1_v
      Mem.store cl65 t66
      let t67 : Ptr ← Ptr.add rc_1 1 12
      let t68 : I32 ← Mem.load I32 t67
      let t69 : Ptr ← Ptr.add cl65 1 4
      Mem.store t69 t68
      let t70 : Ptr ← Ptr.add rc1_v 1 8
      let t71 : I32 ← Mem.load I32 t70
      let t72 : Ptr ← Ptr.add cl65 1 8
      Mem.store t72 t71
      let t73 : Ptr ← Ptr.add rc1_v 1 12
      let t74 : I32 ← Mem.load I32 t73
      let t75 : Ptr ← Ptr.add cl65 1 12
      Mem.store t75 t74
      let t76 : Agg ← Mem.loadAgg cl65 16 4
      Mem.storeAgg t64 t76 4
    return cnt_2
    : M I32)
  Mem.popFrame [rc_1, cl10, cl27, cl45, cl65]
  pure result

/-- C function `mp_snprintf_cat`, ../.mpv/common/common.c:213.
-/
def mp_snprintf_cat [Ext.strnlen] [Ext.vsnprintf] (fuel : Nat) (str : Ptr) (size : U64) (format : Ptr) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let r_2 ← Mem.alloca 4 4
  let ap_3 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut str_v : Ptr := str
    let mut size_v : U64 := size
    let mut format_v : Ptr := format
    let t1 : U64 ← Ext.strnlen.call str_v size_v
    let mut len_1 : U64 := t1
    let mut t2 : Unit := default
    if ((!(size_v != 0)) || (decide (len_1 < size_v))) then
      t2 := ()
    else
      Libc.«__assert_fail» Statics.str_101 Statics.str_102 (SInt.toU 32 (216 : I32)) Statics.str_103
      t2 := ()
    Mem.undefine r_2 4
    Mem.undefine ap_3 24
    VaList.start ap_3 «va args» «va call»
    let t3 : Ptr ← Ptr.add str_v 1 (UInt.toInt len_1)
    let t4 : I32 ← VaList.passing ap_3 (Ext.vsnprintf.call t3 (size_v - len_1) format_v ap_3)
    Mem.store r_2 t4
    VaList.end ap_3 «va call»
    let t5 : I32 ← Mem.load I32 r_2
    return t5
    : M I32)
  Mem.popFrame [r_2, ap_3]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `mp_strerror_buf`, ../.mpv/common/common.c:352.
-/
def mp_strerror_buf [Ext.av_strerror] (fuel : Nat) (buf : Ptr) (buf_size : U64) (errnum : I32) : M Ptr := do
  let mut buf_v : Ptr := buf
  let mut buf_size_v : U64 := buf_size
  let mut errnum_v : I32 := errnum
  let t1 : I32 ← SInt.neg errnum_v
  let t2 : I32 ← Ext.av_strerror.call t1 buf_v buf_size_v
  return buf_v

/-- C function `mp_tprintf_buf`, ../.mpv/common/common.c:375.
-/
def mp_tprintf_buf [Ext.vsnprintf] (fuel : Nat) (buf : Ptr) (buf_size : U64) (format : Ptr) («variadic args» : List VArg) : M Ptr := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : Ptr ← (do
    let mut buf_v : Ptr := buf
    let mut buf_size_v : U64 := buf_size
    let mut format_v : Ptr := format
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.passing ap_1 (Ext.vsnprintf.call buf_v buf_size_v format_v ap_1)
    VaList.end ap_1 «va call»
    return buf_v
    : M Ptr)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `mp_dup_str_array`, ../.mpv/common/common.c:384.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_dup_str_array (fuel : Nat) (tctx : Ptr) (s : Ptr) : M Ptr := do
  let mut tctx_v : Ptr := tctx
  let mut s_v : Ptr := s
  let mut r_1 : Ptr := Ptr.null
  let mut num_r_2 : I32 := (0 : I32)
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let mut t3 : Bool := false
    if (s_v != Ptr.null) then
      let t1 : Ptr ← Ptr.add s_v 8 (SInt.toInt n_3)
      let t2 : Ptr ← Mem.load Ptr t1
      t3 := (t2 != Ptr.null)
    if !t3 then break
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let mut nextidx__4 : U64 := (SInt.toU 64 num_r_2)
              let t4 : U64 ← Talloc.ta_get_size r_1
              let t5 : U64 ← UInt.div t4 (8 : U64)
              if (decide (nextidx__4 ≥ t5)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t6 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__4
                    let t7 : U64 ← Talloc.ta_calc_array_size (8 : U64) t6
                    let t8 : Ptr ← Talloc.ta_xrealloc_size tctx_v r_1 t7
                    let t9 : Ptr ← Talloc.ta_dbg_set_loc t8 Statics.str_105
                    r_1 := t9
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t10 : Ptr ← Ptr.add r_1 8 (SInt.toInt num_r_2)
          let t11 : Ptr ← Ptr.add s_v 8 (SInt.toInt n_3)
          let t12 : Ptr ← Mem.load Ptr t11
          let t13 : Ptr ← Talloc.ta_xstrdup tctx_v t12
          Mem.store t10 t13
          let t14 : I32 := num_r_2
          let t15 : I32 ← SInt.add t14 1
          num_r_2 := t15
        if !((0 : I32) != 0) then break
    let t16 : I32 := n_3
    let t17 : I32 ← SInt.add t16 1
    n_3 := t17
  if (r_1 != Ptr.null) then
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let mut nextidx__5 : U64 := (SInt.toU 64 num_r_2)
            let t18 : U64 ← Talloc.ta_get_size r_1
            let t19 : U64 ← UInt.div t18 (8 : U64)
            if (decide (nextidx__5 ≥ t19)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t20 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__5
                  let t21 : U64 ← Talloc.ta_calc_array_size (8 : U64) t20
                  let t22 : Ptr ← Talloc.ta_xrealloc_size tctx_v r_1 t21
                  let t23 : Ptr ← Talloc.ta_dbg_set_loc t22 Statics.str_106
                  r_1 := t23
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t24 : Ptr ← Ptr.add r_1 8 (SInt.toInt num_r_2)
        let t25 : Ptr := Ptr.null
        Mem.store t24 t25
        let t26 : I32 := num_r_2
        let t27 : I32 ← SInt.add t26 1
        num_r_2 := t27
      if !((0 : I32) != 0) then break
  return r_1

/-- C function `mp_log2`, ../.mpv/common/common.c:400.
-/
def mp_log2 (fuel : Nat) (v : U32) : M U32 := do
  let mut v_v : U32 := v
  let mut t3 : I32 := default
  if (v_v != 0) then
    let t1 : I32 ← (if v_v == (0 : U32) then ub "__builtin_clz of 0" else pure (SInt.ofInt 32 (31 - (Nat.log2 v_v.toNat : Int))))
    let t2 : I32 ← SInt.sub (31 : I32) t1
    t3 := t2
  else
    t3 := (0 : I32)
  return (SInt.toU 32 t3)

/-- C function `mp_round_next_power_of_2`, ../.mpv/common/common.c:418.
-/
def mp_round_next_power_of_2 (fuel : Nat) (v : U32) : M U32 := do
  let mut v_v : U32 := v
  if (!(v_v != 0)) then
    return (SInt.toU 32 (1 : I32))
  if (!((UInt.band v_v (v_v - (SInt.toU 32 (1 : I32)))) != 0)) then
    return v_v
  let t1 : U32 ← Common.Common_c.mp_log2 fuel v_v
  let mut l_1 : I32 := (UInt.toS 32 (t1 + (SInt.toU 32 (1 : I32))))
  let mut t3 : U32 := default
  if (l_1 == (32 : I32)) then
    t3 := (SInt.toU 32 (0 : I32))
  else
    let t2 : U32 ← UInt.shl (SInt.toU 32 (1 : I32)) (SInt.toInt l_1)
    t3 := t2
  return t3

/-- C function `mp_lcm`, ../.mpv/common/common.c:428.
-/
def mp_lcm [Ext.av_gcd] (fuel : Nat) (x : I32) (y : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut y_v : I32 := y
  let mut t1 : Unit := default
  if ((x_v != 0) && (y_v != 0)) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_107 Statics.str_102 (SInt.toU 32 (430 : I32)) Statics.str_108
    t1 := ()
  let t2 : I64 ← Ext.av_gcd.call (SInt.toS 64 x_v) (SInt.toS 64 y_v)
  let t3 : I64 ← SInt.div (SInt.toS 64 y_v) t2
  let t4 : I64 ← SInt.mul (SInt.toS 64 x_v) t3
  return (SInt.toS 32 t4)

/-- C function `mp_gcd`, ../.mpv/common/common.c:434.
-/
def mp_gcd [Ext.av_gcd] (fuel : Nat) (x : I64) (y : I64) : M I64 := do
  let mut x_v : I64 := x
  let mut y_v : I64 := y
  let t1 : I64 ← Ext.av_gcd.call x_v y_v
  return t1

end Common.Common.Common_c
