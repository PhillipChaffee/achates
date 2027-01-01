import Achates
import Common.Statics
import Common.Externals
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Options.M_option_c

/-- C function `free_str_list`, ../.mpv/options/m_option.c:1332.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def free_str_list (fuel : Nat) (dst : Ptr) : M Unit := do
  let d_1 ← Mem.alloca 8 8
  let i_2 ← Mem.alloca 4 4
  let result : Unit ← (do
    let mut dst_v : Ptr := dst
    Mem.undefine d_1 8
    Mem.undefine i_2 4
    let mut t2 : Bool := true
    if !(!(dst_v != Ptr.null)) then
      let t1 : Ptr ← Mem.load Ptr dst_v
      t2 := (!(t1 != Ptr.null))
    if t2 then
      return ()
    let t3 : Ptr ← Mem.load Ptr dst_v
    Mem.store d_1 t3
    let t4 : I32 := (0 : I32)
    Mem.store i_2 t4
    for _ in Fuel.mk fuel do
      let t5 : Ptr ← Mem.load Ptr d_1
      let t6 : I32 ← Mem.load I32 i_2
      let t7 : Ptr ← Ptr.add t5 8 (SInt.toInt t6)
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : Bool ← Ptr.isNull t8
      if !(!t9) then break
      for _ in Once.mk do
        let t10 : Ptr ← Mem.load Ptr d_1
        let t11 : I32 ← Mem.load I32 i_2
        let t12 : Ptr ← Ptr.add t10 8 (SInt.toInt t11)
        let t13 : Ptr ← Mem.load Ptr t12
        Talloc.ta_free t13
      let t14 : I32 ← Mem.load I32 i_2
      let t15 : I32 ← SInt.add t14 1
      Mem.store i_2 t15
    let t16 : Ptr ← Mem.load Ptr d_1
    Talloc.ta_free t16
    let t17 : Ptr := Ptr.null
    Mem.store dst_v t17
    pure ()
    : M Unit)
  Mem.popFrame [d_1, i_2]
  pure result

/-- C function `copy_str_list`, ../.mpv/options/m_option.c:1542.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def copy_str_list (fuel : Nat) (opt : Ptr) (dst : Ptr) (src : Ptr) : M Unit := do
  let n_1 ← Mem.alloca 4 4
  let d_2 ← Mem.alloca 8 8
  let s_3 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut opt_v : Ptr := opt
    let mut dst_v : Ptr := dst
    let mut src_v : Ptr := src
    Mem.undefine n_1 4
    Mem.undefine d_2 8
    Mem.undefine s_3 8
    if (!((dst_v != Ptr.null) && (src_v != Ptr.null))) then
      return ()
    let t1 : Ptr ← Mem.load Ptr src_v
    Mem.store s_3 t1
    let t2 : Ptr ← Mem.load Ptr dst_v
    if (t2 != Ptr.null) then
      Options.M_option_c.free_str_list fuel dst_v
    let t3 : Ptr ← Mem.load Ptr s_3
    if (!(t3 != Ptr.null)) then
      let t4 : Ptr := Ptr.null
      Mem.store dst_v t4
      return ()
    let t5 : I32 := (0 : I32)
    Mem.store n_1 t5
    for _ in Fuel.mk fuel do
      let t6 : Ptr ← Mem.load Ptr s_3
      let t7 : I32 ← Mem.load I32 n_1
      let t8 : Ptr ← Ptr.add t6 8 (SInt.toInt t7)
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Bool ← Ptr.isNull t9
      if !(!t10) then break
      for _ in Once.mk do
        pure ()
      let t11 : I32 ← Mem.load I32 n_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store n_1 t12
    let t13 : I32 ← Mem.load I32 n_1
    let t14 : I32 ← SInt.add t13 (1 : I32)
    let t15 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 t14)
    let t16 : Ptr ← Talloc.ta_alloc_size Ptr.null t15
    let t17 : Ptr ← Talloc.ta_dbg_set_loc t16 Statics.str_404
    let t18 : Ptr ← Ta.Ta_h.ta_oom_p fuel t17
    Mem.store d_2 t18
    for _ in Fuel.mk fuel do
      let t19 : I32 ← Mem.load I32 n_1
      if !(decide (t19 ≥ (0 : I32))) then break
      for _ in Once.mk do
        let t20 : Ptr ← Mem.load Ptr d_2
        let t21 : I32 ← Mem.load I32 n_1
        let t22 : Ptr ← Ptr.add t20 8 (SInt.toInt t21)
        let t23 : Ptr ← Mem.load Ptr s_3
        let t24 : I32 ← Mem.load I32 n_1
        let t25 : Ptr ← Ptr.add t23 8 (SInt.toInt t24)
        let t26 : Ptr ← Mem.load Ptr t25
        let t27 : Ptr ← Talloc.ta_xstrdup Ptr.null t26
        Mem.store t22 t27
      let t28 : I32 ← Mem.load I32 n_1
      let t29 : I32 ← SInt.sub t28 1
      Mem.store n_1 t29
    let t30 : Ptr ← Mem.load Ptr d_2
    Mem.store dst_v t30
    pure ()
    : M Unit)
  Mem.popFrame [n_1, d_2, s_3]
  pure result

end Common.Options.M_option_c
