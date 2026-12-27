import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Common.Tags_c

/-- C function `mp_tags_set_bstr`, ../.mpv/common/tags.c:31.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_set_bstr [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Agg) (value : Agg) : M Unit := do
  let key_p ← Mem.alloca 16 8
  let value_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut tags_v : Ptr := tags
    Mem.storeAgg key_p key 8
    Mem.storeAgg value_p value 8
    let mut n_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add tags_v 1 16
      let t2 : I32 ← Mem.load I32 t1
      if !(decide (n_1 < t2)) then break
      for _ in Once.mk do
        let t3 : Agg ← Mem.loadAgg key_p 16 8
        let t4 : Ptr ← Mem.load Ptr tags_v
        let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
        let t6 : Ptr ← Mem.load Ptr t5
        let t7 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t3 t6
        if (t7 == (0 : I32)) then
          let t8 : Ptr ← Ptr.add tags_v 1 8
          let t9 : Ptr ← Mem.load Ptr t8
          let t10 : Ptr ← Ptr.add t9 8 (SInt.toInt n_1)
          let t11 : Ptr ← Mem.load Ptr t10
          Talloc.ta_free t11
          let t12 : Ptr ← Ptr.add tags_v 1 8
          let t13 : Ptr ← Mem.load Ptr t12
          let t14 : Ptr ← Ptr.add t13 8 (SInt.toInt n_1)
          let t15 : Agg ← Mem.loadAgg value_p 16 8
          let t16 : Ptr ← Misc.Bstr_h.bstrto0 fuel tags_v t15
          Mem.store t14 t16
          return ()
      let t17 : I32 := n_1
      let t18 : I32 ← SInt.add t17 1
      n_1 := t18
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t19 : Ptr ← Mem.load Ptr tags_v
        let t20 : Ptr ← Ptr.add tags_v 1 16
        let t21 : I32 ← Mem.load I32 t20
        let t22 : I32 ← SInt.add t21 (1 : I32)
        let t23 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 t22)
        let t24 : Ptr ← Talloc.ta_xrealloc_size tags_v t19 t23
        let t25 : Ptr ← Talloc.ta_dbg_set_loc t24 Statics.str_333
        Mem.store tags_v t25
      if !((0 : I32) != 0) then break
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t26 : Ptr ← Ptr.add tags_v 1 8
        let t27 : Ptr ← Ptr.add tags_v 1 8
        let t28 : Ptr ← Mem.load Ptr t27
        let t29 : Ptr ← Ptr.add tags_v 1 16
        let t30 : I32 ← Mem.load I32 t29
        let t31 : I32 ← SInt.add t30 (1 : I32)
        let t32 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 t31)
        let t33 : Ptr ← Talloc.ta_xrealloc_size tags_v t28 t32
        let t34 : Ptr ← Talloc.ta_dbg_set_loc t33 Statics.str_334
        Mem.store t26 t34
      if !((0 : I32) != 0) then break
    let t35 : Ptr ← Mem.load Ptr tags_v
    let t36 : Ptr ← Ptr.add tags_v 1 16
    let t37 : I32 ← Mem.load I32 t36
    let t38 : Ptr ← Ptr.add t35 8 (SInt.toInt t37)
    let t39 : Agg ← Mem.loadAgg key_p 16 8
    let t40 : Ptr ← Misc.Bstr_h.bstrto0 fuel tags_v t39
    Mem.store t38 t40
    let t41 : Ptr ← Ptr.add tags_v 1 8
    let t42 : Ptr ← Mem.load Ptr t41
    let t43 : Ptr ← Ptr.add tags_v 1 16
    let t44 : I32 ← Mem.load I32 t43
    let t45 : Ptr ← Ptr.add t42 8 (SInt.toInt t44)
    let t46 : Agg ← Mem.loadAgg value_p 16 8
    let t47 : Ptr ← Misc.Bstr_h.bstrto0 fuel tags_v t46
    Mem.store t45 t47
    let t48 : Ptr ← Ptr.add tags_v 1 16
    let t49 : I32 ← Mem.load I32 t48
    let t50 : I32 ← SInt.add t49 1
    Mem.store t48 t50
    pure ()
    : M Unit)
  Mem.popFrame [key_p, value_p]
  pure result

end Stream.Common.Tags_c
