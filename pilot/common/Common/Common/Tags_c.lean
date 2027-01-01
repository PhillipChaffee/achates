import Achates
import Common.Statics
import Common.Externals
import Common.Misc.Bstr_h
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Tags_c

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
        let t25 : Ptr ← Talloc.ta_dbg_set_loc t24 Statics.str_351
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
        let t34 : Ptr ← Talloc.ta_dbg_set_loc t33 Statics.str_352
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

/-- C function `mp_tags_set_str`, ../.mpv/common/tags.c:26.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_set_str [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Ptr) (value : Ptr) : M Unit := do
  let mut tags_v : Ptr := tags
  let mut key_v : Ptr := key
  let mut value_v : Ptr := value
  let t1 : Agg ← Misc.Bstr_h.bstr0 fuel key_v
  let t2 : Agg ← Misc.Bstr_h.bstr0 fuel value_v
  Common.Tags_c.mp_tags_set_bstr fuel tags_v t1 t2
  pure ()

/-- C function `mp_tags_remove_bstr`, ../.mpv/common/tags.c:53.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_remove_bstr [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Agg) : M Unit := do
  let key_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut tags_v : Ptr := tags
    Mem.storeAgg key_p key 8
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
          let t8 : Ptr ← Mem.load Ptr tags_v
          let t9 : Ptr ← Ptr.add t8 8 (SInt.toInt n_1)
          let t10 : Ptr ← Mem.load Ptr t9
          Talloc.ta_free t10
          let t11 : Ptr ← Ptr.add tags_v 1 8
          let t12 : Ptr ← Mem.load Ptr t11
          let t13 : Ptr ← Ptr.add t12 8 (SInt.toInt n_1)
          let t14 : Ptr ← Mem.load Ptr t13
          Talloc.ta_free t14
          let t15 : Ptr ← Ptr.add tags_v 1 16
          let t16 : I32 ← Mem.load I32 t15
          let mut num_keys_2 : I32 := t16
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let mut at__3 : U64 := (SInt.toU 64 n_1)
              let mut t17 : Unit := default
              if (decide (at__3 < (SInt.toU 64 num_keys_2))) then
                t17 := ()
              else
                Libc.«__assert_fail» Statics.str_353 Statics.str_354 (SInt.toU 32 (60 : I32)) Statics.str_355
                t17 := ()
              let t18 : Ptr ← Mem.load Ptr tags_v
              let t19 : Ptr ← Ptr.add t18 8 (UInt.toInt at__3)
              let t20 : Ptr ← Mem.load Ptr tags_v
              let t21 : Ptr ← Ptr.add t20 8 (UInt.toInt at__3)
              let t22 : Ptr ← Ptr.add t21 8 (SInt.toInt (1 : I32))
              let t23 : Ptr ← Libc.memmove t19 t22 ((((SInt.toU 64 num_keys_2) - at__3) - (SInt.toU 64 (1 : I32))) * (8 : U64))
              let t24 : I32 := num_keys_2
              let t25 : I32 ← SInt.sub t24 1
              num_keys_2 := t25
            if !((0 : I32) != 0) then break
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let mut at__4 : U64 := (SInt.toU 64 n_1)
              let t26 : Ptr ← Ptr.add tags_v 1 16
              let t27 : I32 ← Mem.load I32 t26
              let mut t28 : Unit := default
              if (decide (at__4 < (SInt.toU 64 t27))) then
                t28 := ()
              else
                Libc.«__assert_fail» Statics.str_356 Statics.str_354 (SInt.toU 32 (61 : I32)) Statics.str_355
                t28 := ()
              let t29 : Ptr ← Ptr.add tags_v 1 8
              let t30 : Ptr ← Mem.load Ptr t29
              let t31 : Ptr ← Ptr.add t30 8 (UInt.toInt at__4)
              let t32 : Ptr ← Ptr.add tags_v 1 8
              let t33 : Ptr ← Mem.load Ptr t32
              let t34 : Ptr ← Ptr.add t33 8 (UInt.toInt at__4)
              let t35 : Ptr ← Ptr.add t34 8 (SInt.toInt (1 : I32))
              let t36 : Ptr ← Ptr.add tags_v 1 16
              let t37 : I32 ← Mem.load I32 t36
              let t38 : Ptr ← Libc.memmove t31 t35 ((((SInt.toU 64 t37) - at__4) - (SInt.toU 64 (1 : I32))) * (8 : U64))
              let t39 : Ptr ← Ptr.add tags_v 1 16
              let t40 : I32 ← Mem.load I32 t39
              let t41 : I32 ← SInt.sub t40 1
              Mem.store t39 t41
            if !((0 : I32) != 0) then break
      let t42 : I32 := n_1
      let t43 : I32 ← SInt.add t42 1
      n_1 := t43
    pure ()
    : M Unit)
  Mem.popFrame [key_p]
  pure result

/-- C function `mp_tags_remove_str`, ../.mpv/common/tags.c:48.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_remove_str [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Ptr) : M Unit := do
  let mut tags_v : Ptr := tags
  let mut key_v : Ptr := key
  let t1 : Agg ← Misc.Bstr_h.bstr0 fuel key_v
  Common.Tags_c.mp_tags_remove_bstr fuel tags_v t1
  pure ()

/-- C function `mp_tags_get_bstr`, ../.mpv/common/tags.c:71.
-/
def mp_tags_get_bstr [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Agg) : M Ptr := do
  let key_p ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut tags_v : Ptr := tags
    Mem.storeAgg key_p key 8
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
          return t11
      let t12 : I32 := n_1
      let t13 : I32 ← SInt.add t12 1
      n_1 := t13
    return Ptr.null
    : M Ptr)
  Mem.popFrame [key_p]
  pure result

/-- C function `mp_tags_get_str`, ../.mpv/common/tags.c:66.
-/
def mp_tags_get_str [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (key : Ptr) : M Ptr := do
  let mut tags_v : Ptr := tags
  let mut key_v : Ptr := key
  let t1 : Agg ← Misc.Bstr_h.bstr0 fuel key_v
  let t2 : Ptr ← Common.Tags_c.mp_tags_get_bstr fuel tags_v t1
  return t2

/-- C function `mp_tags_clear`, ../.mpv/common/tags.c:80.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_clear (fuel : Nat) (tags : Ptr) : M Unit := do
  let cl1 ← Mem.alloca 24 8
  let result : Unit ← (do
    let mut tags_v : Ptr := tags
    Mem.undefine cl1 24
    Mem.store cl1 Ptr.null
    let t2 : Ptr ← Ptr.add cl1 1 8
    Mem.zero t2 8
    let t3 : Ptr ← Ptr.add cl1 1 16
    Mem.zero t3 4
    let t4 : Agg ← Mem.loadAgg cl1 24 8
    Mem.storeAgg tags_v t4 8
    Talloc.ta_free_children tags_v
    pure ()
    : M Unit)
  Mem.popFrame [cl1]
  pure result

/-- C function `mp_tags_replace`, ../.mpv/common/tags.c:95.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_replace (fuel : Nat) (dst : Ptr) (src : Ptr) : M Unit := do
  let mut dst_v : Ptr := dst
  let mut src_v : Ptr := src
  Common.Tags_c.mp_tags_clear fuel dst_v
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t1 : Ptr ← Mem.load Ptr dst_v
      let t2 : Ptr ← Ptr.add src_v 1 16
      let t3 : I32 ← Mem.load I32 t2
      let t4 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 t3)
      let t5 : Ptr ← Talloc.ta_xrealloc_size dst_v t1 t4
      let t6 : Ptr ← Talloc.ta_dbg_set_loc t5 Statics.str_358
      Mem.store dst_v t6
    if !((0 : I32) != 0) then break
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t7 : Ptr ← Ptr.add dst_v 1 8
      let t8 : Ptr ← Ptr.add dst_v 1 8
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Ptr ← Ptr.add src_v 1 16
      let t11 : I32 ← Mem.load I32 t10
      let t12 : U64 ← Talloc.ta_calc_array_size (8 : U64) (SInt.toU 64 t11)
      let t13 : Ptr ← Talloc.ta_xrealloc_size dst_v t9 t12
      let t14 : Ptr ← Talloc.ta_dbg_set_loc t13 Statics.str_359
      Mem.store t7 t14
    if !((0 : I32) != 0) then break
  let t15 : Ptr ← Ptr.add dst_v 1 16
  let t16 : Ptr ← Ptr.add src_v 1 16
  let t17 : I32 ← Mem.load I32 t16
  Mem.store t15 t17
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t18 : Ptr ← Ptr.add src_v 1 16
    let t19 : I32 ← Mem.load I32 t18
    if !(decide (n_1 < t19)) then break
    for _ in Once.mk do
      let t20 : Ptr ← Mem.load Ptr dst_v
      let t21 : Ptr ← Ptr.add t20 8 (SInt.toInt n_1)
      let t22 : Ptr ← Mem.load Ptr src_v
      let t23 : Ptr ← Ptr.add t22 8 (SInt.toInt n_1)
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : Ptr ← Talloc.ta_xstrdup dst_v t24
      Mem.store t21 t25
      let t26 : Ptr ← Ptr.add dst_v 1 8
      let t27 : Ptr ← Mem.load Ptr t26
      let t28 : Ptr ← Ptr.add t27 8 (SInt.toInt n_1)
      let t29 : Ptr ← Ptr.add src_v 1 8
      let t30 : Ptr ← Mem.load Ptr t29
      let t31 : Ptr ← Ptr.add t30 8 (SInt.toInt n_1)
      let t32 : Ptr ← Mem.load Ptr t31
      let t33 : Ptr ← Talloc.ta_xstrdup dst_v t32
      Mem.store t28 t33
    let t34 : I32 := n_1
    let t35 : I32 ← SInt.add t34 1
    n_1 := t35
  pure ()

/-- C function `mp_tags_dup`, ../.mpv/common/tags.c:88.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_dup (fuel : Nat) (tparent : Ptr) (tags : Ptr) : M Ptr := do
  let mut tparent_v : Ptr := tparent
  let mut tags_v : Ptr := tags
  let t1 : Ptr ← Talloc.ta_zalloc_size tparent_v (24 : U64)
  let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_357
  let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
  let mut new_1 : Ptr := t3
  Common.Tags_c.mp_tags_replace fuel new_1 tags_v
  return new_1

/-- C function `mp_tags_filtered`, ../.mpv/common/tags.c:110.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_filtered [Ext.bstrcasecmp] [Ext.snprintf] [Ext.strncasecmp] (fuel : Nat) (tparent : Ptr) (tags : Ptr) (list : Ptr) : M Ptr := do
  let skey_8 ← Mem.alloca 320 1
  let result : Ptr ← (do
    let mut tparent_v : Ptr := tparent
    let mut tags_v : Ptr := tags
    let mut list_v : Ptr := list
    let t1 : Ptr ← Talloc.ta_zalloc_size tparent_v (24 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_360
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut new_1 : Ptr := t3
    let mut n_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let mut t6 : Bool := false
      if (list_v != Ptr.null) then
        let t4 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_2)
        let t5 : Ptr ← Mem.load Ptr t4
        t6 := (t5 != Ptr.null)
      if !t6 then break
      for _ in Once.mk do
        let t7 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_2)
        let t8 : Ptr ← Mem.load Ptr t7
        let mut key_3 : Ptr := t8
        let t9 : U64 ← Libc.strlen key_3
        let mut keylen_4 : U64 := t9
        if (decide (keylen_4 ≥ (SInt.toU 64 (2147483647 : I32)))) then
          break
        let mut t12 : Bool := false
        if (keylen_4 != 0) then
          let t10 : Ptr ← Ptr.add key_3 1 (UInt.toInt (keylen_4 - (SInt.toU 64 (1 : I32))))
          let t11 : I8 ← Mem.load I8 t10
          t12 := ((SInt.toS 32 t11) == (42 : I32))
        let mut v_prefix_5 : Bool := ((SInt.ofBool 32 t12) != 0)
        let mut matchlen_6 : I32 := (UInt.toS 32 (if ((SInt.ofBool 32 v_prefix_5) != 0) then (keylen_4 - (SInt.toU 64 (1 : I32))) else (keylen_4 + (SInt.toU 64 (1 : I32)))))
        let mut x_7 : I32 := (0 : I32)
        for _ in Fuel.mk fuel do
          let t13 : Ptr ← Ptr.add tags_v 1 16
          let t14 : I32 ← Mem.load I32 t13
          if !(decide (x_7 < t14)) then break
          for _ in Once.mk do
            let t15 : Ptr ← Mem.load Ptr tags_v
            let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt x_7)
            let t17 : Ptr ← Mem.load Ptr t16
            let t18 : I32 ← Ext.strncasecmp.call t17 key_3 (SInt.toU 64 matchlen_6)
            if (t18 == (0 : I32)) then
              Mem.undefine skey_8 320
              let mut t24 : Ptr := default
              if ((SInt.ofBool 32 v_prefix_5) != 0) then
                let t19 : Ptr ← Mem.load Ptr tags_v
                let t20 : Ptr ← Ptr.add t19 8 (SInt.toInt x_7)
                let t21 : Ptr ← Mem.load Ptr t20
                let t22 : Ptr ← Ptr.add t21 1 (UInt.toInt keylen_4)
                let t23 : Ptr ← Ptr.sub t22 1 (SInt.toInt (1 : I32))
                t24 := t23
              else
                t24 := Statics.str_50
              let t25 : I32 ← Ext.snprintf.call skey_8 (320 : U64) Statics.str_361 [(VArg.sint "int" matchlen_6), (VArg.ptr "char" key_3), (VArg.ptr "char" t24)]
              let t26 : Ptr ← Ptr.add tags_v 1 8
              let t27 : Ptr ← Mem.load Ptr t26
              let t28 : Ptr ← Ptr.add t27 8 (SInt.toInt x_7)
              let t29 : Ptr ← Mem.load Ptr t28
              Common.Tags_c.mp_tags_set_str fuel new_1 skey_8 t29
          let t30 : I32 := x_7
          let t31 : I32 ← SInt.add t30 1
          x_7 := t31
      let t32 : I32 := n_2
      let t33 : I32 ← SInt.add t32 1
      n_2 := t33
    return new_1
    : M Ptr)
  Mem.popFrame [skey_8]
  pure result

/-- C function `mp_tags_merge`, ../.mpv/common/tags.c:132.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_merge [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (src : Ptr) : M Unit := do
  let mut tags_v : Ptr := tags
  let mut src_v : Ptr := src
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add src_v 1 16
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr src_v
      let t4 : Ptr ← Ptr.add t3 8 (SInt.toInt n_1)
      let t5 : Ptr ← Mem.load Ptr t4
      let t6 : Ptr ← Ptr.add src_v 1 8
      let t7 : Ptr ← Mem.load Ptr t6
      let t8 : Ptr ← Ptr.add t7 8 (SInt.toInt n_1)
      let t9 : Ptr ← Mem.load Ptr t8
      Common.Tags_c.mp_tags_set_str fuel tags_v t5 t9
    let t10 : I32 := n_1
    let t11 : I32 ← SInt.add t10 1
    n_1 := t11
  pure ()

/-- C function `mp_tags_copy_from_av_dictionary`, ../.mpv/common/tags.c:138.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_copy_from_av_dictionary [Ext.av_dict_get] [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (av_dict : Ptr) : M Unit := do
  let mut tags_v : Ptr := tags
  let mut av_dict_v : Ptr := av_dict
  let mut entry_1 : Ptr := Ptr.null
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ext.av_dict_get.call av_dict_v Statics.str_50 entry_1 (2 : I32)
    entry_1 := t1
    if !(entry_1 != Ptr.null) then break
    let t2 : Ptr ← Mem.load Ptr entry_1
    let t3 : Ptr ← Ptr.add entry_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    Common.Tags_c.mp_tags_set_str fuel tags_v t2 t4
  pure ()

/-- C function `mp_tags_move_from_av_dictionary`, ../.mpv/common/tags.c:146.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_tags_move_from_av_dictionary [Ext.av_dict_free] [Ext.av_dict_get] [Ext.bstrcasecmp] (fuel : Nat) (tags : Ptr) (av_dict_ptr : Ptr) : M Unit := do
  let mut tags_v : Ptr := tags
  let mut av_dict_ptr_v : Ptr := av_dict_ptr
  let t1 : Ptr ← Mem.load Ptr av_dict_ptr_v
  Common.Tags_c.mp_tags_copy_from_av_dictionary fuel tags_v t1
  Ext.av_dict_free.call av_dict_ptr_v
  pure ()

end Common.Common.Tags_c
