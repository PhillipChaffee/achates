import Achates
import Misc.Statics
import Misc.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Misc.Misc.Bstr_c

/-- C function `bstrcmp`, ../.mpv/misc/bstr.c:30.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstrcmp (fuel : Nat) (str1 : Agg) (str2 : Agg) : M I32 := do
  let str1_p ← Mem.alloca 16 8
  let str2_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg str1_p str1 8
    Mem.storeAgg str2_p str2 8
    let mut ret_1 : I32 := (0 : I32)
    let t1 : Ptr ← Ptr.add str1_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let mut t5 : Bool := false
    if (t2 != 0) then
      let t3 : Ptr ← Ptr.add str2_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      t5 := (t4 != 0)
    if t5 then
      let t6 : Ptr ← Mem.load Ptr str1_p
      let t7 : Ptr ← Mem.load Ptr str2_p
      let t8 : Ptr ← Ptr.add str1_p 1 8
      let t9 : U64 ← Mem.load U64 t8
      let t10 : Ptr ← Ptr.add str2_p 1 8
      let t11 : U64 ← Mem.load U64 t10
      let mut t16 : U64 := default
      if (decide (t9 > t11)) then
        let t12 : Ptr ← Ptr.add str2_p 1 8
        let t13 : U64 ← Mem.load U64 t12
        t16 := t13
      else
        let t14 : Ptr ← Ptr.add str1_p 1 8
        let t15 : U64 ← Mem.load U64 t14
        t16 := t15
      let t17 : I32 ← Libc.memcmp t6 t7 t16
      ret_1 := t17
    if (!(ret_1 != 0)) then
      let t18 : Ptr ← Ptr.add str1_p 1 8
      let t19 : U64 ← Mem.load U64 t18
      let t20 : Ptr ← Ptr.add str2_p 1 8
      let t21 : U64 ← Mem.load U64 t20
      if (t19 == t21) then
        return (0 : I32)
      else
        let t22 : Ptr ← Ptr.add str1_p 1 8
        let t23 : U64 ← Mem.load U64 t22
        let t24 : Ptr ← Ptr.add str2_p 1 8
        let t25 : U64 ← Mem.load U64 t24
        if (decide (t23 > t25)) then
          return (1 : I32)
        else
          return (SInt.ofInt 32 (-1))
    return ret_1
    : M I32)
  Mem.popFrame [str1_p, str2_p]
  pure result

/-- C function `bstrcasecmp`, ../.mpv/misc/bstr.c:47.
-/
def bstrcasecmp [Ext.strncasecmp] (fuel : Nat) (str1 : Agg) (str2 : Agg) : M I32 := do
  let str1_p ← Mem.alloca 16 8
  let str2_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg str1_p str1 8
    Mem.storeAgg str2_p str2 8
    let mut ret_1 : I32 := (0 : I32)
    let t1 : Ptr ← Ptr.add str1_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let mut t5 : Bool := false
    if (t2 != 0) then
      let t3 : Ptr ← Ptr.add str2_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      t5 := (t4 != 0)
    if t5 then
      let t6 : Ptr ← Mem.load Ptr str1_p
      let t7 : Ptr ← Mem.load Ptr str2_p
      let t8 : Ptr ← Ptr.add str1_p 1 8
      let t9 : U64 ← Mem.load U64 t8
      let t10 : Ptr ← Ptr.add str2_p 1 8
      let t11 : U64 ← Mem.load U64 t10
      let mut t16 : U64 := default
      if (decide (t9 > t11)) then
        let t12 : Ptr ← Ptr.add str2_p 1 8
        let t13 : U64 ← Mem.load U64 t12
        t16 := t13
      else
        let t14 : Ptr ← Ptr.add str1_p 1 8
        let t15 : U64 ← Mem.load U64 t14
        t16 := t15
      let t17 : I32 ← Ext.strncasecmp.call t6 t7 t16
      ret_1 := t17
    if (!(ret_1 != 0)) then
      let t18 : Ptr ← Ptr.add str1_p 1 8
      let t19 : U64 ← Mem.load U64 t18
      let t20 : Ptr ← Ptr.add str2_p 1 8
      let t21 : U64 ← Mem.load U64 t20
      if (t19 == t21) then
        return (0 : I32)
      else
        let t22 : Ptr ← Ptr.add str1_p 1 8
        let t23 : U64 ← Mem.load U64 t22
        let t24 : Ptr ← Ptr.add str2_p 1 8
        let t25 : U64 ← Mem.load U64 t24
        if (decide (t23 > t25)) then
          return (1 : I32)
        else
          return (SInt.ofInt 32 (-1))
    return ret_1
    : M I32)
  Mem.popFrame [str1_p, str2_p]
  pure result

/-- C function `bstrchr`, ../.mpv/misc/bstr.c:64.
-/
def bstrchr (fuel : Nat) (str : Agg) (c : I32) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut c_v : I32 := c
    let t1 : Ptr ← Ptr.add str_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      return (SInt.ofInt 32 (-1))
    let t3 : Ptr ← Mem.load Ptr str_p
    let t4 : Ptr ← Ptr.add str_p 1 8
    let t5 : U64 ← Mem.load U64 t4
    let t6 : Ptr ← Libc.memchr t3 c_v t5
    let mut pos_1 : Ptr := t6
    let mut t9 : I64 := default
    if (pos_1 != Ptr.null) then
      let t7 : Ptr ← Mem.load Ptr str_p
      let t8 : I64 ← Ptr.diff pos_1 t7 1
      t9 := t8
    else
      t9 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
    return (SInt.toS 32 t9)
    : M I32)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstrrchr`, ../.mpv/misc/bstr.c:72.
-/
def bstrrchr [Ext.memrchr] (fuel : Nat) (str : Agg) (c : I32) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut c_v : I32 := c
    let t1 : Ptr ← Ptr.add str_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      return (SInt.ofInt 32 (-1))
    let t3 : Ptr ← Mem.load Ptr str_p
    let t4 : Ptr ← Ptr.add str_p 1 8
    let t5 : U64 ← Mem.load U64 t4
    let t6 : Ptr ← Ext.memrchr.call t3 c_v t5
    let mut pos_1 : Ptr := t6
    let mut t9 : I64 := default
    if (pos_1 != Ptr.null) then
      let t7 : Ptr ← Mem.load Ptr str_p
      let t8 : I64 ← Ptr.diff pos_1 t7 1
      t9 := t8
    else
      t9 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
    return (SInt.toS 32 t9)
    : M I32)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstrcspn`, ../.mpv/misc/bstr.c:87.
-/
def bstrcspn (fuel : Nat) (str : Agg) (reject : Ptr) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let i_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut reject_v : Ptr := reject
    Mem.undefine i_1 4
    let t1 : I32 := (0 : I32)
    Mem.store i_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 i_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 i_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr reject_v (UInt.toS 32 t8)
        if (t9 != Ptr.null) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 i_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store i_1 t12
    let t13 : I32 ← Mem.load I32 i_1
    return t13
    : M I32)
  Mem.popFrame [str_p, i_1]
  pure result

/-- C function `bstrspn`, ../.mpv/misc/bstr.c:96.
-/
def bstrspn (fuel : Nat) (str : Agg) (accept : Ptr) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let i_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut accept_v : Ptr := accept
    Mem.undefine i_1 4
    let t1 : I32 := (0 : I32)
    Mem.store i_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 i_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 i_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr accept_v (UInt.toS 32 t8)
        if (!(t9 != Ptr.null)) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 i_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store i_1 t12
    let t13 : I32 ← Mem.load I32 i_1
    return t13
    : M I32)
  Mem.popFrame [str_p, i_1]
  pure result

/-- C function `bstr_splice`, ../.mpv/misc/bstr.c:158.
-/
def bstr_splice (fuel : Nat) (str : Agg) (start : I32) (v_end : I32) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut start_v : I32 := start
    let mut v_end_v : I32 := v_end
    let t1 : Ptr ← Ptr.add str_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      let t3 : Agg ← Mem.loadAgg str_p 16 8
      return t3
    if (decide (start_v < (0 : I32))) then
      let t4 : Ptr ← Ptr.add str_p 1 8
      let t5 : U64 ← Mem.load U64 t4
      let t6 : I32 := (UInt.toS 32 ((SInt.toU 64 start_v) + t5))
      start_v := t6
    if (decide (v_end_v < (0 : I32))) then
      let t7 : Ptr ← Ptr.add str_p 1 8
      let t8 : U64 ← Mem.load U64 t7
      let t9 : I32 := (UInt.toS 32 ((SInt.toU 64 v_end_v) + t8))
      v_end_v := t9
    let t10 : Ptr ← Ptr.add str_p 1 8
    let t11 : U64 ← Mem.load U64 t10
    let mut t14 : U64 := default
    if (decide ((SInt.toU 64 v_end_v) > t11)) then
      let t12 : Ptr ← Ptr.add str_p 1 8
      let t13 : U64 ← Mem.load U64 t12
      t14 := t13
    else
      t14 := (SInt.toU 64 v_end_v)
    let t15 : I32 := (UInt.toS 32 t14)
    v_end_v := t15
    let t16 : I32 := (if (decide (start_v > (0 : I32))) then start_v else (0 : I32))
    start_v := t16
    let t17 : I32 := (if (decide (v_end_v > start_v)) then v_end_v else start_v)
    v_end_v := t17
    let t18 : Ptr ← Mem.load Ptr str_p
    let t19 : Ptr ← Ptr.add t18 1 (SInt.toInt start_v)
    Mem.store str_p t19
    let t20 : Ptr ← Ptr.add str_p 1 8
    let t21 : I32 ← SInt.sub v_end_v start_v
    let t22 : U64 := (SInt.toU 64 t21)
    Mem.store t20 t22
    let t23 : Agg ← Mem.loadAgg str_p 16 8
    return t23
    : M Agg)
  Mem.popFrame [str_p]
  pure result

/-- C function `resize_append`, ../.mpv/misc/bstr.c:361.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def resize_append (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (append_min : U64) : M Unit := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut s_v : Ptr := s
  let mut append_min_v : U64 := append_min
  let t1 : Ptr ← Mem.load Ptr s_v
  let t2 : U64 ← Talloc.ta_get_size t1
  let mut size_1 : U64 := t2
  let t3 : Ptr ← Ptr.add s_v 1 8
  let t4 : U64 ← Mem.load U64 t3
  let mut t5 : Unit := default
  if (decide (t4 ≤ size_1)) then
    t5 := ()
  else
    Libc.«__assert_fail» Statics.str_21 Statics.str_22 (SInt.toU 32 (364 : I32)) Statics.str_23
    t5 := ()
  let t6 : Ptr ← Ptr.add s_v 1 8
  let t7 : U64 ← Mem.load U64 t6
  if (decide (append_min_v > (size_1 - t7))) then
    if (decide (append_min_v < size_1)) then
      append_min_v := size_1
    let t8 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
    let mut t10 : Bool := true
    if !(decide (size_1 ≥ t8)) then
      let t9 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
      t10 := (decide (append_min_v ≥ t9))
    if t10 then
      Libc.abort
    let t11 : Ptr ← Mem.load Ptr s_v
    let t12 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v t11 (size_1 + append_min_v)
    let t13 : Ptr ← Talloc.ta_dbg_set_loc t12 Statics.str_24
    Mem.store s_v t13
  pure ()

/-- C function `bstr_xappend`, ../.mpv/misc/bstr.c:374.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_xappend (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (append : Agg) : M Unit := do
  let append_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    Mem.storeAgg append_p append 8
    let t1 : Ptr ← Ptr.add append_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      return ()
    let t3 : Ptr ← Ptr.add append_p 1 8
    let t4 : U64 ← Mem.load U64 t3
    Misc.Bstr_c.resize_append fuel talloc_ctx_v s_v (t4 + (SInt.toU 64 (1 : I32)))
    let t5 : Ptr ← Mem.load Ptr s_v
    let t6 : Ptr ← Ptr.add s_v 1 8
    let t7 : U64 ← Mem.load U64 t6
    let t8 : Ptr ← Ptr.add t5 1 (UInt.toInt t7)
    let t9 : Ptr ← Mem.load Ptr append_p
    let t10 : Ptr ← Ptr.add append_p 1 8
    let t11 : U64 ← Mem.load U64 t10
    let t12 : Ptr ← Libc.memmove t8 t9 t11
    let t13 : Ptr ← Ptr.add s_v 1 8
    let t14 : U64 ← Mem.load U64 t13
    let t15 : Ptr ← Ptr.add append_p 1 8
    let t16 : U64 ← Mem.load U64 t15
    let t17 : U64 := (t14 + t16)
    Mem.store t13 t17
    let t18 : Ptr ← Mem.load Ptr s_v
    let t19 : Ptr ← Ptr.add s_v 1 8
    let t20 : U64 ← Mem.load U64 t19
    let t21 : Ptr ← Ptr.add t18 1 (UInt.toInt t20)
    let t22 : U8 := (SInt.toU 8 (0 : I32))
    Mem.store t21 t22
    pure ()
    : M Unit)
  Mem.popFrame [append_p]
  pure result

/-- C function `bstr_xappend_vasprintf`, ../.mpv/misc/bstr.c:393.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_xappend_vasprintf [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr) (ap : Ptr) : M I32 := do
  let «va call» ← VaList.call
  let size_1 ← Mem.alloca 4 4
  let copy_2 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    let mut fmt_v : Ptr := fmt
    let mut ap_v : Ptr := ap
    Mem.undefine size_1 4
    Mem.undefine copy_2 24
    VaList.copy copy_2 ap_v «va call»
    let t1 : Ptr ← Mem.load Ptr s_v
    let t2 : U64 ← Talloc.ta_get_size t1
    let t3 : Ptr ← Ptr.add s_v 1 8
    let t4 : U64 ← Mem.load U64 t3
    let mut avail_3 : U64 := (t2 - t4)
    let t5 : Ptr ← Mem.load Ptr s_v
    let mut t10 : Ptr := default
    if (t5 != Ptr.null) then
      let t6 : Ptr ← Mem.load Ptr s_v
      let t7 : Ptr ← Ptr.add s_v 1 8
      let t8 : U64 ← Mem.load U64 t7
      let t9 : Ptr ← Ptr.add t6 1 (UInt.toInt t8)
      t10 := t9
    else
      t10 := Ptr.null
    let mut dest_4 : Ptr := t10
    let t11 : I32 ← VaList.passing copy_2 (Ext.vsnprintf.call dest_4 avail_3 fmt_v copy_2)
    Mem.store size_1 t11
    VaList.end copy_2 «va call»
    let t12 : I32 ← Mem.load I32 size_1
    if (decide (t12 < (0 : I32))) then
      let t13 : I32 ← Mem.load I32 size_1
      return t13
    let mut t16 : Bool := true
    if !(decide (avail_3 < (SInt.toU 64 (1 : I32)))) then
      let t14 : I32 ← Mem.load I32 size_1
      let t15 : I32 ← SInt.add t14 (1 : I32)
      t16 := (decide ((SInt.toU 64 t15) > avail_3))
    if t16 then
      let t17 : I32 ← Mem.load I32 size_1
      let t18 : I32 ← SInt.add t17 (1 : I32)
      Misc.Bstr_c.resize_append fuel talloc_ctx_v s_v (SInt.toU 64 t18)
      let t19 : Ptr ← Mem.load Ptr s_v
      let t20 : Ptr ← Ptr.add s_v 1 8
      let t21 : U64 ← Mem.load U64 t20
      let t22 : Ptr ← Ptr.add t19 1 (UInt.toInt t21)
      let t23 : I32 ← Mem.load I32 size_1
      let t24 : I32 ← SInt.add t23 (1 : I32)
      let t25 : I32 ← VaList.passing ap_v (Ext.vsnprintf.call t22 (SInt.toU 64 t24) fmt_v ap_v)
      pure ()
    let t26 : Ptr ← Ptr.add s_v 1 8
    let t27 : U64 ← Mem.load U64 t26
    let t28 : I32 ← Mem.load I32 size_1
    let t29 : U64 := (t27 + (SInt.toU 64 t28))
    Mem.store t26 t29
    let t30 : I32 ← Mem.load I32 size_1
    return t30
    : M I32)
  Mem.popFrame [size_1, copy_2]
  VaList.checkEnded «va call»
  pure result

/-- C function `bstr_xappend_asprintf`, ../.mpv/misc/bstr.c:384.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_xappend_asprintf [Ext.vsnprintf] (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    let mut fmt_v : Ptr := fmt
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.passing ap_1 (Misc.Bstr_c.bstr_xappend_vasprintf fuel talloc_ctx_v s_v fmt_v ap_1)
    let mut ret_2 : I32 := t1
    VaList.end ap_1 «va call»
    return ret_2
    : M I32)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `bstr_case_startswith`, ../.mpv/misc/bstr.c:415.
-/
def bstr_case_startswith [Ext.strncasecmp] (fuel : Nat) (s : Agg) (v_prefix : Agg) : M Bool := do
  let s_p ← Mem.alloca 16 8
  let v_prefix_p ← Mem.alloca 16 8
  let start_1 ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg s_p s 8
    Mem.storeAgg v_prefix_p v_prefix 8
    let t1 : Agg ← Mem.loadAgg s_p 16 8
    let t2 : Ptr ← Ptr.add v_prefix_p 1 8
    let t3 : U64 ← Mem.load U64 t2
    let t4 : Agg ← Misc.Bstr_c.bstr_splice fuel t1 (0 : I32) (UInt.toS 32 t3)
    Mem.storeAgg start_1 t4 8
    let t5 : Ptr ← Ptr.add start_1 1 8
    let t6 : U64 ← Mem.load U64 t5
    let t7 : Ptr ← Ptr.add v_prefix_p 1 8
    let t8 : U64 ← Mem.load U64 t7
    let mut t12 : Bool := false
    if (t6 == t8) then
      let t9 : Agg ← Mem.loadAgg start_1 16 8
      let t10 : Agg ← Mem.loadAgg v_prefix_p 16 8
      let t11 : I32 ← Misc.Bstr_c.bstrcasecmp fuel t9 t10
      t12 := (t11 == (0 : I32))
    return ((SInt.ofBool 32 t12) != 0)
    : M Bool)
  Mem.popFrame [s_p, v_prefix_p, start_1]
  pure result

/-- C function `h_to_i`, ../.mpv/misc/bstr.c:427.
-/
def h_to_i (fuel : Nat) (c : U8) : M I32 := do
  let mut c_v : U8 := c
  if ((decide ((UInt.toS 32 c_v) ≥ (48 : I32))) && (decide ((UInt.toS 32 c_v) ≤ (57 : I32)))) then
    let t1 : I32 ← SInt.sub (UInt.toS 32 c_v) (48 : I32)
    return t1
  if ((decide ((UInt.toS 32 c_v) ≥ (97 : I32))) && (decide ((UInt.toS 32 c_v) ≤ (102 : I32)))) then
    let t2 : I32 ← SInt.sub (UInt.toS 32 c_v) (97 : I32)
    let t3 : I32 ← SInt.add t2 (10 : I32)
    return t3
  if ((decide ((UInt.toS 32 c_v) ≥ (65 : I32))) && (decide ((UInt.toS 32 c_v) ≤ (70 : I32)))) then
    let t4 : I32 ← SInt.sub (UInt.toS 32 c_v) (65 : I32)
    let t5 : I32 ← SInt.add t4 (10 : I32)
    return t5
  return (SInt.ofInt 32 (-1))

end Misc.Misc.Bstr_c
