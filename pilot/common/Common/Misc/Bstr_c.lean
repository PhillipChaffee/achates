import Achates
import Common.Statics
import Common.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Misc.Bstr_c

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
    Libc.«__assert_fail» Statics.str_369 Statics.str_370 (SInt.toU 32 (364 : I32)) Statics.str_371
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
    let t13 : Ptr ← Talloc.ta_dbg_set_loc t12 Statics.str_372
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

end Common.Misc.Bstr_c
