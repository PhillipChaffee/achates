import Achates
import Misc.Statics
import Misc.Externals
import Misc.Common.Common_c.Part2
import Misc.Misc.Bstr_c
import Misc.Misc.Bstr_c.Part2
import Misc.Misc.Bstr_h.Part2

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Misc.Misc.Bstr_c

/-- C function `bstr_sanitize_utf8_latin1`, ../.mpv/misc/bstr.c:339.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_sanitize_utf8_latin1 [Adjacency] [Ext.av_log2] (fuel : Nat) (talloc_ctx : Ptr) (s : Agg) : M Agg := do
  let s_p ← Mem.alloca 16 8
  let new_1 ← Mem.alloca 16 8
  let left_2 ← Mem.alloca 16 8
  let cl8 ← Mem.alloca 16 8
  let cl26 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    Mem.storeAgg s_p s 8
    Mem.store new_1 Ptr.null
    let t1 : Ptr ← Ptr.add new_1 1 8
    Mem.zero t1 8
    let t2 : Agg ← Mem.loadAgg s_p 16 8
    Mem.storeAgg left_2 t2 8
    let t3 : Ptr ← Mem.load Ptr s_p
    let mut first_ok_3 : Ptr := t3
    for _ in Fuel.mk fuel do
      let t4 : Ptr ← Ptr.add left_2 1 8
      let t5 : U64 ← Mem.load U64 t4
      if !(t5 != 0) then break
      let t6 : Agg ← Mem.loadAgg left_2 16 8
      let t7 : I32 ← Misc.Bstr_c.bstr_decode_utf8 fuel t6 left_2
      let mut r_4 : I32 := t7
      if (decide (r_4 < (0 : I32))) then
        Mem.undefine cl8 16
        Mem.store cl8 first_ok_3
        let t9 : Ptr ← Mem.load Ptr left_2
        let t10 : I64 ← Ptr.diff t9 first_ok_3 1
        let t11 : Ptr ← Ptr.add cl8 1 8
        Mem.store t11 (SInt.toU 64 t10)
        let t12 : Agg ← Mem.loadAgg cl8 16 8
        Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v new_1 t12
        let t13 : Ptr ← Mem.load Ptr left_2
        let t14 : Ptr ← Ptr.add t13 1 (SInt.toInt (0 : I32))
        let t15 : U8 ← Mem.load U8 t14
        Common.Common_c.mp_append_utf8_bstr fuel talloc_ctx_v new_1 (UInt.toU 32 t15)
        let t16 : Ptr ← Mem.load Ptr left_2
        let t17 : Ptr ← Ptr.add t16 1 (SInt.toInt (1 : I32))
        Mem.store left_2 t17
        let t18 : Ptr ← Ptr.add left_2 1 8
        let t19 : U64 ← Mem.load U64 t18
        let t20 : U64 := (t19 - (SInt.toU 64 (1 : I32)))
        Mem.store t18 t20
        let t21 : Ptr ← Mem.load Ptr left_2
        first_ok_3 := t21
    let t22 : Ptr ← Mem.load Ptr new_1
    if (!(t22 != Ptr.null)) then
      let t23 : Agg ← Mem.loadAgg s_p 16 8
      return t23
    let t24 : Ptr ← Mem.load Ptr left_2
    let t25 : Bool ← Ptr.ne first_ok_3 t24
    if t25 then
      Mem.undefine cl26 16
      Mem.store cl26 first_ok_3
      let t27 : Ptr ← Mem.load Ptr left_2
      let t28 : I64 ← Ptr.diff t27 first_ok_3 1
      let t29 : Ptr ← Ptr.add cl26 1 8
      Mem.store t29 (SInt.toU 64 t28)
      let t30 : Agg ← Mem.loadAgg cl26 16 8
      Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v new_1 t30
    let t31 : Agg ← Mem.loadAgg new_1 16 8
    return t31
    : M Agg)
  Mem.popFrame [s_p, new_1, left_2, cl8, cl26]
  pure result

/-- C function `bstr_find_in_list0`, ../.mpv/misc/bstr.c:464.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_find_in_list0 [Ext.strncasecmp] (fuel : Nat) (str : Agg) (list : Ptr) (case_sensitive : Bool) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut list_v : Ptr := list
    let mut case_sensitive_v : Bool := case_sensitive
    let mut n_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let mut t3 : Bool := false
      if (list_v != Ptr.null) then
        let t1 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_1)
        let t2 : Ptr ← Mem.load Ptr t1
        t3 := (t2 != Ptr.null)
      if !t3 then break
      for _ in Once.mk do
        let mut t12 : I32 := default
        if ((SInt.ofBool 32 case_sensitive_v) != 0) then
          let t4 : Agg ← Mem.loadAgg str_p 16 8
          let t5 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_1)
          let t6 : Ptr ← Mem.load Ptr t5
          let t7 : I32 ← Misc.Bstr_h.bstrcmp0 fuel t4 t6
          t12 := (SInt.ofBool 32 (!(t7 != 0)))
        else
          let t8 : Agg ← Mem.loadAgg str_p 16 8
          let t9 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_1)
          let t10 : Ptr ← Mem.load Ptr t9
          let t11 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t8 t10
          t12 := (SInt.ofBool 32 (!(t11 != 0)))
        if (t12 != 0) then
          return n_1
      let t13 : I32 := n_1
      let t14 : I32 ← SInt.add t13 1
      n_1 := t14
    return (SInt.ofInt 32 (-1))
    : M I32)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_in_list0`, ../.mpv/misc/bstr.c:473.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_in_list0 [Ext.strncasecmp] (fuel : Nat) (str : Agg) (list : Ptr) : M Bool := do
  let str_p ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg str_p str 8
    let mut list_v : Ptr := list
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : I32 ← Misc.Bstr_c.bstr_find_in_list0 fuel t1 list_v ((0 : I32) != 0)
    return ((SInt.ofBool 32 (t2 != (SInt.ofInt 32 (-1)))) != 0)
    : M Bool)
  Mem.popFrame [str_p]
  pure result

end Misc.Misc.Bstr_c
