import Achates
import Stream.Statics
import Stream.Externals
import Stream.Common.Common_c
import Stream.Misc.Bstr_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Misc.Bstr_c

/-- C function `bstr_sanitize_utf8_latin1`, ../.mpv/misc/bstr.c:339.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_sanitize_utf8_latin1 [Adjacency] [Ext.av_log2] [Ext.mp_log2] (fuel : Nat) (talloc_ctx : Ptr) (s : Agg) : M Agg := do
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

end Stream.Misc.Bstr_c
