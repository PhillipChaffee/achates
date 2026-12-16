import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_c
import Stream.Misc.Bstr_h
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Misc.Bstr_c

/-- C function `bstr_find`, ../.mpv/misc/bstr.c:105.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_find (fuel : Nat) (haystack : Agg) (needle : Agg) : M I32 := do
  let haystack_p ← Mem.alloca 16 8
  let needle_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg haystack_p haystack 8
    Mem.storeAgg needle_p needle 8
    let mut i_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add haystack_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      if !(decide ((SInt.toU 64 i_1) < t2)) then break
      for _ in Once.mk do
        let t3 : Agg ← Mem.loadAgg haystack_p 16 8
        let t4 : Ptr ← Ptr.add haystack_p 1 8
        let t5 : U64 ← Mem.load U64 t4
        let t6 : Agg ← Misc.Bstr_c.bstr_splice fuel t3 i_1 (UInt.toS 32 t5)
        let t7 : Agg ← Mem.loadAgg needle_p 16 8
        let t8 : Bool ← Misc.Bstr_h.bstr_startswith fuel t6 t7
        if t8 then
          return i_1
      let t9 : I32 := i_1
      let t10 : I32 ← SInt.add t9 1
      i_1 := t10
    return (SInt.ofInt 32 (-1))
    : M I32)
  Mem.popFrame [haystack_p, needle_p]
  pure result

/-- C function `bstr_strip_linebreaks`, ../.mpv/misc/bstr.c:213.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_strip_linebreaks (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Bool ← Misc.Bstr_h.bstr_endswith0 fuel t1 Statics.str_318
    if t2 then
      let t3 : Agg ← Mem.loadAgg str_p 16 8
      let t4 : Ptr ← Ptr.add str_p 1 8
      let t5 : U64 ← Mem.load U64 t4
      let t6 : Agg ← Misc.Bstr_c.bstr_splice fuel t3 (0 : I32) (UInt.toS 32 (t5 - (SInt.toU 64 (2 : I32))))
      Mem.storeAgg str_p t6 8
    else
      let t7 : Agg ← Mem.loadAgg str_p 16 8
      let t8 : Bool ← Misc.Bstr_h.bstr_endswith0 fuel t7 Statics.str_319
      if t8 then
        let t9 : Agg ← Mem.loadAgg str_p 16 8
        let t10 : Ptr ← Ptr.add str_p 1 8
        let t11 : U64 ← Mem.load U64 t10
        let t12 : Agg ← Misc.Bstr_c.bstr_splice fuel t9 (0 : I32) (UInt.toS 32 (t11 - (SInt.toU 64 (1 : I32))))
        Mem.storeAgg str_p t12 8
    let t13 : Agg ← Mem.loadAgg str_p 16 8
    return t13
    : M Agg)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_decode_hex`, ../.mpv/misc/bstr.c:439.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_decode_hex (fuel : Nat) (talloc_ctx : Ptr) (hex : Agg) (out : Ptr) : M Bool := do
  let hex_p ← Mem.alloca 16 8
  let cl27 ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    Mem.storeAgg hex_p hex 8
    let mut out_v : Ptr := out
    if (!(out_v != Ptr.null)) then
      return ((0 : I32) != 0)
    let t1 : Ptr ← Ptr.add hex_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let t3 : U64 ← UInt.div t2 (SInt.toU 64 (2 : I32))
    let t4 : U64 ← Talloc.ta_calc_array_size (1 : U64) t3
    let t5 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v t4
    let t6 : Ptr ← Talloc.ta_dbg_set_loc t5 Statics.str_324
    let t7 : Ptr ← Ta.Ta_h.ta_oom_p fuel t6
    let mut arr_1 : Ptr := t7
    let mut len_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t8 : Ptr ← Ptr.add hex_p 1 8
      let t9 : U64 ← Mem.load U64 t8
      if !(decide (t9 ≥ (SInt.toU 64 (2 : I32)))) then break
      let t10 : Ptr ← Mem.load Ptr hex_p
      let t11 : Ptr ← Ptr.add t10 1 (SInt.toInt (0 : I32))
      let t12 : U8 ← Mem.load U8 t11
      let t13 : I32 ← Misc.Bstr_c.h_to_i fuel t12
      let mut a_3 : I32 := t13
      let t14 : Ptr ← Mem.load Ptr hex_p
      let t15 : Ptr ← Ptr.add t14 1 (SInt.toInt (1 : I32))
      let t16 : U8 ← Mem.load U8 t15
      let t17 : I32 ← Misc.Bstr_c.h_to_i fuel t16
      let mut b_4 : I32 := t17
      let t18 : Agg ← Mem.loadAgg hex_p 16 8
      let t19 : Ptr ← Ptr.add hex_p 1 8
      let t20 : U64 ← Mem.load U64 t19
      let t21 : Agg ← Misc.Bstr_c.bstr_splice fuel t18 (2 : I32) (UInt.toS 32 t20)
      Mem.storeAgg hex_p t21 8
      if ((decide (a_3 < (0 : I32))) || (decide (b_4 < (0 : I32)))) then
        Talloc.ta_free arr_1
        return ((0 : I32) != 0)
      let t22 : I32 := len_2
      let t23 : I32 ← SInt.add t22 1
      len_2 := t23
      let t24 : Ptr ← Ptr.add arr_1 1 (SInt.toInt t22)
      let t25 : I32 ← SInt.shl a_3 (SInt.toInt (4 : I32))
      let t26 : I8 := (SInt.toS 8 (SInt.bor t25 b_4))
      Mem.store t24 t26
    Mem.undefine cl27 16
    Mem.store cl27 arr_1
    let t28 : Ptr ← Ptr.add cl27 1 8
    Mem.store t28 (SInt.toU 64 len_2)
    let t29 : Agg ← Mem.loadAgg cl27 16 8
    Mem.storeAgg out_v t29 8
    return ((1 : I32) != 0)
    : M Bool)
  Mem.popFrame [hex_p, cl27]
  pure result

end Stream.Misc.Bstr_c
