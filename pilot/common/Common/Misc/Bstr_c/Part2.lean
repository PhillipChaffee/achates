import Achates
import Common.Statics
import Common.Externals
import Common.Common.Common_c
import Common.Misc.Bstr_c
import Common.Misc.Bstr_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Misc.Bstr_c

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

/-- C function `bstr_parse_utf8_code_length`, ../.mpv/misc/bstr.c:256.
-/
def bstr_parse_utf8_code_length (fuel : Nat) (b : U8) : M I32 := do
  let mut b_v : U8 := b
  if (decide ((UInt.toS 32 b_v) < (128 : I32))) then
    return (1 : I32)
  let t1 : U32 ← Common.Common_c.mp_log2 fuel (SInt.toU 32 (SInt.bxor (UInt.toS 32 b_v) (255 : I32)))
  let mut bytes_1 : I32 := (UInt.toS 32 ((SInt.toU 32 (7 : I32)) - t1))
  return (if ((decide (bytes_1 ≥ (2 : I32))) && (decide (bytes_1 ≤ (4 : I32)))) then bytes_1 else (SInt.ofInt 32 (-1)))

/-- C function `bstr_decode_partial_utf8`, ../.mpv/misc/bstr.c:264.
-/
def bstr_decode_partial_utf8 (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 8
  let t2 : U64 ← Mem.load U64 t1
  if (t2 == (SInt.toU 64 (0 : I32))) then
    return (SInt.ofInt 32 (-1))
  let t3 : Ptr ← Mem.load Ptr s_v
  let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt (0 : I32))
  let t5 : U8 ← Mem.load U8 t4
  let mut codepoint_1 : U32 := (UInt.toU 32 t5)
  let t6 : Ptr ← Mem.load Ptr s_v
  let t7 : Ptr ← Ptr.add t6 1 1
  Mem.store s_v t7
  let t8 : Ptr ← Ptr.add s_v 1 8
  let t9 : U64 ← Mem.load U64 t8
  let t10 : U64 := (t9 - 1)
  Mem.store t8 t10
  if (decide (codepoint_1 ≥ (SInt.toU 32 (128 : I32)))) then
    let t11 : I32 ← Misc.Bstr_c.bstr_parse_utf8_code_length fuel (UInt.toU 8 codepoint_1)
    let mut bytes_2 : I32 := t11
    if (decide (bytes_2 < (1 : I32))) then
      return (SInt.ofInt 32 (-1))
    let t12 : I32 ← SInt.shr (127 : I32) (SInt.toInt bytes_2)
    let t13 : U32 := (UInt.band codepoint_1 (SInt.toU 32 t12))
    codepoint_1 := t13
    let mut n_3 : I32 := (1 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (n_3 < bytes_2)) then break
      for _ in Once.mk do
        let t14 : Ptr ← Ptr.add s_v 1 8
        let t15 : U64 ← Mem.load U64 t14
        if (!(t15 != 0)) then
          return (SInt.ofInt 32 (-2))
        let t16 : Ptr ← Mem.load Ptr s_v
        let t17 : Ptr ← Ptr.add t16 1 (SInt.toInt (0 : I32))
        let t18 : U8 ← Mem.load U8 t17
        let mut tmp_4 : I32 := (UInt.toS 32 t18)
        if ((SInt.band tmp_4 (192 : I32)) != (128 : I32)) then
          return (SInt.ofInt 32 (-2))
        let t19 : U32 ← UInt.shl codepoint_1 (SInt.toInt (6 : I32))
        let t20 : U32 := (UInt.bor t19 (SInt.toU 32 (SInt.band tmp_4 (SInt.bnot (192 : I32)))))
        codepoint_1 := t20
        let t21 : Ptr ← Mem.load Ptr s_v
        let t22 : Ptr ← Ptr.add t21 1 1
        Mem.store s_v t22
        let t23 : Ptr ← Ptr.add s_v 1 8
        let t24 : U64 ← Mem.load U64 t23
        let t25 : U64 := (t24 - 1)
        Mem.store t23 t25
      let t26 : I32 := n_3
      let t27 : I32 ← SInt.add t26 1
      n_3 := t27
    if ((decide (codepoint_1 > (SInt.toU 32 (1114111 : I32)))) || ((decide (codepoint_1 ≥ (SInt.toU 32 (55296 : I32)))) && (decide (codepoint_1 ≤ (SInt.toU 32 (57343 : I32)))))) then
      return (SInt.ofInt 32 (-1))
    let mut t31 : I32 := default
    if (bytes_2 == (2 : I32)) then
      t31 := (128 : I32)
    else
      let t28 : I32 ← SInt.mul (5 : I32) bytes_2
      let t29 : I32 ← SInt.sub t28 (4 : I32)
      let t30 : I32 ← SInt.shl (1 : I32) (SInt.toInt t29)
      t31 := t30
    let mut min_5 : U32 := (SInt.toU 32 t31)
    if (decide (codepoint_1 < min_5)) then
      return (SInt.ofInt 32 (-3))
  return (UInt.toS 32 codepoint_1)

/-- C function `bstr_decode_utf8`, ../.mpv/misc/bstr.c:295.
-/
def bstr_decode_utf8 (fuel : Nat) (s : Agg) (out_next : Ptr) : M I32 := do
  let s_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg s_p s 8
    let mut out_next_v : Ptr := out_next
    let t1 : I32 ← Misc.Bstr_c.bstr_decode_partial_utf8 fuel s_p
    let mut res_1 : I32 := t1
    if ((decide (res_1 ≥ (0 : I32))) && (out_next_v != Ptr.null)) then
      let t2 : Agg ← Mem.loadAgg s_p 16 8
      Mem.storeAgg out_next_v t2 8
    return res_1
    : M I32)
  Mem.popFrame [s_p]
  pure result

end Common.Misc.Bstr_c
