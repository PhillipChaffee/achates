import Achates
import Misc.Statics
import Misc.Externals
import Misc.Common.Common_c
import Misc.Misc.Bstr_c
import Misc.Misc.Bstr_h
import Misc.Misc.Ctype_h
import Misc.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Misc.Misc.Bstr_c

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

/-- C function `bstr_lstrip`, ../.mpv/misc/bstr.c:113.
-/
def bstr_lstrip (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add str_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      let mut t6 : Bool := false
      if (t2 != 0) then
        let t3 : Ptr ← Mem.load Ptr str_p
        let t4 : U8 ← Mem.load U8 t3
        let t5 : I32 ← Misc.Ctype_h.mp_isspace fuel (UInt.toS 8 t4)
        t6 := (t5 != 0)
      if !t6 then break
      let t7 : Ptr ← Mem.load Ptr str_p
      let t8 : Ptr ← Ptr.add t7 1 1
      Mem.store str_p t8
      let t9 : Ptr ← Ptr.add str_p 1 8
      let t10 : U64 ← Mem.load U64 t9
      let t11 : U64 := (t10 - 1)
      Mem.store t9 t11
    let t12 : Agg ← Mem.loadAgg str_p 16 8
    return t12
    : M Agg)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_strip`, ../.mpv/misc/bstr.c:122.
-/
def bstr_strip (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Agg ← Misc.Bstr_c.bstr_lstrip fuel t1
    Mem.storeAgg str_p t2 8
    for _ in Fuel.mk fuel do
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      let mut t11 : Bool := false
      if (t4 != 0) then
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : Ptr ← Ptr.add str_p 1 8
        let t7 : U64 ← Mem.load U64 t6
        let t8 : Ptr ← Ptr.add t5 1 (UInt.toInt (t7 - (SInt.toU 64 (1 : I32))))
        let t9 : U8 ← Mem.load U8 t8
        let t10 : I32 ← Misc.Ctype_h.mp_isspace fuel (UInt.toS 8 t9)
        t11 := (t10 != 0)
      if !t11 then break
      let t12 : Ptr ← Ptr.add str_p 1 8
      let t13 : U64 ← Mem.load U64 t12
      let t14 : U64 := (t13 - 1)
      Mem.store t12 t14
    let t15 : Agg ← Mem.loadAgg str_p 16 8
    return t15
    : M Agg)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_split`, ../.mpv/misc/bstr.c:130.
-/
def bstr_split (fuel : Nat) (str : Agg) (sep : Ptr) (rest : Ptr) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let start_1 ← Mem.alloca 4 4
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut sep_v : Ptr := sep
    let mut rest_v : Ptr := rest
    Mem.undefine start_1 4
    let t1 : I32 := (0 : I32)
    Mem.store start_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 start_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 start_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr sep_v (UInt.toS 32 t8)
        if (!(t9 != Ptr.null)) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 start_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store start_1 t12
    let t13 : Agg ← Mem.loadAgg str_p 16 8
    let t14 : I32 ← Mem.load I32 start_1
    let t15 : Agg ← Misc.Bstr_h.bstr_cut fuel t13 t14
    Mem.storeAgg str_p t15 8
    let t16 : Agg ← Mem.loadAgg str_p 16 8
    let t17 : I32 ← Misc.Bstr_c.bstrcspn fuel t16 sep_v
    let mut v_end_2 : I32 := t17
    if (rest_v != Ptr.null) then
      let t18 : Agg ← Mem.loadAgg str_p 16 8
      let t19 : Agg ← Misc.Bstr_h.bstr_cut fuel t18 v_end_2
      Mem.storeAgg rest_v t19 8
    let t20 : Agg ← Mem.loadAgg str_p 16 8
    let t21 : Agg ← Misc.Bstr_c.bstr_splice fuel t20 (0 : I32) v_end_2
    return t21
    : M Agg)
  Mem.popFrame [str_p, start_1]
  pure result

/-- C function `bstr_split_tok`, ../.mpv/misc/bstr.c:147.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_split_tok (fuel : Nat) (str : Agg) (tok : Ptr) (out_left : Ptr) (out_right : Ptr) : M Bool := do
  let str_p ← Mem.alloca 16 8
  let bsep_1 ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg str_p str 8
    let mut tok_v : Ptr := tok
    let mut out_left_v : Ptr := out_left
    let mut out_right_v : Ptr := out_right
    let t1 : Agg ← Misc.Bstr_h.bstr0 fuel tok_v
    Mem.storeAgg bsep_1 t1 8
    let t2 : Agg ← Mem.loadAgg str_p 16 8
    let t3 : Agg ← Mem.loadAgg bsep_1 16 8
    let t4 : I32 ← Misc.Bstr_c.bstr_find fuel t2 t3
    let mut pos_2 : I32 := t4
    if (decide (pos_2 < (0 : I32))) then
      let t5 : Ptr ← Ptr.add str_p 1 8
      let t6 : U64 ← Mem.load U64 t5
      let t7 : I32 := (UInt.toS 32 t6)
      pos_2 := t7
    let t8 : Agg ← Mem.loadAgg str_p 16 8
    let t9 : Agg ← Misc.Bstr_c.bstr_splice fuel t8 (0 : I32) pos_2
    Mem.storeAgg out_left_v t9 8
    let t10 : Agg ← Mem.loadAgg str_p 16 8
    let t11 : Ptr ← Ptr.add bsep_1 1 8
    let t12 : U64 ← Mem.load U64 t11
    let t13 : Agg ← Misc.Bstr_h.bstr_cut fuel t10 (UInt.toS 32 ((SInt.toU 64 pos_2) + t12))
    Mem.storeAgg out_right_v t13 8
    let t14 : Ptr ← Ptr.add str_p 1 8
    let t15 : U64 ← Mem.load U64 t14
    return ((SInt.ofBool 32 ((SInt.toU 64 pos_2) != t15)) != 0)
    : M Bool)
  Mem.popFrame [str_p, bsep_1]
  pure result

/-- C function `bstrtoll`, ../.mpv/misc/bstr.c:175.
-/
def bstrtoll [Ext.strtoll] (fuel : Nat) (str : Agg) (rest : Ptr) (base : I32) : M I64 := do
  let str_p ← Mem.alloca 16 8
  let buf_1 ← Mem.alloca 51 1
  let endptr_3 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.storeAgg str_p str 8
    let mut rest_v : Ptr := rest
    let mut base_v : I32 := base
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Agg ← Misc.Bstr_c.bstr_lstrip fuel t1
    Mem.storeAgg str_p t2 8
    Mem.undefine buf_1 51
    let t3 : Ptr ← Ptr.add str_p 1 8
    let t4 : U64 ← Mem.load U64 t3
    let mut t7 : U64 := default
    if (decide (t4 > (SInt.toU 64 (50 : I32)))) then
      t7 := (SInt.toU 64 (50 : I32))
    else
      let t5 : Ptr ← Ptr.add str_p 1 8
      let t6 : U64 ← Mem.load U64 t5
      t7 := t6
    let mut len_2 : I32 := (UInt.toS 32 t7)
    let t8 : Ptr ← Mem.load Ptr str_p
    let t9 : Ptr ← Libc.memcpy buf_1 t8 (SInt.toU 64 len_2)
    let t10 : Ptr ← Ptr.add buf_1 1 (SInt.toInt len_2)
    let t11 : I8 := (SInt.toS 8 (0 : I32))
    Mem.store t10 t11
    Mem.undefine endptr_3 8
    let t12 : I64 ← Ext.strtoll.call buf_1 endptr_3 base_v
    let mut r_4 : I64 := t12
    if (rest_v != Ptr.null) then
      let t13 : Agg ← Mem.loadAgg str_p 16 8
      let t14 : Ptr ← Mem.load Ptr endptr_3
      let t15 : I64 ← Ptr.diff t14 buf_1 1
      let t16 : Agg ← Misc.Bstr_h.bstr_cut fuel t13 (SInt.toS 32 t15)
      Mem.storeAgg rest_v t16 8
    return r_4
    : M I64)
  Mem.popFrame [str_p, buf_1, endptr_3]
  pure result

/-- C function `bstrtod`, ../.mpv/misc/bstr.c:189.
-/
def bstrtod [Ext.strtod] (fuel : Nat) (str : Agg) (rest : Ptr) : M F64 := do
  let str_p ← Mem.alloca 16 8
  let buf_1 ← Mem.alloca 101 1
  let endptr_3 ← Mem.alloca 8 8
  let result : F64 ← (do
    Mem.storeAgg str_p str 8
    let mut rest_v : Ptr := rest
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Agg ← Misc.Bstr_c.bstr_lstrip fuel t1
    Mem.storeAgg str_p t2 8
    Mem.undefine buf_1 101
    let t3 : Ptr ← Ptr.add str_p 1 8
    let t4 : U64 ← Mem.load U64 t3
    let mut t7 : U64 := default
    if (decide (t4 > (SInt.toU 64 (100 : I32)))) then
      t7 := (SInt.toU 64 (100 : I32))
    else
      let t5 : Ptr ← Ptr.add str_p 1 8
      let t6 : U64 ← Mem.load U64 t5
      t7 := t6
    let mut len_2 : I32 := (UInt.toS 32 t7)
    let t8 : Ptr ← Mem.load Ptr str_p
    let t9 : Ptr ← Libc.memcpy buf_1 t8 (SInt.toU 64 len_2)
    let t10 : Ptr ← Ptr.add buf_1 1 (SInt.toInt len_2)
    let t11 : I8 := (SInt.toS 8 (0 : I32))
    Mem.store t10 t11
    Mem.undefine endptr_3 8
    let t12 : F64 ← Ext.strtod.call buf_1 endptr_3
    let mut r_4 : F64 := t12
    if (rest_v != Ptr.null) then
      let t13 : Agg ← Mem.loadAgg str_p 16 8
      let t14 : Ptr ← Mem.load Ptr endptr_3
      let t15 : I64 ← Ptr.diff t14 buf_1 1
      let t16 : Agg ← Misc.Bstr_h.bstr_cut fuel t13 (SInt.toS 32 t15)
      Mem.storeAgg rest_v t16 8
    return r_4
    : M F64)
  Mem.popFrame [str_p, buf_1, endptr_3]
  pure result

/-- C function `bstr_splitchar`, ../.mpv/misc/bstr.c:203.
-/
def bstr_splitchar (fuel : Nat) (str : Agg) (rest : Ptr) (c : I8) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut rest_v : Ptr := rest
    let mut c_v : I8 := c
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : I32 ← Misc.Bstr_c.bstrchr fuel t1 (SInt.toS 32 c_v)
    let mut pos_1 : I32 := t2
    if (decide (pos_1 < (0 : I32))) then
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      let t5 : I32 := (UInt.toS 32 t4)
      pos_1 := t5
    if (rest_v != Ptr.null) then
      let t6 : Agg ← Mem.loadAgg str_p 16 8
      let t7 : I32 ← SInt.add pos_1 (1 : I32)
      let t8 : Agg ← Misc.Bstr_h.bstr_cut fuel t6 t7
      Mem.storeAgg rest_v t8 8
    let t9 : Agg ← Mem.loadAgg str_p 16 8
    let t10 : I32 ← SInt.add pos_1 (1 : I32)
    let t11 : Agg ← Misc.Bstr_c.bstr_splice fuel t9 (0 : I32) t10
    return t11
    : M Agg)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_strip_linebreaks`, ../.mpv/misc/bstr.c:213.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_strip_linebreaks (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Bool ← Misc.Bstr_h.bstr_endswith0 fuel t1 Statics.str_19
    if t2 then
      let t3 : Agg ← Mem.loadAgg str_p 16 8
      let t4 : Ptr ← Ptr.add str_p 1 8
      let t5 : U64 ← Mem.load U64 t4
      let t6 : Agg ← Misc.Bstr_c.bstr_splice fuel t3 (0 : I32) (UInt.toS 32 (t5 - (SInt.toU 64 (2 : I32))))
      Mem.storeAgg str_p t6 8
    else
      let t7 : Agg ← Mem.loadAgg str_p 16 8
      let t8 : Bool ← Misc.Bstr_h.bstr_endswith0 fuel t7 Statics.str_20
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

/-- C function `bstr_eatstart`, ../.mpv/misc/bstr.c:223.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_eatstart (fuel : Nat) (s : Ptr) (v_prefix : Agg) : M Bool := do
  let v_prefix_p ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut s_v : Ptr := s
    Mem.storeAgg v_prefix_p v_prefix 8
    let t1 : Agg ← Mem.loadAgg s_v 16 8
    let t2 : Agg ← Mem.loadAgg v_prefix_p 16 8
    let t3 : Bool ← Misc.Bstr_h.bstr_startswith fuel t1 t2
    if (!t3) then
      return ((0 : I32) != 0)
    let t4 : Agg ← Mem.loadAgg s_v 16 8
    let t5 : Ptr ← Ptr.add v_prefix_p 1 8
    let t6 : U64 ← Mem.load U64 t5
    let t7 : Agg ← Misc.Bstr_h.bstr_cut fuel t4 (UInt.toS 32 t6)
    Mem.storeAgg s_v t7 8
    return ((1 : I32) != 0)
    : M Bool)
  Mem.popFrame [v_prefix_p]
  pure result

/-- C function `bstr_eatend`, ../.mpv/misc/bstr.c:231.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bstr_eatend (fuel : Nat) (s : Ptr) (v_prefix : Agg) : M Bool := do
  let v_prefix_p ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut s_v : Ptr := s
    Mem.storeAgg v_prefix_p v_prefix 8
    let t1 : Agg ← Mem.loadAgg s_v 16 8
    let t2 : Agg ← Mem.loadAgg v_prefix_p 16 8
    let t3 : Bool ← Misc.Bstr_h.bstr_endswith fuel t1 t2
    if (!t3) then
      return ((0 : I32) != 0)
    let t4 : Ptr ← Ptr.add s_v 1 8
    let t5 : U64 ← Mem.load U64 t4
    let t6 : Ptr ← Ptr.add v_prefix_p 1 8
    let t7 : U64 ← Mem.load U64 t6
    let t8 : U64 := (t5 - t7)
    Mem.store t4 t8
    return ((1 : I32) != 0)
    : M Bool)
  Mem.popFrame [v_prefix_p]
  pure result

/-- C function `bstr_lower`, ../.mpv/misc/bstr.c:239.
-/
def bstr_lower (fuel : Nat) (str : Agg) : M Unit := do
  let str_p ← Mem.alloca 16 8
  let result : Unit ← (do
    Mem.storeAgg str_p str 8
    let mut i_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add str_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      if !(decide ((SInt.toU 64 i_1) < t2)) then break
      for _ in Once.mk do
        let t3 : Ptr ← Mem.load Ptr str_p
        let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt i_1)
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : Ptr ← Ptr.add t5 1 (SInt.toInt i_1)
        let t7 : U8 ← Mem.load U8 t6
        let t8 : I8 ← Misc.Ctype_h.mp_tolower fuel (UInt.toS 8 t7)
        let t9 : U8 := (SInt.toU 8 t8)
        Mem.store t4 t9
      let t10 : I32 := i_1
      let t11 : I32 ← SInt.add t10 1
      i_1 := t11
    pure ()
    : M Unit)
  Mem.popFrame [str_p]
  pure result

/-- C function `bstr_sscanf`, ../.mpv/misc/bstr.c:245.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_sscanf [Ext.vsscanf] (fuel : Nat) (str : Agg) (format : Ptr) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let str_p ← Mem.alloca 16 8
  let va_2 ← Mem.alloca 24 8
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut format_v : Ptr := format
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Ptr ← Misc.Bstr_h.bstrdup0 fuel Ptr.null t1
    let mut ptr_1 : Ptr := t2
    Mem.undefine va_2 24
    VaList.start va_2 «va args» «va call»
    let t3 : I32 ← VaList.passing va_2 (Ext.vsscanf.call ptr_1 format_v va_2)
    let mut ret_3 : I32 := t3
    VaList.end va_2 «va call»
    Talloc.ta_free ptr_1
    return ret_3
    : M I32)
  Mem.popFrame [str_p, va_2]
  VaList.checkEnded «va call»
  VaList.leave «va args»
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

/-- C function `bstr_split_utf8`, ../.mpv/misc/bstr.c:303.
-/
def bstr_split_utf8 (fuel : Nat) (str : Agg) (out_next : Ptr) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let rest_1 ← Mem.alloca 16 8
  let cl3 ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut out_next_v : Ptr := out_next
    Mem.undefine rest_1 16
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : I32 ← Misc.Bstr_c.bstr_decode_utf8 fuel t1 rest_1
    let mut code_2 : I32 := t2
    if (decide (code_2 < (0 : I32))) then
      Mem.undefine cl3 16
      Mem.store cl3 Ptr.null
      let t4 : Ptr ← Ptr.add cl3 1 8
      Mem.zero t4 8
      let t5 : Agg ← Mem.loadAgg cl3 16 8
      return t5
    if (out_next_v != Ptr.null) then
      let t6 : Agg ← Mem.loadAgg rest_1 16 8
      Mem.storeAgg out_next_v t6 8
    let t7 : Agg ← Mem.loadAgg str_p 16 8
    let t8 : Ptr ← Ptr.add str_p 1 8
    let t9 : U64 ← Mem.load U64 t8
    let t10 : Ptr ← Ptr.add rest_1 1 8
    let t11 : U64 ← Mem.load U64 t10
    let t12 : Agg ← Misc.Bstr_c.bstr_splice fuel t7 (0 : I32) (UInt.toS 32 (t9 - t11))
    return t12
    : M Agg)
  Mem.popFrame [str_p, rest_1, cl3]
  pure result

/-- C function `bstr_validate_utf8`, ../.mpv/misc/bstr.c:314.
-/
def bstr_validate_utf8 (fuel : Nat) (s : Agg) : M I32 := do
  let s_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg s_p s 8
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add s_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      if !(t2 != 0) then break
      let t3 : Agg ← Mem.loadAgg s_p 16 8
      let t4 : I32 ← Misc.Bstr_c.bstr_decode_utf8 fuel t3 s_p
      if (decide (t4 < (0 : I32))) then
        let t5 : Ptr ← Mem.load Ptr s_p
        let t6 : Ptr ← Ptr.add t5 1 (SInt.toInt (0 : I32))
        let t7 : U8 ← Mem.load U8 t6
        let mut codepoint_1 : U32 := (UInt.toU 32 t7)
        let t8 : I32 ← Misc.Bstr_c.bstr_parse_utf8_code_length fuel (UInt.toU 8 codepoint_1)
        let mut bytes_2 : I32 := t8
        let mut t11 : Bool := false
        if (decide (bytes_2 > (1 : I32))) then
          let t9 : Ptr ← Ptr.add s_p 1 8
          let t10 : U64 ← Mem.load U64 t9
          t11 := (decide (t10 < (SInt.toU 64 (6 : I32))))
        if t11 then
          let mut n_3 : I32 := (1 : I32)
          for _ in Fuel.mk fuel do
            if !(decide (n_3 < bytes_2)) then break
            let mut j19 := false
            for _ in Once.mk do
              let t12 : Ptr ← Ptr.add s_p 1 8
              let t13 : U64 ← Mem.load U64 t12
              if (decide ((SInt.toU 64 n_3) ≥ t13)) then
                let t14 : Ptr ← Ptr.add s_p 1 8
                let t15 : U64 ← Mem.load U64 t14
                return (UInt.toS 32 (UInt.neg ((SInt.toU 64 bytes_2) - t15)))
              let t16 : Ptr ← Mem.load Ptr s_p
              let t17 : Ptr ← Ptr.add t16 1 (SInt.toInt n_3)
              let t18 : U8 ← Mem.load U8 t17
              let mut tmp_4 : I32 := (UInt.toS 32 t18)
              if ((SInt.band tmp_4 (192 : I32)) != (128 : I32)) then
                j19 := true
                break
            if j19 then break
            let t20 : I32 := n_3
            let t21 : I32 ← SInt.add t20 1
            n_3 := t21
        return (SInt.ofInt 32 (-8))
    return (0 : I32)
    : M I32)
  Mem.popFrame [s_p]
  pure result

/-- C function `bstr_sanitize_utf8_latin1`, ../.mpv/misc/bstr.c:339.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def bstr_sanitize_utf8_latin1 [Adjacency] [Ext.mp_append_utf8_bstr] (fuel : Nat) (talloc_ctx : Ptr) (s : Agg) : M Agg := do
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
        Ext.mp_append_utf8_bstr.call talloc_ctx_v new_1 (UInt.toU 32 t15)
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

/-- C function `bstr_case_endswith`, ../.mpv/misc/bstr.c:421.
-/
def bstr_case_endswith [Ext.strncasecmp] (fuel : Nat) (s : Agg) (suffix : Agg) : M Bool := do
  let s_p ← Mem.alloca 16 8
  let suffix_p ← Mem.alloca 16 8
  let v_end_1 ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg s_p s 8
    Mem.storeAgg suffix_p suffix 8
    let t1 : Agg ← Mem.loadAgg s_p 16 8
    let t2 : Ptr ← Ptr.add suffix_p 1 8
    let t3 : U64 ← Mem.load U64 t2
    let t4 : Agg ← Misc.Bstr_h.bstr_cut fuel t1 (UInt.toS 32 (UInt.neg t3))
    Mem.storeAgg v_end_1 t4 8
    let t5 : Ptr ← Ptr.add v_end_1 1 8
    let t6 : U64 ← Mem.load U64 t5
    let t7 : Ptr ← Ptr.add suffix_p 1 8
    let t8 : U64 ← Mem.load U64 t7
    let mut t12 : Bool := false
    if (t6 == t8) then
      let t9 : Agg ← Mem.loadAgg v_end_1 16 8
      let t10 : Agg ← Mem.loadAgg suffix_p 16 8
      let t11 : I32 ← Misc.Bstr_c.bstrcasecmp fuel t9 t10
      t12 := (t11 == (0 : I32))
    return ((SInt.ofBool 32 t12) != 0)
    : M Bool)
  Mem.popFrame [s_p, suffix_p, v_end_1]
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
    let t6 : Ptr ← Talloc.ta_dbg_set_loc t5 Statics.str_25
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

end Misc.Misc.Bstr_c
