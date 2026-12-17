import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_c.Part3
import Stream.Misc.Bstr_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Misc.Charset_conv_c

/-- C function `mp_charset_is_utf8`, ../.mpv/misc/charset_conv.c:41.
-/
def mp_charset_is_utf8 [Ext.strcasecmp] (fuel : Nat) (user_cp : Ptr) : M Bool := do
  let mut user_cp_v : Ptr := user_cp
  let mut t4 : Bool := false
  if (user_cp_v != Ptr.null) then
    let t1 : I32 ← Ext.strcasecmp.call user_cp_v Statics.str_325
    let mut t3 : Bool := true
    if !(t1 == (0 : I32)) then
      let t2 : I32 ← Ext.strcasecmp.call user_cp_v Statics.str_315
      t3 := (t2 == (0 : I32))
    t4 := t3
  return ((SInt.ofBool 32 t4) != 0)

/-- C function `ms_bom_guess`, ../.mpv/misc/charset_conv.c:57.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def ms_bom_guess (fuel : Nat) (buf : Agg) : M Ptr := do
  let buf_p ← Mem.alloca 16 8
  let result : Ptr ← (do
    Mem.storeAgg buf_p buf 8
    let mut n_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (n_1 < (3 : I32))) then break
      for _ in Once.mk do
        let t1 : Agg ← Mem.loadAgg buf_p 16 8
        let t2 : Ptr ← Ptr.add Statics.g_Misc_Charset_conv_c_utf_bom 8 (SInt.toInt n_1)
        let t3 : Ptr ← Mem.load Ptr t2
        let t4 : Bool ← Misc.Bstr_h.bstr_startswith0 fuel t1 t3
        if t4 then
          let t5 : Ptr ← Ptr.add Statics.g_Misc_Charset_conv_c_utf_enc 8 (SInt.toInt n_1)
          let t6 : Ptr ← Mem.load Ptr t5
          return t6
      let t7 : I32 := n_1
      let t8 : I32 ← SInt.add t7 1
      n_1 := t8
    return Ptr.null
    : M Ptr)
  Mem.popFrame [buf_p]
  pure result

/-- C function `mp_charset_guess`, ../.mpv/misc/charset_conv.c:101.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def mp_charset_guess [Ext.bstr_validate_utf8] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (talloc_ctx : Ptr) (log : Ptr) (buf : Agg) (user_cp : Ptr) (flags : I32) : M Ptr := do
  let buf_p ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut log_v : Ptr := log
    Mem.storeAgg buf_p buf 8
    let mut user_cp_v : Ptr := user_cp
    let mut flags_v : I32 := flags
    let t1 : Ptr ← Ptr.add user_cp_v 1 (SInt.toInt (0 : I32))
    let t2 : I8 ← Mem.load I8 t1
    if ((SInt.toS 32 t2) == (43 : I32)) then
      let t3 : Ptr ← Ptr.add user_cp_v 1 (SInt.toInt (1 : I32))
      Ext.mp_msg.call log_v (5 : I32) Statics.str_326 [(VArg.ptr "const char" t3)]
      let t4 : Ptr ← Ptr.add user_cp_v 1 (SInt.toInt (1 : I32))
      return t4
    let t5 : Agg ← Mem.loadAgg buf_p 16 8
    let t6 : Ptr ← Misc.Charset_conv_c.ms_bom_guess fuel t5
    let mut bom_cp_1 : Ptr := t6
    if (bom_cp_1 != Ptr.null) then
      Ext.mp_msg.call log_v (5 : I32) Statics.str_327 [(VArg.ptr "const char" bom_cp_1)]
      return bom_cp_1
    let t7 : Agg ← Mem.loadAgg buf_p 16 8
    let t8 : I32 ← Ext.bstr_validate_utf8.call t7
    let mut r_2 : I32 := t8
    if ((decide (r_2 ≥ (0 : I32))) || ((decide (r_2 > (SInt.ofInt 32 (-8)))) && ((SInt.band flags_v (2 : I32)) != 0))) then
      let t9 : I32 ← Libc.strcmp user_cp_v Statics.str_328
      let mut t11 : Bool := false
      if (t9 != (0 : I32)) then
        let t10 : Bool ← Misc.Charset_conv_c.mp_charset_is_utf8 fuel user_cp_v
        t11 := (!t10)
      if t11 then
        Ext.mp_msg.call log_v (5 : I32) Statics.str_329 []
      return Statics.str_315
    let mut res_3 : Ptr := Ptr.null
    let t12 : I32 ← Ext.strcasecmp.call user_cp_v Statics.str_328
    if (t12 == (0 : I32)) then
      if (!(res_3 != Ptr.null)) then
        Ext.mp_msg.call log_v (5 : I32) Statics.str_330 []
        let t13 : Ptr := Statics.str_331
        res_3 := t13
    else
      res_3 := user_cp_v
    Ext.mp_msg.call log_v (5 : I32) Statics.str_332 [(VArg.ptr "const char" res_3)]
    return res_3
    : M Ptr)
  Mem.popFrame [buf_p]
  pure result

/-- C function `mp_iconv_to_utf8`, ../.mpv/misc/charset_conv.c:150.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_iconv_to_utf8 [Adjacency] [Ext.av_log2] [Ext.mp_log2] (fuel : Nat) (log : Ptr) (buf : Agg) (cp : Ptr) (flags : I32) : M Agg := do
  let buf_p ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut log_v : Ptr := log
    Mem.storeAgg buf_p buf 8
    let mut cp_v : Ptr := cp
    let mut flags_v : I32 := flags
    if ((SInt.band flags_v (8 : I32)) != 0) then
      let t1 : Agg ← Mem.loadAgg buf_p 16 8
      return t1
    else
      let t2 : Agg ← Mem.loadAgg buf_p 16 8
      let t3 : Agg ← Misc.Bstr_c.bstr_sanitize_utf8_latin1 fuel Ptr.null t2
      return t3
    : M Agg)
  Mem.popFrame [buf_p]
  pure result

end Stream.Misc.Charset_conv_c
