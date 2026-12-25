import Achates
import Achates.Destructor
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
import Stream.Misc.Path_utils_c
import Stream.Stream.Stream_h
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_c

/-- C function `hex2dec`, ../.mpv/stream/stream.c:139.
-/
def hex2dec (fuel : Nat) (c : I8) : M I32 := do
  let mut c_v : I8 := c
  if ((decide ((SInt.toS 32 c_v) ≥ (48 : I32))) && (decide ((SInt.toS 32 c_v) ≤ (57 : I32)))) then
    let t1 : I32 ← SInt.sub (SInt.toS 32 c_v) (48 : I32)
    return t1
  if ((decide ((SInt.toS 32 c_v) ≥ (65 : I32))) && (decide ((SInt.toS 32 c_v) ≤ (70 : I32)))) then
    let t2 : I32 ← SInt.add (10 : I32) (SInt.toS 32 c_v)
    let t3 : I32 ← SInt.sub t2 (65 : I32)
    return t3
  if ((decide ((SInt.toS 32 c_v) ≥ (97 : I32))) && (decide ((SInt.toS 32 c_v) ≤ (102 : I32)))) then
    let t4 : I32 ← SInt.add (10 : I32) (SInt.toS 32 c_v)
    let t5 : I32 ← SInt.sub t4 (97 : I32)
    return t5
  return (SInt.ofInt 32 (-1))

/-- C function `mp_url_unescape_inplace`, ../.mpv/stream/stream.c:151.
-/
def mp_url_unescape_inplace (fuel : Nat) (url : Ptr) : M Unit := do
  let mut url_v : Ptr := url
  let t1 : U64 ← Libc.strlen url_v
  let mut len_1 : I32 := (UInt.toS 32 t1)
  let mut i_2 : I32 := (0 : I32)
  let mut o_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 ≤ len_1)) then break
    let t2 : Ptr ← Ptr.add url_v 1 (SInt.toInt i_2)
    let t3 : I8 ← Mem.load I8 t2
    let mut t5 : Bool := true
    if !((SInt.toS 32 t3) != (37 : I32)) then
      let t4 : I32 ← SInt.sub len_1 (3 : I32)
      t5 := (decide (i_2 > t4))
    if t5 then
      let t6 : I32 := o_3
      let t7 : I32 ← SInt.add t6 1
      o_3 := t7
      let t8 : Ptr ← Ptr.add url_v 1 (SInt.toInt t6)
      let t9 : I32 := i_2
      let t10 : I32 ← SInt.add t9 1
      i_2 := t10
      let t11 : Ptr ← Ptr.add url_v 1 (SInt.toInt t9)
      let t12 : I8 ← Mem.load I8 t11
      Mem.store t8 t12
      continue
    let t13 : I32 ← SInt.add i_2 (1 : I32)
    let t14 : Ptr ← Ptr.add url_v 1 (SInt.toInt t13)
    let t15 : I8 ← Mem.load I8 t14
    let t16 : I32 ← Stream.Stream_c.hex2dec fuel t15
    let mut msd_4 : I32 := t16
    let t17 : I32 ← SInt.add i_2 (2 : I32)
    let t18 : Ptr ← Ptr.add url_v 1 (SInt.toInt t17)
    let t19 : I8 ← Mem.load I8 t18
    let t20 : I32 ← Stream.Stream_c.hex2dec fuel t19
    let mut lsd_5 : I32 := t20
    if ((decide (msd_4 ≥ (0 : I32))) && (decide (lsd_5 ≥ (0 : I32)))) then
      let t21 : I32 := o_3
      let t22 : I32 ← SInt.add t21 1
      o_3 := t22
      let t23 : Ptr ← Ptr.add url_v 1 (SInt.toInt t21)
      let t24 : I32 ← SInt.mul (16 : I32) msd_4
      let t25 : I32 ← SInt.add t24 lsd_5
      let t26 : I8 := (SInt.toS 8 t25)
      Mem.store t23 t26
      let t27 : I32 ← SInt.add i_2 (3 : I32)
      i_2 := t27
    else
      let t28 : I32 := o_3
      let t29 : I32 ← SInt.add t28 1
      o_3 := t29
      let t30 : Ptr ← Ptr.add url_v 1 (SInt.toInt t28)
      let t31 : I32 := i_2
      let t32 : I32 ← SInt.add t31 1
      i_2 := t32
      let t33 : Ptr ← Ptr.add url_v 1 (SInt.toInt t31)
      let t34 : I8 ← Mem.load I8 t33
      Mem.store t30 t34
      let t35 : I32 := o_3
      let t36 : I32 ← SInt.add t35 1
      o_3 := t36
      let t37 : Ptr ← Ptr.add url_v 1 (SInt.toInt t35)
      let t38 : I32 := i_2
      let t39 : I32 ← SInt.add t38 1
      i_2 := t39
      let t40 : Ptr ← Ptr.add url_v 1 (SInt.toInt t38)
      let t41 : I8 ← Mem.load I8 t40
      Mem.store t37 t41
      let t42 : I32 := o_3
      let t43 : I32 ← SInt.add t42 1
      o_3 := t43
      let t44 : Ptr ← Ptr.add url_v 1 (SInt.toInt t42)
      let t45 : I32 := i_2
      let t46 : I32 ← SInt.add t45 1
      i_2 := t46
      let t47 : Ptr ← Ptr.add url_v 1 (SInt.toInt t45)
      let t48 : I8 ← Mem.load I8 t47
      Mem.store t44 t48
  pure ()

/-- C function `mp_url_unescape`, ../.mpv/stream/stream.c:173.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_url_unescape (fuel : Nat) (talloc_ctx : Ptr) (url : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut url_v : Ptr := url
  let t1 : Ptr ← Talloc.ta_xstrdup talloc_ctx_v url_v
  let mut unescaped_1 : Ptr := t1
  Stream.Stream_c.mp_url_unescape_inplace fuel unescaped_1
  return unescaped_1

/-- C function `mp_url_escape`, ../.mpv/stream/stream.c:195.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_url_escape (fuel : Nat) (talloc_ctx : Ptr) (url : Ptr) (ok : Ptr) : M Ptr := do
  let c_4 ← Mem.alloca 1 1
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut url_v : Ptr := url
    let mut ok_v : Ptr := ok
    let t1 : U64 ← Libc.strlen url_v
    let t2 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v ((t1 * (SInt.toU 64 (3 : I32))) + (SInt.toU 64 (1 : I32)))
    let t3 : Ptr ← Talloc.ta_dbg_set_loc t2 Statics.str_155
    let t4 : Ptr ← Ta.Ta_h.ta_oom_p fuel t3
    let mut rv_1 : Ptr := t4
    let mut out_2 : Ptr := rv_1
    let mut t7 : Bool := false
    if (ok_v != Ptr.null) then
      let t5 : Ptr ← Ptr.add ok_v 1 (SInt.toInt (0 : I32))
      let t6 : I8 ← Mem.load I8 t5
      t7 := ((SInt.toS 32 t6) == (126 : I32))
    let mut negate_3 : Bool := ((SInt.ofBool 32 t7) != 0)
    Mem.undefine c_4 1
    for _ in Fuel.mk fuel do
      let t8 : I8 ← Mem.load I8 url_v
      Mem.store c_4 t8
      if !(t8 != 0) then break
      for _ in Once.mk do
        let mut t18 : I32 := default
        if ((SInt.ofBool 32 negate_3) != 0) then
          let t9 : Ptr ← Ptr.add ok_v 1 (SInt.toInt (1 : I32))
          let t10 : I8 ← Mem.load I8 c_4
          let t11 : Ptr ← Libc.strchr t9 (SInt.toS 32 t10)
          t18 := (SInt.ofBool 32 (!(t11 != Ptr.null)))
        else
          let t12 : I8 ← Mem.load I8 c_4
          let t13 : Ptr ← Libc.strchr Statics.g_Stream_Stream_c_url_default_ok (SInt.toS 32 t12)
          let mut t17 : Bool := true
          if !(t13 != Ptr.null) then
            let mut t16 : Bool := false
            if (ok_v != Ptr.null) then
              let t14 : I8 ← Mem.load I8 c_4
              let t15 : Ptr ← Libc.strchr ok_v (SInt.toS 32 t14)
              t16 := (t15 != Ptr.null)
            t17 := t16
          t18 := (SInt.ofBool 32 t17)
        let mut as_is_5 : Bool := (t18 != 0)
        if as_is_5 then
          let t19 : Ptr := out_2
          let t20 : Ptr ← Ptr.add t19 1 1
          out_2 := t20
          let t21 : I8 ← Mem.load I8 c_4
          Mem.store t19 t21
        else
          let t22 : I8 ← Mem.load I8 c_4
          let mut v_6 : U8 := (SInt.toU 8 t22)
          let t23 : Ptr := out_2
          let t24 : Ptr ← Ptr.add t23 1 1
          out_2 := t24
          let t25 : I8 := (SInt.toS 8 (37 : I32))
          Mem.store t23 t25
          let t26 : Ptr := out_2
          let t27 : Ptr ← Ptr.add t26 1 1
          out_2 := t27
          let t28 : I32 ← SInt.div (UInt.toS 32 v_6) (16 : I32)
          let t29 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_hex_digits 1 (SInt.toInt t28)
          let t30 : I8 ← Mem.load I8 t29
          Mem.store t26 t30
          let t31 : Ptr := out_2
          let t32 : Ptr ← Ptr.add t31 1 1
          out_2 := t32
          let t33 : I32 ← SInt.rem (UInt.toS 32 v_6) (16 : I32)
          let t34 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_hex_digits 1 (SInt.toInt t33)
          let t35 : I8 ← Mem.load I8 t34
          Mem.store t31 t35
      let t36 : Ptr := url_v
      let t37 : Ptr ← Ptr.add t36 1 1
      url_v := t37
    let t38 : I8 := (SInt.toS 8 (0 : I32))
    Mem.store out_2 t38
    return rv_1
    : M Ptr)
  Mem.popFrame [c_4]
  pure result

/-- C function `match_proto`, ../.mpv/stream/stream.c:218.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def match_proto [Ext.strncasecmp] (fuel : Nat) (url : Ptr) (proto : Ptr) : M Ptr := do
  let mut url_v : Ptr := url
  let mut proto_v : Ptr := proto
  let t1 : U64 ← Libc.strlen proto_v
  let mut l_1 : I32 := (UInt.toS 32 t1)
  if (decide (l_1 > (0 : I32))) then
    let t2 : I32 ← Ext.strncasecmp.call url_v proto_v (SInt.toU 64 l_1)
    let mut t5 : Bool := false
    if (t2 == (0 : I32)) then
      let t3 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)
      let t4 : I32 ← Libc.strncmp Statics.str_156 t3 (SInt.toU 64 (3 : I32))
      t5 := (t4 == (0 : I32))
    if t5 then
      let t6 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)
      let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (3 : I32))
      return t7
  else
    let t8 : Agg ← Misc.Bstr_h.bstr0 fuel url_v
    let t9 : Bool ← Misc.Path_utils_c.mp_is_url fuel t8
    if (!t9) then
      return url_v
  return Ptr.null

/-- C function `check_origin`, ../.mpv/stream/stream.c:233.
-/
def check_origin (fuel : Nat) (src : I32) (new : I32) : M I32 := do
  let mut src_v : I32 := src
  let mut new_v : I32 := new
  let t1 := src_v
  let t6 : Nat := if t1 == (4 : I32) || t1 == (16 : I32) then 0 else if t1 == (8 : I32) then 1 else if t1 == (12 : I32) then 2 else 3
  for _ in Once.mk do
    if t6 ≤ 0 then
      return new_v
    if t6 ≤ 1 then
      let t7 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
      let mut t9 : Bool := true
      if !(new_v == t7) then
        let t8 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
        t9 := (new_v == t8)
      if t9 then
        return new_v
      break
    if t6 ≤ 2 then
      let t10 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
      if (new_v == t10) then
        return new_v
      break
  return (0 : I32)

/-- C function `ring_copy`, ../.mpv/stream/stream.c:259.
-/
def ring_copy (fuel : Nat) (s : Ptr) (dst : Ptr) (len : I32) (pos : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut dst_v : Ptr := dst
  let mut len_v : I32 := len
  let mut pos_v : I32 := pos
  let mut t1 : Unit := default
  if (decide (len_v ≥ (0 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_157 Statics.str_158 (SInt.toU 32 (261 : I32)) Statics.str_159
    t1 := ()
  let t2 : Ptr ← Ptr.add s_v 1 196
  let t3 : U32 ← Mem.load U32 t2
  let mut t6 : Bool := true
  if !(decide ((SInt.toU 32 pos_v) < t3)) then
    let t4 : Ptr ← Ptr.add s_v 1 204
    let t5 : U32 ← Mem.load U32 t4
    t6 := (decide ((SInt.toU 32 pos_v) > t5))
  if t6 then
    return (0 : I32)
  let mut copied_1 : I32 := (0 : I32)
  let t7 : Ptr ← Ptr.add s_v 1 204
  let t8 : U32 ← Mem.load U32 t7
  let mut t11 : U32 := default
  if (decide ((SInt.toU 32 len_v) > (t8 - (SInt.toU 32 pos_v)))) then
    let t9 : Ptr ← Ptr.add s_v 1 204
    let t10 : U32 ← Mem.load U32 t9
    t11 := (t10 - (SInt.toU 32 pos_v))
  else
    t11 := (SInt.toU 32 len_v)
  let t12 : I32 := (UInt.toS 32 t11)
  len_v := t12
  let mut t15 : Bool := false
  if (len_v != 0) then
    let t13 : Ptr ← Ptr.add s_v 1 208
    let t14 : U32 ← Mem.load U32 t13
    t15 := (decide ((SInt.toU 32 pos_v) ≤ t14))
  if t15 then
    let t16 : Ptr ← Ptr.add s_v 1 208
    let t17 : U32 ← Mem.load U32 t16
    let mut t20 : U32 := default
    if (decide ((SInt.toU 32 len_v) > ((t17 + (SInt.toU 32 (1 : I32))) - (SInt.toU 32 pos_v)))) then
      let t18 : Ptr ← Ptr.add s_v 1 208
      let t19 : U32 ← Mem.load U32 t18
      t20 := ((t19 + (SInt.toU 32 (1 : I32))) - (SInt.toU 32 pos_v))
    else
      t20 := (SInt.toU 32 len_v)
    let mut copy_2 : I32 := (UInt.toS 32 t20)
    let t21 : Ptr ← Ptr.add s_v 1 216
    let t22 : Ptr ← Mem.load Ptr t21
    let t23 : Ptr ← Ptr.add t22 1 (SInt.toInt pos_v)
    let t24 : Ptr ← Libc.memcpy dst_v t23 (SInt.toU 64 copy_2)
    let t25 : I32 ← SInt.add copied_1 copy_2
    copied_1 := t25
    let t26 : I32 ← SInt.sub len_v copy_2
    len_v := t26
    let t27 : I32 ← SInt.add pos_v copy_2
    pos_v := t27
  if (len_v != 0) then
    let t28 : Ptr ← Ptr.add dst_v 1 (SInt.toInt copied_1)
    let t29 : Ptr ← Ptr.add s_v 1 216
    let t30 : Ptr ← Mem.load Ptr t29
    let t31 : Ptr ← Ptr.add s_v 1 208
    let t32 : U32 ← Mem.load U32 t31
    let t33 : Ptr ← Ptr.add t30 1 (UInt.toInt (UInt.band (SInt.toU 32 pos_v) t32))
    let t34 : Ptr ← Libc.memcpy t28 t33 (SInt.toU 64 len_v)
    let t35 : I32 ← SInt.add copied_1 len_v
    copied_1 := t35
  return copied_1

/-- C function `stream_resize_buffer`, ../.mpv/stream/stream.c:292.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_resize_buffer [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (keep : I32) (new : I32) : M Bool := do
  let mut s_v : Ptr := s
  let mut keep_v : I32 := keep
  let mut new_v : I32 := new
  let t1 : Ptr ← Ptr.add s_v 1 204
  let t2 : U32 ← Mem.load U32 t1
  let t3 : Ptr ← Ptr.add s_v 1 200
  let t4 : U32 ← Mem.load U32 t3
  let mut t5 : Unit := default
  if (decide ((SInt.toU 32 keep_v) ≥ (t2 - t4))) then
    t5 := ()
  else
    Libc.«__assert_fail» Statics.str_160 Statics.str_158 (SInt.toU 32 (294 : I32)) Statics.str_161
    t5 := ()
  let mut t6 : Unit := default
  if (decide (keep_v ≤ new_v)) then
    t6 := ()
  else
    Libc.«__assert_fail» Statics.str_162 Statics.str_158 (SInt.toU 32 (295 : I32)) Statics.str_161
    t6 := ()
  let t7 : Ptr ← Ptr.add s_v 1 192
  let t8 : I32 ← Mem.load I32 t7
  let mut t11 : I32 := default
  if (decide (new_v > t8)) then
    t11 := new_v
  else
    let t9 : Ptr ← Ptr.add s_v 1 192
    let t10 : I32 ← Mem.load I32 t9
    t11 := t10
  new_v := t11
  let t12 : I32 ← SInt.mul (512 : I32) (1024 : I32)
  let t13 : I32 ← SInt.mul t12 (1024 : I32)
  let mut t16 : I32 := default
  if (decide (new_v > t13)) then
    let t14 : I32 ← SInt.mul (512 : I32) (1024 : I32)
    let t15 : I32 ← SInt.mul t14 (1024 : I32)
    t16 := t15
  else
    t16 := new_v
  new_v := t16
  let t17 : U32 ← Ext.mp_round_next_power_of_2.call (SInt.toU 32 new_v)
  let t18 : I32 := (UInt.toS 32 t17)
  new_v := t18
  let mut t19 : Unit := default
  if (decide (keep_v ≤ new_v)) then
    t19 := ()
  else
    Libc.«__assert_fail» Statics.str_162 Statics.str_158 (SInt.toU 32 (301 : I32)) Statics.str_161
    t19 := ()
  let t20 : Ptr ← Ptr.add s_v 1 208
  let t21 : U32 ← Mem.load U32 t20
  if ((SInt.toU 32 new_v) == (t21 + (SInt.toU 32 (1 : I32)))) then
    return ((1 : I32) != 0)
  let t22 : Ptr ← Ptr.add s_v 1 200
  let t23 : U32 ← Mem.load U32 t22
  let t24 : Ptr ← Ptr.add s_v 1 196
  let t25 : U32 ← Mem.load U32 t24
  let mut old_pos_1 : I32 := (UInt.toS 32 (t23 - t25))
  let t26 : Ptr ← Ptr.add s_v 1 204
  let t27 : U32 ← Mem.load U32 t26
  let t28 : Ptr ← Ptr.add s_v 1 196
  let t29 : U32 ← Mem.load U32 t28
  let mut old_used_len_2 : I32 := (UInt.toS 32 (t27 - t29))
  let mut t31 : I32 := default
  if (decide (old_used_len_2 > new_v)) then
    let t30 : I32 ← SInt.sub old_used_len_2 new_v
    t31 := t30
  else
    t31 := (0 : I32)
  let mut skip_3 : I32 := t31
  let t32 : Ptr ← Ptr.add s_v 1 152
  let t33 : Ptr ← Mem.load Ptr t32
  Ext.mp_msg.call t33 (6 : I32) Statics.str_163 [(VArg.sint "int" new_v), (VArg.sint "int" skip_3)]
  let t34 : Ptr ← Talloc.ta_alloc_size s_v (SInt.toU 64 new_v)
  let t35 : Ptr ← Talloc.ta_dbg_set_loc t34 Statics.str_164
  let mut nbuf_4 : Ptr := t35
  if (!(nbuf_4 != Ptr.null)) then
    return ((0 : I32) != 0)
  let mut new_len_5 : I32 := (0 : I32)
  let t36 : Ptr ← Ptr.add s_v 1 216
  let t37 : Ptr ← Mem.load Ptr t36
  if (t37 != Ptr.null) then
    let t38 : Ptr ← Ptr.add s_v 1 196
    let t39 : U32 ← Mem.load U32 t38
    let t40 : I32 ← Stream.Stream_c.ring_copy fuel s_v nbuf_4 new_v (UInt.toS 32 (t39 + (SInt.toU 32 skip_3)))
    new_len_5 := t40
  let t41 : I32 ← SInt.sub old_used_len_2 skip_3
  let mut t42 : Unit := default
  if (new_len_5 == t41) then
    t42 := ()
  else
    Libc.«__assert_fail» Statics.str_165 Statics.str_158 (SInt.toU 32 (319 : I32)) Statics.str_161
    t42 := ()
  let mut t43 : Unit := default
  if (decide (old_pos_1 ≥ skip_3)) then
    t43 := ()
  else
    Libc.«__assert_fail» Statics.str_166 Statics.str_158 (SInt.toU 32 (320 : I32)) Statics.str_161
    t43 := ()
  let t44 : I32 ← SInt.sub old_pos_1 skip_3
  let mut t45 : Unit := default
  if (decide (t44 ≤ new_len_5)) then
    t45 := ()
  else
    Libc.«__assert_fail» Statics.str_167 Statics.str_158 (SInt.toU 32 (321 : I32)) Statics.str_161
    t45 := ()
  let t46 : Ptr ← Ptr.add s_v 1 196
  let t47 : U32 := (SInt.toU 32 (0 : I32))
  Mem.store t46 t47
  let t48 : Ptr ← Ptr.add s_v 1 200
  let t49 : I32 ← SInt.sub old_pos_1 skip_3
  let t50 : U32 := (SInt.toU 32 t49)
  Mem.store t48 t50
  let t51 : Ptr ← Ptr.add s_v 1 204
  let t52 : U32 := (SInt.toU 32 new_len_5)
  Mem.store t51 t52
  let t53 : Ptr ← Ptr.add s_v 1 216
  let t54 : Ptr ← Mem.load Ptr t53
  Talloc.ta_free t54
  let t55 : Ptr ← Ptr.add s_v 1 216
  Mem.store t55 nbuf_4
  let t56 : Ptr ← Ptr.add s_v 1 208
  let t57 : I32 ← SInt.sub new_v (1 : I32)
  let t58 : U32 := (SInt.toU 32 t57)
  Mem.store t56 t58
  return ((1 : I32) != 0)

/-- C function `free_stream`, ../.mpv/stream/stream.c:814.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
-/
def free_stream [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  if (!(s_v != Ptr.null)) then
    return ()
  let t1 : Ptr ← Ptr.add s_v 1 48
  let t2 : Ptr ← Mem.load Ptr t1
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add s_v 1 48
    let t4 : Ptr ← Mem.load Ptr t3
    (match t4 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.s_close" => Ext.Stream_Stream_aes_ctr_c_s_close.call s_v
      | Ptr.fn "Stream.Stream_cb_c.s_close" => Ext.Stream_Stream_cb_c_s_close.call s_v
      | Ptr.fn "Stream.Stream_concat_c.s_close" => Ext.Stream_Stream_concat_c_s_close.call s_v
      | Ptr.fn "Stream.Stream_file_c.s_close" => Ext.Stream_Stream_file_c_s_close.call s_v
      | Ptr.fn "Stream.Stream_lavf_c.close_f" => Ext.Stream_Stream_lavf_c_close_f.call s_v
      | Ptr.fn "Stream.Stream_slice_c.s_close" => Ext.Stream_Stream_slice_c_s_close.call s_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«void(*)(struct_stream*)».call t4 s_v)
  Talloc.ta_free_run (fun d p => match d with
    | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Ext.Stream_Stream_aes_ctr_c_priv_destructor.call p
    | _ => unsupported "a destructor that no function of the selection sets on such a tree") s_v
  pure ()

/-- C function `stream_create_instance`, ../.mpv/stream/stream.c:334.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_create_instance [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (sinfo : Ptr) (args : Ptr) (ret : Ptr) : M I32 := do
  let mut sinfo_v : Ptr := sinfo
  let mut args_v : Ptr := args
  let mut ret_v : Ptr := ret
  let t1 : Ptr ← Ptr.add args_v 1 16
  let t2 : Ptr ← Mem.load Ptr t1
  let mut url_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add args_v 1 24
  let t4 : I32 ← Mem.load I32 t3
  let mut flags_2 : I32 := t4
  let t5 : Ptr := Ptr.null
  Mem.store ret_v t5
  let mut path_3 : Ptr := url_1
  let t6 : I32 ← SInt.shl (1 : I32) (SInt.toInt (5 : I32))
  if ((SInt.band flags_2 t6) != 0) then
    let t7 : Ptr ← Ptr.add sinfo_v 1 41
    let t8 : Bool ← Mem.load Bool t7
    if (!t8) then
      return (SInt.ofInt 32 (-2))
  else
    let t9 : Ptr ← Ptr.add sinfo_v 1 32
    let t10 : Ptr ← Mem.load Ptr t9
    let mut t14 : Ptr := default
    if (t10 != Ptr.null) then
      let t11 : Ptr ← Ptr.add sinfo_v 1 32
      let t12 : Ptr ← Mem.load Ptr t11
      let t13 : Ptr ← (match t12 with
        | Ptr.fn "Stream.Stream_lavf_c.get_safe_protocols" => Ext.Stream_Stream_lavf_c_get_safe_protocols.call
        | Ptr.fn "Stream.Stream_lavf_c.get_unsafe_protocols" => Ext.Stream_Stream_lavf_c_get_unsafe_protocols.call
        | Ptr.null => ub "call through a null pointer"
        | _ => Ext.«char**(*)(void)».call t12)
      t14 := t13
    else
      t14 := Ptr.null
    let mut get_protocols_4 : Ptr := t14
    let mut t17 : Ptr := default
    if (get_protocols_4 != Ptr.null) then
      t17 := get_protocols_4
    else
      let t15 : Ptr ← Ptr.add sinfo_v 1 24
      let t16 : Ptr ← Mem.load Ptr t15
      t17 := t16
    let mut protocols_5 : Ptr := t17
    let mut n_6 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let mut t20 : Bool := false
      if (protocols_5 != Ptr.null) then
        let t18 : Ptr ← Ptr.add protocols_5 8 (SInt.toInt n_6)
        let t19 : Ptr ← Mem.load Ptr t18
        t20 := (t19 != Ptr.null)
      if !t20 then break
      let mut j24 := false
      for _ in Once.mk do
        let t21 : Ptr ← Ptr.add protocols_5 8 (SInt.toInt n_6)
        let t22 : Ptr ← Mem.load Ptr t21
        let t23 : Ptr ← Stream.Stream_c.match_proto fuel url_1 t22
        path_3 := t23
        if (path_3 != Ptr.null) then
          j24 := true
          break
      if j24 then break
      let t25 : I32 := n_6
      let t26 : I32 ← SInt.add t25 1
      n_6 := t26
    Talloc.ta_free get_protocols_4
    if (!(path_3 != Ptr.null)) then
      return (SInt.ofInt 32 (-2))
  let t27 : Ptr ← Talloc.ta_zalloc_size Ptr.null (224 : U64)
  let t28 : Ptr ← Talloc.ta_dbg_set_loc t27 Statics.str_168
  let t29 : Ptr ← Ta.Ta_h.ta_oom_p fuel t28
  let mut s_7 : Ptr := t29
  let t30 : Ptr ← Ptr.add s_7 1 160
  let t31 : Ptr ← Mem.load Ptr args_v
  Mem.store t30 t31
  let t32 : Ptr ← Ptr.add s_7 1 160
  let t33 : Ptr ← Mem.load Ptr t32
  let t34 : Ptr ← Ext.mp_get_config_group.call s_7 t33 Statics.g_stream_conf
  let mut opts_8 : Ptr := t34
  let t35 : I32 ← SInt.shl (1 : I32) (SInt.toInt (1 : I32))
  if ((SInt.band flags_2 t35) != 0) then
    let t36 : Ptr ← Ptr.add s_7 1 152
    let t37 : Ptr ← Mem.load Ptr Statics.x_mp_null_log
    Mem.store t36 t37
  else
    let t38 : Ptr ← Ptr.add s_7 1 152
    let t39 : Ptr ← Ptr.add s_7 1 160
    let t40 : Ptr ← Mem.load Ptr t39
    let t41 : Ptr ← Mem.load Ptr t40
    let t42 : Ptr ← Mem.load Ptr sinfo_v
    let t43 : Ptr ← Ext.mp_log_new.call s_7 t41 t42
    Mem.store t38 t43
  Mem.store s_7 sinfo_v
  let t44 : Ptr ← Ptr.add s_7 1 145
  let t45 : Ptr ← Ptr.add args_v 1 32
  let t46 : Ptr ← Mem.load Ptr t45
  let t47 : Bool := ((SInt.ofBool 32 (!(t46 != Ptr.null))) != 0)
  let t48 : Nat ← Mem.storeBits t44 1 1 (if t47 then 1 else 0)
  let t49 : Ptr ← Ptr.add s_7 1 168
  let t50 : Ptr ← Ptr.add args_v 1 8
  let t51 : Ptr ← Mem.load Ptr t50
  Mem.store t49 t51
  let t52 : Ptr ← Ptr.add s_7 1 88
  let t53 : Ptr ← Talloc.ta_xstrdup s_7 url_1
  Mem.store t52 t53
  let t54 : Ptr ← Ptr.add s_7 1 96
  let t55 : Ptr ← Talloc.ta_xstrdup s_7 path_3
  Mem.store t54 t55
  let t56 : Ptr ← Ptr.add s_7 1 68
  let t57 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
  let t58 : I32 := (SInt.band flags_2 (SInt.bor (0 : I32) t57))
  Mem.store t56 t58
  let t59 : Ptr ← Ptr.add s_7 1 192
  let t60 : I64 ← Mem.load I64 opts_8
  let t61 : I32 := (SInt.toS 32 t60)
  Mem.store t59 t61
  let t62 : Ptr ← Ptr.add s_7 1 145
  let t63 : I32 ← SInt.shl (1 : I32) (SInt.toInt (7 : I32))
  let t64 : Bool := ((SInt.band flags_2 t63) != 0)
  let t65 : Nat ← Mem.storeBits t62 0 1 (if t64 then 1 else 0)
  let t66 : I32 ← SInt.shl (1 : I32) (SInt.toInt (6 : I32))
  if ((SInt.band flags_2 t66) != 0) then
    let t67 : Ptr ← Ptr.add s_7 1 152
    let t68 : Ptr ← Mem.load Ptr t67
    Ext.mp_msg_set_max_level.call t68 (2 : I32)
  let t69 : Ptr ← Ptr.add s_7 1 160
  let t70 : Ptr ← Mem.load Ptr t69
  let t71 : Ptr ← Ext.mp_get_config_group.call s_7 t70 Statics.x_demux_conf
  let mut demux_opts_9 : Ptr := t71
  let t72 : Ptr ← Ptr.add s_7 1 144
  let t73 : Ptr ← Ptr.add demux_opts_9 1 72
  let t74 : Bool ← Mem.load Bool t73
  let t75 : Nat ← Mem.storeBits t72 7 1 (if t74 then 1 else 0)
  Talloc.ta_free demux_opts_9
  let t76 : Ptr ← Ptr.add s_7 1 152
  let t77 : Ptr ← Mem.load Ptr t76
  Ext.mp_msg.call t77 (5 : I32) Statics.str_170 [(VArg.ptr "const char" url_1)]
  let t78 : U64 ← Libc.strlen url_1
  let t79 : I32 ← SInt.div (2147483647 : I32) (8 : I32)
  if (decide (t78 > (SInt.toU 64 t79))) then
    let t80 : Ptr ← Ptr.add s_7 1 152
    let t81 : Ptr ← Mem.load Ptr t80
    Ext.mp_msg.call t81 (1 : I32) Statics.str_171 []
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Ext.Stream_Stream_aes_ctr_c_priv_destructor.call p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") s_7
    return (0 : I32)
  let t82 : Ptr ← Ptr.add s_7 1 68
  let t83 : I32 ← Mem.load I32 t82
  let t84 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
  let mut t87 : Bool := false
  if ((SInt.band t83 t84) != 0) then
    let t85 : Ptr ← Ptr.add sinfo_v 1 40
    let t86 : Bool ← Mem.load Bool t85
    t87 := (!t86)
  if t87 then
    let t88 : Ptr ← Ptr.add s_7 1 152
    let t89 : Ptr ← Mem.load Ptr t88
    Ext.mp_msg.call t89 (6 : I32) Statics.str_172 []
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Ext.Stream_Stream_aes_ctr_c_priv_destructor.call p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") s_7
    return (SInt.ofInt 32 (-2))
  let t90 : Ptr ← Ptr.add s_7 1 72
  let t91 : I32 ← SInt.shl (7 : I32) (SInt.toInt (2 : I32))
  let t92 : I32 := (SInt.band flags_2 t91)
  Mem.store t90 t92
  let t93 : Ptr ← Ptr.add opts_8 1 8
  let t94 : Bool ← Mem.load Bool t93
  if t94 then
    let t95 : Ptr ← Ptr.add s_7 1 72
    let t96 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
    Mem.store t95 t96
  else
    let t97 : Ptr ← Ptr.add sinfo_v 1 44
    let t98 : I32 ← Mem.load I32 t97
    if (t98 != 0) then
      let t99 : Ptr ← Ptr.add s_7 1 72
      let t100 : Ptr ← Ptr.add s_7 1 72
      let t101 : I32 ← Mem.load I32 t100
      let t102 : Ptr ← Ptr.add sinfo_v 1 44
      let t103 : I32 ← Mem.load I32 t102
      let t104 : I32 ← Stream.Stream_c.check_origin fuel t101 t103
      Mem.store t99 t104
  let t105 : Ptr ← Ptr.add s_7 1 72
  let t106 : I32 ← Mem.load I32 t105
  if (!(t106 != 0)) then
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Ext.Stream_Stream_aes_ctr_c_priv_destructor.call p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") s_7
    return (SInt.ofInt 32 (-3))
  let mut r_10 : I32 := (SInt.ofInt 32 (-1))
  let t107 : Ptr ← Ptr.add sinfo_v 1 16
  let t108 : Ptr ← Mem.load Ptr t107
  if (t108 != Ptr.null) then
    let t109 : Ptr ← Ptr.add sinfo_v 1 16
    let t110 : Ptr ← Mem.load Ptr t109
    let t111 : I32 ← (match t110 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.open2" => Ext.Stream_Stream_aes_ctr_c_open2.call s_7 args_v
      | Ptr.fn "Stream.Stream_concat_c.open2" => Ext.Stream_Stream_concat_c_open2.call s_7 args_v
      | Ptr.fn "Stream.Stream_env_c.open2" => Ext.Stream_Stream_env_c_open2.call s_7 args_v
      | Ptr.fn "Stream.Stream_file_c.open_f" => Ext.Stream_Stream_file_c_open_f.call s_7 args_v
      | Ptr.fn "Stream.Stream_memory_c.open2" => Ext.Stream_Stream_memory_c_open2.call s_7 args_v
      | Ptr.fn "Stream.Stream_slice_c.open2" => Ext.Stream_Stream_slice_c_open2.call s_7 args_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)».call t110 s_7 args_v)
    r_10 := t111
  else
    let t112 : Ptr ← Ptr.add args_v 1 40
    let t113 : Ptr ← Mem.load Ptr t112
    if (!(t113 != Ptr.null)) then
      let t114 : Ptr ← Ptr.add sinfo_v 1 8
      let t115 : Ptr ← Mem.load Ptr t114
      let t116 : I32 ← (match t115 with
        | Ptr.fn "Stream.Stream_avdevice_c.open_f" => Ext.Stream_Stream_avdevice_c_open_f.call s_7
        | Ptr.fn "Stream.Stream_cb_c.open_cb" => Ext.Stream_Stream_cb_c_open_cb.call s_7
        | Ptr.fn "Stream.Stream_edl_c.s_open" => Ext.Stream_Stream_edl_c_s_open.call s_7
        | Ptr.fn "Stream.Stream_lavf_c.open_f" => Ext.Stream_Stream_lavf_c_open_f.call s_7
        | Ptr.fn "Stream.Stream_mf_c.mf_stream_open" => Ext.Stream_Stream_mf_c_mf_stream_open.call s_7
        | Ptr.fn "Stream.Stream_mpv_c.open_mpv" => Ext.Stream_Stream_mpv_c_open_mpv.call s_7
        | Ptr.fn "Stream.Stream_null_c.open_s" => Ext.Stream_Stream_null_c_open_s.call s_7
        | Ptr.null => ub "call through a null pointer"
        | _ => Ext.«int(*)(struct_stream*)».call t115 s_7)
      r_10 := t116
  if (r_10 != (1 : I32)) then
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Ext.Stream_Stream_aes_ctr_c_priv_destructor.call p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") s_7
    return r_10
  let t117 : Bool ← Stream.Stream_c.stream_resize_buffer fuel s_7 (0 : I32) (0 : I32)
  if (!t117) then
    Stream.Stream_c.free_stream fuel s_7
    return (0 : I32)
  let t118 : Ptr ← Ptr.add s_7 1 144
  let t119 : Nat ← Mem.loadBits t118 1 1
  let t120 : Ptr ← Ptr.add s_7 1 24
  let t121 : Ptr ← Mem.load Ptr t120
  let mut t122 : Unit := default
  if ((SInt.ofBool 32 (t119 != 0)) == (SInt.ofBool 32 (!(!(t121 != Ptr.null))))) then
    t122 := ()
  else
    Libc.«__assert_fail» Statics.str_173 Statics.str_158 (SInt.toU 32 (430 : I32)) Statics.str_174
    t122 := ()
  let t123 : Ptr ← Ptr.add s_7 1 112
  let t124 : Ptr ← Mem.load Ptr t123
  if (t124 != Ptr.null) then
    let t125 : Ptr ← Ptr.add s_7 1 152
    let t126 : Ptr ← Mem.load Ptr t125
    let t127 : Ptr ← Ptr.add s_7 1 112
    let t128 : Ptr ← Mem.load Ptr t127
    Ext.mp_msg.call t126 (5 : I32) Statics.str_175 [(VArg.ptr "char" t128)]
  let t129 : Ptr ← Ptr.add s_7 1 120
  let t130 : Ptr ← Mem.load Ptr t129
  if (t130 != Ptr.null) then
    let t131 : Ptr ← Ptr.add s_7 1 152
    let t132 : Ptr ← Mem.load Ptr t131
    let t133 : Ptr ← Ptr.add s_7 1 120
    let t134 : Ptr ← Mem.load Ptr t133
    Ext.mp_msg.call t132 (5 : I32) Statics.str_176 [(VArg.ptr "char" t134)]
  let t135 : Ptr ← Ptr.add s_7 1 152
  let t136 : Ptr ← Mem.load Ptr t135
  Ext.mp_msg.call t136 (6 : I32) Statics.str_177 []
  Mem.store ret_v s_7
  return (1 : I32)

/-- C function `stream_create_with_args`, ../.mpv/stream/stream.c:443.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_create_with_args [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (args : Ptr) (ret : Ptr) : M I32 := do
  let mut args_v : Ptr := args
  let mut ret_v : Ptr := ret
  let t1 : Ptr ← Ptr.add args_v 1 16
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t3 : Unit := default
  if (t2 != Ptr.null) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_178 Statics.str_158 (SInt.toU 32 (445 : I32)) Statics.str_179
    t3 := ()
  let mut r_1 : I32 := (SInt.ofInt 32 (-2))
  let t4 : Ptr := Ptr.null
  Mem.store ret_v t4
  let t5 : Ptr ← Ptr.add args_v 1 32
  let t6 : Ptr ← Mem.load Ptr t5
  if (t6 != Ptr.null) then
    let t7 : Ptr ← Ptr.add args_v 1 32
    let t8 : Ptr ← Mem.load Ptr t7
    let t9 : I32 ← Stream.Stream_c.stream_create_instance fuel t8 args_v ret_v
    r_1 := t9
  else
    let mut i_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t10 : U64 ← UInt.div (112 : U64) (8 : U64)
      if !(decide ((SInt.toU 64 i_2) < t10)) then break
      let mut j14 := false
      let mut j15 := false
      for _ in Once.mk do
        let t11 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_stream_list 8 (SInt.toInt i_2)
        let t12 : Ptr ← Mem.load Ptr t11
        let t13 : I32 ← Stream.Stream_c.stream_create_instance fuel t12 args_v ret_v
        r_1 := t13
        if (r_1 == (1 : I32)) then
          j14 := true
          break
        if ((r_1 == (SInt.ofInt 32 (-2))) || (r_1 == (SInt.ofInt 32 (-1)))) then
          break
        if (r_1 == (SInt.ofInt 32 (-3))) then
          break
        j15 := true
        break
      if j14 then break
      if j15 then break
      let t16 : I32 := i_2
      let t17 : I32 ← SInt.add t16 1
      i_2 := t17
  let t18 : Ptr ← Mem.load Ptr ret_v
  let mut t22 : Bool := false
  if (!(t18 != Ptr.null)) then
    let t19 : Ptr ← Ptr.add args_v 1 24
    let t20 : I32 ← Mem.load I32 t19
    let t21 : I32 ← SInt.shl (1 : I32) (SInt.toInt (1 : I32))
    t22 := (!((SInt.band t20 t21) != 0))
  let mut t26 : Bool := false
  if t22 then
    let t23 : Ptr ← Ptr.add args_v 1 8
    let t24 : Ptr ← Mem.load Ptr t23
    let t25 : Bool ← Ext.mp_cancel_test.call t24
    t26 := (!t25)
  if t26 then
    let t27 : Ptr ← Mem.load Ptr args_v
    let t28 : Ptr ← Mem.load Ptr t27
    let t29 : Ptr ← Ext.mp_log_new.call Ptr.null t28 Statics.str_180
    let mut log_3 : Ptr := t29
    if (r_1 == (SInt.ofInt 32 (-3))) then
      Ext.mp_msg.call log_3 (1 : I32) Statics.str_181 []
    else
      if ((r_1 == (SInt.ofInt 32 (-2))) || (r_1 == (SInt.ofInt 32 (-1)))) then
        let t30 : Ptr ← Ptr.add args_v 1 16
        let t31 : Ptr ← Mem.load Ptr t30
        Ext.mp_msg.call log_3 (1 : I32) Statics.str_182 [(VArg.ptr "const char" t31)]
        Ext.mp_msg.call log_3 (1 : I32) Statics.str_183 []
      else
        let t32 : Ptr ← Ptr.add args_v 1 16
        let t33 : Ptr ← Mem.load Ptr t32
        Ext.mp_msg.call log_3 (1 : I32) Statics.str_184 [(VArg.ptr "const char" t33)]
    Talloc.ta_free log_3
  return r_1

/-- C function `stream_create`, ../.mpv/stream/stream.c:487.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_create [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (url : Ptr) (flags : I32) (c : Ptr) (global : Ptr) : M Ptr := do
  let args_1 ← Mem.alloca 48 8
  let s_2 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut url_v : Ptr := url
    let mut flags_v : I32 := flags
    let mut c_v : Ptr := c
    let mut global_v : Ptr := global
    Mem.store args_1 global_v
    let t1 : Ptr ← Ptr.add args_1 1 8
    Mem.store t1 c_v
    let t2 : Ptr ← Ptr.add args_1 1 16
    Mem.store t2 url_v
    let t3 : Ptr ← Ptr.add args_1 1 24
    Mem.store t3 flags_v
    let t4 : Ptr ← Ptr.add args_1 1 32
    Mem.zero t4 8
    let t5 : Ptr ← Ptr.add args_1 1 40
    Mem.zero t5 8
    Mem.undefine s_2 8
    let t6 : I32 ← Stream.Stream_c.stream_create_with_args fuel args_1 s_2
    let t7 : Ptr ← Mem.load Ptr s_2
    return t7
    : M Ptr)
  Mem.popFrame [args_1, s_2]
  pure result

/-- C function `open_output_stream`, ../.mpv/stream/stream.c:501.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open_output_stream [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (filename : Ptr) (global : Ptr) : M Ptr := do
  let mut filename_v : Ptr := filename
  let mut global_v : Ptr := global
  let t1 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
  let t2 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
  let t3 : Ptr ← Stream.Stream_c.stream_create fuel filename_v (SInt.bor t1 t2) Ptr.null global_v
  let mut s_1 : Ptr := t3
  let mut t6 : Bool := false
  if (s_1 != Ptr.null) then
    let t4 : Ptr ← Ptr.add s_1 1 144
    let t5 : Nat ← Mem.loadBits t4 5 1
    t6 := ((SInt.ofBool 32 (t5 != 0)) != 0)
  if t6 then
    Stream.Stream_c.free_stream fuel s_1
    let t7 : Ptr := Ptr.null
    s_1 := t7
  return s_1

/-- C function `stream_read_unbuffered`, ../.mpv/stream/stream.c:516.
-/
def stream_read_unbuffered [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] (fuel : Nat) (s : Ptr) (buf : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buf_v : Ptr := buf
  let mut len_v : I32 := len
  let mut t1 : Unit := default
  if (decide (len_v ≥ (0 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_157 Statics.str_158 (SInt.toU 32 (518 : I32)) Statics.str_185
    t1 := ()
  if (decide (len_v ≤ (0 : I32))) then
    return (0 : I32)
  let mut res_1 : I32 := (0 : I32)
  let t2 : Ptr ← Ptr.add s_v 1 8
  let t3 : Ptr ← Mem.load Ptr t2
  let mut t7 : Bool := false
  if (t3 != Ptr.null) then
    let t4 : Ptr ← Ptr.add s_v 1 168
    let t5 : Ptr ← Mem.load Ptr t4
    let t6 : Bool ← Ext.mp_cancel_test.call t5
    t7 := (!t6)
  if t7 then
    let t8 : Ptr ← Ptr.add s_v 1 8
    let t9 : Ptr ← Mem.load Ptr t8
    let t10 : I32 ← (match t9 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.fill_buffer" => Ext.Stream_Stream_aes_ctr_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_bstr_c.bs_fill_buffer" => Ext.Stream_Stream_bstr_c_bs_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_cb_c.fill_buffer" => Ext.Stream_Stream_cb_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_concat_c.fill_buffer" => Ext.Stream_Stream_concat_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_file_c.fill_buffer" => Ext.Stream_Stream_file_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_file_c.write_buffer" => Ext.Stream_Stream_file_c_write_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_lavf_c.fill_buffer" => Ext.Stream_Stream_lavf_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_lavf_c.write_buffer" => Ext.Stream_Stream_lavf_c_write_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_slice_c.fill_buffer" => Ext.Stream_Stream_slice_c_fill_buffer.call s_v buf_v len_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_stream*,void*,int)».call t9 s_v buf_v len_v)
    res_1 := t10
  if (decide (res_1 ≤ (0 : I32))) then
    let t11 : Ptr ← Ptr.add s_v 1 64
    let t12 : I32 := (1 : I32)
    Mem.store t11 t12
    return (0 : I32)
  let mut t13 : Unit := default
  if (decide (res_1 ≤ len_v)) then
    t13 := ()
  else
    Libc.«__assert_fail» Statics.str_186 Statics.str_158 (SInt.toU 32 (530 : I32)) Statics.str_185
    t13 := ()
  let t14 : Ptr ← Ptr.add s_v 1 64
  let t15 : I32 := (0 : I32)
  Mem.store t14 t15
  let t16 : Ptr ← Ptr.add s_v 1 56
  let t17 : I64 ← Mem.load I64 t16
  let t18 : I64 ← SInt.add t17 (SInt.toS 64 res_1)
  Mem.store t16 t18
  let t19 : Ptr ← Ptr.add s_v 1 176
  let t20 : U64 ← Mem.load U64 t19
  let t21 : U64 := (t20 + (SInt.toU 64 res_1))
  Mem.store t19 t21
  return res_1

/-- C function `stream_read_more`, ../.mpv/stream/stream.c:542.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_more [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (forward : I32) : M Bool := do
  let mut s_v : Ptr := s
  let mut forward_v : I32 := forward
  let mut t1 : Unit := default
  if (decide (forward_v ≥ (0 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_187 Statics.str_158 (SInt.toU 32 (544 : I32)) Statics.str_188
    t1 := ()
  let t2 : Ptr ← Ptr.add s_v 1 204
  let t3 : U32 ← Mem.load U32 t2
  let t4 : Ptr ← Ptr.add s_v 1 200
  let t5 : U32 ← Mem.load U32 t4
  let mut forward_avail_1 : I32 := (UInt.toS 32 (t3 - t5))
  if (decide (forward_avail_1 ≥ forward_v)) then
    return ((0 : I32) != 0)
  let t6 : Ptr ← Ptr.add s_v 1 192
  let t7 : I32 ← Mem.load I32 t6
  let t8 : I32 ← SInt.div t7 (2 : I32)
  let mut t12 : I32 := default
  if (decide (forward_v > t8)) then
    t12 := forward_v
  else
    let t9 : Ptr ← Ptr.add s_v 1 192
    let t10 : I32 ← Mem.load I32 t9
    let t11 : I32 ← SInt.div t10 (2 : I32)
    t12 := t11
  forward_v := t12
  let mut t13 : Unit := default
  if (decide (forward_avail_1 < forward_v)) then
    t13 := ()
  else
    Libc.«__assert_fail» Statics.str_189 Statics.str_158 (SInt.toU 32 (552 : I32)) Statics.str_188
    t13 := ()
  let t14 : Ptr ← Ptr.add s_v 1 200
  let t15 : U32 ← Mem.load U32 t14
  let t16 : Ptr ← Ptr.add s_v 1 196
  let t17 : U32 ← Mem.load U32 t16
  let t18 : Ptr ← Ptr.add s_v 1 192
  let t19 : I32 ← Mem.load I32 t18
  let t20 : I32 ← SInt.div t19 (2 : I32)
  let mut t28 : U32 := default
  if (decide ((t15 - t17) > (SInt.toU 32 t20))) then
    let t21 : Ptr ← Ptr.add s_v 1 192
    let t22 : I32 ← Mem.load I32 t21
    let t23 : I32 ← SInt.div t22 (2 : I32)
    t28 := (SInt.toU 32 t23)
  else
    let t24 : Ptr ← Ptr.add s_v 1 200
    let t25 : U32 ← Mem.load U32 t24
    let t26 : Ptr ← Ptr.add s_v 1 196
    let t27 : U32 ← Mem.load U32 t26
    t28 := (t25 - t27)
  let mut buf_old_2 : I32 := (UInt.toS 32 t28)
  let t29 : I32 ← SInt.add buf_old_2 forward_v
  let t30 : Ptr ← Ptr.add s_v 1 208
  let t31 : U32 ← Mem.load U32 t30
  let mut t35 : U32 := default
  if (decide ((SInt.toU 32 t29) > (t31 + (SInt.toU 32 (1 : I32))))) then
    let t32 : I32 ← SInt.add buf_old_2 forward_v
    t35 := (SInt.toU 32 t32)
  else
    let t33 : Ptr ← Ptr.add s_v 1 208
    let t34 : U32 ← Mem.load U32 t33
    t35 := (t34 + (SInt.toU 32 (1 : I32)))
  let mut new_size_3 : I32 := (UInt.toS 32 t35)
  let t36 : I32 ← SInt.add buf_old_2 forward_avail_1
  let t37 : Bool ← Stream.Stream_c.stream_resize_buffer fuel s_v t36 new_size_3
  if (!t37) then
    return ((0 : I32) != 0)
  let t38 : Ptr ← Ptr.add s_v 1 208
  let t39 : U32 ← Mem.load U32 t38
  let mut buf_alloc_4 : I32 := (UInt.toS 32 (t39 + (SInt.toU 32 (1 : I32))))
  let t40 : Ptr ← Ptr.add s_v 1 196
  let t41 : U32 ← Mem.load U32 t40
  let t42 : Ptr ← Ptr.add s_v 1 200
  let t43 : U32 ← Mem.load U32 t42
  let mut t44 : Unit := default
  if (decide (t41 ≤ t43)) then
    t44 := ()
  else
    Libc.«__assert_fail» Statics.str_190 Statics.str_158 (SInt.toU 32 (567 : I32)) Statics.str_188
    t44 := ()
  let t45 : Ptr ← Ptr.add s_v 1 200
  let t46 : U32 ← Mem.load U32 t45
  let t47 : Ptr ← Ptr.add s_v 1 204
  let t48 : U32 ← Mem.load U32 t47
  let mut t49 : Unit := default
  if (decide (t46 ≤ t48)) then
    t49 := ()
  else
    Libc.«__assert_fail» Statics.str_191 Statics.str_158 (SInt.toU 32 (568 : I32)) Statics.str_188
    t49 := ()
  let t50 : Ptr ← Ptr.add s_v 1 200
  let t51 : U32 ← Mem.load U32 t50
  let t52 : I32 ← SInt.mul buf_alloc_4 (2 : I32)
  let mut t53 : Unit := default
  if (decide (t51 < (SInt.toU 32 t52))) then
    t53 := ()
  else
    Libc.«__assert_fail» Statics.str_192 Statics.str_158 (SInt.toU 32 (569 : I32)) Statics.str_188
    t53 := ()
  let t54 : Ptr ← Ptr.add s_v 1 204
  let t55 : U32 ← Mem.load U32 t54
  let t56 : I32 ← SInt.mul buf_alloc_4 (2 : I32)
  let mut t57 : Unit := default
  if (decide (t55 < (SInt.toU 32 t56))) then
    t57 := ()
  else
    Libc.«__assert_fail» Statics.str_193 Statics.str_158 (SInt.toU 32 (570 : I32)) Statics.str_188
    t57 := ()
  let t58 : Ptr ← Ptr.add s_v 1 196
  let t59 : U32 ← Mem.load U32 t58
  let mut t60 : Unit := default
  if (decide (t59 < (SInt.toU 32 buf_alloc_4))) then
    t60 := ()
  else
    Libc.«__assert_fail» Statics.str_194 Statics.str_158 (SInt.toU 32 (571 : I32)) Statics.str_188
    t60 := ()
  let t61 : I32 ← SInt.add buf_old_2 forward_avail_1
  let t62 : I32 ← SInt.sub buf_alloc_4 t61
  let mut read_5 : I32 := t62
  let t63 : Ptr ← Ptr.add s_v 1 204
  let t64 : U32 ← Mem.load U32 t63
  let t65 : Ptr ← Ptr.add s_v 1 208
  let t66 : U32 ← Mem.load U32 t65
  let mut pos_6 : I32 := (UInt.toS 32 (UInt.band t64 t66))
  let t67 : I32 ← SInt.sub buf_alloc_4 pos_6
  let mut t69 : I32 := default
  if (decide (read_5 > t67)) then
    let t68 : I32 ← SInt.sub buf_alloc_4 pos_6
    t69 := t68
  else
    t69 := read_5
  read_5 := t69
  let t70 : Ptr ← Ptr.add s_v 1 216
  let t71 : Ptr ← Mem.load Ptr t70
  let t72 : Ptr ← Ptr.add t71 1 (SInt.toInt pos_6)
  let t73 : I32 ← Stream.Stream_c.stream_read_unbuffered fuel s_v t72 read_5
  read_5 := t73
  let t74 : Ptr ← Ptr.add s_v 1 204
  let t75 : U32 ← Mem.load U32 t74
  let t76 : U32 := (t75 + (SInt.toU 32 read_5))
  Mem.store t74 t76
  let t77 : Ptr ← Ptr.add s_v 1 204
  let t78 : U32 ← Mem.load U32 t77
  let t79 : Ptr ← Ptr.add s_v 1 196
  let t80 : U32 ← Mem.load U32 t79
  if (decide ((t78 - t80) ≥ (SInt.toU 32 buf_alloc_4))) then
    let t81 : Ptr ← Ptr.add s_v 1 204
    let t82 : U32 ← Mem.load U32 t81
    let mut t83 : Unit := default
    if (decide (t82 ≥ (SInt.toU 32 buf_alloc_4))) then
      t83 := ()
    else
      Libc.«__assert_fail» Statics.str_195 Statics.str_158 (SInt.toU 32 (590 : I32)) Statics.str_188
      t83 := ()
    let t84 : Ptr ← Ptr.add s_v 1 196
    let t85 : Ptr ← Ptr.add s_v 1 204
    let t86 : U32 ← Mem.load U32 t85
    let t87 : U32 := (t86 - (SInt.toU 32 buf_alloc_4))
    Mem.store t84 t87
    let t88 : Ptr ← Ptr.add s_v 1 196
    let t89 : U32 ← Mem.load U32 t88
    let t90 : Ptr ← Ptr.add s_v 1 200
    let t91 : U32 ← Mem.load U32 t90
    let mut t92 : Unit := default
    if (decide (t89 ≤ t91)) then
      t92 := ()
    else
      Libc.«__assert_fail» Statics.str_190 Statics.str_158 (SInt.toU 32 (594 : I32)) Statics.str_188
      t92 := ()
    let t93 : Ptr ← Ptr.add s_v 1 200
    let t94 : U32 ← Mem.load U32 t93
    let t95 : Ptr ← Ptr.add s_v 1 204
    let t96 : U32 ← Mem.load U32 t95
    let mut t97 : Unit := default
    if (decide (t94 ≤ t96)) then
      t97 := ()
    else
      Libc.«__assert_fail» Statics.str_191 Statics.str_158 (SInt.toU 32 (595 : I32)) Statics.str_188
      t97 := ()
    let t98 : Ptr ← Ptr.add s_v 1 196
    let t99 : U32 ← Mem.load U32 t98
    if (decide (t99 ≥ (SInt.toU 32 buf_alloc_4))) then
      let t100 : Ptr ← Ptr.add s_v 1 196
      let t101 : U32 ← Mem.load U32 t100
      let t102 : U32 := (t101 - (SInt.toU 32 buf_alloc_4))
      Mem.store t100 t102
      let t103 : Ptr ← Ptr.add s_v 1 200
      let t104 : U32 ← Mem.load U32 t103
      let t105 : U32 := (t104 - (SInt.toU 32 buf_alloc_4))
      Mem.store t103 t105
      let t106 : Ptr ← Ptr.add s_v 1 204
      let t107 : U32 ← Mem.load U32 t106
      let t108 : U32 := (t107 - (SInt.toU 32 buf_alloc_4))
      Mem.store t106 t108
  let t109 : Ptr ← Ptr.add s_v 1 200
  let t110 : U32 ← Mem.load U32 t109
  let t111 : Ptr ← Ptr.add s_v 1 196
  let t112 : U32 ← Mem.load U32 t111
  let mut t113 : Unit := default
  if (decide ((t110 - t112) ≥ (SInt.toU 32 buf_old_2))) then
    t113 := ()
  else
    Libc.«__assert_fail» Statics.str_196 Statics.str_158 (SInt.toU 32 (605 : I32)) Statics.str_188
    t113 := ()
  let t114 : Ptr ← Ptr.add s_v 1 200
  let t115 : U32 ← Mem.load U32 t114
  let t116 : Ptr ← Ptr.add s_v 1 204
  let t117 : U32 ← Mem.load U32 t116
  if (decide (t115 < t117)) then
    let t118 : Ptr ← Ptr.add s_v 1 64
    let t119 : I32 := (0 : I32)
    Mem.store t118 t119
  return ((SInt.ofBool 32 (!(!(read_5 != 0)))) != 0)

/-- C function `stream_drop_buffers`, ../.mpv/stream/stream.c:707.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_drop_buffers [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 56
  let t2 : I64 ← Stream.Stream_h.stream_tell fuel s_v
  Mem.store t1 t2
  let t3 : Ptr ← Ptr.add s_v 1 196
  let t4 : Ptr ← Ptr.add s_v 1 200
  let t5 : Ptr ← Ptr.add s_v 1 204
  let t6 : U32 := (SInt.toU 32 (0 : I32))
  Mem.store t5 t6
  Mem.store t4 t6
  Mem.store t3 t6
  let t7 : Ptr ← Ptr.add s_v 1 64
  let t8 : I32 := (0 : I32)
  Mem.store t7 t8
  let t9 : Bool ← Stream.Stream_c.stream_resize_buffer fuel s_v (0 : I32) (0 : I32)
  pure ()

/-- C function `stream_read_partial`, ../.mpv/stream/stream.c:615.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_partial [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buf : Ptr) (buf_size : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buf_v : Ptr := buf
  let mut buf_size_v : I32 := buf_size
  let t1 : Ptr ← Ptr.add s_v 1 200
  let t2 : U32 ← Mem.load U32 t1
  let t3 : Ptr ← Ptr.add s_v 1 204
  let t4 : U32 ← Mem.load U32 t3
  let mut t5 : Unit := default
  if (decide (t2 ≤ t4)) then
    t5 := ()
  else
    Libc.«__assert_fail» Statics.str_191 Statics.str_158 (SInt.toU 32 (617 : I32)) Statics.str_197
    t5 := ()
  let mut t6 : Unit := default
  if (decide (buf_size_v ≥ (0 : I32))) then
    t6 := ()
  else
    Libc.«__assert_fail» Statics.str_198 Statics.str_158 (SInt.toU 32 (618 : I32)) Statics.str_197
    t6 := ()
  let t7 : Ptr ← Ptr.add s_v 1 200
  let t8 : U32 ← Mem.load U32 t7
  let t9 : Ptr ← Ptr.add s_v 1 204
  let t10 : U32 ← Mem.load U32 t9
  if ((t8 == t10) && (decide (buf_size_v > (0 : I32)))) then
    let t11 : Ptr ← Ptr.add s_v 1 208
    let t12 : U32 ← Mem.load U32 t11
    let t13 : U32 ← UInt.div (t12 + (SInt.toU 32 (1 : I32))) (SInt.toU 32 (2 : I32))
    if (decide ((SInt.toU 32 buf_size_v) > t13)) then
      Stream.Stream_c.stream_drop_buffers fuel s_v
      let t14 : I32 ← Stream.Stream_c.stream_read_unbuffered fuel s_v buf_v buf_size_v
      return t14
    let t15 : Bool ← Stream.Stream_c.stream_read_more fuel s_v (1 : I32)
    pure ()
  let t16 : Ptr ← Ptr.add s_v 1 200
  let t17 : U32 ← Mem.load U32 t16
  let t18 : I32 ← Stream.Stream_c.ring_copy fuel s_v buf_v buf_size_v (UInt.toS 32 t17)
  let mut res_1 : I32 := t18
  let t19 : Ptr ← Ptr.add s_v 1 200
  let t20 : U32 ← Mem.load U32 t19
  let t21 : U32 := (t20 + (SInt.toU 32 res_1))
  Mem.store t19 t21
  return res_1

/-- C function `stream_read_char_fallback`, ../.mpv/stream/stream.c:633.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_char_fallback [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) : M I32 := do
  let c_1 ← Mem.alloca 1 1
  let result : I32 ← (do
    let mut s_v : Ptr := s
    Mem.undefine c_1 1
    let t1 : I32 ← Stream.Stream_c.stream_read_partial fuel s_v c_1 (1 : I32)
    let mut t3 : I32 := default
    if (t1 != 0) then
      let t2 : U8 ← Mem.load U8 c_1
      t3 := (UInt.toS 32 t2)
    else
      t3 := (SInt.ofInt 32 (-256))
    return t3
    : M I32)
  Mem.popFrame [c_1]
  pure result

/-- C function `stream_read`, ../.mpv/stream/stream.c:639.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (mem : Ptr) (total : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut mem_v : Ptr := mem
  let mut total_v : I32 := total
  let mut len_1 : I32 := total_v
  for _ in Fuel.mk fuel do
    if !(decide (len_1 > (0 : I32))) then break
    let t1 : I32 ← Stream.Stream_c.stream_read_partial fuel s_v mem_v len_1
    let mut read_2 : I32 := t1
    if (decide (read_2 ≤ (0 : I32))) then
      break
    let t2 : Ptr ← Ptr.add mem_v 1 (SInt.toInt read_2)
    mem_v := t2
    let t3 : I32 ← SInt.sub len_1 read_2
    len_1 := t3
  let t4 : I32 ← SInt.sub total_v len_1
  total_v := t4
  return total_v

/-- C function `stream_peek`, ../.mpv/stream/stream.c:655.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_peek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (forward_size : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut forward_size_v : I32 := forward_size
  for _ in Fuel.mk fuel do
    let t1 : Bool ← Stream.Stream_c.stream_read_more fuel s_v forward_size_v
    if !t1 then break
  let t2 : Ptr ← Ptr.add s_v 1 204
  let t3 : U32 ← Mem.load U32 t2
  let t4 : Ptr ← Ptr.add s_v 1 200
  let t5 : U32 ← Mem.load U32 t4
  return (UInt.toS 32 (t3 - t5))

/-- C function `stream_read_peek`, ../.mpv/stream/stream.c:663.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_peek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buf : Ptr) (buf_size : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buf_v : Ptr := buf
  let mut buf_size_v : I32 := buf_size
  let t1 : I32 ← Stream.Stream_c.stream_peek fuel s_v buf_size_v
  let t2 : Ptr ← Ptr.add s_v 1 200
  let t3 : U32 ← Mem.load U32 t2
  let t4 : I32 ← Stream.Stream_c.ring_copy fuel s_v buf_v buf_size_v (UInt.toS 32 t3)
  return t4

/-- C function `stream_write_buffer`, ../.mpv/stream/stream.c:669.
-/
def stream_write_buffer [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] (fuel : Nat) (s : Ptr) (buf : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buf_v : Ptr := buf
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 16
  let t2 : Ptr ← Mem.load Ptr t1
  if (!(t2 != Ptr.null)) then
    return (SInt.ofInt 32 (-1))
  let mut orig_len_1 : I32 := len_v
  for _ in Fuel.mk fuel do
    if !(len_v != 0) then break
    let t3 : Ptr ← Ptr.add s_v 1 16
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I32 ← (match t4 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.fill_buffer" => Ext.Stream_Stream_aes_ctr_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_bstr_c.bs_fill_buffer" => Ext.Stream_Stream_bstr_c_bs_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_cb_c.fill_buffer" => Ext.Stream_Stream_cb_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_concat_c.fill_buffer" => Ext.Stream_Stream_concat_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_file_c.fill_buffer" => Ext.Stream_Stream_file_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_file_c.write_buffer" => Ext.Stream_Stream_file_c_write_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_lavf_c.fill_buffer" => Ext.Stream_Stream_lavf_c_fill_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_lavf_c.write_buffer" => Ext.Stream_Stream_lavf_c_write_buffer.call s_v buf_v len_v
      | Ptr.fn "Stream.Stream_slice_c.fill_buffer" => Ext.Stream_Stream_slice_c_fill_buffer.call s_v buf_v len_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_stream*,void*,int)».call t4 s_v buf_v len_v)
    let mut w_2 : I32 := t5
    if (decide (w_2 ≤ (0 : I32))) then
      return (SInt.ofInt 32 (-1))
    let t6 : Ptr ← Ptr.add s_v 1 56
    let t7 : I64 ← Mem.load I64 t6
    let t8 : I64 ← SInt.add t7 (SInt.toS 64 w_2)
    Mem.store t6 t8
    let t9 : Ptr ← Ptr.add buf_v 1 (SInt.toInt w_2)
    buf_v := t9
    let t10 : I32 ← SInt.sub len_v w_2
    len_v := t10
  return orig_len_1

/-- C function `stream_skip_read`, ../.mpv/stream/stream.c:688.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_skip_read [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (len : I64) : M Bool := do
  let mut s_v : Ptr := s
  let mut len_v : I64 := len
  for _ in Fuel.mk fuel do
    if !(decide (len_v > (SInt.toS 64 (0 : I32)))) then break
    let t1 : Ptr ← Ptr.add s_v 1 204
    let t2 : U32 ← Mem.load U32 t1
    let t3 : Ptr ← Ptr.add s_v 1 200
    let t4 : U32 ← Mem.load U32 t3
    let mut left_1 : U32 := (t2 - t4)
    if (!(left_1 != 0)) then
      let t5 : Bool ← Stream.Stream_c.stream_read_more fuel s_v (1 : I32)
      if (!t5) then
        return ((0 : I32) != 0)
      continue
    let mut skip_2 : U32 := (SInt.toU 32 (if (decide (len_v > (UInt.toS 64 left_1))) then (UInt.toS 64 left_1) else len_v))
    let t6 : Ptr ← Ptr.add s_v 1 200
    let t7 : U32 ← Mem.load U32 t6
    let t8 : U32 := (t7 + skip_2)
    Mem.store t6 t8
    let t9 : I64 ← SInt.sub len_v (UInt.toS 64 skip_2)
    len_v := t9
  return ((1 : I32) != 0)

/-- C function `stream_rebase_position`, ../.mpv/stream/stream.c:718.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_rebase_position [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  Stream.Stream_c.stream_drop_buffers fuel s_v
  let t1 : Ptr ← Ptr.add s_v 1 56
  let t2 : I64 := (SInt.toS 64 (0 : I32))
  Mem.store t1 t2
  pure ()

/-- C function `stream_get_size`, ../.mpv/stream/stream.c:809.
-/
def stream_get_size [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t6 : I64 := default
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add s_v 1 32
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I64 ← (match t4 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.get_size" => Ext.Stream_Stream_aes_ctr_c_get_size.call s_v
      | Ptr.fn "Stream.Stream_bstr_c.bs_get_size" => Ext.Stream_Stream_bstr_c_bs_get_size.call s_v
      | Ptr.fn "Stream.Stream_cb_c.get_size" => Ext.Stream_Stream_cb_c_get_size.call s_v
      | Ptr.fn "Stream.Stream_concat_c.get_size" => Ext.Stream_Stream_concat_c_get_size.call s_v
      | Ptr.fn "Stream.Stream_file_c.get_size" => Ext.Stream_Stream_file_c_get_size.call s_v
      | Ptr.fn "Stream.Stream_lavf_c.get_size" => Ext.Stream_Stream_lavf_c_get_size.call s_v
      | Ptr.fn "Stream.Stream_slice_c.get_size" => Ext.Stream_Stream_slice_c_get_size.call s_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«long(*)(struct_stream*)».call t4 s_v)
    t6 := t5
  else
    t6 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
  return t6

/-- C function `stream_seek_unbuffered`, ../.mpv/stream/stream.c:725.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_seek_unbuffered [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (newpos : I64) : M Bool := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 56
  let t2 : I64 ← Mem.load I64 t1
  if (newpos_v != t2) then
    let t3 : Ptr ← Ptr.add s_v 1 152
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Ptr ← Ptr.add s_v 1 56
    let t6 : I64 ← Mem.load I64 t5
    Ext.mp_msg.call t4 (5 : I32) Statics.str_199 [(VArg.sint "long" t6), (VArg.sint "long" newpos_v)]
    let t7 : Ptr ← Ptr.add s_v 1 184
    let t8 : U64 ← Mem.load U64 t7
    let t9 : U64 := (t8 + 1)
    Mem.store t7 t9
    let t10 : Ptr ← Ptr.add s_v 1 56
    let t11 : I64 ← Mem.load I64 t10
    let mut t14 : Bool := false
    if (decide (newpos_v > t11)) then
      let t12 : Ptr ← Ptr.add s_v 1 144
      let t13 : Nat ← Mem.loadBits t12 1 1
      t14 := (!(t13 != 0))
    if t14 then
      let t15 : Ptr ← Ptr.add s_v 1 152
      let t16 : Ptr ← Mem.load Ptr t15
      Ext.mp_msg.call t16 (1 : I32) Statics.str_200 []
      return ((0 : I32) != 0)
    let t17 : Ptr ← Ptr.add s_v 1 56
    let t18 : I64 ← Mem.load I64 t17
    let mut t21 : Bool := false
    if (decide (newpos_v < t18)) then
      let t19 : Ptr ← Ptr.add s_v 1 144
      let t20 : Nat ← Mem.loadBits t19 1 1
      t21 := (!(t20 != 0))
    if t21 then
      let t22 : Ptr ← Ptr.add s_v 1 152
      let t23 : Ptr ← Mem.load Ptr t22
      Ext.mp_msg.call t23 (1 : I32) Statics.str_201 []
      return ((0 : I32) != 0)
    let t24 : Ptr ← Ptr.add s_v 1 24
    let t25 : Ptr ← Mem.load Ptr t24
    let t26 : I32 ← (match t25 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.seek" => Ext.Stream_Stream_aes_ctr_c_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_bstr_c.bs_seek" => Ext.Stream_Stream_bstr_c_bs_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_cb_c.seek" => Ext.Stream_Stream_cb_c_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_concat_c.seek" => Ext.Stream_Stream_concat_c_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_file_c.seek" => Ext.Stream_Stream_file_c_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_lavf_c.seek" => Ext.Stream_Stream_lavf_c_seek.call s_v newpos_v
      | Ptr.fn "Stream.Stream_slice_c.seek" => Ext.Stream_Stream_slice_c_seek.call s_v newpos_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_stream*,long)».call t25 s_v newpos_v)
    if (decide (t26 ≤ (0 : I32))) then
      let t27 : Ptr ← Ptr.add s_v 1 168
      let t28 : Ptr ← Mem.load Ptr t27
      let t29 : Bool ← Ext.mp_cancel_test.call t28
      let mut level_1 : I32 := (if ((SInt.ofBool 32 t29) != 0) then (5 : I32) else (1 : I32))
      let t30 : Ptr ← Ptr.add s_v 1 152
      let t31 : Ptr ← Mem.load Ptr t30
      let t32 : Ptr ← Ptr.add s_v 1 152
      let t33 : Ptr ← Mem.load Ptr t32
      let t34 : I64 ← Stream.Stream_c.stream_get_size fuel s_v
      let t35 : Ptr ← Ptr.add s_v 1 152
      let t36 : Ptr ← Mem.load Ptr t35
      if t36 != t31 then unsupported "operands C does not sequence: a call changed what another operand reads"
      Ext.mp_msg.call t33 level_1 Statics.str_202 [(VArg.sint "long long" (SInt.toS 64 newpos_v)), (VArg.sint "long long" (SInt.toS 64 t34))]
      return ((0 : I32) != 0)
    Stream.Stream_c.stream_drop_buffers fuel s_v
    let t37 : Ptr ← Ptr.add s_v 1 56
    Mem.store t37 newpos_v
  return ((1 : I32) != 0)

/-- C function `stream_seek`, ../.mpv/stream/stream.c:753.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_seek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (pos : I64) : M Bool := do
  let mut s_v : Ptr := s
  let mut pos_v : I64 := pos
  let t1 : Ptr ← Ptr.add s_v 1 152
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I64 ← Stream.Stream_h.stream_tell fuel s_v
  Ext.mp_msg.call t2 (7 : I32) Statics.str_203 [(VArg.sint "long" t3), (VArg.sint "long" pos_v)]
  let t4 : Ptr ← Ptr.add s_v 1 64
  let t5 : I32 := (0 : I32)
  Mem.store t4 t5
  if (decide (pos_v < (SInt.toS 64 (0 : I32)))) then
    let t6 : Ptr ← Ptr.add s_v 1 152
    let t7 : Ptr ← Mem.load Ptr t6
    Ext.mp_msg.call t7 (1 : I32) Statics.str_204 [(VArg.sint "long long" (SInt.toS 64 pos_v))]
    let t8 : I64 := (SInt.toS 64 (0 : I32))
    pos_v := t8
  let t9 : Ptr ← Ptr.add s_v 1 56
  let t10 : I64 ← Mem.load I64 t9
  if (decide (pos_v ≤ t10)) then
    let t11 : Ptr ← Ptr.add s_v 1 56
    let t12 : I64 ← Mem.load I64 t11
    let t13 : Ptr ← Ptr.add s_v 1 204
    let t14 : U32 ← Mem.load U32 t13
    let t15 : I64 ← SInt.sub t12 (SInt.toS 64 (UInt.toS 32 t14))
    let t16 : I64 ← SInt.sub pos_v t15
    let mut x_1 : I64 := t16
    let t17 : Ptr ← Ptr.add s_v 1 196
    let t18 : U32 ← Mem.load U32 t17
    if (decide (x_1 ≥ (SInt.toS 64 (UInt.toS 32 t18)))) then
      let t19 : Ptr ← Ptr.add s_v 1 200
      let t20 : U32 := (SInt.toU 32 x_1)
      Mem.store t19 t20
      let t21 : Ptr ← Ptr.add s_v 1 200
      let t22 : U32 ← Mem.load U32 t21
      let t23 : Ptr ← Ptr.add s_v 1 196
      let t24 : U32 ← Mem.load U32 t23
      let mut t25 : Unit := default
      if (decide (t22 ≥ t24)) then
        t25 := ()
      else
        Libc.«__assert_fail» Statics.str_205 Statics.str_158 (SInt.toU 32 (769 : I32)) Statics.str_206
        t25 := ()
      let t26 : Ptr ← Ptr.add s_v 1 200
      let t27 : U32 ← Mem.load U32 t26
      let t28 : Ptr ← Ptr.add s_v 1 204
      let t29 : U32 ← Mem.load U32 t28
      let mut t30 : Unit := default
      if (decide (t27 ≤ t29)) then
        t30 := ()
      else
        Libc.«__assert_fail» Statics.str_191 Statics.str_158 (SInt.toU 32 (770 : I32)) Statics.str_206
        t30 := ()
      return ((1 : I32) != 0)
  let t31 : Ptr ← Ptr.add s_v 1 68
  let t32 : I32 ← Mem.load I32 t31
  let t33 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
  if (t32 == t33) then
    let t34 : Ptr ← Ptr.add s_v 1 144
    let t35 : Nat ← Mem.loadBits t34 1 1
    let mut t39 : Bool := false
    if ((SInt.ofBool 32 (t35 != 0)) != 0) then
      let t36 : Ptr ← Ptr.add s_v 1 24
      let t37 : Ptr ← Mem.load Ptr t36
      let t38 : I32 ← (match t37 with
        | Ptr.fn "Stream.Stream_aes_ctr_c.seek" => Ext.Stream_Stream_aes_ctr_c_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_bstr_c.bs_seek" => Ext.Stream_Stream_bstr_c_bs_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_cb_c.seek" => Ext.Stream_Stream_cb_c_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_concat_c.seek" => Ext.Stream_Stream_concat_c_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_file_c.seek" => Ext.Stream_Stream_file_c_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_lavf_c.seek" => Ext.Stream_Stream_lavf_c_seek.call s_v pos_v
        | Ptr.fn "Stream.Stream_slice_c.seek" => Ext.Stream_Stream_slice_c_seek.call s_v pos_v
        | Ptr.null => ub "call through a null pointer"
        | _ => Ext.«int(*)(struct_stream*,long)».call t37 s_v pos_v)
      t39 := (t38 != 0)
    return ((SInt.ofBool 32 t39) != 0)
  let t40 : Ptr ← Ptr.add s_v 1 56
  let t41 : I64 ← Mem.load I64 t40
  let mut t53 : Bool := false
  if (decide (pos_v ≥ t41)) then
    let t42 : Ptr ← Ptr.add s_v 1 144
    let t43 : Nat ← Mem.loadBits t42 1 1
    let mut t46 : Bool := false
    if (!(t43 != 0)) then
      let t44 : Ptr ← Ptr.add s_v 1 144
      let t45 : Nat ← Mem.loadBits t44 2 1
      t46 := ((SInt.ofBool 32 (t45 != 0)) != 0)
    let mut t52 : Bool := true
    if !t46 then
      let t47 : Ptr ← Ptr.add s_v 1 56
      let t48 : I64 ← Mem.load I64 t47
      let t49 : I64 ← SInt.sub pos_v t48
      let t50 : Ptr ← Ptr.add s_v 1 192
      let t51 : I32 ← Mem.load I32 t50
      t52 := (decide (t49 ≤ (SInt.toS 64 t51)))
    t53 := t52
  if t53 then
    let t54 : I64 ← Stream.Stream_h.stream_tell fuel s_v
    let t55 : I64 ← SInt.sub pos_v t54
    let t56 : Bool ← Stream.Stream_c.stream_skip_read fuel s_v t55
    return t56
  let t57 : Bool ← Stream.Stream_c.stream_seek_unbuffered fuel s_v pos_v
  return t57

/-- C function `stream_seek_skip`, ../.mpv/stream/stream.c:791.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_seek_skip [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (pos : I64) : M Bool := do
  let mut s_v : Ptr := s
  let mut pos_v : I64 := pos
  let t1 : I64 ← Stream.Stream_h.stream_tell fuel s_v
  let mut cur_pos_1 : U64 := (SInt.toU 64 t1)
  if (cur_pos_1 == (SInt.toU 64 pos_v)) then
    return ((1 : I32) != 0)
  let t2 : Ptr ← Ptr.add s_v 1 144
  let t3 : Nat ← Mem.loadBits t2 1 1
  let mut t6 : I32 := default
  if ((!(t3 != 0)) && (decide ((SInt.toU 64 pos_v) > cur_pos_1))) then
    let t4 : Bool ← Stream.Stream_c.stream_skip_read fuel s_v (UInt.toS 64 ((SInt.toU 64 pos_v) - cur_pos_1))
    t6 := (SInt.ofBool 32 t4)
  else
    let t5 : Bool ← Stream.Stream_c.stream_seek fuel s_v pos_v
    t6 := (SInt.ofBool 32 t5)
  return (t6 != 0)

/-- C function `stream_control`, ../.mpv/stream/stream.c:803.
-/
def stream_control [Adjacency] [Ext.Stream_Stream_lavf_c_control] [Ext.«int(*)(struct_stream*,int,void*)»] (fuel : Nat) (s : Ptr) (cmd : I32) (arg : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let mut cmd_v : I32 := cmd
  let mut arg_v : Ptr := arg
  let t1 : Ptr ← Ptr.add s_v 1 40
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t6 : I32 := default
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add s_v 1 40
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I32 ← (match t4 with
      | Ptr.fn "Stream.Stream_lavf_c.control" => Ext.Stream_Stream_lavf_c_control.call s_v cmd_v arg_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_stream*,int,void*)».call t4 s_v cmd_v arg_v)
    t6 := t5
  else
    t6 := (SInt.ofInt 32 (-1))
  return t6

/-- C function `stream_skip_bom`, ../.mpv/stream/stream.c:827.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_skip_bom [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) : M I32 := do
  let buf_1 ← Mem.alloca 4 1
  let data_3 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut s_v : Ptr := s
    Mem.undefine buf_1 4
    let t1 : I32 ← Stream.Stream_c.stream_read_peek fuel s_v buf_1 (UInt.toS 32 (4 : U64))
    let mut len_2 : I32 := t1
    Mem.store data_3 buf_1
    let t2 : Ptr ← Ptr.add data_3 1 8
    Mem.store t2 (SInt.toU 64 len_2)
    let mut n_4 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (n_4 < (3 : I32))) then break
      for _ in Once.mk do
        let t3 : Agg ← Mem.loadAgg data_3 16 8
        let t4 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_bom 8 (SInt.toInt n_4)
        let t5 : Ptr ← Mem.load Ptr t4
        let t6 : Bool ← Misc.Bstr_h.bstr_startswith0 fuel t3 t5
        if t6 then
          let t7 : I64 ← Stream.Stream_h.stream_tell fuel s_v
          let t8 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_bom 8 (SInt.toInt n_4)
          let t9 : Ptr ← Mem.load Ptr t8
          let t10 : U64 ← Libc.strlen t9
          let t11 : Bool ← Stream.Stream_c.stream_seek_skip fuel s_v (UInt.toS 64 ((SInt.toU 64 t7) + t10))
          return n_4
      let t12 : I32 := n_4
      let t13 : I32 ← SInt.add t12 1
      n_4 := t13
    return (SInt.ofInt 32 (-1))
    : M I32)
  Mem.popFrame [buf_1, data_3]
  pure result

/-- C function `stream_read_complete`, ../.mpv/stream/stream.c:852.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_complete [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (talloc_ctx : Ptr) (max_size : I32) : M Agg := do
  let bufsize_1 ← Mem.alloca 4 4
  let cl5 ← Mem.alloca 16 8
  let cl16 ← Mem.alloca 16 8
  let cl42 ← Mem.alloca 16 8
  let cl61 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut s_v : Ptr := s
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut max_size_v : I32 := max_size
    let mut t2 : Bool := true
    if !(decide (max_size_v < (0 : I32))) then
      let t1 : I32 ← SInt.sub (2147483647 : I32) (1 : I32)
      t2 := (decide (max_size_v > t1))
    if t2 then
      Libc.abort
    let t3 : Ptr ← Ptr.add s_v 1 144
    let t4 : Nat ← Mem.loadBits t3 5 1
    if (t4 != 0) then
      Mem.undefine cl5 16
      Mem.store cl5 Ptr.null
      let t6 : Ptr ← Ptr.add cl5 1 8
      Mem.store t6 (SInt.toU 64 (0 : I32))
      let t7 : Agg ← Mem.loadAgg cl5 16 8
      return t7
    Mem.undefine bufsize_1 4
    let mut total_read_2 : I32 := (0 : I32)
    let mut padding_3 : I32 := (1 : I32)
    let mut buf_4 : Ptr := Ptr.null
    let t8 : I64 ← Stream.Stream_h.stream_tell fuel s_v
    let t9 : I64 ← Stream.Stream_c.stream_get_size fuel s_v
    let t10 : I64 ← Stream.Stream_h.stream_tell fuel s_v
    let t11 : I64 ← SInt.sub t9 t10
    let t12 : I64 ← Stream.Stream_h.stream_tell fuel s_v
    if t12 != t8 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let mut size_5 : I64 := t11
    let mut t15 : Bool := false
    if (decide (size_5 > (SInt.toS 64 max_size_v))) then
      let t13 : Ptr ← Ptr.add s_v 1 145
      let t14 : Nat ← Mem.loadBits t13 0 1
      t15 := (!(t14 != 0))
    if t15 then
      Mem.undefine cl16 16
      Mem.store cl16 Ptr.null
      let t17 : Ptr ← Ptr.add cl16 1 8
      Mem.store t17 (SInt.toU 64 (0 : I32))
      let t18 : Agg ← Mem.loadAgg cl16 16 8
      return t18
    if (decide (size_5 > (SInt.toS 64 (0 : I32)))) then
      let t19 : I64 ← SInt.add size_5 (SInt.toS 64 padding_3)
      let t20 : I32 := (SInt.toS 32 t19)
      Mem.store bufsize_1 t20
    else
      let t21 : I32 := (1000 : I32)
      Mem.store bufsize_1 t21
    let t22 : Ptr ← Ptr.add s_v 1 145
    let t23 : Nat ← Mem.loadBits t22 0 1
    if (t23 != 0) then
      let t24 : I32 ← Mem.load I32 bufsize_1
      let t25 : I32 ← SInt.add max_size_v padding_3
      let mut t28 : I32 := default
      if (decide (t24 > t25)) then
        let t26 : I32 ← SInt.add max_size_v padding_3
        t28 := t26
      else
        let t27 : I32 ← Mem.load I32 bufsize_1
        t28 := t27
      Mem.store bufsize_1 t28
    for _ in Fuel.mk fuel do
      if !((1 : I32) != 0) then break
      let t29 : I32 ← Mem.load I32 bufsize_1
      let t30 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v buf_4 (SInt.toU 64 t29)
      let t31 : Ptr ← Talloc.ta_dbg_set_loc t30 Statics.str_207
      buf_4 := t31
      let t32 : Ptr ← Ptr.add buf_4 1 (SInt.toInt total_read_2)
      let t33 : I32 ← Mem.load I32 bufsize_1
      let t34 : I32 ← SInt.sub t33 total_read_2
      let t35 : I32 ← Stream.Stream_c.stream_read fuel s_v t32 t34
      let mut readsize_6 : I32 := t35
      let t36 : I32 ← SInt.add total_read_2 readsize_6
      total_read_2 := t36
      let mut t39 : Bool := false
      if (decide (total_read_2 ≥ max_size_v)) then
        let t37 : Ptr ← Ptr.add s_v 1 145
        let t38 : Nat ← Mem.loadBits t37 0 1
        t39 := ((SInt.ofBool 32 (t38 != 0)) != 0)
      if t39 then
        total_read_2 := max_size_v
        break
      let t40 : I32 ← Mem.load I32 bufsize_1
      if (decide (total_read_2 < t40)) then
        break
      let t41 : I32 ← Mem.load I32 bufsize_1
      if (decide (t41 > max_size_v)) then
        Talloc.ta_free buf_4
        Mem.undefine cl42 16
        Mem.store cl42 Ptr.null
        let t43 : Ptr ← Ptr.add cl42 1 8
        Mem.store t43 (SInt.toU 64 (0 : I32))
        let t44 : Agg ← Mem.loadAgg cl42 16 8
        return t44
      let t45 : I32 ← Mem.load I32 bufsize_1
      let t46 : I32 ← Mem.load I32 bufsize_1
      let t47 : I32 ← SInt.shr t46 (SInt.toInt (1 : I32))
      let t48 : I32 ← SInt.add t45 t47
      let t49 : I32 ← SInt.add max_size_v padding_3
      let mut t55 : I32 := default
      if (decide (t48 > t49)) then
        let t50 : I32 ← SInt.add max_size_v padding_3
        t55 := t50
      else
        let t51 : I32 ← Mem.load I32 bufsize_1
        let t52 : I32 ← Mem.load I32 bufsize_1
        let t53 : I32 ← SInt.shr t52 (SInt.toInt (1 : I32))
        let t54 : I32 ← SInt.add t51 t53
        t55 := t54
      Mem.store bufsize_1 t55
    let t56 : I32 ← SInt.add total_read_2 padding_3
    let t57 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v buf_4 (SInt.toU 64 t56)
    let t58 : Ptr ← Talloc.ta_dbg_set_loc t57 Statics.str_208
    buf_4 := t58
    let t59 : Ptr ← Ptr.add buf_4 1 (SInt.toInt total_read_2)
    let t60 : Ptr ← Libc.memset t59 (0 : I32) (SInt.toU 64 padding_3)
    Mem.undefine cl61 16
    Mem.store cl61 buf_4
    let t62 : Ptr ← Ptr.add cl61 1 8
    Mem.store t62 (SInt.toU 64 total_read_2)
    let t63 : Agg ← Mem.loadAgg cl61 16 8
    return t63
    : M Agg)
  Mem.popFrame [bufsize_1, cl5, cl16, cl42, cl61]
  pure result

/-- C function `stream_read_file2`, ../.mpv/stream/stream.c:901.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_file2 [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (filename : Ptr) (talloc_ctx : Ptr) (flags : I32) (global : Ptr) (max_size : I32) : M Agg := do
  let res_1 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut filename_v : Ptr := filename
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut flags_v : I32 := flags
    let mut global_v : Ptr := global
    let mut max_size_v : I32 := max_size
    Mem.store res_1 Ptr.null
    let t1 : Ptr ← Ptr.add res_1 1 8
    Mem.zero t1 8
    let t2 : Ptr ← Stream.Stream_c.stream_create fuel filename_v flags_v Ptr.null global_v
    let mut s_2 : Ptr := t2
    if (s_2 != Ptr.null) then
      let t3 : Ptr ← Ptr.add s_2 1 144
      let t4 : Nat ← Mem.loadBits t3 5 1
      if (t4 != 0) then
        let t5 : Ptr ← Ptr.add s_2 1 152
        let t6 : Ptr ← Mem.load Ptr t5
        Ext.mp_msg.call t6 (1 : I32) Statics.str_209 [(VArg.ptr "const char" filename_v)]
      else
        let t7 : Agg ← Stream.Stream_c.stream_read_complete fuel s_2 talloc_ctx_v max_size_v
        Mem.storeAgg res_1 t7 8
    Stream.Stream_c.free_stream fuel s_2
    let t8 : Agg ← Mem.loadAgg res_1 16 8
    return t8
    : M Agg)
  Mem.popFrame [res_1]
  pure result

/-- C function `stream_read_file`, ../.mpv/stream/stream.c:894.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_read_file [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (filename : Ptr) (talloc_ctx : Ptr) (global : Ptr) (max_size : I32) : M Agg := do
  let mut filename_v : Ptr := filename
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut global_v : Ptr := global
  let mut max_size_v : I32 := max_size
  let t1 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
  let t2 : I32 ← SInt.shl (1 : I32) (SInt.toInt (5 : I32))
  let t3 : I32 ← SInt.shl (1 : I32) (SInt.toInt (6 : I32))
  let t4 : Agg ← Stream.Stream_c.stream_read_file2 fuel filename_v talloc_ctx_v (SInt.bor (SInt.bor (SInt.bor t1 (0 : I32)) t2) t3) global_v max_size_v
  return t4

/-- C function `stream_get_proto_list`, ../.mpv/stream/stream.c:916.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_get_proto_list [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.«char**(*)(void)»] (fuel : Nat) (safe_only : Bool) : M Ptr := do
  let mut safe_only_v : Bool := safe_only
  let mut list_1 : Ptr := Ptr.null
  let mut num_2 : I32 := (0 : I32)
  let mut i_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : U64 ← UInt.div (112 : U64) (8 : U64)
    if !(decide ((SInt.toU 64 i_3) < t1)) then break
    for _ in Once.mk do
      let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_stream_list 8 (SInt.toInt i_3)
      let t3 : Ptr ← Mem.load Ptr t2
      let mut stream_info_4 : Ptr := t3
      let mut t7 : Bool := false
      if ((SInt.ofBool 32 safe_only_v) != 0) then
        let t4 : Ptr ← Ptr.add stream_info_4 1 44
        let t5 : I32 ← Mem.load I32 t4
        let t6 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
        t7 := ((SInt.band t5 t6) != 0)
      if t7 then
        break
      let t8 : Ptr ← Ptr.add stream_info_4 1 32
      let t9 : Ptr ← Mem.load Ptr t8
      let mut t13 : Ptr := default
      if (t9 != Ptr.null) then
        let t10 : Ptr ← Ptr.add stream_info_4 1 32
        let t11 : Ptr ← Mem.load Ptr t10
        let t12 : Ptr ← (match t11 with
          | Ptr.fn "Stream.Stream_lavf_c.get_safe_protocols" => Ext.Stream_Stream_lavf_c_get_safe_protocols.call
          | Ptr.fn "Stream.Stream_lavf_c.get_unsafe_protocols" => Ext.Stream_Stream_lavf_c_get_unsafe_protocols.call
          | Ptr.null => ub "call through a null pointer"
          | _ => Ext.«char**(*)(void)».call t11)
        t13 := t12
      else
        t13 := Ptr.null
      let mut get_protocols_5 : Ptr := t13
      let mut t16 : Ptr := default
      if (get_protocols_5 != Ptr.null) then
        t16 := get_protocols_5
      else
        let t14 : Ptr ← Ptr.add stream_info_4 1 24
        let t15 : Ptr ← Mem.load Ptr t14
        t16 := t15
      let mut protocols_6 : Ptr := t16
      let mut j_7 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let mut t19 : Bool := false
        if (protocols_6 != Ptr.null) then
          let t17 : Ptr ← Ptr.add protocols_6 8 (SInt.toInt j_7)
          let t18 : Ptr ← Mem.load Ptr t17
          t19 := (t18 != Ptr.null)
        if !t19 then break
        for _ in Once.mk do
          let t20 : Ptr ← Ptr.add protocols_6 8 (SInt.toInt j_7)
          let t21 : Ptr ← Mem.load Ptr t20
          let t22 : I8 ← Mem.load I8 t21
          if ((SInt.toS 32 t22) == (0 : I32)) then
            break
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let mut nextidx__8 : U64 := (SInt.toU 64 num_2)
                  let t23 : U64 ← Talloc.ta_get_size list_1
                  let t24 : U64 ← UInt.div t23 (8 : U64)
                  if (decide (nextidx__8 ≥ t24)) then
                    for _ in Fuel.mk fuel do
                      for _ in Once.mk do
                        let t25 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__8
                        let t26 : U64 ← Talloc.ta_calc_array_size (8 : U64) t25
                        let t27 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t26
                        let t28 : Ptr ← Talloc.ta_dbg_set_loc t27 Statics.str_210
                        list_1 := t28
                      if !((0 : I32) != 0) then break
                if !((0 : I32) != 0) then break
              let t29 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_2)
              let t30 : Ptr ← Ptr.add protocols_6 8 (SInt.toInt j_7)
              let t31 : Ptr ← Mem.load Ptr t30
              let t32 : Ptr ← Talloc.ta_xstrdup list_1 t31
              Mem.store t29 t32
              let t33 : I32 := num_2
              let t34 : I32 ← SInt.add t33 1
              num_2 := t34
            if !((0 : I32) != 0) then break
        let t35 : I32 := j_7
        let t36 : I32 ← SInt.add t35 1
        j_7 := t36
      Talloc.ta_free get_protocols_5
    let t37 : I32 := i_3
    let t38 : I32 ← SInt.add t37 1
    i_3 := t38
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let mut nextidx__9 : U64 := (SInt.toU 64 num_2)
          let t39 : U64 ← Talloc.ta_get_size list_1
          let t40 : U64 ← UInt.div t39 (8 : U64)
          if (decide (nextidx__9 ≥ t40)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t41 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__9
                let t42 : U64 ← Talloc.ta_calc_array_size (8 : U64) t41
                let t43 : Ptr ← Talloc.ta_xrealloc_size Ptr.null list_1 t42
                let t44 : Ptr ← Talloc.ta_dbg_set_loc t43 Statics.str_211
                list_1 := t44
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t45 : Ptr ← Ptr.add list_1 8 (SInt.toInt num_2)
      let t46 : Ptr := Ptr.null
      Mem.store t45 t46
      let t47 : I32 := num_2
      let t48 : I32 ← SInt.add t47 1
      num_2 := t48
    if !((0 : I32) != 0) then break
  return list_1

/-- C function `stream_print_proto_list`, ../.mpv/stream/stream.c:941.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_print_proto_list [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.«char**(*)(void)»] [Ext.mp_msg] (fuel : Nat) (log : Ptr) : M Unit := do
  let mut log_v : Ptr := log
  let mut count_1 : I32 := (0 : I32)
  Ext.mp_msg.call log_v (3 : I32) Statics.str_212 []
  let t1 : Ptr ← Stream.Stream_c.stream_get_proto_list fuel ((0 : I32) != 0)
  let mut list_2 : Ptr := t1
  let mut i_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t2 : Ptr ← Ptr.add list_2 8 (SInt.toInt i_3)
    let t3 : Ptr ← Mem.load Ptr t2
    if !(t3 != Ptr.null) then break
    for _ in Once.mk do
      let t4 : Ptr ← Ptr.add list_2 8 (SInt.toInt i_3)
      let t5 : Ptr ← Mem.load Ptr t4
      Ext.mp_msg.call log_v (3 : I32) Statics.str_213 [(VArg.ptr "char" t5)]
      let t6 : I32 := count_1
      let t7 : I32 ← SInt.add t6 1
      count_1 := t7
    let t8 : I32 := i_3
    let t9 : I32 ← SInt.add t8 1
    i_3 := t9
  Talloc.ta_free list_2
  Ext.mp_msg.call log_v (3 : I32) Statics.str_214 [(VArg.sint "int" count_1)]
  pure ()

/-- C function `stream_has_proto`, ../.mpv/stream/stream.c:955.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_has_proto [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.«char**(*)(void)»] (fuel : Nat) (proto : Ptr) : M Bool := do
  let mut proto_v : Ptr := proto
  let mut i_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : U64 ← UInt.div (112 : U64) (8 : U64)
    if !(decide ((SInt.toU 64 i_1) < t1)) then break
    for _ in Once.mk do
      let t2 : Ptr ← Ptr.add Statics.g_Stream_Stream_c_stream_list 8 (SInt.toInt i_1)
      let t3 : Ptr ← Mem.load Ptr t2
      let mut stream_info_2 : Ptr := t3
      let mut v_match_3 : Bool := ((0 : I32) != 0)
      let t4 : Ptr ← Ptr.add stream_info_2 1 32
      let t5 : Ptr ← Mem.load Ptr t4
      let mut t9 : Ptr := default
      if (t5 != Ptr.null) then
        let t6 : Ptr ← Ptr.add stream_info_2 1 32
        let t7 : Ptr ← Mem.load Ptr t6
        let t8 : Ptr ← (match t7 with
          | Ptr.fn "Stream.Stream_lavf_c.get_safe_protocols" => Ext.Stream_Stream_lavf_c_get_safe_protocols.call
          | Ptr.fn "Stream.Stream_lavf_c.get_unsafe_protocols" => Ext.Stream_Stream_lavf_c_get_unsafe_protocols.call
          | Ptr.null => ub "call through a null pointer"
          | _ => Ext.«char**(*)(void)».call t7)
        t9 := t8
      else
        t9 := Ptr.null
      let mut get_protocols_4 : Ptr := t9
      let mut t12 : Ptr := default
      if (get_protocols_4 != Ptr.null) then
        t12 := get_protocols_4
      else
        let t10 : Ptr ← Ptr.add stream_info_2 1 24
        let t11 : Ptr ← Mem.load Ptr t10
        t12 := t11
      let mut protocols_5 : Ptr := t12
      let mut j_6 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let mut t15 : Bool := false
        if (protocols_5 != Ptr.null) then
          let t13 : Ptr ← Ptr.add protocols_5 8 (SInt.toInt j_6)
          let t14 : Ptr ← Mem.load Ptr t13
          t15 := (t14 != Ptr.null)
        if !t15 then break
        let mut j20 := false
        for _ in Once.mk do
          let t16 : Ptr ← Ptr.add protocols_5 8 (SInt.toInt j_6)
          let t17 : Ptr ← Mem.load Ptr t16
          let t18 : I32 ← Libc.strcmp t17 proto_v
          if (t18 == (0 : I32)) then
            let t19 : Bool := ((1 : I32) != 0)
            v_match_3 := t19
            j20 := true
            break
        if j20 then break
        let t21 : I32 := j_6
        let t22 : I32 ← SInt.add t21 1
        j_6 := t22
      Talloc.ta_free get_protocols_4
      if v_match_3 then
        return v_match_3
    let t23 : I32 := i_1
    let t24 : I32 ← SInt.add t23 1
    i_1 := t24
  return ((0 : I32) != 0)

end Stream.Stream.Stream_c
