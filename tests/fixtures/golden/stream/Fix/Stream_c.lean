import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Stream_c

/-- C function `bs_fill_buffer`, stream.c:37.
-/
def bs_fill_buffer (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add s_v 1 16
  let t4 : I64 ← Mem.load I64 t3
  let mut t9 : Bool := true
  if !(decide (t4 < (SInt.toS 64 (0 : I32)))) then
    let t5 : Ptr ← Ptr.add s_v 1 16
    let t6 : I64 ← Mem.load I64 t5
    let t7 : Ptr ← Ptr.add p_1 1 8
    let t8 : U64 ← Mem.load U64 t7
    t9 := (decide ((SInt.toU 64 t6) > t8))
  if t9 then
    return (0 : I32)
  let t10 : Ptr ← Ptr.add p_1 1 8
  let t11 : U64 ← Mem.load U64 t10
  let t12 : Ptr ← Ptr.add s_v 1 16
  let t13 : I64 ← Mem.load I64 t12
  if (decide ((SInt.toU 64 len_v) > (t11 - (SInt.toU 64 t13)))) then
    let t14 : Ptr ← Ptr.add p_1 1 8
    let t15 : U64 ← Mem.load U64 t14
    let t16 : Ptr ← Ptr.add s_v 1 16
    let t17 : I64 ← Mem.load I64 t16
    let t18 : I32 := (UInt.toS 32 (t15 - (SInt.toU 64 t17)))
    len_v := t18
  let t19 : Ptr ← Mem.load Ptr p_1
  let t20 : Ptr ← Ptr.add s_v 1 16
  let t21 : I64 ← Mem.load I64 t20
  let t22 : Ptr ← Ptr.add t19 1 (SInt.toInt t21)
  let t23 : Ptr ← Libc.memcpy buffer_v t22 (SInt.toU 64 len_v)
  return len_v

/-- C function `bs_get_size`, stream.c:48.
-/
def bs_get_size (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 8
  let t4 : U64 ← Mem.load U64 t3
  return (UInt.toS 64 t4)

/-- C function `stream_bstr_open2`, stream.c:54.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_bstr_open2 (fuel : Nat) (s : Ptr) (args : Ptr) (data : Agg) : M I32 := do
  let data_p ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let mut args_v : Ptr := args
    Mem.storeAgg data_p data 8
    let t1 : Ptr := (Ptr.fn "Stream_c.bs_fill_buffer")
    Mem.store s_v t1
    let t2 : Ptr ← Ptr.add s_v 1 8
    let t3 : Ptr := (Ptr.fn "Stream_c.bs_get_size")
    Mem.store t2 t3
    let t4 : Ptr ← Ptr.add s_v 1 48
    let t5 : Bool := ((1 : I32) != 0)
    let t6 : Nat ← Mem.storeBits t4 0 1 (if t5 then 1 else 0)
    let t7 : Ptr ← Talloc.ta_zalloc_size s_v (16 : U64)
    let mut p_1 : Ptr := t7
    let t8 : Ptr ← Ptr.add s_v 1 32
    Mem.store t8 p_1
    let t9 : Ptr ← Mem.load Ptr data_p
    Talloc.ta_set_parent t9 p_1
    let t10 : Agg ← Mem.loadAgg data_p 16 8
    Mem.storeAgg p_1 t10 8
    return (0 : I32)
    : M I32)
  Mem.popFrame [data_p]
  pure result

/-- C function `stream_read_some`, stream.c:68.
-/
def stream_read_some [Ext.«int(*)(struct_stream*,void*,int)»] (fuel : Nat) (s : Ptr) (buf : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buf_v : Ptr := buf
  let mut len_v : I32 := len
  let mut t2 : Bool := true
  if !(decide (len_v ≤ (0 : I32))) then
    let t1 : Ptr ← Mem.load Ptr s_v
    t2 := (!(t1 != Ptr.null))
  if t2 then
    return (0 : I32)
  let t3 : Ptr ← Mem.load Ptr s_v
  let t4 : I32 ← (match t3 with
    | Ptr.fn "Stream_c.bs_fill_buffer" => Stream_c.bs_fill_buffer fuel s_v buf_v len_v
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(struct_stream*,void*,int)».call t3 s_v buf_v len_v)
  let mut r_1 : I32 := t4
  if (decide (r_1 ≤ (0 : I32))) then
    let t5 : Ptr ← Ptr.add s_v 1 24
    let t6 : I32 := (1 : I32)
    Mem.store t5 t6
    return (0 : I32)
  let t7 : Ptr ← Ptr.add s_v 1 24
  let t8 : I32 := (0 : I32)
  Mem.store t7 t8
  let t9 : Ptr ← Ptr.add s_v 1 16
  let t10 : I64 ← Mem.load I64 t9
  let t11 : I64 ← SInt.add t10 (SInt.toS 64 r_1)
  Mem.store t9 t11
  return r_1

/-- C function `window_first`, stream.c:94.
-/
def window_first [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_msg] (fuel : Nat) (s : Ptr) : M I32 := do
  let c_2 ← Mem.alloca 1 1
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let t1 : Ptr ← Ptr.add s_v 1 32
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    Mem.store c_2 (SInt.toU 8 (0 : I32))
    let t3 : Ptr ← Ptr.add p_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Ptr ← Ptr.add t4 1 16
    let t6 : I64 ← Mem.load I64 p_1
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add s_v 1 56
    let t8 : Ptr ← Mem.load Ptr t7
    let t9 : Ptr ← Ptr.add p_1 1 32
    let t10 : Ptr ← Mem.load Ptr t9
    Ext.mp_msg.call t8 (1 : I32) Statics.str_0 [(VArg.ptr "const char" t10)]
    let t11 : Ptr ← Ptr.add p_1 1 8
    let t12 : Ptr ← Mem.load Ptr t11
    let t13 : I32 ← Stream_c.stream_read_some fuel t12 c_2 (1 : I32)
    let mut t15 : I32 := default
    if (t13 != 0) then
      let t14 : U8 ← Mem.load U8 c_2
      t15 := (UInt.toS 32 t14)
    else
      t15 := (SInt.ofInt 32 (-1))
    return t15
    : M I32)
  Mem.popFrame [c_2]
  pure result

/-- C function `joined_size`, stream.c:104.
-/
def joined_size [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let mut total_2 : I64 := (SInt.toS 64 (0 : I32))
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add p_1 1 24
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (n_3 < t4)) then break
    for _ in Once.mk do
      let t5 : Ptr ← Ptr.add p_1 1 16
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Ptr.add t6 8 (SInt.toInt n_3)
      let t8 : Ptr ← Mem.load Ptr t7
      let mut part_4 : Ptr := t8
      let t9 : Ptr ← Ptr.add part_4 1 8
      let t10 : Ptr ← Mem.load Ptr t9
      if (!(t10 != Ptr.null)) then
        return (SInt.toS 64 (SInt.ofInt 32 (-1)))
      let t11 : Ptr ← Ptr.add part_4 1 8
      let t12 : Ptr ← Mem.load Ptr t11
      let t13 : I64 ← (match t12 with
        | Ptr.fn "Stream_c.bs_get_size" => Stream_c.bs_get_size fuel part_4
        | Ptr.null => ub "call through a null pointer"
        | _ => Ext.«long(*)(struct_stream*)».call t12 part_4)
      let t14 : I64 ← SInt.add total_2 t13
      total_2 := t14
    let t15 : I32 := n_3
    let t16 : I32 ← SInt.add t15 1
    n_3 := t16
  return total_2

/-- C function `state_of`, stream.c:118.
-/
def state_of (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  if (!(s_v != Ptr.null)) then
    return (SInt.ofInt 32 (-1))
  let t1 : Ptr ← Ptr.add s_v 1 84
  let t2 : U32 ← Mem.load U32 t1
  let t3 : Ptr ← Ptr.add s_v 1 80
  let t4 : U32 ← Mem.load U32 t3
  let mut fwd_1 : I32 := (UInt.toS 32 (t2 - t4))
  let t5 : Ptr ← Ptr.add s_v 1 96
  let t6 : Ptr ← Mem.load Ptr t5
  let mut t11 : Bool := false
  if (t6 != Ptr.null) then
    let t7 : Ptr ← Ptr.add s_v 1 80
    let t8 : U32 ← Mem.load U32 t7
    let t9 : Ptr ← Ptr.add s_v 1 84
    let t10 : U32 ← Mem.load U32 t9
    t11 := (decide (t8 < t10))
  if t11 then
    let t12 : Ptr ← Ptr.add s_v 1 96
    let t13 : Ptr ← Mem.load Ptr t12
    let t14 : Ptr ← Ptr.add s_v 1 80
    let t15 : U32 ← Mem.load U32 t14
    let t16 : Ptr ← Ptr.add s_v 1 88
    let t17 : U32 ← Mem.load U32 t16
    let t18 : Ptr ← Ptr.add t13 1 (UInt.toInt (UInt.band t15 t17))
    let t19 : U8 ← Mem.load U8 t18
    let t20 : I32 ← SInt.add fwd_1 (UInt.toS 32 t19)
    fwd_1 := t20
  let t21 : Ptr ← Ptr.add s_v 1 40
  let t22 : Ptr ← Mem.load Ptr t21
  let mut t27 : Bool := false
  if (t22 != Ptr.null) then
    let t23 : Ptr ← Ptr.add s_v 1 40
    let t24 : Ptr ← Mem.load Ptr t23
    let t25 : Ptr ← Ptr.add t24 1 (SInt.toInt (0 : I32))
    let t26 : I8 ← Mem.load I8 t25
    t27 := ((SInt.toS 32 t26) != 0)
  if t27 then
    let t28 : I32 ← SInt.add fwd_1 (1000 : I32)
    fwd_1 := t28
  let t29 : Ptr ← Ptr.add s_v 1 48
  let t30 : Nat ← Mem.loadBits t29 0 1
  let t31 : I32 ← SInt.mul (SInt.ofBool 32 (t30 != 0)) (2 : I32)
  let t32 : I32 ← SInt.add fwd_1 t31
  let t33 : Ptr ← Ptr.add s_v 1 48
  let t34 : Nat ← Mem.loadBits t33 1 1
  let t35 : I32 ← SInt.mul (SInt.ofBool 32 (t34 != 0)) (4 : I32)
  let t36 : I32 ← SInt.add t32 t35
  let t37 : Ptr ← Ptr.add s_v 1 48
  let t38 : Nat ← Mem.loadBits t37 2 3
  let t39 : I32 ← SInt.mul (UInt.toS 32 (UInt.ofNat 32 t38)) (8 : I32)
  let t40 : I32 ← SInt.add t36 t39
  let t41 : Ptr ← Ptr.add s_v 1 72
  let t42 : I32 ← Mem.load I32 t41
  let t43 : I32 ← SInt.add t40 t42
  return t43

/-- C function `drop_or_close`, stream.c:131.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def drop_or_close (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 96
  let t2 : Ptr ← Mem.load Ptr t1
  Talloc.ta_free t2
  let t3 : Ptr ← Ptr.add s_v 1 96
  let t4 : Ptr := Ptr.null
  Mem.store t3 t4
  let t5 : Ptr ← Ptr.add s_v 1 76
  let t6 : Ptr ← Ptr.add s_v 1 80
  let t7 : Ptr ← Ptr.add s_v 1 84
  let t8 : U32 := (SInt.toU 32 (0 : I32))
  Mem.store t7 t8
  Mem.store t6 t8
  Mem.store t5 t8
  let t9 : Ptr ← Ptr.add s_v 1 88
  let t10 : U32 := (SInt.toU 32 (0 : I32))
  Mem.store t9 t10
  let t11 : Ptr ← Ptr.add s_v 1 24
  let t12 : I32 ← Mem.load I32 t11
  if (t12 != 0) then
    Talloc.ta_free s_v
  pure ()

/-- C function `fill_bytes`, stream.c:142.
-/
def fill_bytes (fuel : Nat) (dst : Ptr) (n : I32) (c : I32) : M I32 := do
  let mut dst_v : Ptr := dst
  let mut n_v : I32 := n
  let mut c_v : I32 := c
  if ((!(dst_v != Ptr.null)) || (decide (n_v ≤ (0 : I32)))) then
    return (0 : I32)
  let t1 : Ptr ← Libc.memset dst_v c_v (SInt.toU 64 n_v)
  return n_v

/-- C function `has_cancel`, stream.c:151.
-/
def has_cancel (fuel : Nat) (c : Ptr) : M I32 := do
  let mut c_v : Ptr := c
  return (if (c_v != Ptr.null) then (1 : I32) else (0 : I32))

/-- C function `through_outside`, stream.c:156.
-/
def through_outside [Ext.outside] (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  if (decide (x_v > (40 : I32))) then
    let t1 : I32 ← Ext.outside.call x_v
    return t1
  let t2 : I32 ← SInt.mul x_v (3 : I32)
  return t2

/-- C function `two`, stream.c:163.
-/
def two (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 := (2 : I32)
  Mem.store p_v t1
  return t1

/-- C function `calls_refused`, stream.c:169.
-/
def calls_refused [Ext.unsequenced] (fuel : Nat) (x : I32) : M I32 := do
  let v_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut x_v : I32 := x
    Mem.store v_1 x_v
    let mut t2 : I32 := default
    if (decide (x_v < (0 : I32))) then
      let t1 : I32 ← Ext.unsequenced.call v_1
      t2 := t1
    else
      t2 := x_v
    return t2
    : M I32)
  Mem.popFrame [v_1]
  pure result

end Fix.Stream_c
