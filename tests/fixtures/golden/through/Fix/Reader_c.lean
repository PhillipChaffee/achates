import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Reader_c

/-- C function `bs_fill_buffer`, reader.c:12.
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

/-- C function `stream_bstr_open2`, reader.c:23.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_bstr_open2 (fuel : Nat) (s : Ptr) (args : Ptr) (data : Agg) : M I32 := do
  let data_p ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let mut args_v : Ptr := args
    Mem.storeAgg data_p data 8
    let t1 : Ptr := (Ptr.fn "Reader_c.bs_fill_buffer")
    Mem.store s_v t1
    let t2 : Ptr ← Talloc.ta_zalloc_size s_v (16 : U64)
    let mut p_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add s_v 1 32
    Mem.store t3 p_1
    let t4 : Ptr ← Mem.load Ptr data_p
    Talloc.ta_set_parent t4 p_1
    let t5 : Agg ← Mem.loadAgg data_p 16 8
    Mem.storeAgg p_1 t5 8
    return (0 : I32)
    : M I32)
  Mem.popFrame [data_p]
  pure result

/-- C function `stream_read_some`, reader.c:34.
-/
def stream_read_some [Ext.Window_c_window_fill] [Ext.«int(*)(struct_stream*,void*,int)»] (fuel : Nat) (s : Ptr) (buf : Ptr) (len : I32) : M I32 := do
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
    | Ptr.fn "Reader_c.bs_fill_buffer" => Reader_c.bs_fill_buffer fuel s_v buf_v len_v
    | Ptr.fn "Window_c.window_fill" => Ext.Window_c_window_fill.call s_v buf_v len_v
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

/-- C function `stream_size`, reader.c:48.
-/
def stream_size [Ext.Window_c_window_size] [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 8
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t6 : I64 := default
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add s_v 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I64 ← (match t4 with
      | Ptr.fn "Window_c.window_size" => Ext.Window_c_window_size.call s_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«long(*)(struct_stream*)».call t4 s_v)
    t6 := t5
  else
    t6 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
  return t6

end Fix.Reader_c
