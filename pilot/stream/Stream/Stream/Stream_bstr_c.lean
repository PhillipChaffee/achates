import Achates
import Stream.Statics
import Stream.Externals
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_bstr_c

/-- C function `bs_fill_buffer`, ../.mpv/stream/stream_bstr.c:25.
-/
def bs_fill_buffer (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let data_2 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let mut buffer_v : Ptr := buffer
    let mut len_v : I32 := len
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    let t3 : Agg ← Mem.loadAgg p_1 16 8
    Mem.storeAgg data_2 t3 8
    let t4 : Ptr ← Ptr.add s_v 1 56
    let t5 : I64 ← Mem.load I64 t4
    let mut t10 : Bool := true
    if !(decide (t5 < (SInt.toS 64 (0 : I32)))) then
      let t6 : Ptr ← Ptr.add s_v 1 56
      let t7 : I64 ← Mem.load I64 t6
      let t8 : Ptr ← Ptr.add data_2 1 8
      let t9 : U64 ← Mem.load U64 t8
      t10 := (decide ((SInt.toU 64 t7) > t9))
    if t10 then
      return (0 : I32)
    let t11 : Ptr ← Ptr.add data_2 1 8
    let t12 : U64 ← Mem.load U64 t11
    let t13 : Ptr ← Ptr.add s_v 1 56
    let t14 : I64 ← Mem.load I64 t13
    let mut t19 : U64 := default
    if (decide ((SInt.toU 64 len_v) > (t12 - (SInt.toU 64 t14)))) then
      let t15 : Ptr ← Ptr.add data_2 1 8
      let t16 : U64 ← Mem.load U64 t15
      let t17 : Ptr ← Ptr.add s_v 1 56
      let t18 : I64 ← Mem.load I64 t17
      t19 := (t16 - (SInt.toU 64 t18))
    else
      t19 := (SInt.toU 64 len_v)
    let t20 : I32 := (UInt.toS 32 t19)
    len_v := t20
    let t21 : Ptr ← Mem.load Ptr data_2
    let t22 : Ptr ← Ptr.add s_v 1 56
    let t23 : I64 ← Mem.load I64 t22
    let t24 : Ptr ← Ptr.add t21 1 (SInt.toInt t23)
    let t25 : Ptr ← Libc.memcpy buffer_v t24 (SInt.toU 64 len_v)
    return len_v
    : M I32)
  Mem.popFrame [data_2]
  pure result

/-- C function `bs_seek`, ../.mpv/stream/stream_bstr.c:36.
-/
def bs_seek (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  return (1 : I32)

/-- C function `bs_get_size`, ../.mpv/stream/stream_bstr.c:41.
-/
def bs_get_size (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 8
  let t4 : U64 ← Mem.load U64 t3
  return (UInt.toS 64 t4)

/-- C function `stream_bstr_open2`, ../.mpv/stream/stream_bstr.c:47.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_bstr_open2 (fuel : Nat) (s : Ptr) (args : Ptr) (data : Agg) : M I32 := do
  let data_p ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let mut args_v : Ptr := args
    Mem.storeAgg data_p data 8
    let t1 : Ptr ← Ptr.add s_v 1 8
    let t2 : Ptr := (Ptr.fn "Stream.Stream_bstr_c.bs_fill_buffer")
    Mem.store t1 t2
    let t3 : Ptr ← Ptr.add s_v 1 24
    let t4 : Ptr := (Ptr.fn "Stream.Stream_bstr_c.bs_seek")
    Mem.store t3 t4
    let t5 : Ptr ← Ptr.add s_v 1 144
    let t6 : Bool := ((1 : I32) != 0)
    let t7 : Nat ← Mem.storeBits t5 1 1 (if t6 then 1 else 0)
    let t8 : Ptr ← Ptr.add s_v 1 32
    let t9 : Ptr := (Ptr.fn "Stream.Stream_bstr_c.bs_get_size")
    Mem.store t8 t9
    let t10 : Ptr ← Talloc.ta_zalloc_size s_v (16 : U64)
    let t11 : Ptr ← Talloc.ta_dbg_set_loc t10 Statics.str_302
    let t12 : Ptr ← Ta.Ta_h.ta_oom_p fuel t11
    let mut p_1 : Ptr := t12
    let t13 : Ptr ← Ptr.add s_v 1 80
    Mem.store t13 p_1
    let t14 : Ptr ← Mem.load Ptr data_p
    Talloc.ta_set_parent t14 p_1
    let t15 : Agg ← Mem.loadAgg data_p 16 8
    Mem.storeAgg p_1 t15 8
    return (1 : I32)
    : M I32)
  Mem.popFrame [data_p]
  pure result

end Stream.Stream.Stream_bstr_c
