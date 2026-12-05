import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
import Stream.Stream.Stream_bstr_c
import Stream.Stream.Stream_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_memory_c

/-- C function `open2`, ../.mpv/stream/stream_memory.c:21.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Ext.bstr_decode_hex] [Ext.bstr_eatstart] [Ext.mp_msg] [Ext.ta_xmemdup] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let data_1 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Ptr.add stream_v 1 88
    let t2 : Ptr ← Mem.load Ptr t1
    let t3 : Agg ← Misc.Bstr_h.bstr0 fuel t2
    Mem.storeAgg data_1 t3 8
    let t4 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel data_1 Statics.str_285
    let mut use_hex_2 : Bool := t4
    if (!use_hex_2) then
      let t5 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel data_1 Statics.str_286
      pure ()
    let t6 : Ptr ← Ptr.add args_v 1 40
    let t7 : Ptr ← Mem.load Ptr t6
    if (t7 != Ptr.null) then
      let t8 : Ptr ← Ptr.add args_v 1 40
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Agg ← Mem.loadAgg t9 16 8
      Mem.storeAgg data_1 t10 8
    let t11 : Agg ← Mem.loadAgg data_1 16 8
    let t12 : Agg ← Misc.Bstr_h.bstrdup fuel stream_v t11
    Mem.storeAgg data_1 t12 8
    let mut t15 : Bool := false
    if ((SInt.ofBool 32 use_hex_2) != 0) then
      let t13 : Agg ← Mem.loadAgg data_1 16 8
      let t14 : Bool ← Ext.bstr_decode_hex.call stream_v t13 data_1
      t15 := (!t14)
    if t15 then
      let t16 : Ptr ← Ptr.add stream_v 1 152
      let t17 : Ptr ← Mem.load Ptr t16
      Ext.mp_msg.call t17 (0 : I32) Statics.str_287 []
      return (0 : I32)
    let t18 : Agg ← Mem.loadAgg data_1 16 8
    let t19 : I32 ← Stream.Stream_bstr_c.stream_bstr_open2 fuel stream_v args_v t18
    return t19
    : M I32)
  Mem.popFrame [data_1]
  pure result

/-- C function `stream_memory_open`, ../.mpv/stream/stream_memory.c:50.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_memory_open [Adjacency] [Ext.Stream_Stream_c_stream_create_instance] [Ext.mp_cancel_test] [Ext.mp_log_new] [Ext.mp_msg] (fuel : Nat) (global : Ptr) (data : Ptr) (len : I32) : M Ptr := do
  let sargs_1 ← Mem.alloca 48 8
  let s_2 ← Mem.alloca 8 8
  let cl8 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut global_v : Ptr := global
    let mut data_v : Ptr := data
    let mut len_v : I32 := len
    let mut t1 : Unit := default
    if (decide (len_v ≥ (0 : I32))) then
      t1 := ()
    else
      Libc.«__assert_fail» Statics.str_150 Statics.str_288 (SInt.toU 32 (52 : I32)) Statics.str_289
      t1 := ()
    Mem.store sargs_1 global_v
    let t2 : Ptr ← Ptr.add sargs_1 1 8
    Mem.zero t2 8
    let t3 : Ptr ← Ptr.add sargs_1 1 16
    Mem.store t3 Statics.str_286
    let t4 : I32 ← SInt.shl (1 : I32) (SInt.toInt (1 : I32))
    let t5 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
    let t6 : Ptr ← Ptr.add sargs_1 1 24
    Mem.store t6 (SInt.bor (SInt.bor (0 : I32) t4) t5)
    let t7 : Ptr ← Ptr.add sargs_1 1 32
    Mem.store t7 Statics.g_stream_info_memory
    Mem.undefine cl8 16
    Mem.store cl8 data_v
    let t9 : Ptr ← Ptr.add cl8 1 8
    Mem.store t9 (SInt.toU 64 len_v)
    let t10 : Ptr ← Ptr.add sargs_1 1 40
    Mem.store t10 cl8
    Mem.store s_2 Ptr.null
    let t11 : I32 ← Stream.Stream_c.stream_create_with_args fuel sargs_1 s_2
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t12 : Ptr ← Mem.load Ptr s_2
        let mut oom_p__3 : Ptr := t12
        if (!(oom_p__3 != Ptr.null)) then
          Libc.abort
      if !((0 : I32) != 0) then break
    let t13 : Ptr ← Mem.load Ptr s_2
    return t13
    : M Ptr)
  Mem.popFrame [sargs_1, s_2, cl8]
  pure result

end Stream.Stream.Stream_memory_c
