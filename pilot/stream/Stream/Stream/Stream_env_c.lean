import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
import Stream.Stream.Stream_bstr_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_env_c

/-- C function `open2`, ../.mpv/stream/stream_env.c:23.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Ext.bstr_eatstart] [Ext.getenv] [Ext.mp_msg] [Ext.ta_xmemdup] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let data_1 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Ptr.add stream_v 1 88
    let t2 : Ptr ← Mem.load Ptr t1
    let t3 : Agg ← Misc.Bstr_h.bstr0 fuel t2
    Mem.storeAgg data_1 t3 8
    let t4 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel data_1 Statics.str_303
    let t5 : Agg ← Mem.loadAgg data_1 16 8
    let t6 : Ptr ← Misc.Bstr_h.bstrdup0 fuel stream_v t5
    let mut name_2 : Ptr := t6
    let t7 : Ptr ← Ext.getenv.call name_2
    let mut val_3 : Ptr := t7
    Talloc.ta_free name_2
    if (!(val_3 != Ptr.null)) then
      let t8 : Ptr ← Ptr.add stream_v 1 152
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Ptr ← Ptr.add data_1 1 8
      let t11 : U64 ← Mem.load U64 t10
      let t12 : Ptr ← Mem.load Ptr data_1
      let mut t14 : Ptr := default
      if (t12 != Ptr.null) then
        let t13 : Ptr ← Mem.load Ptr data_1
        t14 := t13
      else
        t14 := Statics.str_57
      Ext.mp_msg.call t9 (0 : I32) Statics.str_304 [(VArg.sint "int" (UInt.toS 32 t11)), (VArg.ptr "char" t14)]
      return (0 : I32)
    let t15 : Agg ← Misc.Bstr_h.bstr0 fuel val_3
    let t16 : Agg ← Misc.Bstr_h.bstrdup fuel stream_v t15
    Mem.storeAgg data_1 t16 8
    let t17 : Agg ← Mem.loadAgg data_1 16 8
    let t18 : I32 ← Stream.Stream_bstr_c.stream_bstr_open2 fuel stream_v args_v t17
    return t18
    : M I32)
  Mem.popFrame [data_1]
  pure result

end Stream.Stream.Stream_env_c
