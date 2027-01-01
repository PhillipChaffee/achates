import Achates
import Common.Statics
import Common.Externals
import Common.Sys.Rational_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Sys.Timestamp_h

/-- C function `av_ts_make_time_string`, /usr/include/x86_64-linux-gnu/libavutil/timestamp.h:65.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def av_ts_make_time_string [Ext.snprintf] (fuel : Nat) (buf : Ptr) (ts : I64) (tb : Ptr) : M Ptr := do
  let mut buf_v : Ptr := buf
  let mut ts_v : I64 := ts
  let mut tb_v : Ptr := tb
  if (ts_v == (UInt.toS 64 (9223372036854775808 : U64))) then
    let t1 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 (32 : I32)) Statics.str_192 []
    pure ()
  else
    let t2 : Agg ← Mem.loadAgg tb_v 8 4
    let t3 : F64 ← Sys.Rational_h.av_q2d fuel t2
    let t4 : F64 ← F64.ofS ts_v
    let t5 : I32 ← Ext.snprintf.call buf_v (SInt.toU 64 (32 : I32)) Statics.str_193 [(VArg.f64 (t3 * t4))]
    pure ()
  return buf_v

end Common.Sys.Timestamp_h
