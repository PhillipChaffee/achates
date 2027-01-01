import Achates
import Common.Statics
import Common.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Sys.Rational_h

/-- C function `av_inv_q`, /usr/include/x86_64-linux-gnu/libavutil/rational.h:159.
-/
def av_inv_q (fuel : Nat) (q : Agg) : M Agg := do
  let q_p ← Mem.alloca 8 4
  let r_1 ← Mem.alloca 8 4
  let result : Agg ← (do
    Mem.storeAgg q_p q 4
    let t1 : Ptr ← Ptr.add q_p 1 4
    let t2 : I32 ← Mem.load I32 t1
    Mem.store r_1 t2
    let t3 : I32 ← Mem.load I32 q_p
    let t4 : Ptr ← Ptr.add r_1 1 4
    Mem.store t4 t3
    let t5 : Agg ← Mem.loadAgg r_1 8 4
    return t5
    : M Agg)
  Mem.popFrame [q_p, r_1]
  pure result

/-- C function `av_q2d`, /usr/include/x86_64-linux-gnu/libavutil/rational.h:104.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def av_q2d (fuel : Nat) (a : Agg) : M F64 := do
  let a_p ← Mem.alloca 8 4
  let result : F64 ← (do
    Mem.storeAgg a_p a 4
    let t1 : I32 ← Mem.load I32 a_p
    let t2 : F64 ← F64.ofS t1
    let t3 : Ptr ← Ptr.add a_p 1 4
    let t4 : I32 ← Mem.load I32 t3
    let t5 : F64 ← F64.ofS t4
    return (t2 / t5)
    : M F64)
  Mem.popFrame [a_p]
  pure result

end Common.Sys.Rational_h
