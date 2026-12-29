import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Sys.Bswap_h

/-- C function `av_bswap32`, /usr/include/x86_64-linux-gnu/libavutil/bswap.h:68.
-/
def av_bswap32 (fuel : Nat) (x : U32) : M U32 := do
  let mut x_v : U32 := x
  let t1 : U32 ← UInt.shl x_v (SInt.toInt (8 : I32))
  let t2 : U32 ← UInt.shr x_v (SInt.toInt (8 : I32))
  let t3 : U32 ← UInt.shl (UInt.bor (UInt.band t1 (SInt.toU 32 (65280 : I32))) (UInt.band t2 (SInt.toU 32 (255 : I32)))) (SInt.toInt (16 : I32))
  let t4 : U32 ← UInt.shr x_v (SInt.toInt (16 : I32))
  let t5 : U32 ← UInt.shl t4 (SInt.toInt (8 : I32))
  let t6 : U32 ← UInt.shr x_v (SInt.toInt (16 : I32))
  let t7 : U32 ← UInt.shr t6 (SInt.toInt (8 : I32))
  return (UInt.bor t3 (UInt.bor (UInt.band t5 (SInt.toU 32 (65280 : I32))) (UInt.band t7 (SInt.toU 32 (255 : I32)))))

/-- C function `av_bswap64`, /usr/include/x86_64-linux-gnu/libavutil/bswap.h:75.
-/
def av_bswap64 (fuel : Nat) (x : U64) : M U64 := do
  let mut x_v : U64 := x
  let t1 : U32 ← Sys.Bswap_h.av_bswap32 fuel (UInt.toU 32 x_v)
  let t2 : U64 ← UInt.shl (UInt.toU 64 t1) (SInt.toInt (32 : I32))
  let t3 : U64 ← UInt.shr x_v (SInt.toInt (32 : I32))
  let t4 : U32 ← Sys.Bswap_h.av_bswap32 fuel (UInt.toU 32 t3)
  return (UInt.bor t2 (UInt.toU 64 t4))

end Stream.Sys.Bswap_h
