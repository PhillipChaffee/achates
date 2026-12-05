import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_h

/-- C function `stream_tell`, ../.mpv/stream/stream.h:385.
-/
def stream_tell (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 56
  let t2 : I64 ← Mem.load I64 t1
  let t3 : Ptr ← Ptr.add s_v 1 200
  let t4 : U32 ← Mem.load U32 t3
  let t5 : I64 ← SInt.add t2 (UInt.toS 64 t4)
  let t6 : Ptr ← Ptr.add s_v 1 204
  let t7 : U32 ← Mem.load U32 t6
  let t8 : I64 ← SInt.sub t5 (UInt.toS 64 t7)
  return t8

end Stream.Stream.Stream_h
