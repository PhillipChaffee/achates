import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_mf_c

/-- C function `mf_stream_open`, ../.mpv/stream/stream_mf.c:29.
-/
def mf_stream_open (fuel : Nat) (stream : Ptr) : M I32 := do
  let mut stream_v : Ptr := stream
  let t1 : Ptr ← Ptr.add stream_v 1 128
  let t2 : Ptr := Statics.str_124
  Mem.store t1 t2
  return (1 : I32)

end Stream.Stream.Stream_mf_c
