import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_null_c

/-- C function `open_s`, ../.mpv/stream/stream_null.c:25.
-/
def open_s (fuel : Nat) (stream : Ptr) : M I32 := do
  let mut stream_v : Ptr := stream
  return (1 : I32)

end Stream.Stream.Stream_null_c
