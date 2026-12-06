import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_mpv_c

/-- C function `open_mpv`, ../.mpv/stream/stream_mpv.c:23.
-/
def open_mpv (fuel : Nat) (st : Ptr) : M I32 := do
  let mut st_v : Ptr := st
  let t1 : Ptr ← Ptr.add st_v 1 128
  let t2 : Ptr := Statics.str_126
  Mem.store t1 t2
  return (1 : I32)

end Stream.Stream.Stream_mpv_c
