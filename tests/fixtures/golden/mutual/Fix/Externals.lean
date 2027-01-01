import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `pong_odd`. -/
class Ext.pong_odd where
  call : I32 → M I32

end Fix
