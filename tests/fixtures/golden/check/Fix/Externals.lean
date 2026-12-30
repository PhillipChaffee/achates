import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `vsnprintf`. -/
class Ext.vsnprintf where
  call : Ptr → U64 → Ptr → Ptr → M I32

/-- C function `vsscanf`. -/
class Ext.vsscanf where
  call : Ptr → Ptr → Ptr → M I32

end Fix
