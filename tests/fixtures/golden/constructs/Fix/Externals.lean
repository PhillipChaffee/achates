import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `Edges_c.inc1`. -/
class Ext.Edges_c_inc1 where
  call : I32 → M I32

/-- Calls through a pointer of C type `int(*)(int)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(int)» where
  call : Ptr → I32 → M I32

end Fix
