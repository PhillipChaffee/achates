import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- Calls through a pointer of C type `int(*)(struct_stream*,void*,int)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(struct_stream*,void*,int)» where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- Calls through a pointer of C type `long(*)(struct_stream*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«long(*)(struct_stream*)» where
  call : Ptr → Ptr → M I64

/-- C function `mp_msg`. -/
class Ext.mp_msg where
  call : Ptr → I32 → Ptr → List VArg → M Unit

/-- C function `outside`. -/
class Ext.outside where
  call : I32 → M I32

/-- C function `unsequenced`. -/
class Ext.unsequenced where
  call : Ptr → M I32

end Fix
