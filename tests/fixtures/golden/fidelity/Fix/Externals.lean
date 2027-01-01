import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- Calls through a pointer of C type `int(*)(const_int*,int,int)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(const_int*,int,int)» where
  call : Ptr → Ptr → I32 → I32 → M I32

/-- Calls through a pointer of C type `int(*)(int)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(int)» where
  call : Ptr → I32 → M I32

/-- Calls through a pointer of C type `int(*)(struct_order_box*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(struct_order_box*)» where
  call : Ptr → Ptr → M I32

end Fix
