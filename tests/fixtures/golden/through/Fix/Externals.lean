import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `Window_c.window_fill`. -/
class Ext.Window_c_window_fill where
  call : Ptr → Ptr → I32 → M I32

/-- C function `Window_c.window_size`. -/
class Ext.Window_c_window_size where
  call : Ptr → M I64

/-- Calls through a pointer of C type `int(*)(struct_stream*,void*,int)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«int(*)(struct_stream*,void*,int)» where
  call : Ptr → Ptr → Ptr → I32 → M I32

/-- Calls through a pointer of C type `long(*)(struct_stream*)` to a function the selection does not define: the pointer, then the call's arguments. -/
class Ext.«long(*)(struct_stream*)» where
  call : Ptr → Ptr → M I64

end Fix
