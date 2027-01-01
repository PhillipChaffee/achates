import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `Order_c.w_atomic`. -/
class Ext.Order_c_w_atomic where
  call : Ptr → M I32

/-- C function `Order_c.w_statement`. -/
class Ext.Order_c_w_statement where
  call : Ptr → M I32

/-- C function `av_packet_alloc`. -/
class Ext.av_packet_alloc where
  call : M Ptr

/-- C function `avutil_version`. -/
class Ext.avutil_version where
  call : M U32

/-- C function `ext`. -/
class Ext.ext where
  call : I32 → M I32

/-- C function `ext_pointer`. -/
class Ext.ext_pointer where
  call : M Ptr

/-- C function `strcasecmp`. -/
class Ext.strcasecmp where
  call : Ptr → Ptr → M I32

/-- C function `swscale_version`. -/
class Ext.swscale_version where
  call : M U32

end Fix
