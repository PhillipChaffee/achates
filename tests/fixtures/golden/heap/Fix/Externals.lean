import Achates

/-! Functions the emitted code calls and the selection does not define.
Each is a parameter: a definition that needs one says so in its signature.
Emitted by Achates from C; do not edit. -/

open Achates

namespace Fix

/-- C function `clock_gettime`. -/
class Ext.clock_gettime where
  call : I32 → Ptr → M I32

/-- C function `fflush`. -/
class Ext.fflush where
  call : Ptr → M I32

/-- C function `fprintf`. -/
class Ext.fprintf where
  call : Ptr → Ptr → List VArg → M I32

/-- C function `fwrite`. -/
class Ext.fwrite where
  call : Ptr → U64 → U64 → Ptr → M U64

/-- C function `getcwd`. -/
class Ext.getcwd where
  call : Ptr → U64 → M Ptr

/-- C function `getenv`. -/
class Ext.getenv where
  call : Ptr → M Ptr

/-- C function `pthread_getcpuclockid`. -/
class Ext.pthread_getcpuclockid where
  call : U64 → Ptr → M I32

/-- C function `pthread_mutex_lock`. -/
class Ext.pthread_mutex_lock where
  call : Ptr → M I32

/-- C function `pthread_mutex_unlock`. -/
class Ext.pthread_mutex_unlock where
  call : Ptr → M I32

/-- C function `pthread_self`. -/
class Ext.pthread_self where
  call : M U64

/-- C function `pthread_setname_np`. -/
class Ext.pthread_setname_np where
  call : U64 → Ptr → M I32

/-- C function `qsort`. -/
class Ext.qsort where
  call : Ptr → U64 → U64 → Ptr → M Unit

/-- C function `ta_asprintf`. -/
class Ext.ta_asprintf where
  call : Ptr → Ptr → List VArg → M Ptr

end Fix
