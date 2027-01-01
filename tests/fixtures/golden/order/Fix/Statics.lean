import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

/-- C object `global`. -/
def g_global : Ptr := .obj 0 0
/-- C object `Order_c.w_static.calls`. -/
def s_Order_c_w_static_calls : Ptr := .obj 1 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 4 4
  Mem.allocStatic 1 4 4

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  pure ()

end Fix.Statics
