import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

def str_0 : Ptr := .obj 0 0

def alloc_0 : M Unit := do
  Mem.allocString 0 [114, 101, 97, 100, 105, 110, 103, 32, 37, 115, 10] 12

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  pure ()

end Fix.Statics
