import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

def str_0 : Ptr := .obj 0 0
def str_1 : Ptr := .obj 1 0
def str_2 : Ptr := .obj 2 0

def alloc_0 : M Unit := do
  Mem.allocString 0 [120, 32, 62, 61, 32, 48] 7
  Mem.allocString 1 [99, 104, 101, 99, 107, 46, 99] 8
  Mem.allocString 2 [105, 110, 116, 32, 104, 97, 108, 102, 40, 105, 110, 116, 41] 14

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  pure ()

end Fix.Statics
