import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

/-- C object `Heap_c.in_use`. -/
def g_Heap_c_in_use : Ptr := .obj 0 0
def str_1 : Ptr := .obj 1 0
def str_2 : Ptr := .obj 2 0
def str_3 : Ptr := .obj 3 0
def str_4 : Ptr := .obj 4 0
def str_5 : Ptr := .obj 5 0
/-- C object `stderr`, defined outside the selection. -/
def x_stderr : Ptr := .obj 6 0
/-- C object `stdout`, defined outside the selection. -/
def x_stdout : Ptr := .obj 7 0
def str_8 : Ptr := .obj 8 0
def str_9 : Ptr := .obj 9 0
def str_10 : Ptr := .obj 10 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 8 8
  Mem.allocString 1 [101, 45, 62, 108, 105, 115, 116, 32, 61, 61, 32, 108] 13
  Mem.allocString 2 [104, 101, 97, 112, 46, 99] 7
  Mem.allocString 3 [118, 111, 105, 100, 32, 108, 105, 115, 116, 95, 114, 101, 109, 111, 118, 101, 40, 115, 116, 114, 117, 99, 116, 32, 108, 105, 115, 116, 32, 42, 44, 32, 115, 116, 114, 117, 99, 116, 32, 105, 116, 101, 109, 32, 42, 41] 47
  Mem.allocString 4 [115, 116, 101, 112, 32, 61, 61, 32, 45, 49, 32, 124, 124, 32, 115, 116, 101, 112, 32, 61, 61, 32, 49] 24
  Mem.allocString 5 [115, 116, 114, 117, 99, 116, 32, 105, 116, 101, 109, 32, 42, 105, 116, 101, 109, 95, 110, 101, 97, 114, 40, 115, 116, 114, 117, 99, 116, 32, 105, 116, 101, 109, 32, 42, 44, 32, 105, 110, 116, 41] 43
  Mem.allocOpaque 6 8 8
  Mem.allocOpaque 7 8 8
  Mem.allocString 8 [37, 100, 32, 105, 116, 101, 109, 115, 10] 10
  Mem.allocString 9 [98, 105, 103] 4
  Mem.allocString 10 [37, 102] 3

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  pure ()

end Fix.Statics
