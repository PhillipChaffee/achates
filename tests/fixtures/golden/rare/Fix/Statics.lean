import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

/-- C object `by_and`. -/
def g_by_and : Ptr := .obj 0 0
/-- C object `by_cast`. -/
def g_by_cast : Ptr := .obj 1 0
/-- C object `by_char`. -/
def g_by_char : Ptr := .obj 2 0
/-- C object `by_enum`. -/
def g_by_enum : Ptr := .obj 3 0
/-- C object `by_zero_char`. -/
def g_by_zero_char : Ptr := .obj 4 0
/-- C object `shared`. -/
def g_shared : Ptr := .obj 5 0
/-- C object `to_elsewhere`. -/
def g_to_elsewhere : Ptr := .obj 6 0
/-- C object `to_that`. -/
def g_to_that : Ptr := .obj 7 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 4 4
  Mem.allocStatic 1 4 4
  Mem.allocStatic 2 4 4
  Mem.allocStatic 3 4 4
  Mem.allocStatic 4 4 4
  Mem.allocStatic 5 4 4
  Mem.allocStatic 6 8 8
  Mem.allocStatic 7 8 8

def init_0_0 : M Unit := do
  Mem.store Statics.g_by_and (SInt.ofBool 32 false)

def init_1_0 : M Unit := do
  Mem.store Statics.g_by_cast (SInt.ofBool 32 ((SInt.toS 32 (SInt.toS 8 (3 : I32))) != 0))

def init_2_0 : M Unit := do
  Mem.store Statics.g_by_char (5 : I32)

def init_3_0 : M Unit := do
  Mem.store Statics.g_by_enum (7 : I32)

def init_4_0 : M Unit := do
  Mem.store Statics.g_by_zero_char (6 : I32)

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  init_0_0
  init_1_0
  init_2_0
  init_3_0
  init_4_0
  pure ()

end Fix.Statics
