import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

/-- C object `counter`. -/
def g_counter : Ptr := .obj 0 0
/-- C object `Constructs_c.filled`. -/
def g_Constructs_c_filled : Ptr := .obj 1 0
/-- C object `Constructs_c.limits_view`. -/
def g_Constructs_c_limits_view : Ptr := .obj 2 0
/-- C object `shared_limits`. -/
def g_shared_limits : Ptr := .obj 3 0
/-- C object `Constructs_c.names`. -/
def g_Constructs_c_names : Ptr := .obj 4 0
def str_5 : Ptr := .obj 5 0
def str_6 : Ptr := .obj 6 0
/-- C object `Constructs_c.one`. -/
def g_Constructs_c_one : Ptr := .obj 7 0
/-- C object `Constructs_c.origin`. -/
def g_Constructs_c_origin : Ptr := .obj 8 0
/-- C object `Constructs_c.table`. -/
def g_Constructs_c_table : Ptr := .obj 9 0
/-- C object `early_names_bad`. -/
def g_early_names_bad : Ptr := .obj 10 0
/-- C object `late_bad`. -/
def g_late_bad : Ptr := .obj 11 0
/-- C object `early_names_early`. -/
def g_early_names_early : Ptr := .obj 12 0
/-- C object `only_extern`, defined outside the selection. -/
def x_only_extern : Ptr := .obj 13 0
/-- C object `names_bad`. -/
def g_names_bad : Ptr := .obj 14 0
def str_15 : Ptr := .obj 15 0
/-- C object `Constructs_c.with_static.calls`. -/
def s_Constructs_c_with_static_calls : Ptr := .obj 16 0
def str_17 : Ptr := .obj 17 0
def str_18 : Ptr := .obj 18 0
def str_19 : Ptr := .obj 19 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 4 4
  Mem.allocStatic 1 40 4
  Mem.allocStatic 2 8 8
  Mem.allocStatic 3 12 4
  Mem.allocStatic 4 24 8
  Mem.allocString 5 [97] 2
  Mem.allocString 6 [98, 99] 3
  Mem.allocStatic 7 4 4
  Mem.allocStatic 8 8 4
  Mem.allocStatic 9 400 4
  Mem.allocStatic 10 8 8
  Mem.allocStatic 11 8 8
  Mem.allocStatic 12 8 8
  Mem.allocOpaque 13 4 4
  Mem.allocStatic 14 8 8
  Mem.allocString 15 [104, 101, 108, 108, 111] 6
  Mem.allocStatic 16 4 4
  Mem.allocString 17 [121, 101, 115] 4
  Mem.allocString 18 [110, 111] 3
  Mem.allocString 19 [9, 13, 7, 8, 12, 11, 27, 92, 39, 34, 63, 65, 65] 14

def init_1_0 : M Unit := do
  Mem.storeList Statics.g_Constructs_c_filled [(7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32), (7 : I32)]

def init_2_0 : M Unit := do
  Mem.store Statics.g_Constructs_c_limits_view Statics.g_shared_limits

def init_4_0 : M Unit := do
  Mem.storeList Statics.g_Constructs_c_names [Statics.str_5, Statics.str_6, Ptr.null]

def init_7_0 : M Unit := do
  Mem.store Statics.g_Constructs_c_one (Float32.ofBits 0x3f800000)

def init_8_0 : M Unit := do
  Mem.zero Statics.g_Constructs_c_origin 4
  let t1 : Ptr ← Ptr.add Statics.g_Constructs_c_origin 1 4
  Mem.store t1 (2 : I32)

def init_9_0 : M Unit := do
  Mem.storeList Statics.g_Constructs_c_table [(1 : I32), (2 : I32), (3 : I32)]
  let t2 : Ptr ← Ptr.add Statics.g_Constructs_c_table 1 12
  Mem.zero t2 388

def init_10_0 : M Unit := do
  Mem.store Statics.g_early_names_bad Statics.g_late_bad

def init_12_0 : M Unit := do
  Mem.store Statics.g_early_names_early Statics.g_early_names_bad

def init_11_0 : M Unit := do
  Mem.store Statics.g_late_bad Statics.x_only_extern

def init_14_0 : M Unit := do
  Mem.store Statics.g_names_bad Statics.g_late_bad

def init_3_0 : M Unit := do
  Mem.storeList Statics.g_shared_limits [(3 : I32), (5 : I32), (8 : I32)]

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  init_1_0
  init_2_0
  init_4_0
  init_7_0
  init_8_0
  init_9_0
  init_10_0
  init_12_0
  init_11_0
  init_14_0
  init_3_0
  Mem.setReadonly 2
  Mem.setReadonly 3
  Mem.setReadonly 10
  Mem.setReadonly 11
  Mem.setReadonly 12
  Mem.setReadonly 14
  pure ()

end Fix.Statics
