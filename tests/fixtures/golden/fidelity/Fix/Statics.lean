import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics

/-- C object `Fidelity_c.adj_a`. -/
def g_Fidelity_c_adj_a : Ptr := .obj 0 0
/-- C object `Fidelity_c.adj_b`. -/
def g_Fidelity_c_adj_b : Ptr := .obj 1 0
/-- C object `Fidelity_c.bf_static`. -/
def g_Fidelity_c_bf_static : Ptr := .obj 2 0
/-- C object `Fidelity_c.counter`. -/
def g_Fidelity_c_counter : Ptr := .obj 3 0
/-- C object `Fidelity_c.fid_member`. -/
def g_Fidelity_c_fid_member : Ptr := .obj 4 0
/-- C object `fid_outside_rec`, defined outside the selection. -/
def x_fid_outside_rec : Ptr := .obj 5 0
/-- C object `Fidelity_c.fid_ref`. -/
def g_Fidelity_c_fid_ref : Ptr := .obj 6 0
/-- C object `fid_outside`, defined outside the selection. -/
def x_fid_outside : Ptr := .obj 7 0
/-- C object `Fidelity_c.fold_table`. -/
def g_Fidelity_c_fold_table : Ptr := .obj 8 0
/-- C object `Fidelity_c.g_count`. -/
def g_Fidelity_c_g_count : Ptr := .obj 9 0
/-- C object `Fidelity_c.names`. -/
def g_Fidelity_c_names : Ptr := .obj 10 0
def str_11 : Ptr := .obj 11 0
def str_12 : Ptr := .obj 12 0
/-- C object `Fidelity_c.ofs_table`. -/
def g_Fidelity_c_ofs_table : Ptr := .obj 13 0
/-- C object `Fidelity_c.order_fns`. -/
def g_Fidelity_c_order_fns : Ptr := .obj 14 0
/-- C object `Fidelity_c.origin`. -/
def g_Fidelity_c_origin : Ptr := .obj 15 0
/-- C object `proto_late`. -/
def g_proto_late : Ptr := .obj 16 0
def str_17 : Ptr := .obj 17 0
/-- C object `compound literal 18`. -/
def cl_18 : Ptr := .obj 18 0
def str_19 : Ptr := .obj 19 0
/-- C object `compound literal 20`. -/
def cl_20 : Ptr := .obj 20 0
/-- C object `Fidelity_c.proto_table`. -/
def g_Fidelity_c_proto_table : Ptr := .obj 21 0
/-- C object `compound literal 22`. -/
def cl_22 : Ptr := .obj 22 0
def str_23 : Ptr := .obj 23 0
/-- C object `compound literal 24`. -/
def cl_24 : Ptr := .obj 24 0
def str_25 : Ptr := .obj 25 0
def str_26 : Ptr := .obj 26 0
/-- C object `compound literal 27`. -/
def cl_27 : Ptr := .obj 27 0
/-- C object `Fidelity_c.tab`. -/
def g_Fidelity_c_tab : Ptr := .obj 28 0
/-- C object `Fidelity_c.table`. -/
def g_Fidelity_c_table : Ptr := .obj 29 0
/-- C object `Fidelity_c.where`. -/
def g_Fidelity_c_where : Ptr := .obj 30 0
def str_31 : Ptr := .obj 31 0
def str_32 : Ptr := .obj 32 0
/-- C object `Fidelity_c.tick.n`. -/
def s_Fidelity_c_tick_n : Ptr := .obj 33 0
def str_34 : Ptr := .obj 34 0
def str_35 : Ptr := .obj 35 0
def str_36 : Ptr := .obj 36 0
def str_37 : Ptr := .obj 37 0
def str_38 : Ptr := .obj 38 0
def str_39 : Ptr := .obj 39 0
def str_40 : Ptr := .obj 40 0
def str_41 : Ptr := .obj 41 0
def str_42 : Ptr := .obj 42 0
def str_43 : Ptr := .obj 43 0
def str_44 : Ptr := .obj 44 0
def str_45 : Ptr := .obj 45 0
def str_46 : Ptr := .obj 46 0
def str_47 : Ptr := .obj 47 0
def str_48 : Ptr := .obj 48 0
/-- C object `Fidelity_c.t_case_constant_expressions.probes`. -/
def s_Fidelity_c_t_case_constant_expressions_probes : Ptr := .obj 49 0
/-- C object `Fidelity_c.t_case_constant_expressions.more`. -/
def s_Fidelity_c_t_case_constant_expressions_more : Ptr := .obj 50 0
def str_51 : Ptr := .obj 51 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 8 4
  Mem.allocStatic 1 8 4
  Mem.allocStatic 2 16 8
  Mem.allocStatic 3 4 4
  Mem.allocStatic 4 8 8
  Mem.allocOpaque 5 64 8
  Mem.allocStatic 6 8 8
  Mem.allocOpaque 7 4 4
  Mem.allocStatic 8 20 4
  Mem.allocStatic 9 4 4
  Mem.allocStatic 10 16 8
  Mem.allocString 11 [97, 98] 3
  Mem.allocString 12 [99, 100, 101] 4
  Mem.allocStatic 13 24 8
  Mem.allocStatic 14 16 8
  Mem.allocStatic 15 16 8
  Mem.allocStatic 16 24 8
  Mem.allocString 17 [108, 97, 116, 101] 5
  Mem.allocStatic 18 16 8
  Mem.allocString 19 [108, 56] 3
  Mem.allocStatic 20 4 4
  Mem.allocStatic 21 16 8
  Mem.allocStatic 22 24 8
  Mem.allocString 23 [108, 105, 116] 4
  Mem.allocStatic 24 24 8
  Mem.allocString 25 [120] 2
  Mem.allocString 26 [121, 122] 3
  Mem.allocStatic 27 8 4
  Mem.allocStatic 28 8 2
  Mem.allocStatic 29 16 8
  Mem.allocStatic 30 8 8
  Mem.allocString 31 [104, 101, 108, 108, 111, 44, 32, 119, 111, 114, 108, 100] 13
  Mem.allocString 32 [97, 98, 99] 4
  Mem.allocStatic 33 4 4
  Mem.allocString 34 [97, 98, 101] 4
  Mem.allocString 35 [98] 2
  Mem.allocString 36 [97, 98, 99, 120] 5
  Mem.allocString 37 [97, 98, 99, 121] 5
  Mem.allocString 38 [97, 98, 0, 99] 5
  Mem.allocString 39 [104, 101, 108, 108, 111] 6
  Mem.allocString 40 [120, 32, 61, 61, 32, 50] 7
  Mem.allocString 41 [102, 105, 100, 101, 108, 105, 116, 121, 46, 99] 11
  Mem.allocString 42 [108, 108, 32, 116, 95, 97, 115, 115, 101, 114, 116, 95, 102, 97, 105, 108, 115, 40, 118, 111, 105, 100, 41] 24
  Mem.allocString 43 [105, 117, 108, 100, 113, 115, 112] 8
  Mem.allocString 44 [102, 111, 117, 114] 5
  Mem.allocString 45 [105, 105, 105, 100] 5
  Mem.allocString 46 [113] 2
  Mem.allocString 47 [112] 2
  Mem.allocString 48 [99] 2
  Mem.allocStatic 49 44 4

def alloc_1 : M Unit := do
  Mem.allocStatic 50 36 4
  Mem.allocString 51 [99, 104, 97, 110, 103, 101, 100] 8

def init_2_0 : M Unit := do
  Mem.zero Statics.g_Fidelity_c_bf_static 1
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 1
  let _ ← Mem.storeBits t1 0 1 (if ((1 : I32) != 0) then 1 else 0)
  let t2 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 1
  let _ ← Mem.storeBits t2 1 1 (if false then 1 else 0)
  let t3 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 1
  let _ ← Mem.storeBits t3 5 5 (UInt.toNat (SInt.toU 32 (SInt.ofInt 32 (-3))))
  let t4 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 2
  let _ ← Mem.storeBits t4 2 13 (UInt.toNat (SInt.toU 32 (5000 : I32)))
  let t5 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 8
  let _ ← Mem.storeBits t5 0 40 (UInt.toNat (SInt.toU 64 (SInt.toS 64 (SInt.ofInt 32 (-2)))))
  let t6 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 13
  let _ ← Mem.storeBits t6 0 2 (UInt.toNat (SInt.toU 32 (2 : I32)))
  let t7 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 14
  Mem.store t7 (SInt.toU 8 (9 : I32))

def init_4_0 : M Unit := do
  let t8 : Ptr ← Ptr.add Statics.x_fid_outside_rec 1 8
  let t9 : Ptr ← Ptr.add t8 16 (SInt.toInt (1 : I32))
  let t10 : Ptr ← Ptr.add t9 1 (SInt.toInt (2 : I32))
  Mem.store Statics.g_Fidelity_c_fid_member t10

def init_6_0 : M Unit := do
  Mem.store Statics.g_Fidelity_c_fid_ref Statics.x_fid_outside

def init_8_0 : M Unit := do
  let t11 : I32 ← SInt.add (32 : I32) (SInt.ofBool 32 false)
  Mem.storeList Statics.g_Fidelity_c_fold_table [t11, (7 : I32), (SInt.ofBool 32 ((3 : I32) != 0)), (SInt.ofBool 32 ((2 : I32) != 0)), (6 : I32)]

def init_9_0 : M Unit := do
  Mem.store Statics.g_Fidelity_c_g_count (5 : I32)

def init_10_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_names [Statics.str_11, Statics.str_12]

def init_13_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_ofs_table [(0 : U64), (27 : U64), (8 : U64)]

def init_14_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_order_fns [(Ptr.fn "Fidelity_c.order_inc"), (Ptr.fn "Fidelity_c.order_dbl")]

def init_15_0 : M Unit := do
  Mem.store Statics.g_Fidelity_c_origin (1 : I32)
  let t12 : Ptr ← Ptr.add Statics.g_Fidelity_c_origin 1 4
  Mem.store t12 (SInt.toS 8 (111 : I32))
  let t13 : Ptr ← Ptr.add Statics.g_Fidelity_c_origin 1 8
  Mem.store t13 (SInt.toS 64 (2 : I32))

def init_16_0 : M Unit := do
  Mem.store Statics.g_proto_late Statics.str_17
  Mem.storeList Statics.cl_18 [Statics.str_19, Ptr.null]
  let t14 : Ptr ← Ptr.add Statics.g_proto_late 1 8
  Mem.store t14 Statics.cl_18
  Mem.storeList Statics.cl_20 [(40 : I32)]
  let t15 : Ptr ← Ptr.add Statics.g_proto_late 1 16
  Mem.store t15 Statics.cl_20

def init_21_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_proto_table [Statics.g_proto_late]
  Mem.store Statics.cl_22 Statics.str_23
  Mem.storeList Statics.cl_24 [Statics.str_25, Statics.str_26, Ptr.null]
  let t16 : Ptr ← Ptr.add Statics.cl_22 1 8
  Mem.store t16 Statics.cl_24
  Mem.storeList Statics.cl_27 [(7 : I32), (8 : I32)]
  let t17 : Ptr ← Ptr.add Statics.cl_22 1 16
  Mem.store t17 Statics.cl_27
  let t18 : Ptr ← Ptr.add Statics.g_Fidelity_c_proto_table 1 8
  Mem.storeList t18 [Statics.cl_22]

def init_28_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_tab [(SInt.toU 16 (10 : I32)), (SInt.toU 16 (20 : I32)), (SInt.toU 16 (30 : I32)), (SInt.toU 16 (40 : I32))]

def init_29_0 : M Unit := do
  Mem.storeList Statics.g_Fidelity_c_table [(Ptr.fn "Fidelity_c.twice"), (Ptr.fn "Fidelity_c.negate")]

def init_30_0 : M Unit := do
  Mem.store Statics.g_Fidelity_c_where Statics.g_Fidelity_c_origin

def init_33_0 : M Unit := do
  Mem.store Statics.s_Fidelity_c_tick_n (100 : I32)

def init_49_0 : M Unit := do
  Mem.storeList Statics.s_Fidelity_c_t_case_constant_expressions_probes [(4 : I32), (16 : I32), (9 : I32), (SInt.ofInt 32 (-11)), (40 : I32), (98 : I32), (33 : I32), (46 : I32), (8 : I32), (0 : I32), (5 : I32)]

def init_50_0 : M Unit := do
  Mem.storeList Statics.s_Fidelity_c_t_case_constant_expressions_more [(10 : I32), (12 : I32), (SInt.ofInt 32 (-3)), (62 : I32), (69 : I32), (80 : I32), (90 : I32), (81 : I32), (1 : I32)]

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  alloc_1
  init_2_0
  init_4_0
  init_6_0
  init_8_0
  init_9_0
  init_10_0
  init_13_0
  init_14_0
  init_15_0
  init_16_0
  init_21_0
  init_28_0
  init_29_0
  init_30_0
  init_33_0
  init_49_0
  init_50_0
  Mem.setReadonly 4
  Mem.setReadonly 6
  Mem.setReadonly 8
  Mem.setReadonly 10
  Mem.setReadonly 13
  Mem.setReadonly 14
  Mem.setReadonly 15
  Mem.setReadonly 16
  Mem.setReadonly 18
  Mem.setReadonly 21
  Mem.setReadonly 22
  Mem.setReadonly 24
  Mem.setReadonly 28
  Mem.setReadonly 29
  Mem.setReadonly 30
  Mem.setReadonly 49
  Mem.setReadonly 50
  pure ()

end Fix.Statics
