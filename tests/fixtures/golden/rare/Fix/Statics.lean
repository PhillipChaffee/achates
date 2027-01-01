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
/-- C object `of_one_parameter`. -/
def g_of_one_parameter : Ptr := .obj 5 0
/-- C object `shared`. -/
def g_shared : Ptr := .obj 6 0
/-- C object `to_elsewhere`, whose value is not emitted. -/
def g_to_elsewhere : Ptr := .obj 7 0
/-- C object `to_that`, whose value is not emitted. -/
def g_to_that : Ptr := .obj 8 0
/-- C object `Rare_c.counts_in_every_statement.in_while`. -/
def s_Rare_c_counts_in_every_statement_in_while : Ptr := .obj 9 0
/-- C object `Rare_c.counts_in_every_statement.in_do`. -/
def s_Rare_c_counts_in_every_statement_in_do : Ptr := .obj 10 0
/-- C object `Rare_c.counts_in_every_statement.in_for`. -/
def s_Rare_c_counts_in_every_statement_in_for : Ptr := .obj 11 0
/-- C object `Rare_c.counts_in_every_statement.in_case`. -/
def s_Rare_c_counts_in_every_statement_in_case : Ptr := .obj 12 0
/-- C object `Rare_c.counts_in_every_statement.in_default`. -/
def s_Rare_c_counts_in_every_statement_in_default : Ptr := .obj 13 0
/-- C object `Rare_c.counts_in_every_statement.in_then`. -/
def s_Rare_c_counts_in_every_statement_in_then : Ptr := .obj 14 0
/-- C object `Rare_c.counts_in_every_statement.in_else`. -/
def s_Rare_c_counts_in_every_statement_in_else : Ptr := .obj 15 0
/-- C object `Rare_c.counts_in_every_statement.in_label`. -/
def s_Rare_c_counts_in_every_statement_in_label : Ptr := .obj 16 0
/-- C object `Rare_c.attributes_of_locals.b`. -/
def s_Rare_c_attributes_of_locals_b : Ptr := .obj 17 0

def alloc_0 : M Unit := do
  Mem.allocStatic 0 4 4
  Mem.allocStatic 1 4 4
  Mem.allocStatic 2 4 4
  Mem.allocStatic 3 4 4
  Mem.allocStatic 4 4 4
  Mem.allocStatic 5 40 8
  Mem.allocStatic 6 4 4
  Mem.allocOpaque 7 8 8
  Mem.allocOpaque 8 8 8
  Mem.allocStatic 9 4 4
  Mem.allocStatic 10 4 4
  Mem.allocStatic 11 4 4
  Mem.allocStatic 12 4 4
  Mem.allocStatic 13 4 4
  Mem.allocStatic 14 4 4
  Mem.allocStatic 15 4 4
  Mem.allocStatic 16 4 4
  Mem.allocStatic 17 4 4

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

def init_5_0 : M Unit := do
  Mem.storeList Statics.g_of_one_parameter [(Ptr.fn "Rare_c.takes_int"), (Ptr.fn "Rare_c.takes_const"), (Ptr.fn "Rare_c.takes_long"), (Ptr.fn "Rare_c.gives_long"), (Ptr.fn "Rare_c.takes_more")]

def init_9_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_while (1 : I32)

def init_10_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_do (2 : I32)

def init_11_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_for (1 : I32)

def init_12_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_case (5 : I32)

def init_13_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_default (6 : I32)

def init_14_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_then (7 : I32)

def init_15_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_else (8 : I32)

def init_16_0 : M Unit := do
  Mem.store Statics.s_Rare_c_counts_in_every_statement_in_label (9 : I32)

def init_17_0 : M Unit := do
  Mem.store Statics.s_Rare_c_attributes_of_locals_b (1 : I32)

/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  alloc_0
  init_0_0
  init_1_0
  init_2_0
  init_3_0
  init_4_0
  init_5_0
  init_9_0
  init_10_0
  init_11_0
  init_12_0
  init_13_0
  init_14_0
  init_15_0
  init_16_0
  init_17_0
  pure ()

end Fix.Statics
