import Achates
import Fix.Statics
import Fix.Externals
import Fix.Rare_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Rare_c

/-- C function `unit_of`, rare.c:24.
-/
def unit_of [Ext.Rare_h_depends_on_unit] (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← Ext.Rare_h_depends_on_unit.call x_v
  let t2 : I32 ← Rare_h.same_everywhere fuel x_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `braced_bits`, rare.c:33.
-/
def braced_bits (fuel : Nat) : M I32 := do
  let f_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let _ ← Mem.storeBits f_1 0 1 (UInt.toNat (SInt.toU 32 (1 : I32)))
    let _ ← Mem.storeBits f_1 1 4 (UInt.toNat (SInt.toU 32 (SInt.ofInt 32 (-3))))
    let _ ← Mem.storeBits f_1 5 1 (if false then 1 else 0)
    let _ ← Mem.storeBits f_1 6 9 (UInt.toNat (0 : U32))
    let t1 : Nat ← Mem.loadBits f_1 1 4
    return (SInt.ofInt 32 (Mem.signedBits 4 t1))
    : M I32)
  Mem.popFrame [f_1]
  pure result

/-- C function `bits_of_each_kind`, rare.c:38.
-/
def bits_of_each_kind (fuel : Nat) (n : I32) : M I32 := do
  let f_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut n_v : I32 := n
    let _ ← Mem.storeBits f_1 0 1 (UInt.toNat (SInt.toU 32 (1 : I32)))
    let _ ← Mem.storeBits f_1 1 4 (UInt.toNat (SInt.toU 32 n_v))
    let _ ← Mem.storeBits f_1 5 1 (if ((1 : I32) != 0) then 1 else 0)
    let _ ← Mem.storeBits f_1 6 9 (UInt.toNat (SInt.toU 32 (300 : I32)))
    let t1 : Bool := (n_v != 0)
    let t2 : Nat ← Mem.storeBits f_1 5 1 (if t1 then 1 else 0)
    let t3 : U32 := (SInt.toU 32 (3 : I32))
    let t4 : Nat ← Mem.storeBits f_1 6 9 (UInt.toNat t3)
    let t5 : Nat ← Mem.loadBits f_1 0 1
    let t6 : Nat ← Mem.loadBits f_1 1 4
    let t7 : I32 ← SInt.add (UInt.toS 32 (UInt.ofNat 32 t5)) (SInt.ofInt 32 (Mem.signedBits 4 t6))
    let t8 : Nat ← Mem.loadBits f_1 5 1
    let t9 : I32 ← SInt.add t7 (SInt.ofBool 32 (t8 != 0))
    let t10 : Nat ← Mem.loadBits f_1 6 9
    let t11 : I32 ← SInt.add t9 (UInt.toS 32 (UInt.ofNat 32 t10))
    return t11
    : M I32)
  Mem.popFrame [f_1]
  pure result

/-- C function `one_dimension_filled`, rare.c:45.
-/
def one_dimension_filled (fuel : Nat) : M I32 := do
  let a_1 ← Mem.alloca 24 4
  let p_2 ← Mem.alloca 32 4
  let result : I32 ← (do
    Mem.storeList a_1 [(1 : I32)]
    let t1 : Ptr ← Ptr.add a_1 1 4
    Mem.zero t1 8
    let t2 : Ptr ← Ptr.add a_1 1 12
    Mem.storeList t2 [(2 : I32), (3 : I32)]
    let t3 : Ptr ← Ptr.add a_1 1 20
    Mem.zero t3 4
    Mem.zero p_2 8
    let t4 : Ptr ← Ptr.add p_2 1 8
    Mem.store t4 (5 : I32)
    let t5 : Ptr ← Ptr.add p_2 1 12
    Mem.store t5 (6 : I32)
    let t6 : Ptr ← Ptr.add p_2 1 16
    Mem.zero t6 16
    let t7 : Ptr ← Ptr.add a_1 12 (SInt.toInt (1 : I32))
    let t8 : Ptr ← Ptr.add t7 4 (SInt.toInt (1 : I32))
    let t9 : I32 ← Mem.load I32 t8
    let t10 : Ptr ← Ptr.add p_2 8 (SInt.toInt (1 : I32))
    let t11 : Ptr ← Ptr.add t10 1 4
    let t12 : I32 ← Mem.load I32 t11
    let t13 : I32 ← SInt.add t9 t12
    let t14 : Ptr ← Ptr.add p_2 8 (SInt.toInt (3 : I32))
    let t15 : I32 ← Mem.load I32 t14
    let t16 : I32 ← SInt.add t13 t15
    return t16
    : M I32)
  Mem.popFrame [a_1, p_2]
  pure result

/-- C function `calls_among_elements`, rare.c:51.
-/
def calls_among_elements (fuel : Nat) (n : I32) : M I32 := do
  let a_1 ← Mem.alloca 16 4
  let result : I32 ← (do
    let mut n_v : I32 := n
    Mem.storeList a_1 [n_v]
    let t1 : I32 ← Rare_h.same_everywhere fuel n_v
    let t3 : Ptr ← Ptr.add a_1 1 4
    Mem.storeList t3 [t1, (3 : I32)]
    let t2 : I32 ← Rare_h.same_everywhere fuel (4 : I32)
    let t4 : Ptr ← Ptr.add a_1 1 12
    Mem.storeList t4 [t2]
    let t5 : Ptr ← Ptr.add a_1 4 (SInt.toInt (1 : I32))
    let t6 : I32 ← Mem.load I32 t5
    let t7 : Ptr ← Ptr.add a_1 4 (SInt.toInt (3 : I32))
    let t8 : I32 ← Mem.load I32 t7
    let t9 : I32 ← SInt.add t6 t8
    return t9
    : M I32)
  Mem.popFrame [a_1]
  pure result

/-- C function `long_list`, rare.c:57.
-/
def long_list (fuel : Nat) : M I32 := do
  let a_1 ← Mem.alloca 70 1
  let result : I32 ← (do
    Mem.storeList a_1 [(SInt.toU 8 (1 : I32)), (SInt.toU 8 (2 : I32)), (SInt.toU 8 (3 : I32)), (SInt.toU 8 (4 : I32)), (SInt.toU 8 (5 : I32)), (SInt.toU 8 (6 : I32)), (SInt.toU 8 (7 : I32)), (SInt.toU 8 (8 : I32)), (SInt.toU 8 (9 : I32)), (SInt.toU 8 (10 : I32)), (SInt.toU 8 (11 : I32)), (SInt.toU 8 (12 : I32)), (SInt.toU 8 (13 : I32)), (SInt.toU 8 (14 : I32)), (SInt.toU 8 (15 : I32)), (SInt.toU 8 (16 : I32)), (SInt.toU 8 (17 : I32)), (SInt.toU 8 (18 : I32)), (SInt.toU 8 (19 : I32)), (SInt.toU 8 (20 : I32)), (SInt.toU 8 (21 : I32)), (SInt.toU 8 (22 : I32)), (SInt.toU 8 (23 : I32)), (SInt.toU 8 (24 : I32)), (SInt.toU 8 (25 : I32)), (SInt.toU 8 (26 : I32)), (SInt.toU 8 (27 : I32)), (SInt.toU 8 (28 : I32)), (SInt.toU 8 (29 : I32)), (SInt.toU 8 (30 : I32)), (SInt.toU 8 (31 : I32)), (SInt.toU 8 (32 : I32)), (SInt.toU 8 (33 : I32)), (SInt.toU 8 (34 : I32)), (SInt.toU 8 (35 : I32)), (SInt.toU 8 (36 : I32)), (SInt.toU 8 (37 : I32)), (SInt.toU 8 (38 : I32)), (SInt.toU 8 (39 : I32)), (SInt.toU 8 (40 : I32)), (SInt.toU 8 (41 : I32)), (SInt.toU 8 (42 : I32)), (SInt.toU 8 (43 : I32)), (SInt.toU 8 (44 : I32)), (SInt.toU 8 (45 : I32)), (SInt.toU 8 (46 : I32)), (SInt.toU 8 (47 : I32)), (SInt.toU 8 (48 : I32)), (SInt.toU 8 (49 : I32)), (SInt.toU 8 (50 : I32)), (SInt.toU 8 (51 : I32)), (SInt.toU 8 (52 : I32)), (SInt.toU 8 (53 : I32)), (SInt.toU 8 (54 : I32)), (SInt.toU 8 (55 : I32)), (SInt.toU 8 (56 : I32)), (SInt.toU 8 (57 : I32)), (SInt.toU 8 (58 : I32)), (SInt.toU 8 (59 : I32)), (SInt.toU 8 (60 : I32)), (SInt.toU 8 (61 : I32)), (SInt.toU 8 (62 : I32)), (SInt.toU 8 (63 : I32)), (SInt.toU 8 (64 : I32))]
    let t1 : Ptr ← Ptr.add a_1 1 64
    Mem.storeList t1 [(SInt.toU 8 (65 : I32)), (SInt.toU 8 (66 : I32)), (SInt.toU 8 (67 : I32)), (SInt.toU 8 (68 : I32)), (SInt.toU 8 (69 : I32)), (SInt.toU 8 (70 : I32))]
    let t2 : Ptr ← Ptr.add a_1 1 (SInt.toInt (64 : I32))
    let t3 : U8 ← Mem.load U8 t2
    let t4 : Ptr ← Ptr.add a_1 1 (SInt.toInt (69 : I32))
    let t5 : U8 ← Mem.load U8 t4
    let t6 : I32 ← SInt.add (UInt.toS 32 t3) (UInt.toS 32 t5)
    return t6
    : M I32)
  Mem.popFrame [a_1]
  pure result

/-- C function `statics`, rare.c:72.
-/
def statics (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.g_by_char
  let t2 : I32 ← Mem.load I32 Statics.g_by_zero_char
  let t3 : I32 ← SInt.add t1 t2
  let t4 : I32 ← Mem.load I32 Statics.g_by_enum
  let t5 : I32 ← SInt.add t3 t4
  let t6 : I32 ← Mem.load I32 Statics.g_by_cast
  let t7 : I32 ← SInt.add t5 t6
  let t8 : I32 ← Mem.load I32 Statics.g_by_and
  let t9 : I32 ← SInt.add t7 t8
  return t9

/-- C function `not_of_bool`, rare.c:84.
-/
def not_of_bool (fuel : Nat) (b : Bool) : M Bool := do
  let mut b_v : Bool := b
  let mut c_1 : Bool := ((SInt.ofBool 32 (!b_v)) != 0)
  return c_1

/-- C function `negated_pointer`, rare.c:89.
-/
def negated_pointer (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  return (SInt.ofBool 32 (!(p_v != Ptr.null)))

/-- C function `truth_of_float`, rare.c:91.
-/
def truth_of_float (fuel : Nat) (d : F64) : M I32 := do
  let mut d_v : F64 := d
  return (SInt.ofBool 32 ((d_v != 0) && (!(d_v != 0))))

/-- C function `pointer_as_long`, rare.c:93.
-/
def pointer_as_long (fuel : Nat) (p : Ptr) : M I64 := do
  let mut p_v : Ptr := p
  let t1 : Nat ← Ptr.toNat p_v
  return (SInt.ofInt 64 t1)

/-- C function `pointer_as_unsigned`, rare.c:95.
-/
def pointer_as_unsigned (fuel : Nat) (p : Ptr) : M U64 := do
  let mut p_v : Ptr := p
  let t1 : Nat ← Ptr.toNat p_v
  return (UInt.ofNat 64 t1)

/-- C function `long_as_pointer`, rare.c:97.
-/
def long_as_pointer (fuel : Nat) (n : I64) : M Ptr := do
  let mut n_v : I64 := n
  return (Ptr.ofNat (UInt.toNat (SInt.toU 64 n_v)))

/-- C function `folded`, rare.c:99.
-/
def folded (fuel : Nat) : M U32 := do
  let a_1 ← Mem.alloca 36 4
  let result : U32 ← (do
    Mem.undefine a_1 36
    let t1 : Ptr ← Ptr.add a_1 4 (SInt.toInt (0 : I32))
    let t2 : U32 ← UInt.shr (UInt.bnot (0 : U32)) (SInt.toInt (4 : I32))
    let t3 : U32 ← UInt.shl (1 : U32) (SInt.toInt (3 : I32))
    let t4 : U32 := (UInt.bor t2 t3)
    Mem.store t1 t4
    let t5 : Ptr ← Ptr.add a_1 4 (SInt.toInt (1 : I32))
    let t6 : U64 ← UInt.div (36 : U64) (4 : U64)
    let t7 : U32 := (UInt.toU 32 t6)
    Mem.store t5 t7
    let t8 : Ptr ← Ptr.add a_1 4 (SInt.toInt (0 : I32))
    let t9 : U32 ← Mem.load U32 t8
    let t10 : Ptr ← Ptr.add a_1 4 (SInt.toInt (1 : I32))
    let t11 : U32 ← Mem.load U32 t10
    return (t9 + t11)
    : M U32)
  Mem.popFrame [a_1]
  pure result

/-- C function `packed_record_member`, rare.c:115.
-/
def packed_record_member (fuel : Nat) (s : Ptr) (v : Agg) : M I32 := do
  let v_p ← Mem.alloca 8 4
  let back_1 ← Mem.alloca 8 4
  let result : I32 ← (do
    let mut s_v : Ptr := s
    Mem.storeAgg v_p v 4
    let t1 : Ptr ← Ptr.add s_v 1 5
    let t2 : Agg ← Mem.loadAgg v_p 8 4
    Mem.storeAgg t1 t2 1
    let t3 : Ptr ← Ptr.add s_v 1 5
    let t4 : Agg ← Mem.loadAgg t3 8 1
    Mem.storeAgg back_1 t4 4
    let t5 : Ptr ← Ptr.add s_v 1 1
    let t6 : I32 ← Mem.loadBytes t5 4 1 >>= fun bs => monadLift (CVal.decode bs)
    let t7 : I32 ← Mem.load I32 back_1
    let t8 : I32 ← SInt.add t6 t7
    Mem.storeBytes t5 (CVal.encode t8) 1
    let t9 : Ptr ← Ptr.add s_v 1 21
    let t10 : Ptr ← Ptr.add back_1 1 4
    Mem.storeBytes t9 (CVal.encode t10) 1
    let t11 : Ptr ← Ptr.add s_v 1 1
    let t12 : I32 ← Mem.loadBytes t11 4 1 >>= fun bs => monadLift (CVal.decode bs)
    let t13 : Ptr ← Ptr.add s_v 1 21
    let t14 : Ptr ← Mem.loadBytes t13 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t15 : I32 ← Mem.load I32 t14
    let t16 : I32 ← SInt.add t12 t15
    return t16
    : M I32)
  Mem.popFrame [v_p, back_1]
  pure result

/-- C function `packed_float_read`, rare.c:123.
-/
def packed_float_read (fuel : Nat) (s : Ptr) : M F64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 13
  let t2 : F64 ← Mem.loadBytes t1 8 1 >>= fun bs => monadLift (CVal.decode bs)
  return t2

/-- C function `atomic_members`, rare.c:133.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atomic_members (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let t1 : I32 := (3 : I32)
  Mem.store s_v t1
  let t2 : I32 ← Mem.load I32 s_v
  Mem.store Statics.g_shared t2
  let t3 : Ptr ← Ptr.add s_v 1 4
  let t4 : I32 ← Mem.load I32 t3
  let t5 : I32 ← Mem.load I32 Statics.g_shared
  let t6 : I32 ← SInt.add t4 t5
  return t6

/-- C function `volatile_beside_call`, rare.c:141.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def volatile_beside_call [Ext.«int(*)(int,int,int,int)»] (fuel : Nat) (p : Ptr) (f : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut f_v : Ptr := f
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← (match f_v with
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int,int,int,int)».call f_v (1 : I32) (2 : I32) (3 : I32) (4 : I32))
  let t3 : I32 ← SInt.add t1 t2
  return t3

end Fix.Rare_c
