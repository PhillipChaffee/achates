import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Constructs_c

/-- C function `atomic_bump`, constructs.c:37.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atomic_bump (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.g_counter
  let mut v_1 : I32 := t1
  let t2 : I32 ← SInt.add v_1 (1 : I32)
  Mem.store Statics.g_counter t2
  return v_1

/-- C function `float_step`, constructs.c:43.
-/
def float_step (fuel : Nat) (x : F32) : M F32 := do
  let mut x_v : F32 := x
  let t1 : F32 := x_v
  let t2 : F32 := (t1 + 1)
  x_v := t2
  let t3 : F32 := (x_v - (Float32.ofBits 0x3f000000))
  x_v := t3
  let t4 : F32 := x_v
  let t5 : F32 := (t4 - 1)
  x_v := t5
  return t4

/-- C function `float_ops`, constructs.c:49.
-/
def float_ops (fuel : Nat) (a : F64) (b : F64) : M F64 := do
  let mut a_v : F64 := a
  let mut b_v : F64 := b
  return (((-a_v) * b_v) / (a_v - b_v))

/-- C function `expected`, constructs.c:53.
-/
def expected (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  if ((SInt.toS 64 (SInt.ofBool 32 (decide (x_v > (3 : I32))))) != 0) then
    return (1 : I32)
  return (0 : I32)

/-- C function `unreachable`, constructs.c:59.
-/
def unreachable (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  if (x_v != 0) then
    return (1 : I32)
  ub "__builtin_unreachable was reached"
  ub "control reached the end of a function that returns a value"

/-- C function `not_of`, constructs.c:67.
-/
def not_of (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.add (SInt.ofBool 32 (!(x_v != 0))) (SInt.ofBool 32 (!(!((SInt.band x_v (2 : I32)) != 0))))
  return t1

/-- C function `complement`, constructs.c:69.
-/
def complement (fuel : Nat) (c : U8) : M I32 := do
  let mut c_v : U8 := c
  return (SInt.bnot (UInt.toS 32 c_v))

/-- C function `to_integer`, constructs.c:71.
-/
def to_integer (fuel : Nat) (p : Ptr) : M I64 := do
  let mut p_v : Ptr := p
  let t1 : Nat ← Ptr.toNat p_v
  return (SInt.ofInt 64 t1)

/-- C function `from_integer`, constructs.c:73.
-/
def from_integer (fuel : Nat) (i : I64) : M Ptr := do
  let mut i_v : I64 := i
  return (Ptr.ofNat (UInt.toNat (SInt.toU 64 i_v)))

/-- C function `from_bool`, constructs.c:75.
-/
def from_bool (fuel : Nat) (b : Bool) : M F64 := do
  let mut b_v : Bool := b
  return (if b_v then (1 : F64) else 0)

/-- C function `narrow`, constructs.c:77.
-/
def narrow (fuel : Nat) (d : F64) : M F32 := do
  let mut d_v : F64 := d
  return (Float.toFloat32 d_v)

/-- C function `compound_shift`, constructs.c:79.
-/
def compound_shift (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.shl x_v (SInt.toInt (2 : I32))
  x_v := t1
  let t2 : I32 ← SInt.shr x_v (SInt.toInt (1 : I32))
  x_v := t2
  let t3 : I32 := (SInt.bor x_v (3 : I32))
  x_v := t3
  let t4 : I32 := (SInt.band x_v (127 : I32))
  x_v := t4
  let t5 : I32 := (SInt.bxor x_v (5 : I32))
  x_v := t5
  let t6 : I32 ← SInt.rem x_v (7 : I32)
  x_v := t6
  return x_v

/-- C function `advance`, constructs.c:89.
-/
def advance (fuel : Nat) (p : Ptr) (n : I32) : M Ptr := do
  let mut p_v : Ptr := p
  let mut n_v : I32 := n
  let t1 : Ptr ← Ptr.add p_v 4 (SInt.toInt n_v)
  p_v := t1
  let t2 : Ptr ← Ptr.sub p_v 4 (SInt.toInt (1 : I32))
  p_v := t2
  return p_v

/-- C function `ptr_diff`, constructs.c:95.
-/
def ptr_diff (fuel : Nat) (a : Ptr) (b : Ptr) : M I64 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : I64 ← Ptr.diff a_v b_v 4
  return t1

/-- C function `array_fill`, constructs.c:102.
-/
def array_fill (fuel : Nat) : M I32 := do
  let a_1 ← Mem.alloca 80 4
  let b_2 ← Mem.alloca 12 4
  let result : I32 ← (do
    Mem.storeList a_1 [(1 : I32), (2 : I32)]
    let t1 : Ptr ← Ptr.add a_1 1 8
    Mem.zero t1 4
    let t2 : Ptr ← Ptr.add a_1 1 12
    Mem.zero t2 4
    let t3 : Ptr ← Ptr.add a_1 1 16
    Mem.zero t3 4
    let t4 : Ptr ← Ptr.add a_1 1 20
    Mem.zero t4 4
    let t5 : Ptr ← Ptr.add a_1 1 24
    Mem.zero t5 4
    let t6 : Ptr ← Ptr.add a_1 1 28
    Mem.zero t6 4
    let t7 : Ptr ← Ptr.add a_1 1 32
    Mem.zero t7 4
    let t8 : Ptr ← Ptr.add a_1 1 36
    Mem.zero t8 4
    let t9 : Ptr ← Ptr.add a_1 1 40
    Mem.storeList t9 [(5 : I32)]
    let t10 : Ptr ← Ptr.add a_1 1 44
    Mem.zero t10 36
    Mem.storeList b_2 [(0 : I32)]
    let t11 : Ptr ← Ptr.add b_2 1 4
    Mem.zero t11 8
    let t12 : Ptr ← Ptr.add a_1 4 (SInt.toInt (10 : I32))
    let t13 : I32 ← Mem.load I32 t12
    let t14 : Ptr ← Ptr.add b_2 4 (SInt.toInt (2 : I32))
    let t15 : I32 ← Mem.load I32 t14
    let t16 : I32 ← SInt.add t13 t15
    let t17 : Ptr ← Ptr.add Statics.g_Constructs_c_table 4 (SInt.toInt (2 : I32))
    let t18 : I32 ← Mem.load I32 t17
    let t19 : I32 ← SInt.add t16 t18
    let t20 : Ptr ← Ptr.add Statics.g_Constructs_c_filled 4 (SInt.toInt (9 : I32))
    let t21 : I32 ← Mem.load I32 t20
    let t22 : I32 ← SInt.add t19 t21
    return t22
    : M I32)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `union_init`, constructs.c:108.
-/
def union_init (fuel : Nat) : M I32 := do
  let w_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.store w_1 (SInt.toU 32 (3 : I32))
    let t1 : U32 ← Mem.load U32 w_1
    let t2 : U32 ← Mem.load U32 Statics.g_Constructs_c_one
    let t3 : I32 ← SInt.add (UInt.toS 32 t1) (UInt.toS 32 t2)
    return t3
    : M I32)
  Mem.popFrame [w_1]
  pure result

/-- C function `bits_init`, constructs.c:113.
-/
def bits_init (fuel : Nat) : M I32 := do
  let b_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let _ ← Mem.storeBits b_1 0 3 (UInt.toNat (SInt.toU 32 (1 : I32)))
    let _ ← Mem.storeBits b_1 3 5 (UInt.toNat (SInt.toU 32 (2 : I32)))
    let t1 : Nat ← Mem.loadBits b_1 0 3
    return (UInt.toS 32 (UInt.ofNat 32 t1))
    : M I32)
  Mem.popFrame [b_1]
  pure result

/-- C function `make_bits`, constructs.c:129.
-/
def make_bits (fuel : Nat) : M Agg := do
  let b_1 ← Mem.alloca 4 4
  let result : Agg ← (do
    let _ ← Mem.storeBits b_1 0 3 (UInt.toNat (SInt.toU 32 (0 : I32)))
    let _ ← Mem.storeBits b_1 3 5 (UInt.toNat (0 : U32))
    let t1 : Agg ← Mem.loadAgg b_1 4 4
    return t1
    : M Agg)
  Mem.popFrame [b_1]
  pure result

/-- C function `struct_ops`, constructs.c:138.
-/
def struct_ops (fuel : Nat) : M I32 := do
  let p_1 ← Mem.alloca 8 4
  let w_3 ← Mem.alloca 36 4
  let result : I32 ← (do
    let t1 : Agg ← Mem.loadAgg Statics.g_Constructs_c_origin 8 4
    Mem.storeAgg p_1 t1 4
    let mut q_2 : Ptr := p_1
    let t2 : I32 := (4 : I32)
    Mem.store q_2 t2
    Mem.store w_3 (2 : I32)
    let t3 : Ptr ← Ptr.add w_3 1 4
    Mem.storeList t3 [(1 : I32), (2 : I32)]
    let t4 : Ptr ← Ptr.add w_3 1 12
    Mem.zero t4 24
    let t5 : I32 ← Mem.load I32 p_1
    let t6 : Ptr ← Ptr.add q_2 1 4
    let t7 : I32 ← Mem.load I32 t6
    let t8 : I32 ← SInt.add t5 t7
    let t9 : Ptr ← Ptr.add w_3 1 4
    let t10 : Ptr ← Ptr.add t9 4 (SInt.toInt (1 : I32))
    let t11 : I32 ← Mem.load I32 t10
    let t12 : I32 ← SInt.add t8 t11
    let t13 : I32 ← Mem.load I32 w_3
    let t14 : I32 ← SInt.add t12 t13
    return t14
    : M I32)
  Mem.popFrame [p_1, w_3]
  pure result

/-- C function `comma_effects`, constructs.c:146.
-/
def comma_effects (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut y_1 : I32 := (0 : I32)
  let mut i_2 : I32 := (0 : I32)
  let mut j_3 : I32 := (1 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < x_v)) then break
    for _ in Once.mk do
      let t1 : I32 ← SInt.add y_1 j_3
      y_1 := t1
    let t2 : I32 := i_2
    let t3 : I32 ← SInt.add t2 1
    i_2 := t3
    let t4 : I32 := j_3
    let t5 : I32 ← SInt.add t4 1
    j_3 := t5
  let t6 : I32 := x_v
  let t7 : I32 ← SInt.add t6 1
  x_v := t7
  return y_1

/-- C function `conditional_kinds`, constructs.c:153.
-/
def conditional_kinds (fuel : Nat) (x : I32) (d : F64) : M I32 := do
  let mut x_v : I32 := x
  let mut d_v : F64 := d
  let mut t2 : I32 := default
  if (x_v != 0) then
    let t1 : I32 ← F64.toS 32 d_v
    t2 := t1
  else
    t2 := (if (decide (d_v > (Float.ofBits 0x3ff0000000000000))) then (1 : I32) else (2 : I32))
  return t2

/-- C function `big_constant`, constructs.c:155.
-/
def big_constant (fuel : Nat) : M U64 := do
  return (18446744073709551615 : U64)

/-- C function `char_constant`, constructs.c:157.
-/
def char_constant (fuel : Nat) : M I32 := do
  let t1 : I32 ← SInt.add (97 : I32) (98 : I32)
  let t2 : I32 ← SInt.add t1 (UInt.toS 32 (99 : U16))
  return t2

/-- C function `string_index`, constructs.c:159.
-/
def string_index (fuel : Nat) (i : I32) : M I32 := do
  let mut i_v : I32 := i
  let t1 : Ptr ← Ptr.add Statics.str_15 1 (SInt.toInt (SInt.band i_v (3 : I32)))
  let t2 : I8 ← Mem.load I8 t1
  return (SInt.toS 32 t2)

/-- C function `name_count`, constructs.c:161.
-/
def name_count (fuel : Nat) : M I32 := do
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add Statics.g_Constructs_c_names 8 (SInt.toInt n_1)
    let t2 : Ptr ← Mem.load Ptr t1
    if !(t2 != Ptr.null) then break
    let t3 : I32 := n_1
    let t4 : I32 ← SInt.add t3 1
    n_1 := t4
  return n_1

/-- C function `with_static`, constructs.c:168.
-/
def with_static (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.s_Constructs_c_with_static_calls
  let t2 : I32 ← SInt.add t1 1
  Mem.store Statics.s_Constructs_c_with_static_calls t2
  return t2

/-- C function `sum_va`, constructs.c:173.
-/
def sum_va (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let mut s_2 : I32 := (0 : I32)
    let mut i_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (i_3 < n_v)) then break
      for _ in Once.mk do
        let t1 : I32 ← VaList.argS ap_1 32 "int"
        let t2 : I32 ← SInt.add s_2 t1
        s_2 := t2
      let t3 : I32 := i_3
      let t4 : I32 ← SInt.add t3 1
      i_3 := t4
    VaList.end ap_1 «va call»
    return s_2
    : M I32)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `va_double`, constructs.c:183.
-/
def va_double (fuel : Nat) (n : I32) («variadic args» : List VArg) : M F64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : F64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : F64 ← VaList.argF64 ap_1
    let mut d_2 : F64 := t1
    VaList.end ap_1 «va call»
    let t2 : F64 ← F64.ofS n_v
    return (d_2 + t2)
    : M F64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `call_va`, constructs.c:191.
-/
def call_va (fuel : Nat) : M I32 := do
  let t1 : I32 ← Constructs_c.sum_va fuel (3 : I32) [(VArg.sint "int" (1 : I32)), (VArg.sint "int" (2 : I32)), (VArg.sint "int" (3 : I32))]
  let t2 : F64 ← Constructs_c.va_double fuel (1 : I32) [(VArg.f64 (Float.ofBits 0x4004000000000000))]
  let t3 : I32 ← F64.toS 32 t2
  let t4 : I32 ← SInt.add t1 t3
  return t4

/-- C function `pass_struct_va`, constructs.c:193.
-/
def pass_struct_va (fuel : Nat) : M I32 := do
  let p_1 ← Mem.alloca 8 4
  let result : I32 ← (do
    Mem.store p_1 (1 : I32)
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 (2 : I32)
    let t2 : Agg ← Mem.loadAgg p_1 8 4
    let t3 : I32 ← Constructs_c.sum_va fuel (1 : I32) [(VArg.agg "struct point" t2)]
    return t3
    : M I32)
  Mem.popFrame [p_1]
  pure result

/-- C function `twice_of`, constructs.c:202.
-/
def twice_of (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.mul (2 : I32) x_v
  return t1

/-- C function `apply_op`, constructs.c:200.
-/
def apply_op [Ext.Edges_c_inc1] [Ext.«int(*)(int)»] (fuel : Nat) (f : Ptr) (x : I32) : M I32 := do
  let mut f_v : Ptr := f
  let mut x_v : I32 := x
  let mut t2 : I32 := default
  if (f_v != Ptr.null) then
    let t1 : I32 ← (match f_v with
      | Ptr.fn "Edges_c.inc1" => Ext.Edges_c_inc1.call x_v
      | Ptr.fn "twice_of" => Constructs_c.twice_of fuel x_v
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(int)».call f_v x_v)
    t2 := t1
  else
    t2 := x_v
  return t2

/-- C function `apply_known`, constructs.c:204.
-/
def apply_known [Ext.Edges_c_inc1] [Ext.«int(*)(int)»] (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← Constructs_c.apply_op fuel (Ptr.fn "twice_of") x_v
  return t1

/-- C function `fn_compare`, constructs.c:206.
-/
def fn_compare [Adjacency] (fuel : Nat) : M I32 := do
  let t1 : Bool ← Ptr.eq (Ptr.fn "apply_op") (Ptr.fn "apply_op")
  return (SInt.ofBool 32 t1)

/-- C function `do_loop`, constructs.c:240.
-/
def do_loop (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut i_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      if (i_1 == (3 : I32)) then
        break
      let t1 : I32 ← SInt.add i_1 (2 : I32)
      i_1 := t1
    if !(decide (i_1 < n_v)) then break
  return i_1

/-- C function `float_compare`, constructs.c:252.
-/
def float_compare (fuel : Nat) (a : F32) (b : F64) : M I32 := do
  let mut a_v : F32 := a
  let mut b_v : F64 := b
  return (SInt.ofBool 32 ((decide ((Float32.toFloat a_v) < b_v)) && ((Float32.toFloat a_v) != b_v)))

/-- C function `bool_ops`, constructs.c:254.
-/
def bool_ops (fuel : Nat) (a : Bool) (b : Bool) : M I32 := do
  let mut a_v : Bool := a
  let mut b_v : Bool := b
  let mut c_1 : Bool := ((SInt.bxor (SInt.ofBool 32 a_v) (SInt.ofBool 32 b_v)) != 0)
  let t1 : Bool := ((SInt.bor (SInt.ofBool 32 c_1) (SInt.ofBool 32 a_v)) != 0)
  c_1 := t1
  let t2 : I32 ← SInt.add (SInt.ofBool 32 c_1) (SInt.ofBool 32 ((SInt.ofBool 32 a_v) == (SInt.ofBool 32 b_v)))
  return t2

/-- C function `assign_in_condition`, constructs.c:260.
-/
def assign_in_condition (fuel : Nat) (p : Ptr) : M I32 := do
  let x_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut p_v : Ptr := p
    Mem.undefine x_1 4
    let t1 : I32 ← Mem.load I32 p_v
    Mem.store x_1 t1
    if (decide (t1 > (0 : I32))) then
      let t2 : I32 ← Mem.load I32 x_1
      return t2
    let t3 : I32 ← Mem.load I32 x_1
    let t4 : I32 ← SInt.neg t3
    return t4
    : M I32)
  Mem.popFrame [x_1]
  pure result

/-- C function `wrap_char`, constructs.c:267.
-/
def wrap_char (fuel : Nat) (c : U8) : M U8 := do
  let mut c_v : U8 := c
  let t1 : I32 ← SInt.add (UInt.toS 32 c_v) (200 : I32)
  let t2 : U8 := (SInt.toU 8 t1)
  c_v := t2
  let t3 : I32 ← SInt.mul (UInt.toS 32 c_v) (3 : I32)
  let t4 : U8 := (SInt.toU 8 t3)
  c_v := t4
  return c_v

/-- C function `address_of_param`, constructs.c:280.
-/
def address_of_param (fuel : Nat) (x : I32) : M I32 := do
  let x_p ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.store x_p x
    let mut p_1 : Ptr := x_p
    let t1 : I32 ← Mem.load I32 p_1
    let t2 : I32 ← SInt.add t1 (1 : I32)
    Mem.store p_1 t2
    let t3 : I32 ← Mem.load I32 x_p
    return t3
    : M I32)
  Mem.popFrame [x_p]
  pure result

/-- C function `matrix`, constructs.c:286.
-/
def matrix (fuel : Nat) : M I32 := do
  let m_1 ← Mem.alloca 24 4
  let result : I32 ← (do
    Mem.storeList m_1 [(1 : I32), (2 : I32), (3 : I32)]
    let t1 : Ptr ← Ptr.add m_1 1 12
    Mem.storeList t1 [(4 : I32), (5 : I32), (6 : I32)]
    let t2 : Ptr ← Ptr.add m_1 12 (SInt.toInt (1 : I32))
    let mut row_2 : Ptr := t2
    let t3 : Ptr ← Ptr.add row_2 4 (SInt.toInt (2 : I32))
    let t4 : I32 ← Mem.load I32 t3
    let t5 : Ptr ← Ptr.add m_1 12 (SInt.toInt (0 : I32))
    let t6 : Ptr ← Ptr.add t5 4 (SInt.toInt (1 : I32))
    let t7 : I32 ← Mem.load I32 t6
    let t8 : I32 ← SInt.add t4 t7
    return t8
    : M I32)
  Mem.popFrame [m_1]
  pure result

/-- C function `pick_name`, constructs.c:292.
-/
def pick_name (fuel : Nat) (i : I32) : M Ptr := do
  let mut i_v : I32 := i
  return (if (i_v != 0) then Statics.str_17 else Statics.str_18)

/-- C function `local_union`, constructs.c:294.
-/
def local_union (fuel : Nat) (f : F32) : M I32 := do
  let w_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut f_v : F32 := f
    Mem.undefine w_1 4
    Mem.store w_1 f_v
    let t1 : Ptr ← Ptr.add w_1 1 (SInt.toInt (0 : I32))
    let t2 : U8 ← Mem.load U8 t1
    return (UInt.toS 32 t2)
    : M I32)
  Mem.popFrame [w_1]
  pure result

/-- C function `escapes`, constructs.c:300.
-/
def escapes (fuel : Nat) (i : I32) : M I32 := do
  let mut i_v : I32 := i
  let t1 : Ptr ← Ptr.add Statics.str_19 1 (SInt.toInt (SInt.band i_v (15 : I32)))
  let t2 : I8 ← Mem.load I8 t1
  return (SInt.toS 32 t2)

/-- C function `alignments`, constructs.c:304.
-/
def alignments (fuel : Nat) : M I32 := do
  return (UInt.toS 32 ((8 : U64) + (4 : U64)))

/-- C function `falls`, constructs.c:308.
-/
def falls (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 := x_v
  let t2 : Nat := if t1 == (1 : I32) then 0 else if t1 == (2 : I32) then 1 else 2
  for _ in Once.mk do
    if t2 ≤ 0 then
      let t3 : I32 := x_v
      let t4 : I32 ← SInt.add t3 1
      x_v := t4
    if t2 ≤ 1 then
      return x_v
    if t2 ≤ 2 then
      return (0 : I32)
  ub "control reached the end of a function that returns a value"

/-- C function `registers`, constructs.c:320.
-/
def registers (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut r_1 : I32 := x_v
  let t1 : I32 ← SInt.add r_1 (1 : I32)
  return t1

/-- C function `member_offset`, constructs.c:344.
-/
def member_offset (fuel : Nat) : M U64 := do
  return (4 : U64)

/-- C function `unsigned_wrap`, constructs.c:353.
-/
def unsigned_wrap (fuel : Nat) (a : U32) (b : U32) : M I32 := do
  let mut a_v : U32 := a
  let mut b_v : U32 := b
  let t1 : I32 ← SInt.add (UInt.toS 32 (a_v - b_v)) (UInt.toS 32 (a_v * b_v))
  let t2 : U32 ← UInt.div a_v (UInt.bor b_v (SInt.toU 32 (1 : I32)))
  let t3 : I32 ← SInt.add t1 (UInt.toS 32 t2)
  let t4 : U32 ← UInt.rem a_v (UInt.bor b_v (SInt.toU 32 (1 : I32)))
  let t5 : I32 ← SInt.add t3 (UInt.toS 32 t4)
  return t5

/-- C function `mixed_widths`, constructs.c:355.
-/
def mixed_widths (fuel : Nat) (c : I8) (s : I16) (l : I64) : M I64 := do
  let mut c_v : I8 := c
  let mut s_v : I16 := s
  let mut l_v : I64 := l
  let t1 : I32 ← SInt.mul (SInt.toS 32 c_v) (SInt.toS 32 s_v)
  let t2 : I64 ← SInt.add (SInt.toS 64 t1) l_v
  let t3 : I32 ← SInt.shr (SInt.toS 32 c_v) (SInt.toInt (1 : I32))
  let t4 : I64 ← SInt.sub t2 (SInt.toS 64 t3)
  let t5 : I32 ← SInt.shl (SInt.toS 32 s_v) (SInt.toInt (2 : I32))
  let t6 : I64 ← SInt.add t4 (SInt.toS 64 t5)
  return (SInt.toS 64 t6)

/-- C function `pointer_compare`, constructs.c:357.
-/
def pointer_compare (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : Bool ← Ptr.lt a_v b_v
  let t2 : Bool ← Ptr.ge a_v b_v
  let t3 : I32 ← SInt.add (SInt.ofBool 32 t1) (SInt.ofBool 32 t2)
  let t4 : Bool ← Ptr.isNull a_v
  let t5 : I32 ← SInt.add t3 (SInt.ofBool 32 t4)
  let t6 : Bool ← Ptr.isNull b_v
  let t7 : I32 ← SInt.add t5 (SInt.ofBool 32 (!t6))
  return t7

/-- C function `nested_ternary`, constructs.c:359.
-/
def nested_ternary (fuel : Nat) (a : I32) : M I32 := do
  let mut a_v : I32 := a
  return (if (decide (a_v > (2 : I32))) then (if (decide (a_v > (5 : I32))) then (3 : I32) else (2 : I32)) else (if (decide (a_v < (0 : I32))) then (SInt.ofInt 32 (-1)) else (0 : I32)))

/-- C function `out_params`, constructs.c:361.
-/
def out_params (fuel : Nat) (a : Ptr) (d : Ptr) (c : Ptr) : M Unit := do
  let mut a_v : Ptr := a
  let mut d_v : Ptr := d
  let mut c_v : Ptr := c
  let t1 : I32 := (1 : I32)
  Mem.store a_v t1
  let t2 : F64 := (Float.ofBits 0x4004000000000000)
  Mem.store d_v t2
  let t3 : I8 := (SInt.toS 8 (120 : I32))
  Mem.store c_v t3
  pure ()

/-- C function `use_out`, constructs.c:367.
-/
def use_out (fuel : Nat) : M I32 := do
  let a_1 ← Mem.alloca 4 4
  let d_2 ← Mem.alloca 8 8
  let c_3 ← Mem.alloca 1 1
  let result : I32 ← (do
    Mem.undefine a_1 4
    Mem.undefine d_2 8
    Mem.undefine c_3 1
    Constructs_c.out_params fuel a_1 d_2 c_3
    let t1 : I32 ← Mem.load I32 a_1
    let t2 : F64 ← Mem.load F64 d_2
    let t3 : I32 ← F64.toS 32 t2
    let t4 : I32 ← SInt.add t1 t3
    let t5 : I8 ← Mem.load I8 c_3
    let t6 : I32 ← SInt.add t4 (SInt.toS 32 t5)
    return t6
    : M I32)
  Mem.popFrame [a_1, d_2, c_3]
  pure result

/-- C function `make_point`, constructs.c:375.
-/
def make_point (fuel : Nat) (x : I32) : M Agg := do
  let p_1 ← Mem.alloca 8 4
  let result : Agg ← (do
    let mut x_v : I32 := x
    Mem.store p_1 x_v
    let t1 : I32 ← SInt.neg x_v
    let t2 : Ptr ← Ptr.add p_1 1 4
    Mem.store t2 t1
    let t3 : Agg ← Mem.loadAgg p_1 8 4
    return t3
    : M Agg)
  Mem.popFrame [p_1]
  pure result

/-- C function `point_sum`, constructs.c:380.
-/
def point_sum (fuel : Nat) : M I32 := do
  let p_1 ← Mem.alloca 8 4
  let q_2 ← Mem.alloca 8 4
  let result : I32 ← (do
    let t1 : Agg ← Constructs_c.make_point fuel (3 : I32)
    Mem.storeAgg p_1 t1 4
    Mem.undefine q_2 8
    let t2 : Agg ← Mem.loadAgg p_1 8 4
    Mem.storeAgg q_2 t2 4
    let t3 : I32 ← Mem.load I32 q_2
    let t4 : Agg ← Constructs_c.make_point fuel (1 : I32)
    let t5 : I32 ← Agg.get I32 t4 4
    let t6 : I32 ← SInt.add t3 t5
    return t6
    : M I32)
  Mem.popFrame [p_1, q_2]
  pure result

/-- C function `loop_kinds`, constructs.c:387.
-/
def loop_kinds (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut s_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !((1 : I32) != 0) then break
    if (decide (s_1 > n_v)) then
      break
    let t1 : I32 := s_1
    let t2 : I32 ← SInt.add t1 1
    s_1 := t2
  for _ in Fuel.mk fuel do
    let t3 : I32 := s_1
    let t4 : I32 ← SInt.sub t3 1
    s_1 := t4
    if (decide (s_1 < (0 : I32))) then
      break
  return s_1

/-- C function `other_file_object`, constructs.c:405.
-/
def other_file_object (fuel : Nat) (i : I32) : M I32 := do
  let mut i_v : I32 := i
  let t1 : Ptr ← Mem.load Ptr Statics.g_Constructs_c_limits_view
  let t2 : Ptr ← Ptr.add t1 4 (SInt.toInt (SInt.band i_v (1 : I32)))
  let t3 : I32 ← Mem.load I32 t2
  let t4 : Ptr ← Ptr.add Statics.g_shared_limits 4 (SInt.toInt (2 : I32))
  let t5 : I32 ← Mem.load I32 t4
  let t6 : I32 ← SInt.add t3 t5
  return t6

end Fix.Constructs_c
