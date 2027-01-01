import Achates
import Fix.Statics
import Fix.Externals
import Fix.Constructs_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Edges_c

/-- C function `make_pt`, edges.c:12.
-/
def make_pt (fuel : Nat) (x : I32) (y : I32) : M Agg := do
  let p_1 ← Mem.alloca 8 4
  let result : Agg ← (do
    let mut x_v : I32 := x
    let mut y_v : I32 := y
    Mem.store p_1 x_v
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 y_v
    let t2 : Agg ← Mem.loadAgg p_1 8 4
    return t2
    : M Agg)
  Mem.popFrame [p_1]
  pure result

/-- C function `if_else`, edges.c:17.
-/
def if_else (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  if (decide (x_v > (0 : I32))) then
    let t1 : I32 := (1 : I32)
    x_v := t1
  else
    let t2 : I32 := (2 : I32)
    x_v := t2
  return x_v

/-- C function `int_plus_pointer`, edges.c:25.
-/
def int_plus_pointer (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 4 (SInt.toInt (1 : I32))
  let t2 : I32 ← Mem.load I32 t1
  return t2

/-- C function `bool_condition`, edges.c:27.
-/
def bool_condition (fuel : Nat) (b : Bool) : M I32 := do
  let mut b_v : Bool := b
  if b_v then
    return (1 : I32)
  return (0 : I32)

/-- C function `inc1`, edges.c:33.
-/
def inc1 (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.add x_v (1 : I32)
  return t1

/-- C function `call_address`, edges.c:35.
-/
def call_address [Ext.«int(*)(int)»] (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut f_1 : Ptr := (Ptr.fn "Edges_c.inc1")
  let t1 : I32 ← (match f_1 with
    | Ptr.fn "Edges_c.inc1" => Edges_c.inc1 fuel x_v
    | Ptr.fn "twice_of" => Constructs_c.twice_of fuel x_v
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int)».call f_1 x_v)
  return t1

/-- C function `rvalue_member`, edges.c:40.
-/
def rvalue_member (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : Agg ← Edges_c.make_pt fuel x_v (2 : I32)
  let t2 : I32 ← Agg.get I32 t1 4
  return t2

/-- C function `enum_param`, edges.c:42.
-/
def enum_param (fuel : Nat) (c : U32) : M I32 := do
  let mut c_v : U32 := c
  return (UInt.toS 32 (c_v + (SInt.toU 32 (2 : I32))))

/-- C function `ternary_pointer`, edges.c:44.
-/
def ternary_pointer (fuel : Nat) (a : Ptr) (b : Ptr) (x : I32) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let mut x_v : I32 := x
  let t1 : I32 ← Mem.load I32 (if (x_v != 0) then a_v else b_v)
  return t1

/-- C function `pointer_to_bool`, edges.c:100.
-/
def pointer_to_bool (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut t2 : Bool := false
  if (p_v != Ptr.null) then
    let t1 : I32 ← Mem.load I32 p_v
    t2 := (t1 != 0)
  return (SInt.ofBool 32 t2)

/-- C function `negate_chain`, edges.c:102.
-/
def negate_chain (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.neg x_v
  let t2 : I32 ← SInt.neg t1
  let t3 : I32 ← SInt.add t2 (SInt.bnot (SInt.bnot x_v))
  return t3

/-- C function `shift_assign`, edges.c:104.
-/
def shift_assign (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.shl x_v (SInt.toInt (2 : I32))
  x_v := t1
  let t2 : I32 ← SInt.shr x_v (SInt.toInt (1 : I32))
  x_v := t2
  let t3 : I32 := (SInt.bor x_v (1 : I32))
  x_v := t3
  let t4 : I32 := (SInt.band x_v (7 : I32))
  x_v := t4
  let t5 : I32 := (SInt.bxor x_v (2 : I32))
  x_v := t5
  let t6 : I32 ← SInt.rem x_v (5 : I32)
  x_v := t6
  return x_v

/-- C function `char_inc`, edges.c:114.
-/
def char_inc (fuel : Nat) (c : U8) : M U8 := do
  let mut c_v : U8 := c
  let t1 : U8 := c_v
  let t2 : I32 ← SInt.add (UInt.toS 32 t1) 1
  let t3 : U8 := (SInt.toU 8 t2)
  c_v := t3
  let t4 : I32 ← SInt.add (UInt.toS 32 c_v) 1
  let t5 : U8 := (SInt.toU 8 t4)
  c_v := t5
  let t6 : U8 := c_v
  let t7 : I32 ← SInt.sub (UInt.toS 32 t6) 1
  let t8 : U8 := (SInt.toU 8 t7)
  c_v := t8
  return c_v

/-- C function `float_inc`, edges.c:121.
-/
def float_inc (fuel : Nat) (d : F64) : M F64 := do
  let mut d_v : F64 := d
  let t1 : F64 := d_v
  let t2 : F64 := (t1 + 1)
  d_v := t2
  let t3 : F64 := (d_v - 1)
  d_v := t3
  return d_v

/-- C function `pointer_inc`, edges.c:127.
-/
def pointer_inc (fuel : Nat) (p : Ptr) : M Ptr := do
  let mut p_v : Ptr := p
  let t1 : Ptr := p_v
  let t2 : Ptr ← Ptr.add t1 4 1
  p_v := t2
  let t3 : Ptr ← Ptr.sub p_v 4 (SInt.toInt (1 : I32))
  p_v := t3
  let t4 : Ptr ← Ptr.add p_v 4 1
  p_v := t4
  return p_v

/-- C function `while_break`, edges.c:133.
-/
def while_break (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut i_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !((1 : I32) != 0) then break
    if (decide (i_1 ≥ n_v)) then
      break
    let t1 : I32 := i_1
    let t2 : I32 ← SInt.add t1 1
    i_1 := t2
    if (i_1 == (2 : I32)) then
      continue
  return i_1

/-- C function `read_extern`, edges.c:177.
-/
def read_extern (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.x_only_extern
  return t1

/-- C function `scalar_member_braces`, edges.c:185.
-/
def scalar_member_braces (fuel : Nat) : M I32 := do
  let p_1 ← Mem.alloca 8 4
  let result : I32 ← (do
    Mem.store p_1 (1 : I32)
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 (2 : I32)
    let t2 : I32 ← Mem.load I32 p_1
    let t3 : Ptr ← Ptr.add p_1 1 4
    let t4 : I32 ← Mem.load I32 t3
    let t5 : I32 ← SInt.add t2 t4
    return t5
    : M I32)
  Mem.popFrame [p_1]
  pure result

/-- C function `use_early_names`, edges.c:202.
-/
def use_early_names (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Mem.load Ptr Statics.g_early_names_early
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Mem.load Ptr t2
  let t4 : I32 ← Mem.load I32 t3
  return t4

/-- C function `use_names_bad`, edges.c:204.
-/
def use_names_bad (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Mem.load Ptr Statics.g_names_bad
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 ← Mem.load I32 t2
  return t3

end Fix.Edges_c
