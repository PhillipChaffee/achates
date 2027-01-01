import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Order_c

/-- C function `w_assign`, order.c:27.
-/
def w_assign (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 := (1 : I32)
  Mem.store p_v t1
  return t1

/-- C function `w_compound`, order.c:28.
-/
def w_compound (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← SInt.add t1 (1 : I32)
  Mem.store p_v t2
  return t2

/-- C function `w_increment`, order.c:29.
-/
def w_increment (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← SInt.add t1 1
  Mem.store p_v t2
  return t2

/-- C function `w_global`, order.c:30.
-/
def w_global (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 := (1 : I32)
  Mem.store Statics.g_global t1
  return t1

/-- C function `w_static`, order.c:31.
-/
def w_static (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  return (1 : I32)

/-- C function `w_called`, order.c:35.
-/
def w_called (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Order_c.w_assign fuel p_v
  let t2 : I32 ← SInt.add (1 : I32) t1
  return t2

/-- C function `w_list`, order.c:37.
-/
def w_list (fuel : Nat) (l : Ptr) : M I32 := do
  let mut l_v : Ptr := l
  let t1 : I32 ← VaList.argS l_v 32 "int"
  return t1

/-- C function `r_scalar`, order.c:44.
-/
def r_scalar (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let mut n_1 : I32 := t1
  let t2 : I32 ← SInt.add n_1 (1 : I32)
  n_1 := t2
  let t3 : I32 ← SInt.add n_1 (2 : I32)
  n_1 := t3
  let t4 : I32 := n_1
  let t5 : I32 ← SInt.add t4 1
  n_1 := t5
  return n_1

/-- C function `r_parts`, order.c:51.
-/
def r_parts (fuel : Nat) (p : Ptr) : M I32 := do
  let s_1 ← Mem.alloca 32 4
  let result : I32 ← (do
    let mut p_v : Ptr := p
    Mem.undefine s_1 32
    let t1 : Ptr ← Ptr.add s_1 16 (SInt.toInt (1 : I32))
    let t2 : Ptr ← Ptr.add t1 1 8
    let t3 : I32 ← Mem.load I32 p_v
    Mem.store t2 t3
    let t4 : Ptr ← Ptr.add s_1 16 (SInt.toInt (1 : I32))
    let t5 : Ptr ← Ptr.add t4 1 12
    let t6 : I32 := (4 : I32)
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add s_1 16 (SInt.toInt (0 : I32))
    let t8 : I32 := (5 : I32)
    Mem.store t7 t8
    let t9 : Ptr ← Ptr.add s_1 16 (SInt.toInt (1 : I32))
    let t10 : Ptr ← Ptr.add t9 1 8
    let t11 : I32 ← Mem.load I32 t10
    let t12 : Ptr ← Ptr.add s_1 16 (SInt.toInt (1 : I32))
    let t13 : Ptr ← Ptr.add t12 1 12
    let t14 : I32 ← Mem.load I32 t13
    let t15 : I32 ← SInt.add t11 t14
    return t15
    : M I32)
  Mem.popFrame [s_1]
  pure result

/-- C function `r_list`, order.c:58.
-/
def r_list (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let l_1 ← Mem.alloca 24 8
  let k_2 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut n_v : I32 := n
    Mem.undefine l_1 24
    Mem.undefine k_2 24
    VaList.start l_1 «va args» «va call»
    VaList.copy k_2 l_1 «va call»
    let t1 : I32 ← VaList.argS l_1 32 "int"
    n_v := t1
    VaList.end k_2 «va call»
    VaList.end l_1 «va call»
    return n_v
    : M I32)
  Mem.popFrame [l_1, k_2]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `beside_assign`, order.c:68.
-/
def beside_assign (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_assign fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_compound`, order.c:69.
-/
def beside_compound (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_compound fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_increment`, order.c:70.
-/
def beside_increment (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_increment fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_global`, order.c:71.
-/
def beside_global (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_global fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_static`, order.c:72.
-/
def beside_static (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_static fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_called`, order.c:73.
-/
def beside_called (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_called fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_atomic`, order.c:74.
-/
def beside_atomic [Ext.Order_c_w_atomic] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Ext.Order_c_w_atomic.call p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_list`, order.c:75.
-/
def beside_list (fuel : Nat) (p : Ptr) (l : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut l_v : Ptr := l
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.w_list fuel l_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_statement`, order.c:76.
-/
def beside_statement [Ext.Order_c_w_statement] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Ext.Order_c_w_statement.call p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_scalar`, order.c:77.
-/
def beside_scalar (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.r_scalar fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `beside_parts`, order.c:78.
-/
def beside_parts (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.r_parts fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `beside_variadic`, order.c:79.
-/
def beside_variadic (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.r_list fuel (1 : I32) [(VArg.sint "int" (2 : I32))]
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `sum`, order.c:83.
-/
def sum (fuel : Nat) (a : I32) (b : I32) (c : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let mut c_v : I32 := c
  let t1 : I32 ← SInt.add a_v b_v
  let t2 : I32 ← SInt.add t1 c_v
  return t2

/-- C function `again_right`, order.c:84.
-/
def again_right (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.w_assign fuel p_v
  let t3 : I32 ← Mem.load I32 p_v
  let t4 : I32 ← SInt.sub t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `again_twice`, order.c:85.
-/
def again_twice (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut q_v : Ptr := q
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 q_v
  let t3 : I32 ← Mem.load I32 p_v
  let t4 : I32 ← Order_c.w_assign fuel p_v
  let t5 : I32 ← Mem.load I32 q_v
  let t6 : I32 ← Mem.load I32 p_v
  if t6 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  let t7 : I32 ← Mem.load I32 q_v
  if t7 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
  let t8 : I32 ← Order_c.sum fuel t3 t4 t5
  return t8

/-- C function `again_enum`, order.c:86.
-/
def again_enum (fuel : Nat) (n : Ptr) (p : Ptr) : M I32 := do
  let mut n_v : Ptr := n
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add n_v 1 12
  let t2 : U32 ← Mem.load U32 t1
  let t3 : Ptr ← Ptr.add n_v 1 12
  let t4 : U32 ← Mem.load U32 t3
  let t5 : I32 ← Order_c.w_assign fuel p_v
  let t6 : Ptr ← Ptr.add n_v 1 12
  let t7 : U32 ← Mem.load U32 t6
  if t7 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return (UInt.toS 32 (t4 + (SInt.toU 32 t5)))

/-- C function `again_bool`, order.c:87.
-/
def again_bool (fuel : Nat) (n : Ptr) (p : Ptr) : M I32 := do
  let mut n_v : Ptr := n
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add n_v 1 16
  let t2 : Bool ← Mem.load Bool t1
  let t3 : Ptr ← Ptr.add n_v 1 16
  let t4 : Bool ← Mem.load Bool t3
  let t5 : I32 ← Order_c.w_assign fuel p_v
  let t6 : I32 ← SInt.add (SInt.ofBool 32 t4) t5
  let t7 : Ptr ← Ptr.add n_v 1 16
  let t8 : Bool ← Mem.load Bool t7
  if (SInt.ofBool 32 t8) != (SInt.ofBool 32 t2) then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t6

/-- C function `again_pointer`, order.c:88.
-/
def again_pointer (fuel : Nat) (n : Ptr) (p : Ptr) : M I32 := do
  let mut n_v : Ptr := n
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add n_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I64 ← Ptr.diff t2 Statics.g_global 4
  let t4 : Ptr ← Ptr.add n_v 1 24
  let t5 : Ptr ← Mem.load Ptr t4
  let t6 : I64 ← Ptr.diff t5 Statics.g_global 4
  let t7 : I32 ← Order_c.w_assign fuel p_v
  let t8 : I64 ← SInt.add t6 (SInt.toS 64 t7)
  let t9 : Ptr ← Ptr.add n_v 1 24
  let t10 : Ptr ← Mem.load Ptr t9
  let t11 : I64 ← Ptr.diff t10 Statics.g_global 4
  if t11 != t3 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return (SInt.toS 32 t8)

/-- C function `again_volatile`, order.c:90.
-/
def again_volatile (fuel : Nat) (n : Ptr) (p : Ptr) : M I32 := do
  let mut n_v : Ptr := n
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add n_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : Ptr ← Ptr.add n_v 1 8
  let t4 : I32 ← Mem.load I32 t3
  let t5 : I32 ← Order_c.w_assign fuel p_v
  let t6 : I32 ← SInt.add t4 t5
  let t7 : Ptr ← Ptr.add n_v 1 8
  let t8 : I32 ← Mem.load I32 t7
  if t8 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t6

/-- C function `placed`, order.c:97.
-/
def placed (fuel : Nat) (n : Ptr) (p : Ptr) : M I32 := do
  let mut n_v : Ptr := n
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add n_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 ← Order_c.w_assign fuel p_v
  let t4 : Ptr ← Ptr.add n_v 1 24
  let t5 : Ptr ← Mem.load Ptr t4
  if t5 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
  Mem.store t2 t3
  return t3

/-- C function `summed`, order.c:100.
-/
def summed (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.w_assign fuel p_v
  if p_v != p_v then unsupported "operands C does not sequence: a call changed what another operand reads"
  let t3 : I32 ← Mem.load I32 p_v
  if t3 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  let t4 : I32 ← SInt.add t1 t2
  Mem.store p_v t4
  return t4

/-- C function `summed_reader`, order.c:103.
-/
def summed_reader (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.r_scalar fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  Mem.store p_v t3
  return t3

/-- C function `kept`, order.c:106.
-/
def kept (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let n_1 ← Mem.alloca 4 4
  let to_2 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut p_v : Ptr := p
    let mut q_v : Ptr := q
    for _ in Once.mk do
      if (!(p_v != Ptr.null)) then
        break
      Mem.store n_1 (1 : I32)
      Mem.store to_2 q_v
      let t1 : Ptr ← Mem.load Ptr to_2
      let t2 : I32 ← Order_c.w_assign fuel p_v
      Mem.store t1 t2
      let t3 : I32 ← Mem.load I32 n_1
      let t4 : I32 ← Order_c.w_assign fuel p_v
      let t5 : I32 ← SInt.add t3 t4
      Mem.store n_1 t5
      let t6 : I32 ← Mem.load I32 n_1
      let t7 : I32 ← Order_c.w_assign fuel p_v
      let t8 : I32 ← SInt.add t6 t7
      return t8
    return (0 : I32)
    : M I32)
  Mem.popFrame [n_1, to_2]
  pure result

/-- C function `apart`, order.c:119.
-/
def apart (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : Ptr ← Ptr.add p_v 1 4
  let t3 : I32 := (1 : I32)
  Mem.store t2 t3
  let t4 : I32 ← SInt.add t1 t3
  return t4

/-- C function `apart_turned`, order.c:120.
-/
def apart_turned (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 1 4
  let t2 : I32 := (1 : I32)
  Mem.store t1 t2
  let t3 : I32 ← Mem.load I32 p_v
  let t4 : I32 ← SInt.add t2 t3
  return t4

/-- C function `apart_above`, order.c:121.
-/
def apart_above (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 1 4
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 := (1 : I32)
  Mem.store p_v t3
  let t4 : I32 ← SInt.add t2 t3
  return t4

/-- C function `apart_nested`, order.c:122.
-/
def apart_nested (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : Ptr ← Ptr.add p_v 1 12
  let t4 : I32 := (1 : I32)
  Mem.store t3 t4
  let t5 : I32 ← SInt.add t2 t4
  return t5

/-- C function `apart_cast`, order.c:123.
-/
def apart_cast (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : Ptr ← Ptr.add p_v 1 4
  let t3 : I32 := (1 : I32)
  Mem.store t2 t3
  let t4 : I32 ← SInt.add t1 t3
  return t4

/-- C function `variables_apart`, order.c:133.
-/
def variables_apart (fuel : Nat) (n : I32) (m : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut m_v : I32 := m
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  let t3 : I32 := m_v
  let t4 : I32 ← SInt.add t3 1
  m_v := t4
  let t5 : I32 ← SInt.add t1 t3
  return t5

/-- C function `assigned_apart`, order.c:136.
-/
def assigned_apart (fuel : Nat) (n : I32) (m : I32) : M I32 := do
  let mut n_v : I32 := n
  let mut m_v : I32 := m
  let t1 : I32 := m_v
  let t2 : I32 ← SInt.add t1 1
  m_v := t2
  n_v := t1
  return n_v

/-- C function `stored_from`, order.c:138.
-/
def stored_from (fuel : Nat) (p : Ptr) (n : I32) : M I32 := do
  let mut p_v : Ptr := p
  let mut n_v : I32 := n
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  Mem.store p_v t1
  return t1

/-- C function `indexed_apart`, order.c:140.
-/
def indexed_apart (fuel : Nat) (p : Ptr) (n : I32) (m : I32) : M I32 := do
  let mut p_v : Ptr := p
  let mut n_v : I32 := n
  let mut m_v : I32 := m
  let t1 : Ptr ← Ptr.add p_v 8 (SInt.toInt n_v)
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 := m_v
  let t4 : I32 ← SInt.add t3 1
  m_v := t4
  let t5 : Ptr ← Ptr.add t2 4 (SInt.toInt t3)
  let t6 : I32 ← Mem.load I32 t5
  return t6

/-- C function `sequenced`, order.c:145.
-/
def sequenced (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  return n_v

/-- C function `sequenced_by_and`, order.c:146.
-/
def sequenced_by_and (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  return (SInt.ofBool 32 ((t1 != 0) && (n_v != 0)))

/-- C function `chosen`, order.c:147.
-/
def chosen (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  let mut t4 : I32 := default
  if (t1 != 0) then
    t4 := n_v
  else
    let t3 : I32 ← SInt.add n_v (1 : I32)
    t4 := t3
  return t4

/-- C function `measured`, order.c:148.
-/
def measured (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 := n_v
  let t2 : I32 ← SInt.add t1 1
  n_v := t2
  return (UInt.toS 32 ((SInt.toU 64 t1) + (4 : U64)))

/-- C function `outside_read`, order.c:151.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def outside_read [Ext.ext] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Ext.ext.call (1 : I32)
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `outside_read_turned`, order.c:152.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def outside_read_turned [Ext.ext] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Ext.ext.call (1 : I32)
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `outside_alone`, order.c:153.
-/
def outside_alone [Ext.ext] (fuel : Nat) (n : I32) : M I32 := do
  let mut n_v : I32 := n
  let t1 : I32 ← Ext.ext.call (1 : I32)
  let t2 : I32 ← SInt.add t1 n_v
  return t2

/-- C function `same`, order.c:156.
-/
def same [Adjacency] (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : Bool ← Ptr.eq a_v b_v
  return (SInt.ofBool 32 t1)

/-- C function `blocks`, order.c:157.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
-/
def blocks [Adjacency] (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t2 : Ptr ← Libc.malloc (SInt.toU 64 (2 : I32))
  let t3 : I32 ← Order_c.same fuel t1 t2
  return t3

/-- C function `block_outside`, order.c:158.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def block_outside [Adjacency] [Ext.ext_pointer] (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t2 : Ptr ← Ext.ext_pointer.call
  let t3 : I32 ← Order_c.same fuel t1 t2
  return t3

/-- C function `block_outside_turned`, order.c:159.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def block_outside_turned [Adjacency] [Ext.ext_pointer] (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Ext.ext_pointer.call
  let t2 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t3 : I32 ← Order_c.same fuel t1 t2
  return t3

/-- C function `block_alone`, order.c:160.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def block_alone [Adjacency] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t2 : I32 ← Order_c.same fuel t1 p_v
  return t2

/-- C function `specified`, order.c:164.
Assumes external-reads: strncasecmp, strcasecmp and memrchr, taken as parameters, write no memory, as POSIX and glibc specify them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
-/
def specified [Ext.strcasecmp] (fuel : Nat) (a : Ptr) (p : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut p_v : Ptr := p
  let t1 : I32 ← Ext.strcasecmp.call a_v a_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `specified_turned`, order.c:165.
Assumes external-reads: strncasecmp, strcasecmp and memrchr, taken as parameters, write no memory, as POSIX and glibc specify them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
-/
def specified_turned [Ext.strcasecmp] (fuel : Nat) (a : Ptr) (p : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Ext.strcasecmp.call a_v a_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `specified_alone`, order.c:166.
-/
def specified_alone [Ext.strcasecmp] (fuel : Nat) (a : Ptr) (n : I32) : M I32 := do
  let mut a_v : Ptr := a
  let mut n_v : I32 := n
  let t1 : I32 ← Ext.strcasecmp.call a_v a_v
  let t2 : I32 ← SInt.add t1 n_v
  return t2

/-- C function `specified_block`, order.c:168.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes external-reads: strncasecmp, strcasecmp and memrchr, taken as parameters, write no memory, as POSIX and glibc specify them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
-/
def specified_block [Adjacency] [Ext.strcasecmp] (fuel : Nat) (a : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let t1 : I32 ← Ext.strcasecmp.call a_v a_v
  let t2 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t3 : I32 ← Order_c.same fuel t2 Ptr.null
  let t4 : I32 ← Order_c.sum fuel t1 t3 (0 : I32)
  return t4

/-- C function `makes_beside_outside`, order.c:174.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes external-makes: ta_asprintf and av_packet_alloc, taken as parameters, write only the object they make, as mpv's talloc and FFmpeg document them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
-/
def makes_beside_outside [Adjacency] [Ext.av_packet_alloc] [Ext.ext_pointer] (fuel : Nat) : M I32 := do
  let t1 : Ptr ← Ext.av_packet_alloc.call
  let t2 : Ptr ← Ext.ext_pointer.call
  let t3 : I32 ← Order_c.same fuel t1 t2
  return t3

/-- C function `constants`, order.c:176.
Assumes external-constant: avcodec_version, avfilter_version, avformat_version, avutil_version, swresample_version and swscale_version, taken as parameters, each return one number for a whole run and write no memory, as FFmpeg documents them; where C leaves the order of two of them open, the definition relies on this.
-/
def constants [Ext.avutil_version] [Ext.swscale_version] (fuel : Nat) : M I32 := do
  let t1 : U32 ← Ext.avutil_version.call
  let t2 : U32 ← Ext.swscale_version.call
  return (UInt.toS 32 (t1 - t2))

/-- C function `checked`, order.c:180.
-/
def checked (fuel : Nat) (q : Ptr) : M Ptr := do
  let mut q_v : Ptr := q
  if (!(q_v != Ptr.null)) then
    Libc.abort
  return q_v

/-- C function `not_checked`, order.c:185.
-/
def not_checked (fuel : Nat) (q : Ptr) (r : Ptr) : M Ptr := do
  let mut q_v : Ptr := q
  let mut r_v : Ptr := r
  if (!(q_v != Ptr.null)) then
    return r_v
  return q_v

/-- C function `moved_on`, order.c:190.
-/
def moved_on (fuel : Nat) (q : Ptr) : M Ptr := do
  let mut q_v : Ptr := q
  let t1 : Ptr ← Ptr.add q_v 1 1
  q_v := t1
  return q_v

/-- C function `m_members`, order.c:191.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_members (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (16 : U64)
  let t2 : Ptr ← Order_c.checked fuel t1
  let mut s_1 : Ptr := t2
  let t3 : I32 ← Mem.load I32 p_v
  Mem.store s_1 t3
  let t4 : Ptr ← Ptr.add s_1 1 8
  let t5 : I32 := (1 : I32)
  Mem.store t4 t5
  let t6 : Ptr ← Ptr.add s_1 1 4
  let t7 : I32 := (2 : I32)
  Mem.store t6 t7
  let t8 : Ptr ← Ptr.add s_1 1 4
  let t9 : I32 ← Mem.load I32 t8
  let t10 : I32 ← Mem.load I32 s_1
  let t11 : I32 ← SInt.add t10 1
  Mem.store s_1 t11
  let t12 : I32 ← SInt.add t9 t10
  Mem.store t8 t12
  let t13 : I32 ← Mem.load I32 s_1
  return t13

/-- C function `m_word`, order.c:199.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_word (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
  let mut n_1 : Ptr := t1
  let t2 : I32 ← Mem.load I32 p_v
  Mem.store n_1 t2
  let t3 : I32 ← Mem.load I32 n_1
  return t3

/-- C function `m_assigned`, order.c:204.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_assigned (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
  let mut n_1 : Ptr := t1
  n_1 := p_v
  let t2 : I32 := (1 : I32)
  Mem.store n_1 t2
  return (1 : I32)

/-- C function `m_addressed`, order.c:210.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_addressed (fuel : Nat) (p : Ptr) : M I32 := do
  let n_1 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut p_v : Ptr := p
    let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
    Mem.store n_1 t1
    let mut v_at_2 : Ptr := n_1
    Mem.store v_at_2 p_v
    let t2 : Ptr ← Mem.load Ptr n_1
    let t3 : I32 := (1 : I32)
    Mem.store t2 t3
    return (1 : I32)
    : M I32)
  Mem.popFrame [n_1]
  pure result

/-- C function `m_later`, order.c:217.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_later (fuel : Nat) (p : Ptr) : M I32 := do
  let n_1 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut p_v : Ptr := p
    Mem.undefine n_1 8
    let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
    Mem.store n_1 t1
    let t2 : Ptr ← Mem.load Ptr n_1
    let t3 : I32 ← Mem.load I32 p_v
    Mem.store t2 t3
    return (1 : I32)
    : M I32)
  Mem.popFrame [n_1]
  pure result

/-- C function `m_outside`, order.c:223.
-/
def m_outside [Ext.ext_pointer] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ext.ext_pointer.call
  let mut n_1 : Ptr := t1
  let t2 : I32 := (1 : I32)
  Mem.store n_1 t2
  return (1 : I32)

/-- C function `m_either`, order.c:228.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_either (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
  let t2 : Ptr ← Order_c.not_checked fuel t1 p_v
  let mut n_1 : Ptr := t2
  let t3 : I32 := (1 : I32)
  Mem.store n_1 t3
  return (1 : I32)

/-- C function `m_moved`, order.c:233.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_moved (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (8 : I32))
  let t2 : Ptr ← Order_c.moved_on fuel t1
  let mut n_1 : Ptr := t2
  let t3 : I32 := (1 : I32)
  Mem.store n_1 t3
  return (1 : I32)

/-- C function `m_reached`, order.c:238.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def m_reached (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Libc.malloc (32 : U64)
  let mut n_1 : Ptr := t1
  let t2 : Ptr ← Ptr.add n_1 1 24
  let t3 : Ptr ← Ptr.add p_v 1 24
  let t4 : Ptr ← Mem.load Ptr t3
  Mem.store t2 t4
  let t5 : Ptr ← Ptr.add n_1 1 24
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : I32 := (1 : I32)
  Mem.store t6 t7
  return (1 : I32)

/-- C function `beside_members`, order.c:244.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_members (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.m_members fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `beside_word`, order.c:245.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_word (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.m_word fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `beside_assigned`, order.c:246.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_assigned (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_assigned fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_addressed`, order.c:247.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_addressed (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_addressed fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_later`, order.c:248.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_later (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_later fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_outside`, order.c:249.
-/
def beside_outside [Ext.ext_pointer] (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_outside fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_either`, order.c:250.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_either (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_either fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_moved`, order.c:251.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_moved (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.m_moved fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `beside_reached`, order.c:252.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def beside_reached (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Ptr.add p_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 ← Mem.load I32 t2
  let t4 : Ptr ← Ptr.add p_v 1 24
  let t5 : Ptr ← Mem.load Ptr t4
  let t6 : I32 ← Mem.load I32 t5
  let t7 : I32 ← Order_c.m_reached fuel p_v
  let t8 : I32 ← SInt.add t6 t7
  let t9 : Ptr ← Ptr.add p_v 1 24
  let t10 : Ptr ← Mem.load Ptr t9
  let t11 : I32 ← Mem.load I32 t10
  if t11 != t3 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t8

/-- C function `at_end`, order.c:257.
-/
def at_end (fuel : Nat) (p : Ptr) : M Unit := do
  let mut p_v : Ptr := p
  pure ()

/-- C function `d_own`, order.c:258.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def d_own (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Ptr ← Talloc.ta_alloc_size Ptr.null (SInt.toU 64 (4 : I32))
  let mut n_1 : Ptr := t1
  Talloc.ta_set_destructor n_1 (Ptr.fn "Order_c.at_end")
  let t2 : I32 ← Mem.load I32 p_v
  return t2

/-- C function `d_given`, order.c:263.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def d_given (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  Talloc.ta_set_destructor p_v (Ptr.fn "Order_c.at_end")
  return (1 : I32)

/-- C function `beside_own_destructor`, order.c:267.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def beside_own_destructor (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Order_c.d_own fuel p_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `beside_given_destructor`, order.c:268.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def beside_given_destructor (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 p_v
  let t3 : I32 ← Order_c.d_given fuel p_v
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← Mem.load I32 p_v
  if t5 != t1 then unsupported "operands C does not sequence: a call changed what another operand reads"
  return t4

/-- C function `atomic_two`, order.c:272.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atomic_two (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut q_v : Ptr := q
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 q_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `atomic_loads`, order.c:273.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atomic_loads (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut q_v : Ptr := q
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← Mem.load I32 q_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

/-- C function `atomic_add`, order.c:276.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atomic_add (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 := (SInt.ofInt 32 (t1.toInt + (1 : I32).toInt))
  Mem.store p_v t2
  return t1

end Fix.Order_c
