import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Check_c

/-- C function `clamp_add`, check.c:18.
-/
def clamp_add (fuel : Nat) (a : I32) (b : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let t1 : I64 ← SInt.add (SInt.toS 64 a_v) (SInt.toS 64 b_v)
  let mut s_1 : I64 := t1
  if (decide (s_1 > (SInt.toS 64 (1000 : I32)))) then
    return (1000 : I32)
  if (decide (s_1 < (SInt.toS 64 (SInt.ofInt 32 (-1000))))) then
    return (SInt.ofInt 32 (-1000))
  return (SInt.toS 32 s_1)

/-- C function `twice`, check.c:28.
-/
def twice (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.div x_v (2 : I32)
  let t2 : I32 ← SInt.mul t1 (4 : I32)
  return t2

/-- C function `count_a`, check.c:33.
-/
def count_a (fuel : Nat) (s : Ptr) : M U64 := do
  let mut s_v : Ptr := s
  let mut n_1 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    let t1 : I8 ← Mem.load I8 s_v
    if !(t1 != 0) then break
    for _ in Once.mk do
      let t2 : I8 ← Mem.load I8 s_v
      if ((SInt.toS 32 t2) == (97 : I32)) then
        let t3 : U64 := n_1
        let t4 : U64 := (t3 + 1)
        n_1 := t4
    let t5 : Ptr := s_v
    let t6 : Ptr ← Ptr.add t5 1 1
    s_v := t6
  return n_1

/-- C function `order`, check.c:43.
-/
def order (fuel : Nat) (p : Ptr) : M Unit := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : Ptr ← Ptr.add p_v 1 4
  let t3 : I32 ← Mem.load I32 t2
  if (decide (t1 > t3)) then
    let t4 : I32 ← Mem.load I32 p_v
    let mut t_1 : I32 := t4
    let t5 : Ptr ← Ptr.add p_v 1 4
    let t6 : I32 ← Mem.load I32 t5
    Mem.store p_v t6
    let t7 : Ptr ← Ptr.add p_v 1 4
    Mem.store t7 t_1
  pure ()

/-- C function `same`, check.c:52.
-/
def same (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut y_1 : I32 := x_v
  y_1 := x_v
  return y_1

/-- C function `via_union`, check.c:59.
-/
def via_union (fuel : Nat) (v : Agg) : M I32 := do
  let v_p ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg v_p v 4
    let t1 : I32 ← Mem.load I32 v_p
    return t1
    : M I32)
  Mem.popFrame [v_p]
  pure result

/-- C function `half`, check.c:64.
-/
def half (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut t1 : Unit := default
  if (decide (x_v ≥ (0 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_0 Statics.str_1 (SInt.toU 32 (66 : I32)) Statics.str_2
    t1 := ()
  let t2 : I32 ← SInt.div x_v (2 : I32)
  return t2

/-- C function `bump`, check.c:70.
-/
def bump (fuel : Nat) (x : I32) : M I32 := do
  let y_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut x_v : I32 := x
    Mem.store y_1 x_v
    let mut p_2 : Ptr := y_1
    let t1 : I32 ← Mem.load I32 p_2
    let t2 : I32 ← SInt.add t1 (1 : I32)
    Mem.store p_2 t2
    let t3 : I32 ← Mem.load I32 p_2
    return t3
    : M I32)
  Mem.popFrame [y_1]
  pure result

/-- C function `many_calls`, check.c:80.
-/
def many_calls (fuel : Nat) : M I32 := do
  let mut k_1 : I32 := (0 : I32)
  let mut i_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < (90000 : I32))) then break
    for _ in Once.mk do
      let t1 : I32 ← Check_c.bump fuel k_1
      let t2 : I32 ← Check_c.bump fuel t1
      let t3 : I32 ← Check_c.bump fuel t2
      k_1 := t3
    let t4 : I32 := i_2
    let t5 : I32 ← SInt.add t4 1
    i_2 := t5
  return k_1

/-- C function `vformat_sum`, check.c:89.
-/
def vformat_sum [Ext.vsnprintf] (fuel : Nat) (fmt : Ptr) (ap : Ptr) : M U32 := do
  let buf_1 ← Mem.alloca 48 1
  let result : U32 ← (do
    let mut fmt_v : Ptr := fmt
    let mut ap_v : Ptr := ap
    Mem.undefine buf_1 48
    let t1 : I32 ← VaList.passing ap_v (Ext.vsnprintf.call buf_1 (48 : U64) fmt_v ap_v)
    let mut n_2 : I32 := t1
    let mut s_3 : U32 := (SInt.toU 32 (0 : I32))
    let mut i_4 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !((decide (i_4 < n_2)) && (decide (i_4 < (47 : I32)))) then break
      for _ in Once.mk do
        let t2 : Ptr ← Ptr.add buf_1 1 (SInt.toInt i_4)
        let t3 : I8 ← Mem.load I8 t2
        let t4 : U32 := ((s_3 * (SInt.toU 32 (31 : I32))) + (UInt.toU 32 (SInt.toU 8 t3)))
        s_3 := t4
      let t5 : I32 := i_4
      let t6 : I32 ← SInt.add t5 1
      i_4 := t6
    return (UInt.bxor s_3 (SInt.toU 32 n_2))
    : M U32)
  Mem.popFrame [buf_1]
  pure result

/-- C function `format_sum`, check.c:99.
-/
def format_sum [Ext.vsnprintf] (fuel : Nat) (fmt : Ptr) («variadic args» : List VArg) : M U32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : U32 ← (do
    let mut fmt_v : Ptr := fmt
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : U32 ← VaList.passing ap_1 (Check_c.vformat_sum fuel fmt_v ap_1)
    let mut r_2 : U32 := t1
    VaList.end ap_1 «va call»
    return r_2
    : M U32)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `list_chars`, check.c:109.
-/
def list_chars (fuel : Nat) (v : Ptr) : M U64 := do
  let mut v_v : Ptr := v
  let mut n_1 : U64 := (SInt.toU 64 (0 : I32))
  let mut i_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let mut t3 : Bool := false
    if (v_v != Ptr.null) then
      let t1 : Ptr ← Ptr.add v_v 8 (SInt.toInt i_2)
      let t2 : Ptr ← Mem.load Ptr t1
      t3 := (t2 != Ptr.null)
    if !t3 then break
    for _ in Once.mk do
      let t4 : Ptr ← Ptr.add v_v 8 (SInt.toInt i_2)
      let t5 : Ptr ← Mem.load Ptr t4
      let t6 : U64 ← Check_c.count_a fuel t5
      let t7 : U64 := (n_1 + (t6 + (SInt.toU 64 (1 : I32))))
      n_1 := t7
    let t8 : I32 := i_2
    let t9 : I32 ← SInt.add t8 1
    i_2 := t9
  return n_1

/-- C function `scan_into`, check.c:118.
-/
def scan_into [Ext.vsscanf] (fuel : Nat) (text : Ptr) (fmt : Ptr) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut text_v : Ptr := text
    let mut fmt_v : Ptr := fmt
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.passing ap_1 (Ext.vsscanf.call text_v fmt_v ap_1)
    let mut r_2 : I32 := t1
    VaList.end ap_1 «va call»
    return r_2
    : M I32)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `follows`, check.c:129.
-/
def follows [Adjacency] (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : U64 ← Libc.strlen a_v
  let mut n_1 : U64 := t1
  let t2 : I32 ← SInt.mul (2 : I32) (UInt.toS 32 n_1)
  let t3 : Ptr ← Ptr.add a_v 1 (UInt.toInt n_1)
  let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt (1 : I32))
  let t5 : Bool ← Ptr.eq t4 b_v
  let t6 : I32 ← SInt.add t2 (SInt.ofBool 32 t5)
  return t6

end Fix.Check_c
