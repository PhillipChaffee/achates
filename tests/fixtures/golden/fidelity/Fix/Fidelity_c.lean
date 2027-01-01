import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Fidelity_c

/-- C function `add_chars`, fidelity.c:15.
-/
def add_chars (fuel : Nat) (a : I8) (b : I8) : M I32 := do
  let mut a_v : I8 := a
  let mut b_v : I8 := b
  let t1 : I32 ← SInt.add (SInt.toS 32 a_v) (SInt.toS 32 b_v)
  return t1

/-- C function `t_char_promotion`, fidelity.c:16.
-/
def t_char_promotion (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.add_chars fuel (SInt.toS 8 (100 : I32)) (SInt.toS 8 (100 : I32))
  return (SInt.toS 64 t1)

/-- C function `wrap8`, fidelity.c:17.
-/
def wrap8 (fuel : Nat) (a : U8) (b : U8) : M U8 := do
  let mut a_v : U8 := a
  let mut b_v : U8 := b
  let t1 : I32 ← SInt.add (UInt.toS 32 a_v) (UInt.toS 32 b_v)
  return (SInt.toU 8 t1)

/-- C function `t_wrap_u8`, fidelity.c:18.
-/
def t_wrap_u8 (fuel : Nat) : M I64 := do
  let t1 : U8 ← Fidelity_c.wrap8 fuel (SInt.toU 8 (200 : I32)) (SInt.toU 8 (100 : I32))
  return (UInt.toS 64 t1)

/-- C function `wrap16`, fidelity.c:19.
-/
def wrap16 (fuel : Nat) (a : U16) (b : U16) : M U16 := do
  let mut a_v : U16 := a
  let mut b_v : U16 := b
  let t1 : I32 ← SInt.add (UInt.toS 32 a_v) (UInt.toS 32 b_v)
  return (SInt.toU 16 t1)

/-- C function `t_wrap_u16`, fidelity.c:20.
-/
def t_wrap_u16 (fuel : Nat) : M I64 := do
  let t1 : U16 ← Fidelity_c.wrap16 fuel (SInt.toU 16 (65535 : I32)) (SInt.toU 16 (2 : I32))
  return (UInt.toS 64 t1)

/-- C function `wrap32`, fidelity.c:21.
-/
def wrap32 (fuel : Nat) (a : U32) (b : U32) : M U32 := do
  let mut a_v : U32 := a
  let mut b_v : U32 := b
  return (a_v + b_v)

/-- C function `t_wrap_u32`, fidelity.c:22.
-/
def t_wrap_u32 (fuel : Nat) : M I64 := do
  let t1 : U32 ← Fidelity_c.wrap32 fuel (4000000000 : U32) (500000000 : U32)
  return (UInt.toS 64 t1)

/-- C function `wrap64`, fidelity.c:23.
-/
def wrap64 (fuel : Nat) (a : U64) (b : U64) : M U64 := do
  let mut a_v : U64 := a
  let mut b_v : U64 := b
  return (a_v * b_v)

/-- C function `t_wrap_u64`, fidelity.c:24.
-/
def t_wrap_u64 (fuel : Nat) : M I64 := do
  let t1 : U64 ← Fidelity_c.wrap64 fuel (UInt.bnot (0 : U64)) (SInt.toU 64 (5 : I32))
  let t2 : U64 ← UInt.shr t1 (SInt.toInt (60 : I32))
  return (UInt.toS 64 t2)

/-- C function `mul16`, fidelity.c:25.
-/
def mul16 (fuel : Nat) (a : U16) (b : U16) : M I32 := do
  let mut a_v : U16 := a
  let mut b_v : U16 := b
  let t1 : I32 ← SInt.mul (UInt.toS 32 a_v) (UInt.toS 32 b_v)
  return t1

/-- C function `t_u16_mul_small`, fidelity.c:26.
-/
def t_u16_mul_small (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.mul16 fuel (SInt.toU 16 (300 : I32)) (SInt.toU 16 (300 : I32))
  return (SInt.toS 64 t1)

/-- C function `t_u16_mul_overflows_int`, fidelity.c:27.
-/
def t_u16_mul_overflows_int (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.mul16 fuel (SInt.toU 16 (65535 : I32)) (SInt.toU 16 (65535 : I32))
  return (SInt.toS 64 t1)

/-- C function `t_char_inc`, fidelity.c:28.
-/
def t_char_inc (fuel : Nat) : M I64 := do
  let mut c_1 : I8 := (SInt.toS 8 (127 : I32))
  let t1 : I8 := c_1
  let t2 : I32 ← SInt.add (SInt.toS 32 t1) 1
  let t3 : I8 := (SInt.toS 8 t2)
  c_1 := t3
  return (SInt.toS 64 c_1)

/-- C function `t_uchar_compound`, fidelity.c:29.
-/
def t_uchar_compound (fuel : Nat) : M I64 := do
  let mut c_1 : U8 := (SInt.toU 8 (250 : I32))
  let t1 : I32 ← SInt.add (UInt.toS 32 c_1) (10 : I32)
  let t2 : U8 := (SInt.toU 8 t1)
  c_1 := t2
  return (UInt.toS 64 c_1)

/-- C function `t_plain_char_is_signed`, fidelity.c:30.
-/
def t_plain_char_is_signed (fuel : Nat) : M I64 := do
  let mut c_1 : I8 := (SInt.toS 8 (200 : I32))
  return (SInt.toS 64 c_1)

/-- C function `t_negate_unsigned`, fidelity.c:31.
-/
def t_negate_unsigned (fuel : Nat) : M I64 := do
  let mut u_1 : U32 := (SInt.toU 32 (1 : I32))
  return (UInt.toS 64 (UInt.neg u_1))

/-- C function `t_bitops`, fidelity.c:32.
-/
def t_bitops (fuel : Nat) : M I64 := do
  let mut a_1 : I32 := (SInt.ofInt 32 (-8))
  let mut b_2 : U32 := (61680 : U32)
  return (UInt.toS 64 ((((SInt.toU 32 (SInt.band a_1 (255 : I32))) + (UInt.bxor b_2 (255 : U32))) + (SInt.toU 32 (SInt.bnot a_1))) + (UInt.bor b_2 (SInt.toU 32 (1 : I32)))))

/-- C function `clz32`, fidelity.c:34.
-/
def clz32 (fuel : Nat) (v : U32) : M I32 := do
  let mut v_v : U32 := v
  let t1 : I32 ← (if v_v == (0 : U32) then ub "__builtin_clz of 0" else pure (SInt.ofInt 32 (31 - (Nat.log2 v_v.toNat : Int))))
  return t1

/-- C function `clz64`, fidelity.c:35.
-/
def clz64 (fuel : Nat) (v : U64) : M I32 := do
  let mut v_v : U64 := v
  let t1 : I32 ← (if v_v == (0 : U64) then ub "__builtin_clz of 0" else pure (SInt.ofInt 32 (63 - (Nat.log2 v_v.toNat : Int))))
  return t1

/-- C function `t_clz`, fidelity.c:36.
-/
def t_clz (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.clz64 fuel (1 : U64)
  let t2 : I32 ← SInt.mul t1 (1000000 : I32)
  let t3 : I32 ← Fidelity_c.clz32 fuel (SInt.toU 32 (1 : I32))
  let t4 : I32 ← SInt.mul t3 (10000 : I32)
  let t5 : I32 ← SInt.add t2 t4
  let t6 : I32 ← Fidelity_c.clz32 fuel (2147483648 : U32)
  let t7 : I32 ← SInt.mul t6 (100 : I32)
  let t8 : I32 ← SInt.add t5 t7
  let t9 : I32 ← Fidelity_c.clz32 fuel (15728640 : U32)
  let t10 : I32 ← SInt.add t8 t9
  return (SInt.toS 64 t10)

/-- C function `t_clz_zero`, fidelity.c:37.
-/
def t_clz_zero (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.clz32 fuel (SInt.toU 32 (0 : I32))
  return (SInt.toS 64 t1)

/-- C function `add_int`, fidelity.c:40.
-/
def add_int (fuel : Nat) (a : I32) (b : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let t1 : I32 ← SInt.add a_v b_v
  return t1

/-- C function `t_signed_overflow`, fidelity.c:41.
-/
def t_signed_overflow (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.add_int fuel (2147483647 : I32) (1 : I32)
  return (SInt.toS 64 t1)

/-- C function `div_int`, fidelity.c:42.
-/
def div_int (fuel : Nat) (a : I32) (b : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let t1 : I32 ← SInt.div a_v b_v
  return t1

/-- C function `rem_int`, fidelity.c:43.
-/
def rem_int (fuel : Nat) (a : I32) (b : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let t1 : I32 ← SInt.rem a_v b_v
  return t1

/-- C function `t_div_truncates`, fidelity.c:44.
-/
def t_div_truncates (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.div_int fuel (SInt.ofInt 32 (-7)) (2 : I32)
  let t2 : I32 ← SInt.mul t1 (10 : I32)
  let t3 : I32 ← Fidelity_c.rem_int fuel (SInt.ofInt 32 (-7)) (2 : I32)
  let t4 : I32 ← SInt.add t2 t3
  return (SInt.toS 64 t4)

/-- C function `t_div_zero`, fidelity.c:45.
-/
def t_div_zero (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.div_int fuel (1 : I32) (0 : I32)
  return (SInt.toS 64 t1)

/-- C function `t_int_min_div`, fidelity.c:46.
-/
def t_int_min_div (fuel : Nat) : M I64 := do
  let t1 : I32 ← SInt.sub (SInt.ofInt 32 (-2147483647)) (1 : I32)
  let t2 : I32 ← Fidelity_c.div_int fuel t1 (SInt.ofInt 32 (-1))
  return (SInt.toS 64 t2)

/-- C function `t_int_min_rem`, fidelity.c:47.
-/
def t_int_min_rem (fuel : Nat) : M I64 := do
  let t1 : I32 ← SInt.sub (SInt.ofInt 32 (-2147483647)) (1 : I32)
  let t2 : I32 ← Fidelity_c.rem_int fuel t1 (SInt.ofInt 32 (-1))
  return (SInt.toS 64 t2)

/-- C function `t_negate_int_min`, fidelity.c:48.
-/
def t_negate_int_min (fuel : Nat) : M I64 := do
  let t1 : I32 ← SInt.sub (SInt.ofInt 32 (-2147483647)) (1 : I32)
  let mut m_1 : I32 := t1
  let t2 : I32 ← SInt.neg m_1
  return (SInt.toS 64 t2)

/-- C function `t_cmp_signed_unsigned`, fidelity.c:51.
-/
def t_cmp_signed_unsigned (fuel : Nat) : M I64 := do
  let mut a_1 : I32 := (SInt.ofInt 32 (-1))
  let mut b_2 : U32 := (SInt.toU 32 (1 : I32))
  return (SInt.toS 64 (SInt.ofBool 32 (decide ((SInt.toU 32 a_1) < b_2))))

/-- C function `t_cmp_long_unsigned`, fidelity.c:52.
-/
def t_cmp_long_unsigned (fuel : Nat) : M I64 := do
  let mut a_1 : I64 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
  let mut b_2 : U32 := (SInt.toU 32 (1 : I32))
  return (SInt.toS 64 (SInt.ofBool 32 (decide (a_1 < (UInt.toS 64 b_2)))))

/-- C function `shl`, fidelity.c:55.
-/
def shl (fuel : Nat) (x : U32) (n : I32) : M U32 := do
  let mut x_v : U32 := x
  let mut n_v : I32 := n
  let t1 : U32 ← UInt.shl x_v (SInt.toInt n_v)
  return t1

/-- C function `sshl`, fidelity.c:56.
-/
def sshl (fuel : Nat) (x : I32) (n : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut n_v : I32 := n
  let t1 : I32 ← SInt.shl x_v (SInt.toInt n_v)
  return t1

/-- C function `sshr`, fidelity.c:57.
-/
def sshr (fuel : Nat) (x : I32) (n : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut n_v : I32 := n
  let t1 : I32 ← SInt.shr x_v (SInt.toInt n_v)
  return t1

/-- C function `t_shift_31`, fidelity.c:58.
-/
def t_shift_31 (fuel : Nat) : M I64 := do
  let t1 : U32 ← Fidelity_c.shl fuel (SInt.toU 32 (1 : I32)) (31 : I32)
  return (UInt.toS 64 t1)

/-- C function `t_shift_32`, fidelity.c:59.
-/
def t_shift_32 (fuel : Nat) : M I64 := do
  let t1 : U32 ← Fidelity_c.shl fuel (SInt.toU 32 (1 : I32)) (32 : I32)
  return (UInt.toS 64 t1)

/-- C function `t_shift_negative_count`, fidelity.c:60.
-/
def t_shift_negative_count (fuel : Nat) : M I64 := do
  let t1 : U32 ← Fidelity_c.shl fuel (SInt.toU 32 (1 : I32)) (SInt.ofInt 32 (-1))
  return (UInt.toS 64 t1)

/-- C function `t_shift_into_sign`, fidelity.c:61.
-/
def t_shift_into_sign (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.sshl fuel (1 : I32) (31 : I32)
  return (SInt.toS 64 t1)

/-- C function `t_shift_right_negative`, fidelity.c:62.
-/
def t_shift_right_negative (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.sshr fuel (SInt.ofInt 32 (-8)) (1 : I32)
  return (SInt.toS 64 t1)

/-- C function `t_shift_count_is_long`, fidelity.c:63.
-/
def t_shift_count_is_long (fuel : Nat) : M I64 := do
  let mut c_1 : U8 := (SInt.toU 8 (1 : I32))
  let mut n_2 : I64 := (SInt.toS 64 (20 : I32))
  let t1 : I32 ← SInt.shl (UInt.toS 32 c_1) (SInt.toInt n_2)
  return (SInt.toS 64 t1)

/-- C function `bump`, fidelity.c:67.
-/
def bump (fuel : Nat) (r : I32) : M I32 := do
  let mut r_v : I32 := r
  let t1 : I32 ← Mem.load I32 Statics.g_Fidelity_c_counter
  let t2 : I32 ← SInt.add t1 1
  Mem.store Statics.g_Fidelity_c_counter t2
  return r_v

/-- C function `t_short_circuit`, fidelity.c:68.
-/
def t_short_circuit (fuel : Nat) : M I64 := do
  let t1 : I32 := (0 : I32)
  Mem.store Statics.g_Fidelity_c_counter t1
  let t2 : I32 ← Fidelity_c.bump fuel (0 : I32)
  let mut t4 : Bool := false
  if (t2 != 0) then
    let t3 : I32 ← Fidelity_c.bump fuel (1 : I32)
    t4 := (t3 != 0)
  let mut a_1 : I32 := (SInt.ofBool 32 t4)
  let t5 : I32 ← Fidelity_c.bump fuel (1 : I32)
  let mut t7 : Bool := true
  if !(t5 != 0) then
    let t6 : I32 ← Fidelity_c.bump fuel (1 : I32)
    t7 := (t6 != 0)
  let mut b_2 : I32 := (SInt.ofBool 32 t7)
  let t8 : I32 ← Fidelity_c.bump fuel (1 : I32)
  let mut t10 : Bool := false
  if (t8 != 0) then
    let t9 : I32 ← Fidelity_c.bump fuel (0 : I32)
    t10 := (t9 != 0)
  let mut c_3 : I32 := (SInt.ofBool 32 t10)
  let t11 : I32 ← Mem.load I32 Statics.g_Fidelity_c_counter
  let t12 : I32 ← SInt.mul t11 (100 : I32)
  let t13 : I32 ← SInt.mul a_1 (10 : I32)
  let t14 : I32 ← SInt.add t12 t13
  let t15 : I32 ← SInt.add t14 b_2
  let t16 : I32 ← SInt.mul c_3 (1000 : I32)
  let t17 : I32 ← SInt.add t15 t16
  return (SInt.toS 64 t17)

/-- C function `t_conditional_side_effects`, fidelity.c:75.
-/
def t_conditional_side_effects (fuel : Nat) : M I64 := do
  let mut i_1 : I32 := (0 : I32)
  let t1 : I32 := i_1
  let t2 : I32 ← SInt.add t1 1
  i_1 := t2
  let mut t6 : I32 := default
  if (decide (t1 > (0 : I32))) then
    let t3 : I32 := i_1
    let t4 : I32 ← SInt.add t3 1
    i_1 := t4
    t6 := t3
  else
    let t5 : I32 ← SInt.add i_1 (10 : I32)
    t6 := t5
  let mut r_2 : I32 := t6
  let t7 : I32 ← SInt.mul r_2 (10 : I32)
  let t8 : I32 ← SInt.add t7 i_1
  return (SInt.toS 64 t8)

/-- C function `t_comma`, fidelity.c:76.
-/
def t_comma (fuel : Nat) : M I64 := do
  let mut i_1 : I32 := (1 : I32)
  let t1 : I32 ← SInt.add i_1 (2 : I32)
  i_1 := t1
  let t2 : I32 ← SInt.mul i_1 (5 : I32)
  let mut r_2 : I32 := t2
  return (SInt.toS 64 r_2)

/-- C function `t_for_break_continue`, fidelity.c:79.
-/
def t_for_break_continue (fuel : Nat) : M I64 := do
  let mut sum_1 : I32 := (0 : I32)
  let mut i_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < (100 : I32))) then break
    let mut j2 := false
    for _ in Once.mk do
      let t1 : I32 ← SInt.rem i_2 (2 : I32)
      if (t1 != 0) then
        break
      if (decide (i_2 > (10 : I32))) then
        j2 := true
        break
      let t3 : I32 ← SInt.add sum_1 i_2
      sum_1 := t3
    if j2 then break
    let t4 : I32 := i_2
    let t5 : I32 ← SInt.add t4 1
    i_2 := t5
  return (SInt.toS 64 sum_1)

/-- C function `t_do_while_continue`, fidelity.c:90.
-/
def t_do_while_continue (fuel : Nat) : M I64 := do
  let mut i_1 : I32 := (0 : I32)
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t1 : I32 := i_1
      let t2 : I32 ← SInt.add t1 1
      i_1 := t2
      if (i_1 == (2 : I32)) then
        break
      let t3 : I32 ← SInt.add n_2 i_1
      n_2 := t3
    if !(decide (i_1 < (5 : I32))) then break
  return (SInt.toS 64 n_2)

/-- C function `t_nested_loops`, fidelity.c:100.
-/
def t_nested_loops (fuel : Nat) : M I64 := do
  let mut n_1 : I32 := (0 : I32)
  let mut i_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < (5 : I32))) then break
    let mut j4 := false
    for _ in Once.mk do
      let mut j_3 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        if !((1 : I32) != 0) then break
        if (decide (j_3 > i_2)) then
          break
        let t1 : I32 := j_3
        let t2 : I32 ← SInt.add t1 1
        j_3 := t2
        if (j_3 == (2 : I32)) then
          continue
        let t3 : I32 ← SInt.add n_1 j_3
        n_1 := t3
      if (i_2 == (3 : I32)) then
        j4 := true
        break
    if j4 then break
    let t5 : I32 := i_2
    let t6 : I32 ← SInt.add t5 1
    i_2 := t6
  return (SInt.toS 64 n_1)

/-- C function `t_infinite_loop`, fidelity.c:117.
-/
def t_infinite_loop (fuel : Nat) : M I64 := do
  let mut x_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !((1 : I32) != 0) then break
    let t1 : I32 := (SInt.bxor x_1 (1 : I32))
    x_1 := t1
  return (SInt.toS 64 x_1)

/-- C function `sw`, fidelity.c:120.
-/
def sw (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut r_1 : I32 := (0 : I32)
  let t1 := x_v
  let t2 : Nat := if t1 == (1 : I32) then 0 else if t1 == (2 : I32) then 1 else if t1 == (3 : I32) then 3 else if t1 == (4 : I32) then 4 else 2
  for _ in Once.mk do
    if t2 ≤ 0 then
      let t3 : I32 ← SInt.add r_1 (1 : I32)
      r_1 := t3
    if t2 ≤ 1 then
      let t4 : I32 ← SInt.add r_1 (2 : I32)
      r_1 := t4
      break
    if t2 ≤ 2 then
      let t5 : I32 ← SInt.add r_1 (100 : I32)
      r_1 := t5
    if t2 ≤ 3 then
      let t6 : I32 ← SInt.add r_1 (3 : I32)
      r_1 := t6
      break
    if t2 ≤ 4 then
      return (SInt.ofInt 32 (-1))
  return r_1

/-- C function `t_switch`, fidelity.c:138.
-/
def t_switch (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.sw fuel (1 : I32)
  let t2 : I32 ← Fidelity_c.sw fuel (2 : I32)
  let t3 : I32 ← SInt.mul (10 : I32) t2
  let t4 : I32 ← SInt.add t1 t3
  let t5 : I32 ← Fidelity_c.sw fuel (7 : I32)
  let t6 : I32 ← SInt.mul (100 : I32) t5
  let t7 : I32 ← SInt.add t4 t6
  let t8 : I32 ← Fidelity_c.sw fuel (3 : I32)
  let t9 : I32 ← SInt.mul (100000 : I32) t8
  let t10 : I32 ← SInt.add t7 t9
  let t11 : I32 ← Fidelity_c.sw fuel (4 : I32)
  let t12 : I32 ← SInt.mul (10000000 : I32) t11
  let t13 : I32 ← SInt.add t10 t12
  return (SInt.toS 64 t13)

/-- C function `t_switch_in_loop`, fidelity.c:139.
-/
def t_switch_in_loop (fuel : Nat) : M I64 := do
  let mut n_1 : I32 := (0 : I32)
  let mut i_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < (6 : I32))) then break
    for _ in Once.mk do
      let t1 := i_2
      let t2 : Nat := if t1 == (1 : I32) then 0 else if t1 == (4 : I32) then 1 else if t1 == (5 : I32) then 2 else 3
      let mut j3 := false
      for _ in Once.mk do
        if t2 ≤ 0 then
          j3 := true
          break
        if t2 ≤ 1 then
          break
        if t2 ≤ 2 then
          let t4 : I32 ← SInt.add n_1 (1000 : I32)
          n_1 := t4
        if t2 ≤ 3 then
          let t5 : I32 ← SInt.add n_1 i_2
          n_1 := t5
      if j3 then break
      let t6 : I32 ← SInt.add n_1 (10 : I32)
      n_1 := t6
    let t7 : I32 := i_2
    let t8 : I32 ← SInt.add t7 1
    i_2 := t8
  return (SInt.toS 64 n_1)

/-- C function `cleanup`, fidelity.c:158.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def cleanup (fuel : Nat) (x : I32) : M I32 := do
  let r_1 ← Mem.alloca 4 4
  let p_2 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut x_v : I32 := x
    for _ in Once.mk do
      Mem.store r_1 (0 : I32)
      let t1 : Ptr ← Libc.malloc (SInt.toU 64 (4 : I32))
      Mem.store p_2 t1
      let t2 : Ptr ← Mem.load Ptr p_2
      if (!(t2 != Ptr.null)) then
        return (SInt.ofInt 32 (-1))
      if (decide (x_v < (0 : I32))) then
        let t3 : I32 := (SInt.ofInt 32 (-2))
        Mem.store r_1 t3
        break
      let mut i_3 : I32 := (0 : I32)
      let mut j5 := false
      for _ in Fuel.mk fuel do
        if !(decide (i_3 < x_v)) then break
        for _ in Once.mk do
          if (i_3 == (3 : I32)) then
            let t4 : I32 := (3 : I32)
            Mem.store r_1 t4
            j5 := true
            break
          let t6 : I32 ← Mem.load I32 r_1
          let t7 : I32 ← SInt.add t6 (1 : I32)
          Mem.store r_1 t7
        if j5 then break
        let t8 : I32 := i_3
        let t9 : I32 ← SInt.add t8 1
        i_3 := t9
      if j5 then break
      let t10 : I32 ← Mem.load I32 r_1
      let t11 : I32 ← SInt.add t10 (10 : I32)
      Mem.store r_1 t11
    let t12 : Ptr ← Mem.load Ptr p_2
    Libc.free t12
    let t13 : I32 ← Mem.load I32 r_1
    return t13
    : M I32)
  Mem.popFrame [r_1, p_2]
  pure result

/-- C function `t_goto_cleanup`, fidelity.c:179.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_goto_cleanup (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.cleanup fuel (SInt.ofInt 32 (-1))
  let mut a_1 : I32 := t1
  let t2 : I32 ← Fidelity_c.cleanup fuel (2 : I32)
  let mut b_2 : I32 := t2
  let t3 : I32 ← Fidelity_c.cleanup fuel (9 : I32)
  let mut c_3 : I32 := t3
  let t4 : I32 ← SInt.mul (10 : I32) b_2
  let t5 : I32 ← SInt.add a_1 t4
  let t6 : I32 ← SInt.mul (1000 : I32) c_3
  let t7 : I32 ← SInt.add t5 t6
  return (SInt.toS 64 t7)

/-- C function `move`, fidelity.c:192.
-/
def move (fuel : Nat) (p : Ptr) (d : I32) : M Unit := do
  let mut p_v : Ptr := p
  let mut d_v : I32 := d
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← SInt.add t1 d_v
  Mem.store p_v t2
  let t3 : Ptr ← Ptr.add p_v 1 8
  let t4 : I64 ← Mem.load I64 t3
  let t5 : I64 ← SInt.sub t4 (SInt.toS 64 d_v)
  Mem.store t3 t5
  let t6 : Ptr ← Ptr.add p_v 1 4
  let t7 : I8 := (SInt.toS 8 (107 : I32))
  Mem.store t6 t7
  pure ()

/-- C function `t_struct_through_pointer`, fidelity.c:197.
-/
def t_struct_through_pointer (fuel : Nat) : M I64 := do
  let p_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store p_1 (1 : I32)
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 (SInt.toS 8 (97 : I32))
    let t2 : Ptr ← Ptr.add p_1 1 8
    Mem.store t2 (SInt.toS 64 (2 : I32))
    Fidelity_c.move fuel p_1 (5 : I32)
    let t3 : I32 ← Mem.load I32 p_1
    let t4 : I32 ← SInt.mul t3 (100 : I32)
    let t5 : Ptr ← Ptr.add p_1 1 8
    let t6 : I64 ← Mem.load I64 t5
    let t7 : I64 ← SInt.add (SInt.toS 64 t4) t6
    let t8 : Ptr ← Ptr.add p_1 1 4
    let t9 : I8 ← Mem.load I8 t8
    let t10 : I64 ← SInt.add t7 (SInt.toS 64 t9)
    return (SInt.toS 64 t10)
    : M I64)
  Mem.popFrame [p_1]
  pure result

/-- C function `swap`, fidelity.c:202.
-/
def swap (fuel : Nat) (p : Agg) : M Agg := do
  let p_p ← Mem.alloca 16 8
  let q_1 ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg p_p p 8
    let t1 : Ptr ← Ptr.add p_p 1 8
    let t2 : I64 ← Mem.load I64 t1
    Mem.store q_1 (SInt.toS 32 t2)
    let t3 : Ptr ← Ptr.add p_p 1 4
    let t4 : I8 ← Mem.load I8 t3
    let t5 : Ptr ← Ptr.add q_1 1 4
    Mem.store t5 t4
    let t6 : I32 ← Mem.load I32 p_p
    let t7 : Ptr ← Ptr.add q_1 1 8
    Mem.store t7 (SInt.toS 64 t6)
    let t8 : Agg ← Mem.loadAgg q_1 16 8
    return t8
    : M Agg)
  Mem.popFrame [p_p, q_1]
  pure result

/-- C function `t_struct_by_value`, fidelity.c:206.
-/
def t_struct_by_value (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 16 8
  let b_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store a_1 (7 : I32)
    let t1 : Ptr ← Ptr.add a_1 1 4
    Mem.store t1 (SInt.toS 8 (99 : I32))
    let t2 : Ptr ← Ptr.add a_1 1 8
    Mem.store t2 (SInt.toS 64 (9 : I32))
    let t3 : Agg ← Mem.loadAgg a_1 16 8
    let t4 : Agg ← Fidelity_c.swap fuel t3
    Mem.storeAgg b_2 t4 8
    let t5 : Agg ← Mem.loadAgg b_2 16 8
    Mem.storeAgg a_1 t5 8
    let t6 : I32 ← Mem.load I32 a_1
    let t7 : I32 ← SInt.mul t6 (10 : I32)
    let t8 : Ptr ← Ptr.add a_1 1 8
    let t9 : I64 ← Mem.load I64 t8
    let t10 : I64 ← SInt.add (SInt.toS 64 t7) t9
    let t11 : Agg ← Mem.loadAgg b_2 16 8
    let t12 : Agg ← Fidelity_c.swap fuel t11
    let t13 : I32 ← Agg.get I32 t12 0
    let t14 : I32 ← SInt.mul t13 (100 : I32)
    let t15 : I64 ← SInt.add t10 (SInt.toS 64 t14)
    return (SInt.toS 64 t15)
    : M I64)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `t_compound_literal`, fidelity.c:212.
-/
def t_compound_literal (fuel : Nat) : M I64 := do
  let cl1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine cl1 16
    Mem.store cl1 (3 : I32)
    let t2 : Ptr ← Ptr.add cl1 1 4
    Mem.store t2 (SInt.toS 8 (122 : I32))
    let t3 : Ptr ← Ptr.add cl1 1 8
    Mem.store t3 (SInt.toS 64 (4 : I32))
    let mut p_1 : Ptr := cl1
    let t4 : I32 ← Mem.load I32 p_1
    let t5 : Ptr ← Ptr.add p_1 1 8
    let t6 : I64 ← Mem.load I64 t5
    let t7 : I64 ← SInt.add (SInt.toS 64 t4) t6
    let t8 : Ptr ← Ptr.add p_1 1 4
    let t9 : I8 ← Mem.load I8 t8
    let t10 : I64 ← SInt.add t7 (SInt.toS 64 t9)
    return (SInt.toS 64 t10)
    : M I64)
  Mem.popFrame [cl1]
  pure result

/-- C function `t_union`, fidelity.c:220.
-/
def t_union (fuel : Nat) : M I64 := do
  let v_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine v_1 4
    let t1 : U32 := (SInt.toU 32 (287454020 : I32))
    Mem.store v_1 t1
    let t2 : Ptr ← Ptr.add v_1 1 (SInt.toInt (0 : I32))
    let t3 : U8 ← Mem.load U8 t2
    let t4 : I32 ← SInt.mul (UInt.toS 32 t3) (256 : I32)
    let t5 : Ptr ← Ptr.add v_1 1 (SInt.toInt (3 : I32))
    let t6 : U8 ← Mem.load U8 t5
    let t7 : I32 ← SInt.add t4 (UInt.toS 32 t6)
    return (SInt.toS 64 t7)
    : M I64)
  Mem.popFrame [v_1]
  pure result

/-- C function `t_enum`, fidelity.c:226.
-/
def t_enum (fuel : Nat) : M I64 := do
  let mut c_1 : U32 := (SInt.toU 32 (6 : I32))
  return (UInt.toS 64 ((UInt.toU 64 (c_1 + (SInt.toU 32 (5 : I32)))) + (16 : U64)))

/-- C function `sum`, fidelity.c:229.
-/
def sum (fuel : Nat) (a : Ptr) (n : I32) : M I32 := do
  let mut a_v : Ptr := a
  let mut n_v : I32 := n
  let mut s_1 : I32 := (0 : I32)
  let mut p_2 : Ptr := a_v
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add a_v 4 (SInt.toInt n_v)
    let t2 : Bool ← Ptr.lt p_2 t1
    if !t2 then break
    for _ in Once.mk do
      let t3 : I32 ← Mem.load I32 p_2
      let t4 : I32 ← SInt.add s_1 t3
      s_1 := t4
    let t5 : Ptr := p_2
    let t6 : Ptr ← Ptr.add t5 4 1
    p_2 := t6
  return s_1

/-- C function `t_array_sum`, fidelity.c:235.
-/
def t_array_sum (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 20 4
  let result : I64 ← (do
    Mem.storeList a_1 [(1 : I32), (2 : I32), (3 : I32), (4 : I32), (5 : I32)]
    let t1 : I32 ← Fidelity_c.sum fuel a_1 (5 : I32)
    return (SInt.toS 64 t1)
    : M I64)
  Mem.popFrame [a_1]
  pure result

/-- C function `t_2d_array`, fidelity.c:236.
-/
def t_2d_array (fuel : Nat) : M I64 := do
  let m_1 ← Mem.alloca 24 4
  let result : I64 ← (do
    Mem.storeList m_1 [(1 : I32), (2 : I32), (3 : I32)]
    let t1 : Ptr ← Ptr.add m_1 1 12
    Mem.storeList t1 [(4 : I32), (5 : I32)]
    let t2 : Ptr ← Ptr.add m_1 1 20
    Mem.zero t2 4
    let t3 : Ptr ← Ptr.add m_1 12 (SInt.toInt (1 : I32))
    let t4 : Ptr ← Ptr.add t3 4 (SInt.toInt (2 : I32))
    let t5 : I32 ← Mem.load I32 t4
    let t6 : Ptr ← Ptr.add m_1 12 (SInt.toInt (0 : I32))
    let t7 : Ptr ← Ptr.add t6 4 (SInt.toInt (1 : I32))
    let t8 : I32 ← Mem.load I32 t7
    let t9 : I32 ← SInt.mul t8 (10 : I32)
    let t10 : I32 ← SInt.add t5 t9
    let t11 : Ptr ← Ptr.add m_1 12 (SInt.toInt (1 : I32))
    let t12 : Ptr ← Ptr.add t11 4 (SInt.toInt (1 : I32))
    let t13 : I32 ← Mem.load I32 t12
    let t14 : I32 ← SInt.mul t13 (100 : I32)
    let t15 : I32 ← SInt.add t10 t14
    return (SInt.toS 64 t15)
    : M I64)
  Mem.popFrame [m_1]
  pure result

/-- C function `t_pointer_difference`, fidelity.c:237.
-/
def t_pointer_difference (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 64 8
  let result : I64 ← (do
    Mem.undefine a_1 64
    let t1 : Ptr ← Ptr.add a_1 8 (SInt.toInt (6 : I32))
    let mut p_2 : Ptr := t1
    let t2 : Ptr ← Ptr.add a_1 8 (SInt.toInt (1 : I32))
    let mut q_3 : Ptr := t2
    let t3 : I64 ← Ptr.diff p_2 q_3 8
    let t4 : I64 ← SInt.mul t3 (SInt.toS 64 (10 : I32))
    let t5 : Bool ← Ptr.lt q_3 p_2
    let t6 : I64 ← SInt.add t4 (SInt.toS 64 (SInt.ofBool 32 t5))
    return (SInt.toS 64 t6)
    : M I64)
  Mem.popFrame [a_1]
  pure result

/-- C function `set`, fidelity.c:238.
-/
def «set» (fuel : Nat) (out : Ptr) (v : I32) : M Unit := do
  let mut out_v : Ptr := out
  let mut v_v : I32 := v
  Mem.store out_v v_v
  pure ()

/-- C function `t_out_parameter`, fidelity.c:239.
-/
def t_out_parameter (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine x_1 4
    Fidelity_c.«set» fuel x_1 (42 : I32)
    let t1 : I32 ← Mem.load I32 x_1
    return (SInt.toS 64 t1)
    : M I64)
  Mem.popFrame [x_1]
  pure result

/-- C function `slen`, fidelity.c:240.
-/
def slen (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : I8 ← Mem.load I8 p_v
    if !(t1 != 0) then break
    let t2 : I32 := n_1
    let t3 : I32 ← SInt.add t2 1
    n_1 := t3
    let t4 : Ptr := p_v
    let t5 : Ptr ← Ptr.add t4 1 1
    p_v := t5
  return n_1

/-- C function `t_string_walk`, fidelity.c:248.
-/
def t_string_walk (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.slen fuel Statics.str_31
  return (SInt.toS 64 t1)

/-- C function `t_reinterpret_bytes`, fidelity.c:249.
-/
def t_reinterpret_bytes (fuel : Nat) : M I64 := do
  let v_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.store v_1 (SInt.toU 32 (287454020 : I32))
    let mut b_2 : Ptr := v_1
    let t1 : Ptr ← Ptr.add b_2 1 (SInt.toInt (0 : I32))
    let t2 : U8 ← Mem.load U8 t1
    let t3 : I32 ← SInt.mul (UInt.toS 32 t2) (1000 : I32)
    let t4 : Ptr ← Ptr.add b_2 1 (SInt.toInt (3 : I32))
    let t5 : U8 ← Mem.load U8 t4
    let t6 : I32 ← SInt.add t3 (UInt.toS 32 t5)
    return (SInt.toS 64 t6)
    : M I64)
  Mem.popFrame [v_1]
  pure result

/-- C function `t_reinterpret_struct`, fidelity.c:254.
-/
def t_reinterpret_struct (fuel : Nat) : M I64 := do
  let p_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store p_1 (16909060 : I32)
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 (SInt.toS 8 (113 : I32))
    let t2 : Ptr ← Ptr.add p_1 1 8
    Mem.store t2 (SInt.toS 64 (SInt.ofInt 32 (-1)))
    let mut raw_2 : Ptr := p_1
    let t3 : Ptr ← Ptr.add raw_2 1 (SInt.toInt (0 : I32))
    let t4 : I8 ← Mem.load I8 t3
    let t5 : Ptr ← Ptr.add raw_2 1 (SInt.toInt (4 : I32))
    let t6 : I8 ← Mem.load I8 t5
    let t7 : I32 ← SInt.mul (SInt.toS 32 t6) (256 : I32)
    let t8 : I32 ← SInt.add (SInt.toS 32 t4) t7
    let t9 : Ptr ← Ptr.add raw_2 1 (SInt.toInt (8 : I32))
    let t10 : I8 ← Mem.load I8 t9
    let t11 : I32 ← SInt.add t8 (SInt.toS 32 t10)
    return (SInt.toS 64 t11)
    : M I64)
  Mem.popFrame [p_1]
  pure result

/-- C function `t_read_past_array`, fidelity.c:259.
-/
def t_read_past_array (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 12 4
  let i_2 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.storeList a_1 [(1 : I32), (2 : I32), (3 : I32)]
    Mem.store i_2 (3 : I32)
    let t1 : I32 ← Mem.load I32 i_2
    let t2 : Ptr ← Ptr.add a_1 4 (SInt.toInt t1)
    let t3 : I32 ← Mem.load I32 t2
    return (SInt.toS 64 t3)
    : M I64)
  Mem.popFrame [a_1, i_2]
  pure result

/-- C function `t_pointer_past_array`, fidelity.c:260.
-/
def t_pointer_past_array (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 12 4
  let i_2 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.storeList a_1 [(1 : I32), (2 : I32), (3 : I32)]
    Mem.store i_2 (5 : I32)
    let t1 : I32 ← Mem.load I32 i_2
    let t2 : Ptr ← Ptr.add a_1 4 (SInt.toInt t1)
    let mut p_3 : Ptr := t2
    let t3 : Bool ← Ptr.isNull p_3
    return (SInt.toS 64 (SInt.ofBool 32 (!t3)))
    : M I64)
  Mem.popFrame [a_1, i_2]
  pure result

/-- C function `t_uninitialised_local`, fidelity.c:261.
-/
def t_uninitialised_local (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine x_1 4
    let t1 : I32 ← Mem.load I32 x_1
    let t2 : I32 ← SInt.add t1 (1 : I32)
    return (SInt.toS 64 t2)
    : M I64)
  Mem.popFrame [x_1]
  pure result

/-- C function `t_use_after_free`, fidelity.c:262.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_use_after_free (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let mut p_1 : Ptr := t1
  let t2 : I8 := (SInt.toS 8 (1 : I32))
  Mem.store p_1 t2
  Libc.free p_1
  let t3 : I8 ← Mem.load I8 p_1
  return (SInt.toS 64 t3)

/-- C function `t_double_free`, fidelity.c:263.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_double_free (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let mut p_1 : Ptr := t1
  Libc.free p_1
  Libc.free p_1
  return (SInt.toS 64 (0 : I32))

/-- C function `t_null_dereference`, fidelity.c:264.
-/
def t_null_dereference (fuel : Nat) : M I64 := do
  let p_1 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.store p_1 Ptr.null
    let t1 : Ptr ← Mem.load Ptr p_1
    let t2 : I32 ← Mem.load I32 t1
    return (SInt.toS 64 t2)
    : M I64)
  Mem.popFrame [p_1]
  pure result

/-- C function `t_write_string_literal`, fidelity.c:265.
-/
def t_write_string_literal (fuel : Nat) : M I64 := do
  let mut s_1 : Ptr := Statics.str_32
  let t1 : Ptr ← Ptr.add s_1 1 (SInt.toInt (0 : I32))
  let t2 : I8 := (SInt.toS 8 (120 : I32))
  Mem.store t1 t2
  let t3 : Ptr ← Ptr.add s_1 1 (SInt.toInt (0 : I32))
  let t4 : I8 ← Mem.load I8 t3
  return (SInt.toS 64 t4)

/-- C function `fact`, fidelity.c:268.
-/
def fact (fuel : Nat) (n : I32) : M I32 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut n_v : I32 := n
    let mut t4 : I32 := default
    if (decide (n_v ≤ (1 : I32))) then
      t4 := (1 : I32)
    else
      let t1 : I32 ← SInt.sub n_v (1 : I32)
      let t2 : I32 ← Fidelity_c.fact fuel t1
      let t3 : I32 ← SInt.mul n_v t2
      t4 := t3
    return t4
termination_by structural fuel

/-- C function `t_recursion`, fidelity.c:269.
-/
def t_recursion (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.fact fuel (10 : I32)
  return (SInt.toS 64 t1)

mutual

/-- C function `is_even`, fidelity.c:271.
-/
def is_even (fuel : Nat) (n : I32) : M I32 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut n_v : I32 := n
    let mut t3 : I32 := default
    if (n_v == (0 : I32)) then
      t3 := (1 : I32)
    else
      let t1 : I32 ← SInt.sub n_v (1 : I32)
      let t2 : I32 ← Fidelity_c.is_odd fuel t1
      t3 := t2
    return t3
termination_by structural fuel

/-- C function `is_odd`, fidelity.c:272.
-/
def is_odd (fuel : Nat) (n : I32) : M I32 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut n_v : I32 := n
    let mut t3 : I32 := default
    if (n_v == (0 : I32)) then
      t3 := (0 : I32)
    else
      let t1 : I32 ← SInt.sub n_v (1 : I32)
      let t2 : I32 ← Fidelity_c.is_even fuel t1
      t3 := t2
    return t3
termination_by structural fuel

end

/-- C function `t_mutual_recursion`, fidelity.c:273.
-/
def t_mutual_recursion (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.is_even fuel (10 : I32)
  let t2 : I32 ← SInt.mul t1 (10 : I32)
  let t3 : I32 ← Fidelity_c.is_odd fuel (7 : I32)
  let t4 : I32 ← SInt.add t2 t3
  return (SInt.toS 64 t4)

/-- C function `twice`, fidelity.c:276.
-/
def twice (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.mul (2 : I32) x_v
  return t1

/-- C function `negate`, fidelity.c:277.
-/
def negate (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.neg x_v
  return t1

/-- C function `apply`, fidelity.c:278.
-/
def apply [Ext.«int(*)(int)»] (fuel : Nat) (f : Ptr) (x : I32) : M I32 := do
  let mut f_v : Ptr := f
  let mut x_v : I32 := x
  let t1 : I32 ← (match f_v with
    | Ptr.fn "Fidelity_c.negate" => Fidelity_c.negate fuel x_v
    | Ptr.fn "Fidelity_c.twice" => Fidelity_c.twice fuel x_v
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int)».call f_v x_v)
  return t1

/-- C function `t_function_pointer`, fidelity.c:279.
-/
def t_function_pointer [Ext.«int(*)(int)»] (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.apply fuel (Ptr.fn "Fidelity_c.twice") (21 : I32)
  let mut a_1 : I32 := t1
  let t2 : I32 ← Fidelity_c.apply fuel (Ptr.fn "Fidelity_c.negate") (1 : I32)
  let mut b_2 : I32 := t2
  let t3 : I32 ← SInt.mul b_2 (1000 : I32)
  let t4 : I32 ← SInt.add a_1 t3
  return (SInt.toS 64 t4)

/-- C function `t_function_pointer_table`, fidelity.c:285.
-/
def t_function_pointer_table [Ext.«int(*)(int)»] (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_table 8 (SInt.toInt (1 : I32))
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 ← (match t2 with
    | Ptr.fn "Fidelity_c.negate" => Fidelity_c.negate fuel (5 : I32)
    | Ptr.fn "Fidelity_c.twice" => Fidelity_c.twice fuel (5 : I32)
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int)».call t2 (5 : I32))
  let mut a_1 : I32 := t3
  let t4 : Ptr ← Ptr.add Statics.g_Fidelity_c_table 8 (SInt.toInt (0 : I32))
  let t5 : Ptr ← Mem.load Ptr t4
  let t6 : I32 ← (match t5 with
    | Ptr.fn "Fidelity_c.negate" => Fidelity_c.negate fuel (1 : I32)
    | Ptr.fn "Fidelity_c.twice" => Fidelity_c.twice fuel (1 : I32)
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int)».call t5 (1 : I32))
  let t7 : I32 ← SInt.add a_1 t6
  return (SInt.toS 64 t7)

/-- C function `t_null_function_pointer`, fidelity.c:289.
-/
def t_null_function_pointer [Ext.«int(*)(int)»] (fuel : Nat) : M I64 := do
  let f_1 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.store f_1 Ptr.null
    let t1 : Ptr ← Mem.load Ptr f_1
    let t2 : I32 ← (match t1 with
      | Ptr.fn "Fidelity_c.negate" => Fidelity_c.negate fuel (1 : I32)
      | Ptr.fn "Fidelity_c.twice" => Fidelity_c.twice fuel (1 : I32)
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(int)».call t1 (1 : I32))
    return (SInt.toS 64 t2)
    : M I64)
  Mem.popFrame [f_1]
  pure result

/-- C function `next`, fidelity.c:293.
-/
def next (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.g_Fidelity_c_g_count
  let t2 : I32 ← SInt.add t1 1
  Mem.store Statics.g_Fidelity_c_g_count t2
  return t2

/-- C function `t_global_updated`, fidelity.c:294.
-/
def t_global_updated (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.next fuel
  let t2 : I32 ← Fidelity_c.next fuel
  let t3 : I32 ← Mem.load I32 Statics.g_Fidelity_c_g_count
  return (SInt.toS 64 t3)

/-- C function `t_global_table`, fidelity.c:296.
-/
def t_global_table (fuel : Nat) : M I64 := do
  let mut s_1 : I32 := (0 : I32)
  let mut i_2 : U32 := (SInt.toU 32 (0 : I32))
  for _ in Fuel.mk fuel do
    if !(decide (i_2 < (SInt.toU 32 (4 : I32)))) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_tab 2 (UInt.toInt i_2)
      let t2 : U16 ← Mem.load U16 t1
      let t3 : I32 ← SInt.add s_1 (UInt.toS 32 t2)
      s_1 := t3
    let t4 : U32 := i_2
    let t5 : U32 := (t4 + 1)
    i_2 := t5
  return (SInt.toS 64 s_1)

/-- C function `tick`, fidelity.c:297.
-/
def tick (fuel : Nat) : M I32 := do
  let t1 : I32 ← Mem.load I32 Statics.s_Fidelity_c_tick_n
  let t2 : I32 ← SInt.add t1 1
  Mem.store Statics.s_Fidelity_c_tick_n t2
  return t1

/-- C function `t_static_local`, fidelity.c:298.
-/
def t_static_local (fuel : Nat) : M I64 := do
  let t1 : I32 ← Fidelity_c.tick fuel
  let t2 : I32 ← Fidelity_c.tick fuel
  let t3 : I32 ← Fidelity_c.tick fuel
  return (SInt.toS 64 t3)

/-- C function `t_global_string_pointers`, fidelity.c:300.
-/
def t_global_string_pointers (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_names 8 (SInt.toInt (0 : I32))
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : I32 ← Fidelity_c.slen fuel t2
  let t4 : I32 ← SInt.mul t3 (10 : I32)
  let t5 : Ptr ← Ptr.add Statics.g_Fidelity_c_names 8 (SInt.toInt (1 : I32))
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : I32 ← Fidelity_c.slen fuel t6
  let t8 : I32 ← SInt.add t4 t7
  return (SInt.toS 64 t8)

/-- C function `t_memcpy`, fidelity.c:303.
-/
def t_memcpy (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 8 1
  let b_2 ← Mem.alloca 8 1
  let result : I64 ← (do
    Mem.zero a_1 8
    Mem.storeRaw a_1 [97, 98, 99, 100, 101, 102, 103]
    Mem.undefine b_2 8
    let t1 : Ptr ← Libc.memcpy b_2 a_1 (SInt.toU 64 (8 : I32))
    let t2 : Ptr ← Ptr.add b_2 1 (SInt.toInt (0 : I32))
    let t3 : I8 ← Mem.load I8 t2
    let t4 : Ptr ← Ptr.add b_2 1 (SInt.toInt (6 : I32))
    let t5 : I8 ← Mem.load I8 t4
    let t6 : I32 ← SInt.mul (SInt.toS 32 t5) (256 : I32)
    let t7 : I32 ← SInt.add (SInt.toS 32 t3) t6
    let t8 : Ptr ← Ptr.add b_2 1 (SInt.toInt (7 : I32))
    let t9 : I8 ← Mem.load I8 t8
    let t10 : I32 ← SInt.add t7 (SInt.ofBool 32 ((SInt.toS 32 t9) == (0 : I32)))
    return (SInt.toS 64 t10)
    : M I64)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `t_memmove_overlapping`, fidelity.c:308.
-/
def t_memmove_overlapping (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 8 1
  let result : I64 ← (do
    Mem.zero b_1 8
    Mem.storeRaw b_1 [97, 98, 99, 100, 101, 102, 103]
    let t1 : Ptr ← Ptr.add b_1 1 (SInt.toInt (2 : I32))
    let t2 : Ptr ← Libc.memmove t1 b_1 (SInt.toU 64 (5 : I32))
    let t3 : Ptr ← Ptr.add b_1 1 (SInt.toInt (2 : I32))
    let t4 : I8 ← Mem.load I8 t3
    let t5 : Ptr ← Ptr.add b_1 1 (SInt.toInt (6 : I32))
    let t6 : I8 ← Mem.load I8 t5
    let t7 : I32 ← SInt.mul (SInt.toS 32 t6) (256 : I32)
    let t8 : I32 ← SInt.add (SInt.toS 32 t4) t7
    let t9 : Ptr ← Ptr.add b_1 1 (SInt.toInt (1 : I32))
    let t10 : I8 ← Mem.load I8 t9
    let t11 : I32 ← SInt.mul (SInt.toS 32 t10) (65536 : I32)
    let t12 : I32 ← SInt.add t8 t11
    return (SInt.toS 64 t12)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `t_memcpy_overlapping`, fidelity.c:313.
-/
def t_memcpy_overlapping (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 8 1
  let result : I64 ← (do
    Mem.zero b_1 8
    Mem.storeRaw b_1 [97, 98, 99, 100, 101, 102, 103]
    let t1 : Ptr ← Ptr.add b_1 1 (SInt.toInt (2 : I32))
    let t2 : Ptr ← Libc.memcpy t1 b_1 (SInt.toU 64 (5 : I32))
    let t3 : Ptr ← Ptr.add b_1 1 (SInt.toInt (2 : I32))
    let t4 : I8 ← Mem.load I8 t3
    return (SInt.toS 64 t4)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `sign`, fidelity.c:314.
-/
def sign (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.sub (SInt.ofBool 32 (decide (x_v > (0 : I32)))) (SInt.ofBool 32 (decide (x_v < (0 : I32))))
  return t1

/-- C function `t_compare_functions`, fidelity.c:315.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def t_compare_functions (fuel : Nat) : M I64 := do
  let t1 : I32 ← Libc.memcmp Statics.str_32 Statics.str_34 (SInt.toU 64 (3 : I32))
  let t2 : I32 ← Fidelity_c.sign fuel t1
  let t3 : I32 ← Libc.strcmp Statics.str_35 Statics.str_32
  let t4 : I32 ← Fidelity_c.sign fuel t3
  let t5 : I32 ← SInt.mul (10 : I32) t4
  let t6 : I32 ← SInt.add t2 t5
  let t7 : I32 ← Libc.strncmp Statics.str_36 Statics.str_37 (SInt.toU 64 (3 : I32))
  let t8 : I32 ← Fidelity_c.sign fuel t7
  let t9 : I32 ← SInt.mul (100 : I32) t8
  let t10 : I32 ← SInt.add t6 t9
  let t11 : I32 ← Libc.strcmp Statics.str_11 Statics.str_38
  let t12 : I32 ← Fidelity_c.sign fuel t11
  let t13 : I32 ← SInt.mul (1000 : I32) t12
  let t14 : I32 ← SInt.add t10 t13
  return (SInt.toS 64 t14)

/-- C function `t_search_functions`, fidelity.c:319.
-/
def t_search_functions (fuel : Nat) : M I64 := do
  let mut s_1 : Ptr := Statics.str_39
  let t1 : Ptr ← Libc.strchr s_1 (108 : I32)
  let t2 : I64 ← Ptr.diff t1 s_1 1
  let t3 : Ptr ← Libc.strchr s_1 (0 : I32)
  let t4 : I64 ← Ptr.diff t3 s_1 1
  let t5 : I64 ← SInt.mul (SInt.toS 64 (10 : I32)) t4
  let t6 : I64 ← SInt.add t2 t5
  let t7 : Ptr ← Libc.strchr s_1 (122 : I32)
  let t8 : Bool ← Ptr.isNull t7
  let t9 : I32 ← SInt.mul (100 : I32) (SInt.ofBool 32 t8)
  let t10 : I64 ← SInt.add t6 (SInt.toS 64 t9)
  let t11 : Ptr ← Libc.memchr s_1 (111 : I32) (SInt.toU 64 (5 : I32))
  let t12 : I64 ← Ptr.diff t11 s_1 1
  let t13 : I64 ← SInt.mul (SInt.toS 64 (1000 : I32)) t12
  let t14 : I64 ← SInt.add t10 t13
  let t15 : U64 ← Libc.strlen s_1
  return (UInt.toS 64 ((SInt.toU 64 t14) + ((SInt.toU 64 (10000 : I32)) * t15)))

/-- C function `t_memset`, fidelity.c:324.
-/
def t_memset (fuel : Nat) : M I64 := do
  let v_1 ← Mem.alloca 8 4
  let result : I64 ← (do
    Mem.undefine v_1 8
    let t1 : Ptr ← Libc.memset v_1 (257 : I32) (8 : U64)
    let t2 : Ptr ← Ptr.add v_1 4 (SInt.toInt (1 : I32))
    let t3 : U32 ← Mem.load U32 t2
    return (UInt.toS 64 t3)
    : M I64)
  Mem.popFrame [v_1]
  pure result

/-- C function `t_assert_fails`, fidelity.c:325.
-/
def t_assert_fails (fuel : Nat) : M I64 := do
  let mut x_1 : I32 := (1 : I32)
  let mut t1 : Unit := default
  if (x_1 == (2 : I32)) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_40 Statics.str_41 (SInt.toU 32 (325 : I32)) Statics.str_42
    t1 := ()
  return (SInt.toS 64 x_1)

/-- C function `t_abort`, fidelity.c:326.
-/
def t_abort (fuel : Nat) : M I64 := do
  Libc.abort
  ub "control reached the end of a function that returns a value"

/-- C function `bits_of`, fidelity.c:329.
-/
def bits_of (fuel : Nat) (d : F64) : M I64 := do
  let d_p ← Mem.alloca 8 8
  let b_1 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.store d_p d
    Mem.undefine b_1 8
    let t1 : Ptr ← Libc.memcpy b_1 d_p (8 : U64)
    let t2 : I64 ← Mem.load I64 b_1
    return t2
    : M I64)
  Mem.popFrame [d_p, b_1]
  pure result

/-- C function `t_float_to_int`, fidelity.c:330.
-/
def t_float_to_int (fuel : Nat) : M I64 := do
  let mut d_1 : F64 := (Float.ofBits 0x400feb851eb851ec)
  let mut e_2 : F64 := (-(Float.ofBits 0x400feb851eb851ec))
  let t1 : I32 ← F64.toS 32 d_1
  let t2 : I32 ← SInt.mul t1 (10 : I32)
  let t3 : I32 ← F64.toS 32 e_2
  let t4 : I32 ← SInt.add t2 t3
  return (SInt.toS 64 t4)

/-- C function `t_float_to_int_out_of_range`, fidelity.c:331.
-/
def t_float_to_int_out_of_range (fuel : Nat) : M I64 := do
  let mut d_1 : F64 := (Float.ofBits 0x4202a05f20000000)
  let t1 : I32 ← F64.toS 32 d_1
  return (SInt.toS 64 t1)

/-- C function `t_int_to_float`, fidelity.c:332.
-/
def t_int_to_float (fuel : Nat) : M I64 := do
  let mut i_1 : I32 := (16777217 : I32)
  let t1 : F32 ← F32.ofS i_1
  let mut f_2 : F32 := t1
  let t2 : I64 ← F32.toS 64 f_2
  return t2

/-- C function `t_u64_to_double`, fidelity.c:333.
-/
def t_u64_to_double (fuel : Nat) : M I64 := do
  let mut x_1 : U64 := (UInt.bnot (0 : U64))
  let t1 : F64 ← F64.ofU x_1
  let mut d_2 : F64 := t1
  return (SInt.toS 64 (SInt.ofBool 32 (d_2 == (Float.ofBits 0x43f0000000000000))))

/-- C function `t_double_arithmetic`, fidelity.c:334.
-/
def t_double_arithmetic (fuel : Nat) : M I64 := do
  let mut a_1 : F64 := (Float.ofBits 0x3fb999999999999a)
  let mut b_2 : F64 := (Float.ofBits 0x3fc999999999999a)
  let t1 : I64 ← Fidelity_c.bits_of fuel (a_1 + b_2)
  let mut x_3 : I64 := t1
  let t2 : I64 ← Fidelity_c.bits_of fuel ((a_1 * b_2) / (Float.ofBits 0x4008000000000000))
  return (SInt.bxor x_3 t2)

/-- C function `t_single_precision`, fidelity.c:339.
-/
def t_single_precision (fuel : Nat) : M I64 := do
  let mut a_1 : F32 := (Float32.ofBits 0x3dcccccd)
  let mut b_2 : F32 := (Float32.ofBits 0x3e4ccccd)
  let mut c_3 : F32 := (a_1 + b_2)
  let t1 : I64 ← Fidelity_c.bits_of fuel (Float32.toFloat c_3)
  let mut x_4 : I64 := t1
  let t2 : I64 ← Fidelity_c.bits_of fuel (Float32.toFloat (c_3 * (Float32.ofBits 0x40400000)))
  return (SInt.bxor x_4 t2)

/-- C function `t_float_compare`, fidelity.c:345.
-/
def t_float_compare (fuel : Nat) : M I64 := do
  let mut z_1 : F64 := (Float.ofBits 0x0000000000000000)
  let mut n_2 : F64 := (z_1 / z_1)
  let t1 : I32 ← SInt.mul (10 : I32) (SInt.ofBool 32 (decide (n_2 < (Float.ofBits 0x3ff0000000000000))))
  let t2 : I32 ← SInt.add (SInt.ofBool 32 (n_2 != n_2)) t1
  let t3 : I32 ← SInt.mul (100 : I32) (SInt.ofBool 32 (decide ((Float.ofBits 0x3ff8000000000000) > z_1)))
  let t4 : I32 ← SInt.add t2 t3
  return (SInt.toS 64 t4)

/-- C function `t_nested_members`, fidelity.c:364.
-/
def t_nested_members (fuel : Nat) : M I64 := do
  let o_1 ← Mem.alloca 40 8
  let result : I64 ← (do
    Mem.store o_1 (SInt.toS 8 (1 : I32))
    let t1 : Ptr ← Ptr.add o_1 1 2
    Mem.store t1 (SInt.toS 16 (2 : I32))
    let t2 : Ptr ← Ptr.add o_1 1 4
    Mem.zero t2 3
    Mem.storeRaw t2 [120, 121]
    let t3 : Ptr ← Ptr.add o_1 1 8
    Mem.store t3 (7 : I32)
    let t4 : Ptr ← Ptr.add o_1 1 16
    Mem.store t4 (SInt.toS 64 (9 : I32))
    let t5 : Ptr ← Ptr.add o_1 1 24
    Mem.storeList t5 [(1 : I32), (2 : I32), (3 : I32), (4 : I32)]
    let t6 : Ptr ← Ptr.add o_1 1 24
    let t7 : Ptr ← Ptr.add t6 4 (SInt.toInt (2 : I32))
    let t8 : I32 ← Mem.load I32 t7
    let t9 : Ptr ← Ptr.add o_1 1 2
    let t10 : I16 ← Mem.load I16 t9
    let t11 : I32 ← SInt.add t8 (SInt.toS 32 t10)
    Mem.store t7 t11
    let t12 : Ptr ← Ptr.add o_1 1 16
    let t13 : I64 ← Mem.load I64 t12
    let t14 : I64 ← SInt.mul t13 (SInt.toS 64 (3 : I32))
    Mem.store t12 t14
    let t15 : I8 ← Mem.load I8 o_1
    let t16 : Ptr ← Ptr.add o_1 1 4
    let t17 : Ptr ← Ptr.add t16 1 (SInt.toInt (1 : I32))
    let t18 : I8 ← Mem.load I8 t17
    let t19 : I32 ← SInt.add (SInt.toS 32 t15) (SInt.toS 32 t18)
    let t20 : Ptr ← Ptr.add o_1 1 8
    let t21 : I32 ← Mem.load I32 t20
    let t22 : I32 ← SInt.mul t21 (100 : I32)
    let t23 : I32 ← SInt.add t19 t22
    let t24 : Ptr ← Ptr.add o_1 1 16
    let t25 : I64 ← Mem.load I64 t24
    let t26 : I64 ← SInt.mul t25 (SInt.toS 64 (1000 : I32))
    let t27 : I64 ← SInt.add (SInt.toS 64 t23) t26
    let t28 : Ptr ← Ptr.add o_1 1 24
    let t29 : Ptr ← Ptr.add t28 4 (SInt.toInt (2 : I32))
    let t30 : I32 ← Mem.load I32 t29
    let t31 : I32 ← SInt.mul t30 (100000 : I32)
    let t32 : I64 ← SInt.add t27 (SInt.toS 64 t31)
    return (UInt.toS 64 ((SInt.toU 64 t32) + (40 : U64)))
    : M I64)
  Mem.popFrame [o_1]
  pure result

/-- C function `t_bool`, fidelity.c:370.
-/
def t_bool (fuel : Nat) : M I64 := do
  let mut b_1 : Bool := ((5 : I32) != 0)
  let mut c_2 : Bool := ((Float.ofBits 0x3fe0000000000000) != 0)
  let mut p_3 : Ptr := Ptr.null
  let mut d_4 : Bool := (p_3 != Ptr.null)
  let t1 : I32 ← SInt.mul (SInt.ofBool 32 c_2) (10 : I32)
  let t2 : I32 ← SInt.add (SInt.ofBool 32 b_1) t1
  let t3 : I32 ← SInt.mul (SInt.ofBool 32 d_4) (100 : I32)
  let t4 : I32 ← SInt.add t2 t3
  let t5 : I32 ← SInt.add (SInt.ofBool 32 b_1) (SInt.ofBool 32 b_1)
  let t6 : I32 ← SInt.mul t5 (1000 : I32)
  let t7 : I32 ← SInt.add t4 t6
  return (SInt.toS 64 t7)

/-- C function `t_pointer_compound`, fidelity.c:377.
-/
def t_pointer_compound (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 24 4
  let p_2 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.storeList a_1 [(1 : I32), (2 : I32), (3 : I32), (4 : I32), (5 : I32), (6 : I32)]
    Mem.store p_2 a_1
    let t1 : Ptr ← Mem.load Ptr p_2
    let t2 : Ptr ← Ptr.add t1 4 (SInt.toInt (2 : I32))
    Mem.store p_2 t2
    let t3 : Ptr ← Mem.load Ptr p_2
    let t4 : Ptr ← Ptr.sub t3 4 (SInt.toInt (1 : I32))
    Mem.store p_2 t4
    let mut pp_3 : Ptr := p_2
    let t5 : Ptr ← Mem.load Ptr pp_3
    let t6 : Ptr ← Ptr.add t5 4 1
    Mem.store pp_3 t6
    let t7 : Ptr ← Mem.load Ptr p_2
    let t8 : I32 ← Mem.load I32 t7
    let t9 : Ptr ← Mem.load Ptr pp_3
    let t10 : I32 ← Mem.load I32 t9
    let t11 : I32 ← SInt.mul t10 (10 : I32)
    let t12 : I32 ← SInt.add t8 t11
    let t13 : Ptr ← Mem.load Ptr p_2
    let t14 : Ptr ← Ptr.add t13 4 (SInt.toInt (SInt.ofInt 32 (-1)))
    let t15 : I32 ← Mem.load I32 t14
    let t16 : I32 ← SInt.mul t15 (100 : I32)
    let t17 : I32 ← SInt.add t12 t16
    return (SInt.toS 64 t17)
    : M I64)
  Mem.popFrame [a_1, p_2]
  pure result

/-- C function `t_char_literals`, fidelity.c:386.
-/
def t_char_literals (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 4 1
  let result : I64 ← (do
    Mem.zero s_1 4
    Mem.storeRaw s_1 [255, 128]
    let t1 : Ptr ← Ptr.add s_1 1 (SInt.toInt (0 : I32))
    let t2 : I8 ← Mem.load I8 t1
    let t3 : Ptr ← Ptr.add s_1 1 (SInt.toInt (1 : I32))
    let t4 : I8 ← Mem.load I8 t3
    let t5 : I32 ← SInt.mul (SInt.toS 32 t4) (256 : I32)
    let t6 : I32 ← SInt.add (SInt.toS 32 t2) t5
    let t7 : I32 ← SInt.mul (SInt.ofInt 32 (-1)) (65536 : I32)
    let t8 : I32 ← SInt.add t6 t7
    let t9 : Ptr ← Ptr.add s_1 1 (SInt.toInt (3 : I32))
    let t10 : I8 ← Mem.load I8 t9
    let t11 : I32 ← SInt.add t8 (SInt.toS 32 t10)
    return (SInt.toS 64 t11)
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_global_struct`, fidelity.c:389.
-/
def t_global_struct (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_where
  let t2 : I32 ← Mem.load I32 t1
  let t3 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_where
  let t4 : Ptr ← Ptr.add t3 1 8
  let t5 : I64 ← Mem.load I64 t4
  let t6 : I64 ← SInt.add (SInt.toS 64 t2) t5
  let t7 : Ptr ← Ptr.add Statics.g_Fidelity_c_origin 1 4
  let t8 : I8 ← Mem.load I8 t7
  let t9 : I64 ← SInt.add t6 (SInt.toS 64 t8)
  return (SInt.toS 64 t9)

/-- C function `t_unsigned_division`, fidelity.c:390.
-/
def t_unsigned_division (fuel : Nat) : M I64 := do
  let mut a_1 : U32 := (4000000000 : U32)
  let mut b_2 : I32 := (SInt.ofInt 32 (-2))
  let t1 : U32 ← UInt.div a_1 (SInt.toU 32 (3 : I32))
  let t2 : U32 ← UInt.div (SInt.toU 32 b_2) (SInt.toU 32 (2 : I32))
  let t3 : U32 ← UInt.rem a_1 (SInt.toU 32 (7 : I32))
  return (UInt.toS 64 ((t1 + t2) + t3))

/-- C function `t_long_overflow`, fidelity.c:391.
-/
def t_long_overflow (fuel : Nat) : M I64 := do
  let b_2 ← Mem.alloca 8 8
  let result : I64 ← (do
    let mut a_1 : I64 := (9223372036854775807 : I64)
    Mem.store b_2 (SInt.toS 64 (1 : I32))
    let t1 : I64 ← Mem.load I64 b_2
    let t2 : I64 ← SInt.add a_1 t1
    return (SInt.toS 64 t2)
    : M I64)
  Mem.popFrame [b_2]
  pure result

/-- C function `t_integer_pointer_round_trip`, fidelity.c:392.
-/
def t_integer_pointer_round_trip (fuel : Nat) : M I64 := do
  let mut p_1 : Ptr := (Ptr.ofNat (UInt.toNat (SInt.toU 64 (SInt.toS 64 (1234 : I32)))))
  let t1 : Nat ← Ptr.toNat p_1
  return (SInt.toS 64 (SInt.ofInt 64 t1))

/-- C function `t_do_while_zero`, fidelity.c:393.
-/
def t_do_while_zero (fuel : Nat) : M I64 := do
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let mut j3 := false
    for _ in Once.mk do
      let t1 : I32 := n_1
      let t2 : I32 ← SInt.add t1 1
      n_1 := t2
      if (n_1 != 0) then
        j3 := true
        break
      let t4 : I32 ← SInt.add n_1 (100 : I32)
      n_1 := t4
    if j3 then break
    if !((0 : I32) != 0) then break
  return (SInt.toS 64 n_1)

/-- C function `t_conditional_pointer`, fidelity.c:403.
-/
def t_conditional_pointer (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 4 4
  let b_2 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.store a_1 (1 : I32)
    Mem.store b_2 (2 : I32)
    let t1 : I32 ← Mem.load I32 a_1
    let t2 : I32 ← Mem.load I32 b_2
    let mut p_3 : Ptr := (if (decide (t1 > t2)) then a_1 else b_2)
    let t3 : I32 ← Mem.load I32 p_3
    let t4 : I32 ← SInt.add t3 (5 : I32)
    Mem.store p_3 t4
    let t5 : I32 ← Mem.load I32 a_1
    let t6 : I32 ← SInt.mul t5 (10 : I32)
    let t7 : I32 ← Mem.load I32 b_2
    let t8 : I32 ← SInt.add t6 t7
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `t_sizeof`, fidelity.c:404.
-/
def t_sizeof (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 28 4
  let result : I64 ← (do
    Mem.undefine a_1 28
    let t1 : U64 ← UInt.div (28 : U64) (4 : U64)
    return (UInt.toS 64 ((t1 + ((8 : U64) * (SInt.toU 64 (10 : I32)))) + ((8 : U64) * (SInt.toU 64 (100 : I32)))))
    : M I64)
  Mem.popFrame [a_1]
  pure result

/-- C function `t_uninitialised_char`, fidelity.c:405.
-/
def t_uninitialised_char (fuel : Nat) : M I64 := do
  let c_1 ← Mem.alloca 1 1
  let result : I64 ← (do
    Mem.undefine c_1 1
    let t1 : U8 ← Mem.load U8 c_1
    return (UInt.toS 64 t1)
    : M I64)
  Mem.popFrame [c_1]
  pure result

/-- C function `t_partly_initialised_struct_copy`, fidelity.c:406.
-/
def t_partly_initialised_struct_copy (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 16 8
  let b_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine a_1 16
    let t1 : I32 := (1 : I32)
    Mem.store a_1 t1
    let t2 : Agg ← Mem.loadAgg a_1 16 8
    Mem.storeAgg b_2 t2 8
    let t3 : I32 ← Mem.load I32 b_2
    return (SInt.toS 64 t3)
    : M I64)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `t_misaligned_access`, fidelity.c:407.
-/
def t_misaligned_access (fuel : Nat) : M I64 := do
  let buf_1 ← Mem.alloca 8 1
  let result : I64 ← (do
    Mem.storeList buf_1 [(SInt.toS 8 (0 : I32))]
    let t1 : Ptr ← Ptr.add buf_1 1 1
    Mem.zero t1 7
    let t2 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (1 : I32))
    let mut p_2 : Ptr := t2
    let t3 : I32 ← Mem.load I32 p_2
    return (SInt.toS 64 t3)
    : M I64)
  Mem.popFrame [buf_1]
  pure result

/-- C function `t_address_as_integer`, fidelity.c:408.
-/
def t_address_as_integer (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.store x_1 (0 : I32)
    let t1 : Nat ← Ptr.toNat x_1
    return (SInt.toS 64 (SInt.ofBool 32 ((SInt.ofInt 64 t1) != (SInt.toS 64 (0 : I32)))))
    : M I64)
  Mem.popFrame [x_1]
  pure result

/-- C function `va_sum`, fidelity.c:412.
-/
def va_sum (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let mut s_2 : I64 := (SInt.toS 64 (0 : I32))
    let mut i_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (i_3 < n_v)) then break
      for _ in Once.mk do
        let t1 : I64 ← SInt.mul s_2 (SInt.toS 64 (10 : I32))
        let t2 : I32 ← VaList.argS ap_1 32 "int"
        let t3 : I64 ← SInt.add t1 (SInt.toS 64 t2)
        s_2 := t3
      let t4 : I32 := i_3
      let t5 : I32 ← SInt.add t4 1
      i_3 := t5
    VaList.end ap_1 «va call»
    return s_2
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_sum`, fidelity.c:421.
-/
def t_va_sum (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_sum fuel (4 : I32) [(VArg.sint "int" (1 : I32)), (VArg.sint "int" (2 : I32)), (VArg.sint "int" (3 : I32)), (VArg.sint "int" (4 : I32))]
  let t2 : I64 ← Fidelity_c.va_sum fuel (0 : I32) []
  let t3 : I64 ← SInt.add t1 t2
  return t3

/-- C function `va_mixed`, fidelity.c:422.
-/
def va_mixed (fuel : Nat) (kinds : Ptr) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut kinds_v : Ptr := kinds
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let mut s_2 : I64 := (SInt.toS 64 (0 : I32))
    let mut k_3 : Ptr := kinds_v
    for _ in Fuel.mk fuel do
      let t1 : I8 ← Mem.load I8 k_3
      if !(t1 != 0) then break
      for _ in Once.mk do
        let t2 : I8 ← Mem.load I8 k_3
        let t3 := (SInt.toS 32 t2)
        let t4 : Nat := if t3 == (105 : I32) then 0 else if t3 == (117 : I32) then 1 else if t3 == (108 : I32) then 2 else if t3 == (113 : I32) then 3 else if t3 == (100 : I32) then 4 else if t3 == (115 : I32) then 5 else if t3 == (99 : I32) then 6 else if t3 == (112 : I32) then 7 else 8
        for _ in Once.mk do
          if t4 ≤ 0 then
            let t5 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t6 : I32 ← VaList.argS ap_1 32 "int"
            let t7 : I64 ← SInt.add t5 (SInt.toS 64 t6)
            s_2 := t7
            break
          if t4 ≤ 1 then
            let t8 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t9 : U32 ← VaList.argU ap_1 32 "int"
            let t10 : I64 ← SInt.add t8 (UInt.toS 64 t9)
            s_2 := t10
            break
          if t4 ≤ 2 then
            let t11 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t12 : I64 ← VaList.argS ap_1 64 "long"
            let t13 : I64 ← SInt.add t11 (SInt.toS 64 t12)
            s_2 := t13
            break
          if t4 ≤ 3 then
            let t14 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t15 : U64 ← VaList.argU ap_1 64 "long long"
            let t16 : I64 ← SInt.add t14 (UInt.toS 64 t15)
            s_2 := t16
            break
          if t4 ≤ 4 then
            let t17 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t18 : F64 ← VaList.argF64 ap_1
            let t19 : F64 ← F64.ofS (4 : I32)
            let t20 : I64 ← F64.toS 64 (t18 * t19)
            let t21 : I64 ← SInt.add t17 t20
            s_2 := t21
            break
          if t4 ≤ 5 then
            let t22 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t23 : Ptr ← VaList.argPtr ap_1 "char"
            let t24 : U64 ← Libc.strlen t23
            let t25 : I64 := (UInt.toS 64 ((SInt.toU 64 t22) + (UInt.toU 64 t24)))
            s_2 := t25
            break
          if t4 ≤ 6 then
            let t26 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t27 : Ptr ← VaList.argPtr ap_1 "const char"
            let t28 : U64 ← Libc.strlen t27
            let t29 : I64 := (UInt.toS 64 ((SInt.toU 64 t26) + (UInt.toU 64 t28)))
            s_2 := t29
            break
          if t4 ≤ 7 then
            let t30 : I64 ← SInt.mul s_2 (SInt.toS 64 (3 : I32))
            let t31 : Ptr ← VaList.argPtr ap_1 "int"
            let t32 : I32 ← Mem.load I32 t31
            let t33 : I64 ← SInt.add t30 (SInt.toS 64 t32)
            s_2 := t33
            break
      let t34 : Ptr := k_3
      let t35 : Ptr ← Ptr.add t34 1 1
      k_3 := t35
    VaList.end ap_1 «va call»
    return s_2
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_mixed`, fidelity.c:441.
-/
def t_va_mixed (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.store x_1 (7 : I32)
    let t1 : U64 ← UInt.shl (1 : U64) (SInt.toInt (40 : I32))
    let t2 : I64 ← Fidelity_c.va_mixed fuel Statics.str_43 [(VArg.sint "int" (SInt.ofInt 32 (-5))), (VArg.uint "int" (4000000000 : U32)), (VArg.sint "long" (SInt.ofInt 64 (-3000000000))), (VArg.f64 (Float.ofBits 0x4006000000000000)), (VArg.uint "long long" t1), (VArg.ptr "char" Statics.str_44), (VArg.ptr "int" x_1)]
    return t2
    : M I64)
  Mem.popFrame [x_1]
  pure result

/-- C function `t_va_promotions`, fidelity.c:446.
-/
def t_va_promotions (fuel : Nat) : M I64 := do
  let mut c_1 : I8 := (SInt.toS 8 (97 : I32))
  let mut h_2 : I16 := (SInt.toS 16 (SInt.ofInt 32 (-300)))
  let mut f_3 : F32 := (Float32.ofBits 0x3fc00000)
  let mut b_4 : Bool := ((1 : I32) != 0)
  let t1 : I64 ← Fidelity_c.va_mixed fuel Statics.str_45 [(VArg.sint "int" (SInt.toS 32 c_1)), (VArg.sint "int" (SInt.toS 32 h_2)), (VArg.sint "int" (SInt.ofBool 32 b_4)), (VArg.f64 (Float32.toFloat f_3))]
  return t1

/-- C function `va_corresponding`, fidelity.c:455.
-/
def va_corresponding (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : U32 ← VaList.argU ap_1 32 "int"
    let mut u_2 : U32 := t1
    let t2 : I32 ← VaList.argS ap_1 32 "int"
    let mut i_3 : I32 := t2
    let t3 : Ptr ← VaList.argPtr ap_1 "void"
    let mut p_4 : Ptr := t3
    VaList.end ap_1 «va call»
    let t4 : Bool ← Ptr.isNull p_4
    return (UInt.toS 64 ((u_2 + (SInt.toU 32 i_3)) + (SInt.toU 32 (SInt.ofBool 32 (!t4)))))
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_corresponding`, fidelity.c:464.
-/
def t_va_corresponding (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_corresponding fuel (3 : I32) [(VArg.sint "int" (5 : I32)), (VArg.uint "int" (6 : U32)), (VArg.ptr "char" Statics.str_25)]
  return t1

/-- C function `va_twice`, fidelity.c:465.
-/
def va_twice (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let again_2 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    Mem.undefine again_2 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.argS ap_1 32 "int"
    let mut first_3 : I32 := t1
    VaList.copy again_2 ap_1 «va call»
    let t2 : I32 ← VaList.argS ap_1 32 "int"
    let mut a_4 : I32 := t2
    let t3 : I32 ← VaList.argS again_2 32 "int"
    let mut b_5 : I32 := t3
    VaList.end again_2 «va call»
    VaList.end ap_1 «va call»
    VaList.start ap_1 «va args» «va call»
    let t4 : I32 ← VaList.argS ap_1 32 "int"
    let mut restarted_6 : I32 := t4
    VaList.end ap_1 «va call»
    let t5 : I32 ← SInt.mul first_3 (1000 : I32)
    let t6 : I32 ← SInt.mul a_4 (100 : I32)
    let t7 : I32 ← SInt.add t5 t6
    let t8 : I32 ← SInt.mul b_5 (10 : I32)
    let t9 : I32 ← SInt.add t7 t8
    let t10 : I32 ← SInt.add t9 restarted_6
    return (SInt.toS 64 t10)
    : M I64)
  Mem.popFrame [ap_1, again_2]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_copy`, fidelity.c:479.
-/
def t_va_copy (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_twice fuel (2 : I32) [(VArg.sint "int" (3 : I32)), (VArg.sint "int" (4 : I32))]
  return t1

/-- C function `va_vsum`, fidelity.c:480.
-/
def va_vsum (fuel : Nat) (n : I32) (ap : Ptr) : M I64 := do
  let mut n_v : I32 := n
  let mut ap_v : Ptr := ap
  let mut s_1 : I64 := (SInt.toS 64 (0 : I32))
  for _ in Fuel.mk fuel do
    let t1 : I32 := n_v
    let t2 : I32 ← SInt.sub t1 1
    n_v := t2
    if !(t1 != 0) then break
    let t3 : I64 ← SInt.mul s_1 (SInt.toS 64 (10 : I32))
    let t4 : I32 ← VaList.argS ap_v 32 "int"
    let t5 : I64 ← SInt.add t3 (SInt.toS 64 t4)
    s_1 := t5
  return s_1

/-- C function `va_through`, fidelity.c:486.
-/
def va_through (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I64 ← VaList.passing ap_1 (Fidelity_c.va_vsum fuel n_v ap_1)
    let mut s_2 : I64 := t1
    VaList.end ap_1 «va call»
    return s_2
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_list_passed_on`, fidelity.c:493.
-/
def t_va_list_passed_on (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_through fuel (3 : I32) [(VArg.sint "int" (7 : I32)), (VArg.sint "int" (8 : I32)), (VArg.sint "int" (9 : I32))]
  return t1

/-- C function `va_count`, fidelity.c:495.
-/
def va_count (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let result : I64 ← (do
    let mut n_v : I32 := n
    return (SInt.toS 64 n_v)
    : M I64)
  VaList.leave «va args»
  pure result

/-- C function `t_va_struct_argument`, fidelity.c:496.
-/
def t_va_struct_argument (fuel : Nat) : M I64 := do
  let p_1 ← Mem.alloca 8 4
  let result : I64 ← (do
    Mem.store p_1 (1 : I32)
    let t1 : Ptr ← Ptr.add p_1 1 4
    Mem.store t1 (2 : I32)
    let t2 : Agg ← Mem.loadAgg p_1 8 4
    let t3 : I64 ← Fidelity_c.va_count fuel (2 : I32) [(VArg.agg "struct va_pair" t2), (VArg.f64 (Float.ofBits 0x4008000000000000))]
    return t3
    : M I64)
  Mem.popFrame [p_1]
  pure result

/-- C function `t_va_past_end`, fidelity.c:497.
-/
def t_va_past_end (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_sum fuel (3 : I32) [(VArg.sint "int" (1 : I32)), (VArg.sint "int" (2 : I32))]
  return t1

/-- C function `t_va_wrong_type`, fidelity.c:498.
-/
def t_va_wrong_type (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_sum fuel (1 : I32) [(VArg.f64 (Float.ofBits 0x4000000000000000))]
  return t1

/-- C function `t_va_long_as_long_long`, fidelity.c:499.
-/
def t_va_long_as_long_long (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_mixed fuel Statics.str_46 [(VArg.sint "long" (5 : I64))]
  return t1

/-- C function `t_va_negative_as_unsigned`, fidelity.c:500.
-/
def t_va_negative_as_unsigned (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_corresponding fuel (3 : I32) [(VArg.sint "int" (SInt.ofInt 32 (-5))), (VArg.sint "int" (6 : I32)), (VArg.ptr "char" Statics.str_25)]
  return t1

/-- C function `t_va_int_as_pointer`, fidelity.c:501.
-/
def t_va_int_as_pointer (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_mixed fuel Statics.str_47 [(VArg.sint "int" (0 : I32))]
  return t1

/-- C function `va_float`, fidelity.c:502.
-/
def va_float (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : F32 ← (do let a ← VaList.next ap_1; VaList.mismatch "float" a.1)
    let mut f_2 : F32 := t1
    VaList.end ap_1 «va call»
    let t2 : I64 ← F32.toS 64 f_2
    return t2
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_float`, fidelity.c:509.
-/
def t_va_float (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_float fuel (1 : I32) [(VArg.f64 (Float32.toFloat (Float32.ofBits 0x3f800000)))]
  return t1

/-- C function `va_no_end`, fidelity.c:510.
-/
def va_no_end (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.argS ap_1 32 "int"
    return (SInt.toS 64 t1)
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_missing_end`, fidelity.c:515.
-/
def t_va_missing_end (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_no_end fuel (1 : I32) [(VArg.sint "int" (5 : I32))]
  return t1

/-- C function `va_reuse`, fidelity.c:516.
-/
def va_reuse (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I64 ← VaList.passing ap_1 (Fidelity_c.va_vsum fuel (1 : I32) ap_1)
    let mut s_2 : I64 := t1
    let t2 : I32 ← VaList.argS ap_1 32 "int"
    let t3 : I64 ← SInt.add s_2 (SInt.toS 64 t2)
    s_2 := t3
    VaList.end ap_1 «va call»
    return s_2
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_used_after_passing`, fidelity.c:524.
-/
def t_va_used_after_passing (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_reuse fuel (2 : I32) [(VArg.sint "int" (1 : I32)), (VArg.sint "int" (2 : I32))]
  return t1

/-- C function `va_restart`, fidelity.c:525.
-/
def va_restart (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    VaList.start ap_1 «va args» «va call»
    VaList.end ap_1 «va call»
    return (SInt.toS 64 n_v)
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_start_twice`, fidelity.c:532.
-/
def t_va_start_twice (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_restart fuel (0 : I32) []
  return t1

/-- C function `va_end_twice`, fidelity.c:533.
-/
def va_end_twice (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I64 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I64 ← (do
    let mut n_v : I32 := n
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    VaList.end ap_1 «va call»
    VaList.end ap_1 «va call»
    return (SInt.toS 64 n_v)
    : M I64)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `t_va_end_twice`, fidelity.c:540.
-/
def t_va_end_twice (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_end_twice fuel (0 : I32) []
  return t1

/-- C function `t_va_qualified_pointer`, fidelity.c:542.
-/
def t_va_qualified_pointer (fuel : Nat) : M I64 := do
  let t1 : I64 ← Fidelity_c.va_mixed fuel Statics.str_48 [(VArg.ptr "char" Statics.str_25)]
  return t1

/-- C function `order_push`, fidelity.c:548.
-/
def order_push (fuel : Nat) (l : Ptr) : M Ptr := do
  let mut l_v : Ptr := l
  let t1 : Ptr ← Mem.load Ptr l_v
  let t2 : Ptr ← Ptr.add l_v 1 8
  let t3 : I32 ← Mem.load I32 t2
  let t4 : I32 ← SInt.add t3 1
  Mem.store t2 t4
  let t5 : Ptr ← Ptr.add t1 4 (SInt.toInt t3)
  return t5

/-- C function `t_order_disjoint_members`, fidelity.c:549.
-/
def t_order_disjoint_members (fuel : Nat) : M I64 := do
  let v_1 ← Mem.alloca 16 4
  let l_2 ← Mem.alloca 24 8
  let result : I64 ← (do
    Mem.storeList v_1 [(0 : I32)]
    let t1 : Ptr ← Ptr.add v_1 1 4
    Mem.zero t1 12
    Mem.store l_2 v_1
    let t2 : Ptr ← Ptr.add l_2 1 8
    Mem.store t2 (1 : I32)
    let t3 : Ptr ← Ptr.add l_2 1 16
    Mem.store t3 Ptr.null
    let t4 : Ptr ← Fidelity_c.order_push fuel l_2
    let mut p_3 : Ptr := t4
    let t5 : I32 := (7 : I32)
    Mem.store p_3 t5
    let t6 : Ptr ← Ptr.add l_2 1 8
    let t7 : I32 ← Mem.load I32 t6
    let t8 : I32 ← SInt.mul t7 (100 : I32)
    let t9 : Ptr ← Ptr.add v_1 4 (SInt.toInt (1 : I32))
    let t10 : I32 ← Mem.load I32 t9
    let t11 : I32 ← SInt.mul t10 (10 : I32)
    let t12 : I32 ← SInt.add t8 t11
    let t13 : I64 ← Ptr.diff p_3 v_1 4
    let t14 : I64 ← SInt.add (SInt.toS 64 t12) t13
    return (SInt.toS 64 t14)
    : M I64)
  Mem.popFrame [v_1, l_2]
  pure result

/-- C function `order_add_key`, fidelity.c:556.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def order_add_key (fuel : Nat) (l : Ptr) : M I32 := do
  let mut l_v : Ptr := l
  let t1 : Ptr ← Ptr.add l_v 1 16
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Ptr.add l_v 1 8
  let t4 : I32 ← Mem.load I32 t3
  let t5 : Ptr ← Ptr.add t2 8 (SInt.toInt t4)
  let t6 : Ptr ← Libc.malloc (SInt.toU 64 (8 : I32))
  Mem.store t5 t6
  let t7 : Ptr ← Ptr.add l_v 1 16
  let t8 : Ptr ← Mem.load Ptr t7
  let t9 : Ptr ← Ptr.add l_v 1 8
  let t10 : I32 ← Mem.load I32 t9
  let t11 : Ptr ← Ptr.add t8 8 (SInt.toInt t10)
  let t12 : Ptr ← Mem.load Ptr t11
  let t13 : Bool ← Ptr.isNull t12
  let mut ok_1 : I32 := (SInt.ofBool 32 (!t13))
  let t14 : Ptr ← Ptr.add l_v 1 16
  let t15 : Ptr ← Mem.load Ptr t14
  let t16 : Ptr ← Ptr.add l_v 1 8
  let t17 : I32 ← Mem.load I32 t16
  let t18 : Ptr ← Ptr.add t15 8 (SInt.toInt t17)
  let t19 : Ptr ← Mem.load Ptr t18
  Libc.free t19
  return ok_1

/-- C function `t_order_allocation_beside_reads`, fidelity.c:562.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_order_allocation_beside_reads (fuel : Nat) : M I64 := do
  let keys_1 ← Mem.alloca 16 8
  let l_2 ← Mem.alloca 24 8
  let result : I64 ← (do
    Mem.storeList keys_1 [Ptr.null, Ptr.null]
    Mem.store l_2 Ptr.null
    let t1 : Ptr ← Ptr.add l_2 1 8
    Mem.store t1 (1 : I32)
    let t2 : Ptr ← Ptr.add l_2 1 16
    Mem.store t2 keys_1
    let t3 : I32 ← Fidelity_c.order_add_key fuel l_2
    let mut r_3 : I32 := t3
    let t4 : I32 ← SInt.mul r_3 (10 : I32)
    let t5 : Ptr ← Ptr.add keys_1 8 (SInt.toInt (0 : I32))
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Bool ← Ptr.isNull t6
    let t8 : I32 ← SInt.add t4 (SInt.ofBool 32 t7)
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [keys_1, l_2]
  pure result

/-- C function `order_pair`, fidelity.c:568.
-/
def order_pair [Adjacency] (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : Bool ← Ptr.ne a_v b_v
  let mut r_1 : I32 := (SInt.ofBool 32 t1)
  Libc.free a_v
  Libc.free b_v
  return r_1

/-- C function `t_order_two_allocations`, fidelity.c:574.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
-/
def t_order_two_allocations [Adjacency] (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (1 : I32))
  let t2 : Ptr ← Libc.malloc (SInt.toU 64 (2 : I32))
  let t3 : I32 ← Fidelity_c.order_pair fuel t1 t2
  return (SInt.toS 64 t3)

/-- C function `order_inc`, fidelity.c:575.
-/
def order_inc (fuel : Nat) (x : Ptr) (y : I32) (z : I32) : M I32 := do
  let mut x_v : Ptr := x
  let mut y_v : I32 := y
  let mut z_v : I32 := z
  let t1 : I32 ← Mem.load I32 x_v
  let t2 : I32 ← SInt.add t1 y_v
  let t3 : I32 ← SInt.add t2 z_v
  return t3

/-- C function `order_dbl`, fidelity.c:576.
-/
def order_dbl (fuel : Nat) (x : Ptr) (y : I32) (z : I32) : M I32 := do
  let mut x_v : Ptr := x
  let mut y_v : I32 := y
  let mut z_v : I32 := z
  let t1 : I32 ← Mem.load I32 x_v
  let t2 : I32 ← SInt.mul t1 y_v
  let t3 : I32 ← SInt.sub t2 z_v
  return t3

/-- C function `t_order_indirect_readers`, fidelity.c:578.
-/
def t_order_indirect_readers [Ext.«int(*)(const_int*,int,int)»] (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.store x_1 (5 : I32)
    let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_order_fns 8 (SInt.toInt (0 : I32))
    let t2 : Ptr ← Mem.load Ptr t1
    let t3 : I32 ← (match t2 with
      | Ptr.fn "Fidelity_c.order_dbl" => Fidelity_c.order_dbl fuel x_1 (1 : I32) (2 : I32)
      | Ptr.fn "Fidelity_c.order_inc" => Fidelity_c.order_inc fuel x_1 (1 : I32) (2 : I32)
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(const_int*,int,int)».call t2 x_1 (1 : I32) (2 : I32))
    let t4 : I32 ← SInt.mul t3 (100 : I32)
    let t5 : Ptr ← Ptr.add Statics.g_Fidelity_c_order_fns 8 (SInt.toInt (1 : I32))
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : I32 ← (match t6 with
      | Ptr.fn "Fidelity_c.order_dbl" => Fidelity_c.order_dbl fuel x_1 (3 : I32) (4 : I32)
      | Ptr.fn "Fidelity_c.order_inc" => Fidelity_c.order_inc fuel x_1 (3 : I32) (4 : I32)
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(const_int*,int,int)».call t6 x_1 (3 : I32) (4 : I32))
    let t8 : I32 ← SInt.add t4 t7
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [x_1]
  pure result

/-- C function `order_keep`, fidelity.c:587.
-/
def order_keep (fuel : Nat) (b : Ptr) : M I32 := do
  let mut b_v : Ptr := b
  let t1 : I32 ← Mem.load I32 b_v
  let t2 : I32 ← SInt.mul t1 (2 : I32)
  return t2

/-- C function `order_bump`, fidelity.c:588.
-/
def order_bump (fuel : Nat) (b : Ptr) : M I32 := do
  let mut b_v : Ptr := b
  let t1 : I32 ← Mem.load I32 b_v
  let t2 : I32 ← SInt.add t1 1
  Mem.store b_v t2
  return t2

/-- C function `order_mix`, fidelity.c:589.
-/
def order_mix (fuel : Nat) (a : I32) (b : I32) : M I32 := do
  let mut a_v : I32 := a
  let mut b_v : I32 := b
  let t1 : I32 ← SInt.mul a_v (100 : I32)
  let t2 : I32 ← SInt.add t1 b_v
  return t2

/-- C function `t_order_reread_kept`, fidelity.c:590.
-/
def t_order_reread_kept [Ext.«int(*)(struct_order_box*)»] (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (4 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 (Ptr.fn "Fidelity_c.order_keep")
    let t2 : I32 ← Mem.load I32 b_1
    let t3 : I32 ← Mem.load I32 b_1
    let t4 : Ptr ← Ptr.add b_1 1 8
    let t5 : Ptr ← Mem.load Ptr t4
    let t6 : I32 ← (match t5 with
      | Ptr.fn "Fidelity_c.order_bump" => Fidelity_c.order_bump fuel b_1
      | Ptr.fn "Fidelity_c.order_keep" => Fidelity_c.order_keep fuel b_1
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_order_box*)».call t5 b_1)
    let t7 : I32 ← Mem.load I32 b_1
    if t7 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t8 : I32 ← Fidelity_c.order_mix fuel t3 t6
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `t_order_reread_binary`, fidelity.c:594.
-/
def t_order_reread_binary [Ext.«int(*)(struct_order_box*)»] (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (3 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 (Ptr.fn "Fidelity_c.order_keep")
    let t2 : I32 ← Mem.load I32 b_1
    let t3 : Ptr ← Ptr.add b_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I32 ← (match t4 with
      | Ptr.fn "Fidelity_c.order_bump" => Fidelity_c.order_bump fuel b_1
      | Ptr.fn "Fidelity_c.order_keep" => Fidelity_c.order_keep fuel b_1
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_order_box*)».call t4 b_1)
    let t6 : I32 ← Mem.load I32 b_1
    let t7 : I32 ← SInt.sub t5 t6
    let t8 : I32 ← Mem.load I32 b_1
    if t8 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
    return (SInt.toS 64 t7)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `t_order_reread_changed`, fidelity.c:598.
-/
def t_order_reread_changed [Ext.«int(*)(struct_order_box*)»] (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (4 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 (Ptr.fn "Fidelity_c.order_bump")
    let t2 : I32 ← Mem.load I32 b_1
    let t3 : I32 ← Mem.load I32 b_1
    let t4 : Ptr ← Ptr.add b_1 1 8
    let t5 : Ptr ← Mem.load Ptr t4
    let t6 : I32 ← (match t5 with
      | Ptr.fn "Fidelity_c.order_bump" => Fidelity_c.order_bump fuel b_1
      | Ptr.fn "Fidelity_c.order_keep" => Fidelity_c.order_keep fuel b_1
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_order_box*)».call t5 b_1)
    let t7 : I32 ← Mem.load I32 b_1
    if t7 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t8 : I32 ← Fidelity_c.order_mix fuel t3 t6
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `order_count`, fidelity.c:605.
-/
def order_count (fuel : Nat) (h : Ptr) : M I32 := do
  let mut h_v : Ptr := h
  let t1 : Ptr ← Ptr.add h_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 ← SInt.add t2 1
  Mem.store t1 t3
  return t3

/-- C function `order_move`, fidelity.c:606.
-/
def order_move (fuel : Nat) (h : Ptr) : M I32 := do
  let mut h_v : Ptr := h
  let t1 : Ptr ← Mem.load Ptr h_v
  let t2 : Ptr ← Ptr.add t1 16 1
  Mem.store h_v t2
  let t3 : Bool ← Ptr.isNull t2
  return (SInt.ofBool 32 (!t3))

/-- C function `t_order_place_kept`, fidelity.c:607.
-/
def t_order_place_kept (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 32 8
  let h_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (1 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 Ptr.null
    let t2 : Ptr ← Ptr.add b_1 1 16
    Mem.store t2 (2 : I32)
    let t3 : Ptr ← Ptr.add b_1 1 24
    Mem.store t3 Ptr.null
    Mem.store h_2 b_1
    let t4 : Ptr ← Ptr.add h_2 1 8
    Mem.store t4 (6 : I32)
    let t5 : Ptr ← Mem.load Ptr h_2
    let t6 : I32 ← Fidelity_c.order_count fuel h_2
    let t7 : Ptr ← Mem.load Ptr h_2
    if t7 != t5 then unsupported "operands C does not sequence: a call changed what another operand reads"
    Mem.store t5 t6
    let t8 : Ptr ← Ptr.add b_1 16 (SInt.toInt (0 : I32))
    let t9 : I32 ← Mem.load I32 t8
    let t10 : I32 ← SInt.mul t9 (100 : I32)
    let t11 : Ptr ← Ptr.add b_1 16 (SInt.toInt (1 : I32))
    let t12 : I32 ← Mem.load I32 t11
    let t13 : I32 ← SInt.mul t12 (10 : I32)
    let t14 : I32 ← SInt.add t10 t13
    let t15 : Ptr ← Ptr.add h_2 1 8
    let t16 : I32 ← Mem.load I32 t15
    let t17 : I32 ← SInt.add t14 t16
    return (SInt.toS 64 t17)
    : M I64)
  Mem.popFrame [b_1, h_2]
  pure result

/-- C function `t_order_place_moved`, fidelity.c:613.
-/
def t_order_place_moved (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 32 8
  let h_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (1 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 Ptr.null
    let t2 : Ptr ← Ptr.add b_1 1 16
    Mem.store t2 (2 : I32)
    let t3 : Ptr ← Ptr.add b_1 1 24
    Mem.store t3 Ptr.null
    Mem.store h_2 b_1
    let t4 : Ptr ← Ptr.add h_2 1 8
    Mem.store t4 (6 : I32)
    let t5 : Ptr ← Mem.load Ptr h_2
    let t6 : I32 ← Fidelity_c.order_move fuel h_2
    let t7 : Ptr ← Mem.load Ptr h_2
    if t7 != t5 then unsupported "operands C does not sequence: a call changed what another operand reads"
    Mem.store t5 t6
    let t8 : Ptr ← Ptr.add b_1 16 (SInt.toInt (0 : I32))
    let t9 : I32 ← Mem.load I32 t8
    return (SInt.toS 64 t9)
    : M I64)
  Mem.popFrame [b_1, h_2]
  pure result

/-- C function `t_order_sum_kept`, fidelity.c:619.
-/
def t_order_sum_kept [Ext.«int(*)(struct_order_box*)»] (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (4 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 (Ptr.fn "Fidelity_c.order_keep")
    let t2 : I32 ← Mem.load I32 b_1
    let t3 : Ptr ← Ptr.add b_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I32 ← (match t4 with
      | Ptr.fn "Fidelity_c.order_bump" => Fidelity_c.order_bump fuel b_1
      | Ptr.fn "Fidelity_c.order_keep" => Fidelity_c.order_keep fuel b_1
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_order_box*)».call t4 b_1)
    if b_1 != b_1 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t6 : I32 ← Mem.load I32 b_1
    if t6 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t7 : I32 ← SInt.add t2 t5
    Mem.store b_1 t7
    let t8 : I32 ← Mem.load I32 b_1
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `t_order_sum_changed`, fidelity.c:624.
-/
def t_order_sum_changed [Ext.«int(*)(struct_order_box*)»] (fuel : Nat) : M I64 := do
  let b_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store b_1 (4 : I32)
    let t1 : Ptr ← Ptr.add b_1 1 8
    Mem.store t1 (Ptr.fn "Fidelity_c.order_bump")
    let t2 : I32 ← Mem.load I32 b_1
    let t3 : Ptr ← Ptr.add b_1 1 8
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : I32 ← (match t4 with
      | Ptr.fn "Fidelity_c.order_bump" => Fidelity_c.order_bump fuel b_1
      | Ptr.fn "Fidelity_c.order_keep" => Fidelity_c.order_keep fuel b_1
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«int(*)(struct_order_box*)».call t4 b_1)
    if b_1 != b_1 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t6 : I32 ← Mem.load I32 b_1
    if t6 != t2 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t7 : I32 ← SInt.add t2 t5
    Mem.store b_1 t7
    let t8 : I32 ← Mem.load I32 b_1
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [b_1]
  pure result

/-- C function `t_order_own_variable`, fidelity.c:631.
-/
def t_order_own_variable (fuel : Nat) : M I64 := do
  let h_1 ← Mem.alloca 16 8
  let to_2 ← Mem.alloca 8 8
  let sum_3 ← Mem.alloca 4 4
  let result : I64 ← (do
    for _ in Once.mk do
      Mem.store h_1 Ptr.null
      let t1 : Ptr ← Ptr.add h_1 1 8
      Mem.store t1 (3 : I32)
      let t2 : Ptr ← Ptr.add h_1 1 8
      Mem.store to_2 t2
      let t3 : Ptr ← Mem.load Ptr h_1
      if (t3 != Ptr.null) then
        break
      Mem.store sum_3 (10 : I32)
      let t4 : I32 ← Mem.load I32 sum_3
      let t5 : I32 ← Fidelity_c.order_count fuel h_1
      let t6 : I32 ← SInt.add t4 t5
      Mem.store sum_3 t6
      let t7 : Ptr ← Mem.load Ptr to_2
      let t8 : I32 ← Mem.load I32 sum_3
      let t9 : I32 ← Fidelity_c.order_count fuel h_1
      let t10 : I32 ← SInt.add t8 t9
      Mem.store t7 t10
    let t11 : Ptr ← Ptr.add h_1 1 8
    let t12 : I32 ← Mem.load I32 t11
    return (SInt.toS 64 t12)
    : M I64)
  Mem.popFrame [h_1, to_2, sum_3]
  pure result

/-- C function `t_atomic_add`, fidelity.c:645.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def t_atomic_add (fuel : Nat) : M I64 := do
  let n_1 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.store n_1 (SInt.toU 64 (41 : I32))
    let t1 : U64 ← Mem.load U64 n_1
    let t2 : U64 := (t1 + (SInt.toU 64 (2 : I32)))
    Mem.store n_1 t2
    let mut was_2 : U64 := t1
    let t3 : U64 ← Mem.load U64 n_1
    return (UInt.toS 64 ((was_2 * (SInt.toU 64 (1000 : I32))) + t3))
    : M I64)
  Mem.popFrame [n_1]
  pure result

/-- C function `t_atomic_add_wraps`, fidelity.c:650.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def t_atomic_add_wraps (fuel : Nat) : M I64 := do
  let n_1 ← Mem.alloca 4 4
  let m_2 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.store n_1 (2147483647 : I32)
    Mem.store m_2 (SInt.toU 64 (1 : I32))
    let t1 : I32 ← Mem.load I32 n_1
    let t2 : I32 := (SInt.ofInt 32 (t1.toInt + (3 : I32).toInt))
    Mem.store n_1 t2
    let mut was_3 : I32 := t1
    let t3 : U64 ← Mem.load U64 m_2
    let t4 : U64 := (t3 + (SInt.toU 64 (SInt.ofInt 32 (-2))))
    Mem.store m_2 t4
    let t5 : I32 ← Mem.load I32 n_1
    let t6 : I32 ← SInt.sub (SInt.ofInt 32 (-2147483647)) (1 : I32)
    let t7 : I32 ← SInt.add t6 (2 : I32)
    let t8 : I32 ← SInt.mul (10 : I32) (SInt.ofBool 32 (t5 == t7))
    let t9 : I32 ← SInt.add (SInt.ofBool 32 (was_3 == (2147483647 : I32))) t8
    let t10 : U64 ← Mem.load U64 m_2
    let t11 : I32 ← SInt.mul (100 : I32) (SInt.ofBool 32 (t10 == (((SInt.toU 64 (9223372036854775807 : I64)) * (2 : U64)) + (1 : U64))))
    let t12 : I32 ← SInt.add t9 t11
    return (SInt.toS 64 t12)
    : M I64)
  Mem.popFrame [n_1, m_2]
  pure result

/-- C function `t_packed_union_read`, fidelity.c:664.
-/
def t_packed_union_read (fuel : Nat) : M I64 := do
  let buf_1 ← Mem.alloca 16 1
  let result : I64 ← (do
    Mem.undefine buf_1 16
    let mut i_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (i_2 < (16 : I32))) then break
      for _ in Once.mk do
        let t1 : Ptr ← Ptr.add buf_1 1 (SInt.toInt i_2)
        let t2 : I32 ← SInt.mul i_2 (17 : I32)
        let t3 : I32 ← SInt.add t2 (1 : I32)
        let t4 : U8 := (SInt.toU 8 t3)
        Mem.store t1 t4
      let t5 : I32 := i_2
      let t6 : I32 ← SInt.add t5 1
      i_2 := t6
    let t7 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (3 : I32))
    let t8 : U64 ← Mem.loadBytes t7 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t9 : U64 ← UInt.shr t8 (SInt.toInt (8 : I32))
    return (UInt.toS 64 t9)
    : M I64)
  Mem.popFrame [buf_1]
  pure result

/-- C function `t_packed_union_write`, fidelity.c:669.
-/
def t_packed_union_write (fuel : Nat) : M I64 := do
  let buf_1 ← Mem.alloca 16 1
  let result : I64 ← (do
    Mem.storeList buf_1 [(SInt.toU 8 (0 : I32))]
    let t1 : Ptr ← Ptr.add buf_1 1 1
    Mem.zero t1 15
    let t2 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (5 : I32))
    let t3 : U64 := (72623859790382856 : U64)
    Mem.storeBytes t2 (CVal.encode t3) 1
    let t4 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (5 : I32))
    let t5 : U8 ← Mem.load U8 t4
    let t6 : I32 ← SInt.mul (UInt.toS 32 t5) (1000 : I32)
    let t7 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (12 : I32))
    let t8 : U8 ← Mem.load U8 t7
    let t9 : I32 ← SInt.mul (UInt.toS 32 t8) (10 : I32)
    let t10 : I32 ← SInt.add t6 t9
    let t11 : Ptr ← Ptr.add buf_1 1 (SInt.toInt (4 : I32))
    let t12 : U8 ← Mem.load U8 t11
    let t13 : I32 ← SInt.add t10 (UInt.toS 32 t12)
    return (SInt.toS 64 t13)
    : M I64)
  Mem.popFrame [buf_1]
  pure result

/-- C function `t_packed_member`, fidelity.c:674.
-/
def t_packed_member (fuel : Nat) : M I64 := do
  let o_1 ← Mem.alloca 14 1
  let result : I64 ← (do
    Mem.undefine o_1 14
    let t1 : I8 := (SInt.toS 8 (1 : I32))
    Mem.store o_1 t1
    let t2 : Ptr ← Ptr.add o_1 1 1
    let t3 : I8 := (SInt.toS 8 (2 : I32))
    Mem.store t2 t3
    let t4 : Ptr ← Ptr.add o_1 1 2
    let t5 : I32 := (305419896 : I32)
    Mem.storeBytes t4 (CVal.encode t5) 1
    let t6 : Ptr ← Ptr.add o_1 1 6
    let t7 : I64 := (SInt.toS 64 (SInt.ofInt 32 (-5)))
    Mem.storeBytes t6 (CVal.encode t7) 1
    let t8 : Ptr ← Ptr.add o_1 1 2
    let t9 : I32 ← Mem.loadBytes t8 4 1 >>= fun bs => monadLift (CVal.decode bs)
    let t10 : I32 ← SInt.add t9 (3 : I32)
    Mem.storeBytes t8 (CVal.encode t10) 1
    let t11 : Ptr ← Ptr.add o_1 1 1
    let mut r_2 : Ptr := t11
    let t12 : Ptr ← Ptr.add r_2 1 5
    let t13 : I64 ← Mem.loadBytes t12 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t14 : I64 ← SInt.mul t13 (SInt.toS 64 (7 : I32))
    Mem.storeBytes t12 (CVal.encode t14) 1
    let t15 : Ptr ← Ptr.add o_1 1 2
    let t16 : I32 ← Mem.loadBytes t15 4 1 >>= fun bs => monadLift (CVal.decode bs)
    let t17 : Ptr ← Ptr.add r_2 1 5
    let t18 : I64 ← Mem.loadBytes t17 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t19 : I64 ← SInt.add (SInt.toS 64 t16) t18
    let t20 : I8 ← Mem.load I8 o_1
    let t21 : I64 ← SInt.add t19 (SInt.toS 64 t20)
    let t22 : I8 ← Mem.load I8 r_2
    let t23 : I64 ← SInt.add t21 (SInt.toS 64 t22)
    let t24 : I64 ← SInt.add t23 (UInt.toS 64 (14 : U64))
    return t24
    : M I64)
  Mem.popFrame [o_1]
  pure result

/-- C function `t_packed_initialiser`, fidelity.c:685.
-/
def t_packed_initialiser (fuel : Nat) : M I64 := do
  let r_1 ← Mem.alloca 13 1
  let result : I64 ← (do
    Mem.store r_1 (SInt.toS 8 (1 : I32))
    let t1 : Ptr ← Ptr.add r_1 1 1
    Mem.storeBytes t1 (CVal.encode (2 : I32)) 1
    let t2 : Ptr ← Ptr.add r_1 1 5
    Mem.zero t2 8
    let t3 : I8 ← Mem.load I8 r_1
    let t4 : Ptr ← Ptr.add r_1 1 1
    let t5 : I32 ← Mem.loadBytes t4 4 1 >>= fun bs => monadLift (CVal.decode bs)
    let t6 : I32 ← SInt.mul t5 (10 : I32)
    let t7 : I32 ← SInt.add (SInt.toS 32 t3) t6
    let t8 : Ptr ← Ptr.add r_1 1 5
    let t9 : I64 ← Mem.loadBytes t8 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t10 : I64 ← SInt.mul t9 (SInt.toS 64 (100 : I32))
    let t11 : I64 ← SInt.add (SInt.toS 64 t7) t10
    return t11
    : M I64)
  Mem.popFrame [r_1]
  pure result

/-- C function `t_nan_bytes`, fidelity.c:690.
-/
def t_nan_bytes (fuel : Nat) : M I64 := do
  let zero_1 ← Mem.alloca 8 8
  let d_2 ← Mem.alloca 8 8
  let b_3 ← Mem.alloca 8 1
  let result : I64 ← (do
    Mem.store zero_1 (Float.ofBits 0x0000000000000000)
    let t1 : F64 ← Mem.load F64 zero_1
    let t2 : F64 ← Mem.load F64 zero_1
    Mem.store d_2 (t1 / t2)
    Mem.undefine b_3 8
    let t3 : Ptr ← Libc.memcpy b_3 d_2 (SInt.toU 64 (8 : I32))
    let t4 : Ptr ← Ptr.add b_3 1 (SInt.toInt (7 : I32))
    let t5 : U8 ← Mem.load U8 t4
    return (UInt.toS 64 t5)
    : M I64)
  Mem.popFrame [zero_1, d_2, b_3]
  pure result

/-- C function `ptr_same`, fidelity.c:703.
-/
def ptr_same [Adjacency] (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut q_v : Ptr := q
  let t1 : Bool ← Ptr.eq p_v q_v
  return (SInt.ofBool 32 t1)

/-- C function `ptr_differ`, fidelity.c:704.
-/
def ptr_differ [Adjacency] (fuel : Nat) (p : Ptr) (q : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let mut q_v : Ptr := q
  let t1 : Bool ← Ptr.ne p_v q_v
  return (SInt.ofBool 32 t1)

/-- C function `t_one_past_globals`, fidelity.c:705.
-/
def t_one_past_globals [Adjacency] (fuel : Nat) : M I64 := do
  let p_1 ← Mem.alloca 8 8
  let q_2 ← Mem.alloca 8 8
  let result : I64 ← (do
    let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_adj_a 4 (SInt.toInt (2 : I32))
    Mem.store p_1 t1
    Mem.store q_2 Statics.g_Fidelity_c_adj_b
    let t2 : Ptr ← Mem.load Ptr p_1
    let t3 : Ptr ← Mem.load Ptr q_2
    let t4 : I32 ← Fidelity_c.ptr_same fuel t2 t3
    return (SInt.toS 64 t4)
    : M I64)
  Mem.popFrame [p_1, q_2]
  pure result

/-- C function `t_one_past_locals`, fidelity.c:710.
-/
def t_one_past_locals [Adjacency] (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 16 4
  let b_2 ← Mem.alloca 16 4
  let p_3 ← Mem.alloca 8 8
  let q_4 ← Mem.alloca 8 8
  let result : I64 ← (do
    Mem.storeList a_1 [(0 : I32)]
    let t1 : Ptr ← Ptr.add a_1 1 4
    Mem.zero t1 12
    Mem.storeList b_2 [(0 : I32)]
    let t2 : Ptr ← Ptr.add b_2 1 4
    Mem.zero t2 12
    Mem.store p_3 b_2
    let t3 : Ptr ← Ptr.add a_1 4 (SInt.toInt (4 : I32))
    Mem.store q_4 t3
    let t4 : Ptr ← Mem.load Ptr p_3
    let t5 : Ptr ← Mem.load Ptr q_4
    let t6 : I32 ← Fidelity_c.ptr_differ fuel t4 t5
    let t7 : Ptr ← Ptr.add a_1 4 (SInt.toInt (0 : I32))
    let t8 : I32 ← Mem.load I32 t7
    let t9 : Ptr ← Ptr.add b_2 4 (SInt.toInt (0 : I32))
    let t10 : I32 ← Mem.load I32 t9
    let t11 : I32 ← SInt.add t8 t10
    let t12 : I32 ← SInt.mul (10 : I32) t11
    let t13 : I32 ← SInt.add t6 t12
    return (SInt.toS 64 t13)
    : M I64)
  Mem.popFrame [a_1, b_2, p_3, q_4]
  pure result

/-- C function `t_one_past_heap`, fidelity.c:716.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_one_past_heap [Adjacency] (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Libc.malloc (SInt.toU 64 (8 : I32))
  let mut p_1 : Ptr := t1
  let t2 : Ptr ← Libc.malloc (SInt.toU 64 (8 : I32))
  let mut q_2 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 4 (SInt.toInt (2 : I32))
  let t4 : I32 ← Fidelity_c.ptr_same fuel t3 q_2
  let mut r_3 : I32 := t4
  Libc.free p_1
  Libc.free q_2
  return (SInt.toS 64 r_3)

/-- C function `bytes_equal`, fidelity.c:725.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def bytes_equal [Adjacency] (fuel : Nat) (a : Ptr) (na : U64) (b : Ptr) (nb : U64) : M I32 := do
  let mut a_v : Ptr := a
  let mut na_v : U64 := na
  let mut b_v : Ptr := b
  let mut nb_v : U64 := nb
  if (na_v != nb_v) then
    return (0 : I32)
  let t1 : Bool ← Ptr.eq a_v b_v
  let mut t3 : Bool := true
  if !t1 then
    let t2 : I32 ← Libc.memcmp a_v b_v na_v
    t3 := (t2 == (0 : I32))
  return (SInt.ofBool 32 t3)

/-- C function `t_one_past_answer_unused`, fidelity.c:730.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def t_one_past_answer_unused [Adjacency] (fuel : Nat) : M I64 := do
  let x_1 ← Mem.alloca 1 1
  let y_2 ← Mem.alloca 2 1
  let result : I64 ← (do
    Mem.storeList x_1 [(SInt.toS 8 (97 : I32))]
    Mem.storeList y_2 [(SInt.toS 8 (98 : I32)), (SInt.toS 8 (99 : I32))]
    let t1 : Ptr ← Ptr.add x_1 1 (SInt.toInt (1 : I32))
    let t2 : Ptr ← Ptr.add y_2 1 (SInt.toInt (2 : I32))
    let t3 : I32 ← Fidelity_c.bytes_equal fuel t1 (SInt.toU 64 (0 : I32)) t2 (SInt.toU 64 (0 : I32))
    let t4 : I32 ← Fidelity_c.bytes_equal fuel x_1 (SInt.toU 64 (1 : I32)) y_2 (SInt.toU 64 (1 : I32))
    let t5 : I32 ← SInt.mul (10 : I32) t4
    let t6 : I32 ← SInt.add t3 t5
    return (SInt.toS 64 t6)
    : M I64)
  Mem.popFrame [x_1, y_2]
  pure result

/-- C function `t_distinct_objects`, fidelity.c:735.
-/
def t_distinct_objects [Adjacency] (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 8 4
  let b_2 ← Mem.alloca 8 4
  let result : I64 ← (do
    Mem.undefine a_1 8
    Mem.undefine b_2 8
    let t1 : Ptr ← Ptr.add a_1 4 (SInt.toInt (1 : I32))
    let t2 : I32 ← Fidelity_c.ptr_same fuel t1 b_2
    let t3 : Ptr ← Ptr.add b_2 4 (SInt.toInt (1 : I32))
    let t4 : I32 ← Fidelity_c.ptr_differ fuel a_1 t3
    let t5 : I32 ← SInt.mul (10 : I32) t4
    let t6 : I32 ← SInt.add t2 t5
    return (SInt.toS 64 t6)
    : M I64)
  Mem.popFrame [a_1, b_2]
  pure result

/-- C function `t_one_past_same_object`, fidelity.c:740.
-/
def t_one_past_same_object [Adjacency] (fuel : Nat) : M I64 := do
  let a_1 ← Mem.alloca 12 4
  let result : I64 ← (do
    Mem.undefine a_1 12
    let t1 : Ptr ← Ptr.add a_1 4 (SInt.toInt (3 : I32))
    let t2 : Ptr ← Ptr.add a_1 4 (SInt.toInt (3 : I32))
    let t3 : I32 ← Fidelity_c.ptr_same fuel t1 t2
    let t4 : Ptr ← Ptr.add a_1 4 (SInt.toInt (3 : I32))
    let t5 : Ptr ← Ptr.add a_1 4 (SInt.toInt (2 : I32))
    let t6 : I32 ← Fidelity_c.ptr_differ fuel t4 t5
    let t7 : I32 ← SInt.mul (10 : I32) t6
    let t8 : I32 ← SInt.add t3 t7
    return (SInt.toS 64 t8)
    : M I64)
  Mem.popFrame [a_1]
  pure result

/-- C function `image`, fidelity.c:760.
-/
def image (fuel : Nat) (p : Ptr) (n : U64) : M I64 := do
  let mut p_v : Ptr := p
  let mut n_v : U64 := n
  let mut b_1 : Ptr := p_v
  let mut h_2 : U64 := (1469598103934665603 : U64)
  let mut i_3 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    if !(decide (i_3 < n_v)) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add b_1 1 (UInt.toInt i_3)
      let t2 : U8 ← Mem.load U8 t1
      let t3 : U64 := ((UInt.bxor h_2 (UInt.toU 64 t2)) * (1099511628211 : U64))
      h_2 := t3
    let t4 : U64 := i_3
    let t5 : U64 := (t4 + 1)
    i_3 := t5
  let t6 : U64 ← UInt.shr h_2 (SInt.toInt (1 : I32))
  return (UInt.toS 64 t6)

/-- C function `t_bits_layout`, fidelity.c:767.
-/
def t_bits_layout (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t2 : I8 := (SInt.toS 8 (113 : I32))
    Mem.store s_1 t2
    let t3 : Ptr ← Ptr.add s_1 1 1
    let t4 : Bool := ((1 : I32) != 0)
    let t5 : Nat ← Mem.storeBits t3 0 1 (if t4 then 1 else 0)
    let t6 : Ptr ← Ptr.add s_1 1 1
    let t7 : I32 := (SInt.ofInt 32 (-3))
    let t8 : Nat ← Mem.storeBits t6 5 5 (UInt.toNat (SInt.toU 32 t7))
    let t9 : Ptr ← Ptr.add s_1 1 2
    let t10 : U32 := (SInt.toU 32 (5000 : I32))
    let t11 : Nat ← Mem.storeBits t9 2 13 (UInt.toNat t10)
    let t12 : Ptr ← Ptr.add s_1 1 8
    let t13 : I64 := (SInt.toS 64 (SInt.ofInt 32 (-2)))
    let t14 : Nat ← Mem.storeBits t12 0 40 (UInt.toNat (SInt.toU 64 t13))
    let t15 : Ptr ← Ptr.add s_1 1 13
    let t16 : U32 := (SInt.toU 32 (2 : I32))
    let t17 : Nat ← Mem.storeBits t15 0 2 (UInt.toNat t16)
    let t18 : Ptr ← Ptr.add s_1 1 14
    let t19 : U8 := (SInt.toU 8 (9 : I32))
    Mem.store t18 t19
    let t20 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    return t20
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_each_field`, fidelity.c:780.
-/
def t_bits_each_field (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let mut h_2 : I64 := (SInt.toS 64 (0 : I32))
    let t1 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t2 : Ptr ← Ptr.add s_1 1 1
    let t3 : Bool := ((1 : I32) != 0)
    let t4 : Nat ← Mem.storeBits t2 0 1 (if t3 then 1 else 0)
    let t5 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t6 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t7 : I64 ← SInt.rem t6 (SInt.toS 64 (1000003 : I32))
    let t8 : I64 ← SInt.add t5 t7
    h_2 := t8
    let t9 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t10 : Ptr ← Ptr.add s_1 1 1
    let t11 : Bool := ((1 : I32) != 0)
    let t12 : Nat ← Mem.storeBits t10 1 1 (if t11 then 1 else 0)
    let t13 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t14 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t15 : I64 ← SInt.rem t14 (SInt.toS 64 (1000003 : I32))
    let t16 : I64 ← SInt.add t13 t15
    h_2 := t16
    let t17 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t18 : Ptr ← Ptr.add s_1 1 1
    let t19 : I32 := (SInt.ofInt 32 (-1))
    let t20 : Nat ← Mem.storeBits t18 5 5 (UInt.toNat (SInt.toU 32 t19))
    let t21 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t22 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t23 : I64 ← SInt.rem t22 (SInt.toS 64 (1000003 : I32))
    let t24 : I64 ← SInt.add t21 t23
    h_2 := t24
    let t25 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t26 : Ptr ← Ptr.add s_1 1 2
    let t27 : U32 := (SInt.toU 32 (8191 : I32))
    let t28 : Nat ← Mem.storeBits t26 2 13 (UInt.toNat t27)
    let t29 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t30 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t31 : I64 ← SInt.rem t30 (SInt.toS 64 (1000003 : I32))
    let t32 : I64 ← SInt.add t29 t31
    h_2 := t32
    let t33 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t34 : Ptr ← Ptr.add s_1 1 8
    let t35 : I64 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
    let t36 : Nat ← Mem.storeBits t34 0 40 (UInt.toNat (SInt.toU 64 t35))
    let t37 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t38 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t39 : I64 ← SInt.rem t38 (SInt.toS 64 (1000003 : I32))
    let t40 : I64 ← SInt.add t37 t39
    h_2 := t40
    let t41 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t42 : Ptr ← Ptr.add s_1 1 13
    let t43 : U32 := (SInt.toU 32 (3 : I32))
    let t44 : Nat ← Mem.storeBits t42 0 2 (UInt.toNat t43)
    let t45 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t46 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t47 : I64 ← SInt.rem t46 (SInt.toS 64 (1000003 : I32))
    let t48 : I64 ← SInt.add t45 t47
    h_2 := t48
    return h_2
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_clear_each_field`, fidelity.c:792.
-/
def t_bits_clear_each_field (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let mut h_2 : I64 := (SInt.toS 64 (0 : I32))
    let t1 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t2 : Ptr ← Ptr.add s_1 1 1
    let t3 : Bool := ((0 : I32) != 0)
    let t4 : Nat ← Mem.storeBits t2 0 1 (if t3 then 1 else 0)
    let t5 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t6 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t7 : I64 ← SInt.rem t6 (SInt.toS 64 (1000003 : I32))
    let t8 : I64 ← SInt.add t5 t7
    h_2 := t8
    let t9 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t10 : Ptr ← Ptr.add s_1 1 1
    let t11 : Bool := ((0 : I32) != 0)
    let t12 : Nat ← Mem.storeBits t10 1 1 (if t11 then 1 else 0)
    let t13 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t14 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t15 : I64 ← SInt.rem t14 (SInt.toS 64 (1000003 : I32))
    let t16 : I64 ← SInt.add t13 t15
    h_2 := t16
    let t17 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t18 : Ptr ← Ptr.add s_1 1 1
    let t19 : I32 := (0 : I32)
    let t20 : Nat ← Mem.storeBits t18 5 5 (UInt.toNat (SInt.toU 32 t19))
    let t21 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t22 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t23 : I64 ← SInt.rem t22 (SInt.toS 64 (1000003 : I32))
    let t24 : I64 ← SInt.add t21 t23
    h_2 := t24
    let t25 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t26 : Ptr ← Ptr.add s_1 1 2
    let t27 : U32 := (SInt.toU 32 (0 : I32))
    let t28 : Nat ← Mem.storeBits t26 2 13 (UInt.toNat t27)
    let t29 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t30 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t31 : I64 ← SInt.rem t30 (SInt.toS 64 (1000003 : I32))
    let t32 : I64 ← SInt.add t29 t31
    h_2 := t32
    let t33 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t34 : Ptr ← Ptr.add s_1 1 8
    let t35 : I64 := (SInt.toS 64 (0 : I32))
    let t36 : Nat ← Mem.storeBits t34 0 40 (UInt.toNat (SInt.toU 64 t35))
    let t37 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t38 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t39 : I64 ← SInt.rem t38 (SInt.toS 64 (1000003 : I32))
    let t40 : I64 ← SInt.add t37 t39
    h_2 := t40
    let t41 : Ptr ← Libc.memset s_1 (255 : I32) (16 : U64)
    let t42 : Ptr ← Ptr.add s_1 1 13
    let t43 : U32 := (SInt.toU 32 (0 : I32))
    let t44 : Nat ← Mem.storeBits t42 0 2 (UInt.toNat t43)
    let t45 : I64 ← SInt.mul h_2 (SInt.toS 64 (31 : I32))
    let t46 : I64 ← Fidelity_c.image fuel s_1 (16 : U64)
    let t47 : I64 ← SInt.rem t46 (SInt.toS 64 (1000003 : I32))
    let t48 : I64 ← SInt.add t45 t47
    h_2 := t48
    return h_2
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_read`, fidelity.c:804.
-/
def t_bits_read (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let mut b_2 : Ptr := s_1
    let mut i_3 : U64 := (SInt.toU 64 (0 : I32))
    for _ in Fuel.mk fuel do
      if !(decide (i_3 < (16 : U64))) then break
      for _ in Once.mk do
        let t1 : Ptr ← Ptr.add b_2 1 (UInt.toInt i_3)
        let t2 : U8 := (UInt.toU 8 ((i_3 * (SInt.toU 64 (37 : I32))) + (SInt.toU 64 (90 : I32))))
        Mem.store t1 t2
      let t3 : U64 := i_3
      let t4 : U64 := (t3 + 1)
      i_3 := t4
    let t5 : Ptr ← Ptr.add s_1 1 1
    let t6 : Nat ← Mem.loadBits t5 0 1
    let t7 : Ptr ← Ptr.add s_1 1 1
    let t8 : Nat ← Mem.loadBits t7 1 1
    let t9 : I32 ← SInt.mul (2 : I32) (SInt.ofBool 32 (t8 != 0))
    let t10 : I32 ← SInt.add (SInt.ofBool 32 (t6 != 0)) t9
    let t11 : Ptr ← Ptr.add s_1 1 1
    let t12 : Nat ← Mem.loadBits t11 5 5
    let t13 : I32 ← SInt.add (SInt.ofInt 32 (Mem.signedBits 5 t12)) (16 : I32)
    let t14 : I32 ← SInt.mul (4 : I32) t13
    let t15 : I32 ← SInt.add t10 t14
    let t16 : Ptr ← Ptr.add s_1 1 2
    let t17 : Nat ← Mem.loadBits t16 2 13
    let t18 : I64 ← SInt.mul (SInt.toS 64 (128 : I32)) (UInt.toS 64 (UInt.ofNat 32 t17))
    let t19 : I64 ← SInt.add (SInt.toS 64 t15) t18
    let t20 : Ptr ← Ptr.add s_1 1 13
    let t21 : Nat ← Mem.loadBits t20 0 2
    let t22 : I64 ← SInt.mul (SInt.toS 64 (1048576 : I32)) (UInt.toS 64 (UInt.ofNat 32 t21))
    let t23 : I64 ← SInt.add t19 t22
    let t24 : Ptr ← Ptr.add s_1 1 8
    let t25 : Nat ← Mem.loadBits t24 0 40
    let t26 : I64 ← SInt.rem (SInt.ofInt 64 (Mem.signedBits 40 t25)) (SInt.toS 64 (100000 : I32))
    let t27 : I64 ← SInt.mul (SInt.toS 64 (4194304 : I32)) t26
    let t28 : I64 ← SInt.add t23 (SInt.toS 64 t27)
    return t28
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_sign`, fidelity.c:811.
-/
def t_bits_sign (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t2 : Ptr ← Ptr.add s_1 1 1
    let t3 : I32 := (15 : I32)
    let t4 : Nat ← Mem.storeBits t2 5 5 (UInt.toNat (SInt.toU 32 t3))
    let t5 : Ptr ← Ptr.add s_1 1 8
    let t6 : I64 ← SInt.shl (1 : I64) (SInt.toInt (39 : I32))
    let t7 : I64 ← SInt.sub t6 (SInt.toS 64 (1 : I32))
    let t8 : Nat ← Mem.storeBits t5 0 40 (UInt.toNat (SInt.toU 64 t7))
    let t9 : Ptr ← Ptr.add s_1 1 1
    let t10 : Nat ← Mem.loadBits t9 5 5
    let t11 : I32 ← SInt.mul (SInt.ofInt 32 (Mem.signedBits 5 t10)) (1000 : I32)
    let t12 : Ptr ← Ptr.add s_1 1 8
    let t13 : Nat ← Mem.loadBits t12 0 40
    let t14 : I32 ← SInt.add t11 (SInt.ofBool 32 (decide ((SInt.ofInt 64 (Mem.signedBits 40 t13)) > (SInt.toS 64 (0 : I32)))))
    let mut r_2 : I64 := (SInt.toS 64 t14)
    let t15 : Ptr ← Ptr.add s_1 1 1
    let t16 : I32 := (SInt.ofInt 32 (-16))
    let t17 : Nat ← Mem.storeBits t15 5 5 (UInt.toNat (SInt.toU 32 t16))
    let t18 : Ptr ← Ptr.add s_1 1 8
    let t19 : I64 ← SInt.shl (1 : I64) (SInt.toInt (39 : I32))
    let t20 : I64 ← SInt.neg t19
    let t21 : Nat ← Mem.storeBits t18 0 40 (UInt.toNat (SInt.toU 64 t20))
    let t22 : I64 ← SInt.mul r_2 (SInt.toS 64 (1000 : I32))
    let t23 : Ptr ← Ptr.add s_1 1 1
    let t24 : Nat ← Mem.loadBits t23 5 5
    let t25 : I64 ← SInt.add t22 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t24)))
    let t26 : Ptr ← Ptr.add s_1 1 8
    let t27 : Nat ← Mem.loadBits t26 0 40
    let t28 : I32 ← SInt.mul (SInt.ofBool 32 (decide ((SInt.ofInt 64 (Mem.signedBits 40 t27)) < (SInt.toS 64 (0 : I32))))) (100 : I32)
    let t29 : I64 ← SInt.add t25 (SInt.toS 64 t28)
    return t29
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_truncate`, fidelity.c:823.
-/
def t_bits_truncate (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let two_3 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t2 : Ptr ← Ptr.add s_1 1 2
    let t3 : U32 := (SInt.toU 32 (74565 : I32))
    let t4 : Nat ← Mem.storeBits t2 2 13 (UInt.toNat t3)
    let mut r_2 : I64 := (UInt.toS 64 (UInt.ofNat 32 t4))
    let t5 : I64 ← SInt.mul r_2 (SInt.toS 64 (100 : I32))
    let t6 : Ptr ← Ptr.add s_1 1 1
    let t7 : I32 := (17 : I32)
    let t8 : Nat ← Mem.storeBits t6 5 5 (UInt.toNat (SInt.toU 32 t7))
    let t9 : I64 ← SInt.add t5 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t8)))
    r_2 := t9
    Mem.store two_3 (2 : I32)
    let t10 : I64 ← SInt.mul r_2 (SInt.toS 64 (10 : I32))
    let t11 : Ptr ← Ptr.add s_1 1 1
    let t12 : I32 ← Mem.load I32 two_3
    let t13 : Bool := (t12 != 0)
    let t14 : Nat ← Mem.storeBits t11 0 1 (if t13 then 1 else 0)
    let t15 : I64 ← SInt.add t10 (SInt.ofBool 64 (t14 != 0))
    r_2 := t15
    let t16 : I64 ← SInt.mul r_2 (SInt.toS 64 (10 : I32))
    let t17 : Ptr ← Ptr.add s_1 1 13
    let t18 : U32 := (SInt.toU 32 (7 : I32))
    let t19 : Nat ← Mem.storeBits t17 0 2 (UInt.toNat t18)
    let t20 : I64 ← SInt.add t16 (UInt.toS 64 (UInt.ofNat 32 t19))
    r_2 := t20
    let t21 : I64 ← SInt.mul r_2 (SInt.toS 64 (100000 : I32))
    let t22 : Ptr ← Ptr.add s_1 1 2
    let t23 : Nat ← Mem.loadBits t22 2 13
    let t24 : I64 ← SInt.add t21 (UInt.toS 64 (UInt.ofNat 32 t23))
    return t24
    : M I64)
  Mem.popFrame [s_1, two_3]
  pure result

/-- C function `t_bits_compound`, fidelity.c:833.
-/
def t_bits_compound (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : Ptr ← Libc.memset s_1 (0 : I32) (16 : U64)
    let t2 : Ptr ← Ptr.add s_1 1 2
    let t3 : U32 := (SInt.toU 32 (8000 : I32))
    let t4 : Nat ← Mem.storeBits t2 2 13 (UInt.toNat t3)
    let t5 : Ptr ← Ptr.add s_1 1 1
    let t6 : I32 := (15 : I32)
    let t7 : Nat ← Mem.storeBits t5 5 5 (UInt.toNat (SInt.toU 32 t6))
    let t8 : Ptr ← Ptr.add s_1 1 2
    let t9 : Nat ← Mem.loadBits t8 2 13
    let t10 : I32 ← SInt.add (UInt.toS 32 (UInt.ofNat 32 t9)) (200 : I32)
    let t11 : U32 := (SInt.toU 32 t10)
    let t12 : Nat ← Mem.storeBits t8 2 13 (UInt.toNat t11)
    let mut r_2 : I64 := (UInt.toS 64 (UInt.ofNat 32 t12))
    let t13 : I64 ← SInt.mul r_2 (SInt.toS 64 (100 : I32))
    let t14 : Ptr ← Ptr.add s_1 1 1
    let t15 : Nat ← Mem.loadBits t14 5 5
    let t16 : I32 ← SInt.add (SInt.ofInt 32 (Mem.signedBits 5 t15)) 1
    let t17 : Nat ← Mem.storeBits t14 5 5 (UInt.toNat (SInt.toU 32 t16))
    let t18 : I64 ← SInt.add t13 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t15)))
    r_2 := t18
    let t19 : I64 ← SInt.mul r_2 (SInt.toS 64 (100 : I32))
    let t20 : Ptr ← Ptr.add s_1 1 1
    let t21 : Nat ← Mem.loadBits t20 5 5
    let t22 : I64 ← SInt.add t19 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t21)))
    r_2 := t22
    let t23 : I64 ← SInt.mul r_2 (SInt.toS 64 (100 : I32))
    let t24 : Ptr ← Ptr.add s_1 1 1
    let t25 : Nat ← Mem.loadBits t24 5 5
    let t26 : I32 ← SInt.sub (SInt.ofInt 32 (Mem.signedBits 5 t25)) 1
    let t27 : Nat ← Mem.storeBits t24 5 5 (UInt.toNat (SInt.toU 32 t26))
    let t28 : I64 ← SInt.add t23 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t27)))
    r_2 := t28
    let t29 : Ptr ← Ptr.add s_1 1 2
    let t30 : Nat ← Mem.loadBits t29 2 13
    let t31 : I32 ← SInt.shl (UInt.toS 32 (UInt.ofNat 32 t30)) (SInt.toInt (3 : I32))
    let t32 : U32 := (SInt.toU 32 t31)
    let t33 : Nat ← Mem.storeBits t29 2 13 (UInt.toNat t32)
    let t34 : Ptr ← Ptr.add s_1 1 8
    let t35 : Nat ← Mem.loadBits t34 0 40
    let t36 : I64 ← SInt.sub (SInt.ofInt 64 (Mem.signedBits 40 t35)) (SInt.toS 64 (5 : I32))
    let t37 : Nat ← Mem.storeBits t34 0 40 (UInt.toNat (SInt.toU 64 t36))
    let t38 : Ptr ← Ptr.add s_1 1 13
    let t39 : Nat ← Mem.loadBits t38 0 2
    let t40 : U32 := (SInt.toU 32 (SInt.bor (UInt.toS 32 (UInt.ofNat 32 t39)) (2 : I32)))
    let t41 : Nat ← Mem.storeBits t38 0 2 (UInt.toNat t40)
    let t42 : I64 ← SInt.mul r_2 (SInt.toS 64 (100000 : I32))
    let t43 : Ptr ← Ptr.add s_1 1 2
    let t44 : Nat ← Mem.loadBits t43 2 13
    let t45 : I64 ← SInt.add t42 (UInt.toS 64 (UInt.ofNat 32 t44))
    let t46 : Ptr ← Ptr.add s_1 1 8
    let t47 : Nat ← Mem.loadBits t46 0 40
    let t48 : I64 ← SInt.add t45 (SInt.toS 64 (SInt.ofInt 64 (Mem.signedBits 40 t47)))
    let t49 : Ptr ← Ptr.add s_1 1 13
    let t50 : Nat ← Mem.loadBits t49 0 2
    let t51 : I64 ← SInt.add t48 (UInt.toS 64 (UInt.ofNat 32 t50))
    return t51
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `bf_set`, fidelity.c:847.
-/
def bf_set (fuel : Nat) (p : Ptr) (v : I32) : M Unit := do
  let mut p_v : Ptr := p
  let mut v_v : I32 := v
  let t1 : Ptr ← Ptr.add p_v 1 1
  let t2 : Bool := (v_v != 0)
  let t3 : Nat ← Mem.storeBits t1 1 1 (if t2 then 1 else 0)
  let t4 : Ptr ← Ptr.add p_v 1 2
  let t5 : U32 := ((SInt.toU 32 v_v) * (SInt.toU 32 (3 : I32)))
  let t6 : Nat ← Mem.storeBits t4 2 13 (UInt.toNat t5)
  pure ()

/-- C function `t_bits_through_pointer`, fidelity.c:851.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def t_bits_through_pointer (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Libc.calloc (SInt.toU 64 (2 : I32)) (16 : U64)
  let mut p_1 : Ptr := t1
  let t2 : Ptr ← Ptr.add p_1 16 (SInt.toInt (1 : I32))
  Fidelity_c.bf_set fuel t2 (77 : I32)
  let t3 : Ptr ← Ptr.add p_1 16 (SInt.toInt (1 : I32))
  let t4 : Ptr ← Ptr.add t3 1 1
  let t5 : Nat ← Mem.loadBits t4 1 1
  let t6 : Ptr ← Ptr.add p_1 16 (SInt.toInt (1 : I32))
  let t7 : Ptr ← Ptr.add t6 1 2
  let t8 : Nat ← Mem.loadBits t7 2 13
  let t9 : I32 ← SInt.mul (UInt.toS 32 (UInt.ofNat 32 t8)) (10 : I32)
  let t10 : I32 ← SInt.add (SInt.ofBool 32 (t5 != 0)) t9
  let t11 : Ptr ← Ptr.add p_1 16 (SInt.toInt (0 : I32))
  let t12 : Ptr ← Ptr.add t11 1 2
  let t13 : Nat ← Mem.loadBits t12 2 13
  let t14 : I32 ← SInt.add t10 (UInt.toS 32 (UInt.ofNat 32 t13))
  let mut r_2 : I64 := (SInt.toS 64 t14)
  Libc.free p_1
  return r_2

/-- C function `t_bits_static_init`, fidelity.c:859.
-/
def t_bits_static_init (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 1
  let t2 : Bool := ((1 : I32) != 0)
  let t3 : Nat ← Mem.storeBits t1 1 1 (if t2 then 1 else 0)
  let t4 : I64 ← Fidelity_c.image fuel Statics.g_Fidelity_c_bf_static (16 : U64)
  let t5 : I64 ← SInt.rem t4 (SInt.toS 64 (1000000007 : I32))
  let t6 : Ptr ← Ptr.add Statics.g_Fidelity_c_bf_static 1 1
  let t7 : Nat ← Mem.loadBits t6 5 5
  let t8 : I64 ← SInt.add t5 (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t7)))
  return t8

/-- C function `t_bits_union`, fidelity.c:868.
-/
def t_bits_union (fuel : Nat) : M I64 := do
  let u_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine u_1 4
    let t1 : U32 := (2882400018 : U32)
    Mem.store u_1 t1
    let t2 : Nat ← Mem.loadBits u_1 0 4
    let t3 : I32 ← SInt.mul (UInt.toS 32 (UInt.ofNat 32 t2)) (10000 : I32)
    let t4 : Nat ← Mem.loadBits u_1 0 12
    let t5 : I32 ← SInt.add t3 (UInt.toS 32 (UInt.ofNat 32 t4))
    let mut r_2 : I64 := (SInt.toS 64 t5)
    let t6 : U32 := (SInt.toU 32 (0 : I32))
    let t7 : Nat ← Mem.storeBits u_1 0 12 (UInt.toNat t6)
    let t8 : I64 ← SInt.mul r_2 (SInt.toS 64 (16 : I32))
    let t9 : U32 ← Mem.load U32 u_1
    let t10 : U32 ← UInt.shr t9 (SInt.toInt (28 : I32))
    let t11 : I64 ← SInt.add t8 (UInt.toS 64 t10)
    return t11
    : M I64)
  Mem.popFrame [u_1]
  pure result

/-- C function `t_bits_whole_bytes`, fidelity.c:881.
-/
def t_bits_whole_bytes (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 4 4
  let result : I64 ← (do
    Mem.undefine s_1 4
    let t1 : U32 := (SInt.toU 32 (300 : I32))
    let t2 : Nat ← Mem.storeBits s_1 0 8 (UInt.toNat t1)
    let t3 : Ptr ← Ptr.add s_1 1 1
    let t4 : U32 := (SInt.toU 32 (2 : I32))
    let t5 : Nat ← Mem.storeBits t3 0 8 (UInt.toNat t4)
    let t6 : Ptr ← Ptr.add s_1 1 2
    let t7 : U32 := (SInt.toU 32 (70000 : I32))
    let t8 : Nat ← Mem.storeBits t6 0 16 (UInt.toNat t7)
    let t9 : Nat ← Mem.loadBits s_1 0 8
    let t10 : Ptr ← Ptr.add s_1 1 1
    let t11 : Nat ← Mem.loadBits t10 0 8
    let t12 : I32 ← SInt.mul (1000 : I32) (UInt.toS 32 (UInt.ofNat 32 t11))
    let t13 : I32 ← SInt.add (UInt.toS 32 (UInt.ofNat 32 t9)) t12
    let t14 : Ptr ← Ptr.add s_1 1 2
    let t15 : Nat ← Mem.loadBits t14 0 16
    let t16 : I64 ← SInt.mul (SInt.toS 64 (1000000 : I32)) (UInt.toS 64 (UInt.ofNat 32 t15))
    let t17 : I64 ← SInt.add (SInt.toS 64 t13) t16
    return t17
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_partial_byte`, fidelity.c:890.
-/
def t_bits_partial_byte (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : Ptr ← Ptr.add s_1 1 1
    let t2 : I32 := (3 : I32)
    let t3 : Nat ← Mem.storeBits t1 5 5 (UInt.toNat (SInt.toU 32 t2))
    let t4 : Ptr ← Ptr.add s_1 1 1
    let t5 : Nat ← Mem.loadBits t4 5 5
    return (SInt.toS 64 (SInt.ofInt 32 (Mem.signedBits 5 t5)))
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_bits_uninitialised_read`, fidelity.c:895.
-/
def t_bits_uninitialised_read (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.undefine s_1 16
    let t1 : I8 := (SInt.toS 8 (0 : I32))
    Mem.store s_1 t1
    let t2 : Ptr ← Ptr.add s_1 1 1
    let t3 : Nat ← Mem.loadBits t2 0 1
    return (SInt.ofBool 64 (t3 != 0))
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `origin_kind`, fidelity.c:903.
-/
def origin_kind (fuel : Nat) (v : I32) : M I32 := do
  let mut v_v : I32 := v
  let t1 := v_v
  let t13 : Nat := if t1 == (4 : I32) || t1 == (16 : I32) then 0 else if t1 == (9 : I32) then 1 else if t1 == (SInt.ofInt 32 (-11)) then 2 else if t1 == (UInt.toS 32 ((4 : U64) * (SInt.toU 64 (10 : I32)))) then 3 else if t1 == (98 : I32) then 4 else if t1 == (33 : I32) then 5 else if t1 == (46 : I32) then 6 else 7
  for _ in Once.mk do
    if t13 ≤ 0 then
      return (1 : I32)
    if t13 ≤ 1 then
      return (2 : I32)
    if t13 ≤ 2 then
      return (3 : I32)
    if t13 ≤ 3 then
      return (4 : I32)
    if t13 ≤ 4 then
      return (5 : I32)
    if t13 ≤ 5 then
      return (6 : I32)
    if t13 ≤ 6 then
      return (7 : I32)
  return (0 : I32)

/-- C function `operator_kind`, fidelity.c:923.
-/
def operator_kind (fuel : Nat) (v : I32) : M I32 := do
  let mut v_v : I32 := v
  let t1 := v_v
  let t15 : Nat := if t1 == (10 : I32) then 0 else if t1 == (12 : I32) then 1 else if t1 == (SInt.ofInt 32 (-3)) then 2 else if t1 == (62 : I32) then 3 else if t1 == (69 : I32) then 4 else if t1 == (if (((5 : U32) - (6 : U32)) == (4294967295 : U32)) then (80 : I32) else (81 : I32)) then 5 else if t1 == (90 : I32) then 6 else 7
  for _ in Once.mk do
    if t15 ≤ 0 then
      return (1 : I32)
    if t15 ≤ 1 then
      return (2 : I32)
    if t15 ≤ 2 then
      return (3 : I32)
    if t15 ≤ 3 then
      return (4 : I32)
    if t15 ≤ 4 then
      return (5 : I32)
    if t15 ≤ 5 then
      return (6 : I32)
    if t15 ≤ 6 then
      return (7 : I32)
  return (0 : I32)

/-- C function `t_case_constant_expressions`, fidelity.c:942.
-/
def t_case_constant_expressions (fuel : Nat) : M I64 := do
  let mut r_2 : I64 := (SInt.toS 64 (0 : I32))
  let mut i_3 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    let t1 : U64 ← UInt.div (44 : U64) (4 : U64)
    if !(decide (i_3 < t1)) then break
    for _ in Once.mk do
      let t2 : I64 ← SInt.mul r_2 (SInt.toS 64 (8 : I32))
      let t3 : Ptr ← Ptr.add Statics.s_Fidelity_c_t_case_constant_expressions_probes 4 (UInt.toInt i_3)
      let t4 : I32 ← Mem.load I32 t3
      let t5 : I32 ← Fidelity_c.origin_kind fuel t4
      let t6 : I64 ← SInt.add t2 (SInt.toS 64 t5)
      r_2 := t6
    let t7 : U64 := i_3
    let t8 : U64 := (t7 + 1)
    i_3 := t8
  let mut i_5 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    let t9 : U64 ← UInt.div (36 : U64) (4 : U64)
    if !(decide (i_5 < t9)) then break
    for _ in Once.mk do
      let t10 : I64 ← SInt.mul r_2 (SInt.toS 64 (8 : I32))
      let t11 : Ptr ← Ptr.add Statics.s_Fidelity_c_t_case_constant_expressions_more 4 (UInt.toInt i_5)
      let t12 : I32 ← Mem.load I32 t11
      let t13 : I32 ← Fidelity_c.operator_kind fuel t12
      let t14 : I64 ← SInt.add t10 (SInt.toS 64 t13)
      r_2 := t14
    let t15 : U64 := i_5
    let t16 : U64 := (t15 + 1)
    i_5 := t16
  return r_2

/-- C function `t_static_forward_and_literals`, fidelity.c:966.
-/
def t_static_forward_and_literals (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_proto_table 8 (SInt.toInt (0 : I32))
  let t2 : Ptr ← Mem.load Ptr t1
  let mut a_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add Statics.g_Fidelity_c_proto_table 8 (SInt.toInt (1 : I32))
  let t4 : Ptr ← Mem.load Ptr t3
  let mut b_2 : Ptr := t4
  let t5 : Ptr ← Ptr.add b_2 1 16
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : Ptr ← Ptr.add t6 4 (SInt.toInt (1 : I32))
  let t8 : I32 ← Mem.load I32 t7
  let t9 : I32 ← SInt.add t8 (3 : I32)
  Mem.store t7 t9
  let t10 : Ptr ← Mem.load Ptr a_1
  let t11 : Ptr ← Ptr.add t10 1 (SInt.toInt (0 : I32))
  let t12 : I8 ← Mem.load I8 t11
  let t13 : Ptr ← Ptr.add a_1 1 8
  let t14 : Ptr ← Mem.load Ptr t13
  let t15 : Ptr ← Ptr.add t14 8 (SInt.toInt (0 : I32))
  let t16 : Ptr ← Mem.load Ptr t15
  let t17 : U64 ← Libc.strlen t16
  let t18 : I64 ← SInt.mul (UInt.toS 64 t17) (SInt.toS 64 (1000 : I32))
  let t19 : I64 ← SInt.add (SInt.toS 64 t12) t18
  let t20 : Ptr ← Ptr.add a_1 1 16
  let t21 : Ptr ← Mem.load Ptr t20
  let t22 : Ptr ← Ptr.add t21 4 (SInt.toInt (0 : I32))
  let t23 : I32 ← Mem.load I32 t22
  let t24 : I32 ← SInt.mul t23 (10 : I32)
  let t25 : I64 ← SInt.add t19 (SInt.toS 64 t24)
  let t26 : Ptr ← Ptr.add b_2 1 8
  let t27 : Ptr ← Mem.load Ptr t26
  let t28 : Ptr ← Ptr.add t27 8 (SInt.toInt (1 : I32))
  let t29 : Ptr ← Mem.load Ptr t28
  let t30 : Ptr ← Ptr.add t29 1 (SInt.toInt (1 : I32))
  let t31 : I8 ← Mem.load I8 t30
  let t32 : I64 ← SInt.add t25 (SInt.toS 64 t31)
  let t33 : Ptr ← Ptr.add b_2 1 16
  let t34 : Ptr ← Mem.load Ptr t33
  let t35 : Ptr ← Ptr.add t34 4 (SInt.toInt (1 : I32))
  let t36 : I32 ← Mem.load I32 t35
  let t37 : I32 ← SInt.mul t36 (100000 : I32)
  let t38 : I64 ← SInt.add t32 (SInt.toS 64 t37)
  let t39 : Ptr ← Ptr.add b_2 1 8
  let t40 : Ptr ← Mem.load Ptr t39
  let t41 : Ptr ← Ptr.add t40 8 (SInt.toInt (2 : I32))
  let t42 : Ptr ← Mem.load Ptr t41
  let t43 : Bool ← Ptr.isNull t42
  let t44 : I64 ← SInt.add t38 (SInt.toS 64 (SInt.ofBool 32 t43))
  return t44

/-- C function `t_static_literal_is_const`, fidelity.c:972.
-/
def t_static_literal_is_const (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_proto_table 8 (SInt.toInt (1 : I32))
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr := Statics.str_51
  Mem.store p_1 t3
  return (SInt.toS 64 (0 : I32))

/-- C function `t_unnamed_enum_member`, fidelity.c:984.
-/
def t_unnamed_enum_member (fuel : Nat) : M I64 := do
  let s_1 ← Mem.alloca 16 8
  let result : I64 ← (do
    Mem.store s_1 (SInt.toU 64 (0 : I32))
    let t1 : Ptr ← Ptr.add s_1 1 8
    Mem.zero t1 4
    let t2 : Ptr ← Ptr.add s_1 1 12
    Mem.zero t2 4
    let t3 : Ptr ← Ptr.add s_1 1 8
    let t4 : U32 := (SInt.toU 32 (2 : I32))
    Mem.store t3 t4
    let t5 : Ptr ← Ptr.add s_1 1 12
    let t6 : I32 := (SInt.ofInt 32 (-1))
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add s_1 1 8
    let t8 : U32 ← Mem.load U32 t7
    let mut u_2 : U32 := t8
    let t9 : Ptr ← Ptr.add s_1 1 12
    let t10 : I32 ← Mem.load I32 t9
    let t11 : I32 ← SInt.mul (10 : I32) (SInt.ofBool 32 (decide (t10 < (0 : I32))))
    let t12 : Ptr ← Ptr.add s_1 1 8
    let t13 : U32 ← Mem.load U32 t12
    let t14 : I32 ← SInt.mul (100 : I32) (SInt.ofBool 32 (t13 == (SInt.toU 32 (2 : I32))))
    let t15 : Ptr ← Ptr.add s_1 1 8
    let t16 : U32 ← Mem.load U32 t15
    let t17 : I32 ← SInt.mul (1000 : I32) (SInt.ofBool 32 (decide ((t16 - (SInt.toU 32 (3 : I32))) < (SInt.toU 32 (0 : I32)))))
    let t18 : Ptr ← Ptr.add s_1 1 12
    let t19 : I32 ← Mem.load I32 t18
    let t20 : I32 ← SInt.sub t19 (1 : I32)
    let t21 : I32 ← SInt.mul (10000 : I32) (SInt.ofBool 32 (decide (t20 < (0 : I32))))
    return (UInt.toS 64 ((((u_2 + (SInt.toU 32 t11)) + (SInt.toU 32 t14)) + (SInt.toU 32 t17)) + (SInt.toU 32 t21)))
    : M I64)
  Mem.popFrame [s_1]
  pure result

/-- C function `t_offsetof`, fidelity.c:999.
-/
def t_offsetof (fuel : Nat) : M I64 := do
  return (UInt.toS 64 (((48 : U64) * (SInt.toU 64 (1000 : I32))) + (56 : U64)))

/-- C function `t_offsetof_static`, fidelity.c:1001.
-/
def t_offsetof_static (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_ofs_table 8 (SInt.toInt (0 : I32))
  let t2 : U64 ← Mem.load U64 t1
  let t3 : Ptr ← Ptr.add Statics.g_Fidelity_c_ofs_table 8 (SInt.toInt (1 : I32))
  let t4 : U64 ← Mem.load U64 t3
  let t5 : Ptr ← Ptr.add Statics.g_Fidelity_c_ofs_table 8 (SInt.toInt (2 : I32))
  let t6 : U64 ← Mem.load U64 t5
  return (UInt.toS 64 ((t2 + (t4 * (SInt.toU 64 (100 : I32)))) + (t6 * (SInt.toU 64 (10000 : I32)))))

/-- C function `t_static_fold`, fidelity.c:1006.
-/
def t_static_fold (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Ptr.add Statics.g_Fidelity_c_fold_table 4 (SInt.toInt (0 : I32))
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 ← SInt.mul t2 (10000 : I32)
  let t4 : Ptr ← Ptr.add Statics.g_Fidelity_c_fold_table 4 (SInt.toInt (1 : I32))
  let t5 : I32 ← Mem.load I32 t4
  let t6 : I32 ← SInt.mul t5 (1000 : I32)
  let t7 : I32 ← SInt.add t3 t6
  let t8 : Ptr ← Ptr.add Statics.g_Fidelity_c_fold_table 4 (SInt.toInt (2 : I32))
  let t9 : I32 ← Mem.load I32 t8
  let t10 : I32 ← SInt.mul t9 (100 : I32)
  let t11 : I32 ← SInt.add t7 t10
  let t12 : Ptr ← Ptr.add Statics.g_Fidelity_c_fold_table 4 (SInt.toInt (3 : I32))
  let t13 : I32 ← Mem.load I32 t12
  let t14 : I32 ← SInt.mul t13 (10 : I32)
  let t15 : I32 ← SInt.add t11 t14
  let t16 : Ptr ← Ptr.add Statics.g_Fidelity_c_fold_table 4 (SInt.toInt (4 : I32))
  let t17 : I32 ← Mem.load I32 t16
  let t18 : I32 ← SInt.add t15 t17
  return (SInt.toS 64 t18)

/-- C function `t_outside_address`, fidelity.c:1015.
-/
def t_outside_address [Adjacency] (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_fid_ref
  let t2 : Bool ← Ptr.eq t1 Statics.x_fid_outside
  let t3 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_fid_member
  let t4 : I64 ← Ptr.diff t3 Statics.x_fid_outside_rec 1
  let t5 : I64 ← SInt.mul (SInt.toS 64 (10 : I32)) t4
  let t6 : I64 ← SInt.add (SInt.toS 64 (SInt.ofBool 32 t2)) t5
  let t7 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_fid_ref
  let t8 : Bool ← Ptr.ne t7 Statics.x_fid_outside_rec
  let t9 : I32 ← SInt.mul (1000 : I32) (SInt.ofBool 32 t8)
  let t10 : I64 ← SInt.add t6 (SInt.toS 64 t9)
  return (SInt.toS 64 t10)

/-- C function `t_outside_read`, fidelity.c:1019.
-/
def t_outside_read (fuel : Nat) : M I64 := do
  let t1 : I32 ← Mem.load I32 Statics.x_fid_outside
  return (SInt.toS 64 t1)

/-- C function `t_outside_write_then_read`, fidelity.c:1020.
-/
def t_outside_write_then_read (fuel : Nat) : M I64 := do
  let t1 : Ptr ← Mem.load Ptr Statics.g_Fidelity_c_fid_ref
  let t2 : I32 := (41 : I32)
  Mem.store t1 t2
  let t3 : Ptr ← Ptr.add Statics.x_fid_outside_rec 1 56
  let t4 : I16 := (SInt.toS 16 (3 : I32))
  Mem.store t3 t4
  let t5 : I32 ← Mem.load I32 Statics.x_fid_outside
  let t6 : Ptr ← Ptr.add Statics.x_fid_outside_rec 1 56
  let t7 : I16 ← Mem.load I16 t6
  let t8 : I32 ← SInt.mul (SInt.toS 32 t7) (100 : I32)
  let t9 : I32 ← SInt.add t5 t8
  return (SInt.toS 64 t9)

end Fix.Fidelity_c
