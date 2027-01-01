import Achates
import Fix.Statics
import Fix.Externals
import Fix.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Shapes_c

/-- C function `bstr_size`, shapes.c:56.
-/
def bstr_size (fuel : Nat) (s : Agg) : M U64 := do
  let s_p ← Mem.alloca 16 8
  let result : U64 ← (do
    Mem.storeAgg s_p s 8
    let t1 : Ptr ← Ptr.add s_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    return t2
    : M U64)
  Mem.popFrame [s_p]
  pure result

/-- C function `bstr_rest`, shapes.c:58.
-/
def bstr_rest (fuel : Nat) (s : Agg) : M Agg := do
  let s_p ← Mem.alloca 16 8
  let cl4 ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg s_p s 8
    let t1 : Ptr ← Ptr.add s_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (t2 == (SInt.toU 64 (0 : I32))) then
      let t3 : Agg ← Mem.loadAgg s_p 16 8
      return t3
    Mem.undefine cl4 16
    let t5 : Ptr ← Mem.load Ptr s_p
    let t6 : Ptr ← Ptr.add t5 1 (SInt.toInt (1 : I32))
    Mem.store cl4 t6
    let t7 : Ptr ← Ptr.add s_p 1 8
    let t8 : U64 ← Mem.load U64 t7
    let t9 : Ptr ← Ptr.add cl4 1 8
    Mem.store t9 (t8 - (SInt.toU 64 (1 : I32)))
    let t10 : Agg ← Mem.loadAgg cl4 16 8
    return t10
    : M Agg)
  Mem.popFrame [s_p, cl4]
  pure result

/-- C function `c_length`, shapes.c:64.
-/
def c_length (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let t1 : U64 ← Libc.strlen s_v
  return (UInt.toS 32 t1)

/-- C function `after_first`, shapes.c:66.
-/
def after_first (fuel : Nat) (s : Ptr) : M Ptr := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 (SInt.toInt (0 : I32))
  let t2 : I8 ← Mem.load I8 t1
  let mut t4 : Ptr := default
  if ((SInt.toS 32 t2) != 0) then
    let t3 : Ptr ← Ptr.add s_v 1 (SInt.toInt (1 : I32))
    t4 := t3
  else
    t4 := s_v
  return t4

/-- C function `pair_sum`, shapes.c:68.
-/
def pair_sum (fuel : Nat) (p : Agg) : M I32 := do
  let p_p ← Mem.alloca 24 8
  let result : I32 ← (do
    Mem.storeAgg p_p p 8
    let t1 : I32 ← Mem.load I32 p_p
    let t2 : Ptr ← Ptr.add p_p 1 4
    let t3 : I16 ← Mem.load I16 t2
    let t4 : I32 ← SInt.add t1 (SInt.toS 32 t3)
    let t5 : Ptr ← Ptr.add p_p 1 6
    let t6 : Ptr ← Ptr.add t5 1 (SInt.toInt (0 : I32))
    let t7 : U8 ← Mem.load U8 t6
    let t8 : I32 ← SInt.add t4 (UInt.toS 32 t7)
    let t9 : Ptr ← Ptr.add p_p 1 6
    let t10 : Ptr ← Ptr.add t9 1 (SInt.toInt (2 : I32))
    let t11 : U8 ← Mem.load U8 t10
    let t12 : I32 ← SInt.add t8 (UInt.toS 32 t11)
    let t13 : Ptr ← Ptr.add p_p 1 16
    let t14 : F64 ← Mem.load F64 t13
    let t15 : F64 ← F64.ofS (0 : I32)
    let t16 : I32 ← SInt.add t12 (SInt.ofBool 32 (decide (t14 > t15)))
    return t16
    : M I32)
  Mem.popFrame [p_p]
  pure result

/-- C function `pair_set`, shapes.c:70.
-/
def pair_set (fuel : Nat) (out : Ptr) (x : I32) : M Unit := do
  let mut out_v : Ptr := out
  let mut x_v : I32 := x
  Mem.store out_v x_v
  let t1 : Ptr ← Ptr.add out_v 1 4
  let t2 : I16 := (SInt.toS 16 (2 : I32))
  Mem.store t1 t2
  let t3 : Ptr ← Ptr.add out_v 1 6
  let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt (0 : I32))
  let t5 : U8 := (SInt.toU 8 (1 : I32))
  Mem.store t4 t5
  let t6 : Ptr ← Ptr.add out_v 1 6
  let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (1 : I32))
  let t8 : U8 := (SInt.toU 8 (2 : I32))
  Mem.store t7 t8
  let t9 : Ptr ← Ptr.add out_v 1 6
  let t10 : Ptr ← Ptr.add t9 1 (SInt.toInt (2 : I32))
  let t11 : U8 := (SInt.toU 8 (3 : I32))
  Mem.store t10 t11
  let t12 : Ptr ← Ptr.add out_v 1 16
  let t13 : F64 := (Float.ofBits 0x3fe0000000000000)
  Mem.store t12 t13
  pure ()

/-- C function `read_through`, shapes.c:79.
-/
def read_through (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : I32 ← Mem.load I32 p_v
  let t2 : I32 ← SInt.add t1 (1 : I32)
  return t2

/-- C function `next_color`, shapes.c:81.
-/
def next_color (fuel : Nat) (c : U32) : M U32 := do
  let mut c_v : U32 := c
  return (if (c_v == (SInt.toU 32 (2 : I32))) then (SInt.toU 32 (0 : I32)) else (c_v + (SInt.toU 32 (1 : I32))))

/-- C function `mode_level`, shapes.c:83.
-/
def mode_level (fuel : Nat) (m : Agg) : M I32 := do
  let m_p ← Mem.alloca 8 4
  let result : I32 ← (do
    Mem.storeAgg m_p m 4
    let t1 : U32 ← Mem.load U32 m_p
    let mut t5 : U32 := default
    if (t1 == (SInt.toU 32 (2 : I32))) then
      t5 := (SInt.toU 32 (SInt.ofInt 32 (-1)))
    else
      let t2 : U32 ← Mem.load U32 m_p
      let t3 : Ptr ← Ptr.add m_p 1 4
      let t4 : I32 ← Mem.load I32 t3
      t5 := (t2 * (SInt.toU 32 t4))
    return (UInt.toS 32 t5)
    : M I32)
  Mem.popFrame [m_p]
  pure result

/-- C function `half`, shapes.c:85.
-/
def half (fuel : Nat) (x : F64) : M F64 := do
  let mut x_v : F64 := x
  let t1 : F64 ← F64.ofS (2 : I32)
  return (x_v / t1)

/-- C function `scaled`, shapes.c:87.
-/
def scaled (fuel : Nat) (x : F32) : M F32 := do
  let mut x_v : F32 := x
  return (x_v * (Float32.ofBits 0x40400000))

/-- C function `both`, shapes.c:89.
-/
def both (fuel : Nat) (a : Bool) (b : Bool) : M Bool := do
  let mut a_v : Bool := a
  let mut b_v : Bool := b
  return ((SInt.ofBool 32 (((SInt.ofBool 32 a_v) != 0) && ((SInt.ofBool 32 b_v) != 0))) != 0)

/-- C function `widen`, shapes.c:91.
-/
def widen (fuel : Nat) (a : I8) (b : U16) (c : U64) : M I64 := do
  let mut a_v : I8 := a
  let mut b_v : U16 := b
  let mut c_v : U64 := c
  let t1 : I32 ← SInt.add (SInt.toS 32 a_v) (UInt.toS 32 b_v)
  let t2 : I64 ← SInt.add (SInt.toS 64 t1) (UInt.toS 64 (UInt.band c_v (SInt.toU 64 (7 : I32))))
  return t2

/-- C function `count_strings`, shapes.c:93.
-/
def count_strings (fuel : Nat) (list : Ptr) : M I32 := do
  let mut list_v : Ptr := list
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add list_v 8 (SInt.toInt n_1)
    let t2 : Ptr ← Mem.load Ptr t1
    if !(t2 != Ptr.null) then break
    let t3 : I32 := n_1
    let t4 : I32 ← SInt.add t3 1
    n_1 := t4
  return n_1

/-- C function `skip_spaces`, shapes.c:100.
-/
def skip_spaces (fuel : Nat) (s : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Mem.load Ptr s_v
    let t2 : I8 ← Mem.load I8 t1
    if !((SInt.toS 32 t2) == (32 : I32)) then break
    let t3 : Ptr ← Mem.load Ptr s_v
    let t4 : Ptr ← Ptr.add t3 1 1
    Mem.store s_v t4
    let t5 : I32 := n_1
    let t6 : I32 ← SInt.add t5 1
    n_1 := t6
  return n_1

/-- C function `clear_slot`, shapes.c:109.
-/
def clear_slot (fuel : Nat) (out : Ptr) : M Unit := do
  let mut out_v : Ptr := out
  let t1 : Ptr := Ptr.null
  Mem.store out_v t1
  pure ()

/-- C function `no_object`, shapes.c:111.
-/
def no_object (fuel : Nat) (x : I32) : M Ptr := do
  let mut x_v : I32 := x
  return (if (x_v != 0) then Ptr.null else Ptr.null)

/-- C function `union_value`, shapes.c:113.
-/
def union_value (fuel : Nat) (n : Agg) : M I32 := do
  let n_p ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg n_p n 4
    let t1 : I32 ← Mem.load I32 n_p
    return t1
    : M I32)
  Mem.popFrame [n_p]
  pure result

/-- C function `call_it`, shapes.c:115.
-/
def call_it [Ext.«int(*)(int)»] (fuel : Nat) (f : Ptr) : M I32 := do
  let mut f_v : Ptr := f
  let t1 : I32 ← (match f_v with
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«int(*)(int)».call f_v (1 : I32))
  return t1

/-- C function `bytes_first`, shapes.c:117.
-/
def bytes_first (fuel : Nat) (b : Ptr) : M I32 := do
  let mut b_v : Ptr := b
  let t1 : Ptr ← Ptr.add b_v 1 (SInt.toInt (0 : I32))
  let t2 : U8 ← Mem.load U8 t1
  return (UInt.toS 32 t2)

/-- C function `raw_pointer`, shapes.c:119.
-/
def raw_pointer (fuel : Nat) (p : Ptr) : M I32 := do
  let mut p_v : Ptr := p
  let t1 : Bool ← Ptr.isNull p_v
  return (SInt.ofBool 32 (!t1))

/-- C function `void_record`, shapes.c:124.
-/
def void_record (fuel : Nat) (p : Ptr) : M I64 := do
  let mut p_v : Ptr := p
  let mut r_1 : Ptr := p_v
  let t1 : Ptr ← Ptr.add r_1 1 8
  let t2 : I64 ← Mem.load I64 t1
  let t3 : I32 ← Mem.load I32 r_1
  let t4 : I64 ← SInt.add t2 (SInt.toS 64 t3)
  return t4

/-- C function `indexed`, shapes.c:126.
-/
def indexed (fuel : Nat) (a : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let t1 : Ptr ← Ptr.add a_v 4 (SInt.toInt (1 : I32))
  let t2 : I32 ← Mem.load I32 t1
  return t2

/-- C function `flag_on`, shapes.c:128.
-/
def flag_on (fuel : Nat) (f : Agg) : M I32 := do
  let f_p ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg f_p f 4
    let t1 : Nat ← Mem.loadBits f_p 0 1
    return (UInt.toS 32 (UInt.ofNat 32 t1))
    : M I32)
  Mem.popFrame [f_p]
  pure result

/-- C function `offset_of_b`, shapes.c:130.
-/
def offset_of_b (fuel : Nat) : M U64 := do
  return (4 : U64)

/-- C function `held`, shapes.c:132.
-/
def held (fuel : Nat) (h : Agg) : M I32 := do
  let h_p ← Mem.alloca 8 8
  let result : I32 ← (do
    Mem.storeAgg h_p h 8
    let t1 : Ptr ← Mem.load Ptr h_p
    let t2 : Bool ← Ptr.isNull t1
    return (SInt.ofBool 32 (!t2))
    : M I32)
  Mem.popFrame [h_p]
  pure result

/-- C function `opaque_null`, shapes.c:134.
-/
def opaque_null (fuel : Nat) (o : Ptr) : M I32 := do
  let mut o_v : Ptr := o
  let t1 : Bool ← Ptr.isNull o_v
  return (SInt.ofBool 32 t1)

/-- C function `pass_on`, shapes.c:136.
-/
def pass_on (fuel : Nat) (pp : Ptr) : M I32 := do
  let mut pp_v : Ptr := pp
  let t1 : Ptr ← Mem.load Ptr pp_v
  let t2 : I32 ← Shapes_c.read_through fuel t1
  return t2

/-- C function `sum_args`, shapes.c:138.
-/
def sum_args (fuel : Nat) (n : I32) («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let result : I32 ← (do
    let mut n_v : I32 := n
    return n_v
    : M I32)
  VaList.leave «va args»
  pure result

/-- C function `copy_name`, shapes.c:140.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def copy_name [Ext.strcpy] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let t1 : Ptr ← Ta.Ta_h.ta_strdup fuel ctx_v name_v
  return t1

/-- C function `new_block`, shapes.c:142.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def new_block (fuel : Nat) (ctx : Ptr) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let t1 : Ptr ← Ta.Ta_h.ta_alloc_size fuel ctx_v (SInt.toU 64 (16 : I32))
  return t1

/-- C function `block_via`, shapes.c:144.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def block_via (fuel : Nat) (ctx : Ptr) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let t1 : Ptr ← Shapes_c.new_block fuel ctx_v
  return t1

/-- C function `never_defined`, shapes.c:146.
-/
def never_defined (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let mut zero_1 : I32 := (0 : I32)
  let t1 : I32 ← SInt.div x_v zero_1
  return t1

/-- C function `with_dead_branch`, shapes.c:152.
-/
def with_dead_branch (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← SInt.add x_v (1 : I32)
  return t1

/-- C function `pick_fn`, shapes.c:160.
-/
def pick_fn (fuel : Nat) (x : I32) : M Ptr := do
  let mut x_v : I32 := x
  return (if (x_v != 0) then Ptr.null else Ptr.null)

/-- C function `make_num`, shapes.c:162.
-/
def make_num (fuel : Nat) (x : I32) : M Agg := do
  let n_1 ← Mem.alloca 4 4
  let result : Agg ← (do
    let mut x_v : I32 := x
    Mem.undefine n_1 4
    Mem.store n_1 x_v
    let t1 : Agg ← Mem.loadAgg n_1 4 4
    return t1
    : M Agg)
  Mem.popFrame [n_1]
  pure result

/-- C function `nest_first`, shapes.c:168.
-/
def nest_first (fuel : Nat) (n : Agg) : M I32 := do
  let n_p ← Mem.alloca 48 8
  let result : I32 ← (do
    Mem.storeAgg n_p n 8
    let t1 : Ptr ← Ptr.add n_p 24 (SInt.toInt (0 : I32))
    let t2 : I32 ← Mem.load I32 t1
    return t2
    : M I32)
  Mem.popFrame [n_p]
  pure result

/-- C function `anon_a`, shapes.c:170.
-/
def anon_a (fuel : Nat) (a : Agg) : M I32 := do
  let a_p ← Mem.alloca 8 4
  let result : I32 ← (do
    Mem.storeAgg a_p a 4
    let t1 : I32 ← Mem.load I32 a_p
    return t1
    : M I32)
  Mem.popFrame [a_p]
  pure result

/-- C function `atom_read`, shapes.c:172.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def atom_read (fuel : Nat) (a : Agg) : M I32 := do
  let a_p ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg a_p a 4
    let t1 : I32 ← Mem.load I32 a_p
    return t1
    : M I32)
  Mem.popFrame [a_p]
  pure result

/-- C function `list_first`, shapes.c:174.
-/
def list_first (fuel : Nat) (ap : Ptr) (n : I32) : M I32 := do
  let mut ap_v : Ptr := ap
  let mut n_v : I32 := n
  return n_v

end Fix.Shapes_c
