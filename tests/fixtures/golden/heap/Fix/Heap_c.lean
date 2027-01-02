import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Heap_c

/-- C function `list_remove`, heap.c:53.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def list_remove [Adjacency] (fuel : Nat) (l : Ptr) (e : Ptr) : M Unit := do
  let mut l_v : Ptr := l
  let mut e_v : Ptr := e
  let t1 : Ptr ← Mem.load Ptr e_v
  let t2 : Bool ← Ptr.eq t1 l_v
  let mut t3 : Unit := default
  if t2 then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_1 Statics.str_2 (SInt.toU 32 (55 : I32)) Statics.str_3
    t3 := ()
  let t4 : Ptr ← Ptr.add l_v 1 56
  let t5 : Ptr ← Mem.load Ptr t4
  let t6 : Bool ← Ptr.eq t5 e_v
  if t6 then
    let t7 : Ptr ← Ptr.add l_v 1 56
    let t8 : Ptr := Ptr.null
    Mem.store t7 t8
  let t9 : Ptr ← Ptr.add e_v 1 8
  let t10 : I32 ← Mem.load I32 t9
  let mut n_1 : I32 := t10
  for _ in Fuel.mk fuel do
    let t11 : Ptr ← Ptr.add l_v 1 48
    let t12 : I32 ← Mem.load I32 t11
    let t13 : I32 ← SInt.sub t12 (1 : I32)
    if !(decide (n_1 < t13)) then break
    for _ in Once.mk do
      let t14 : Ptr ← Ptr.add l_v 1 40
      let t15 : Ptr ← Mem.load Ptr t14
      let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt n_1)
      let t17 : Ptr ← Ptr.add l_v 1 40
      let t18 : Ptr ← Mem.load Ptr t17
      let t19 : I32 ← SInt.add n_1 (1 : I32)
      let t20 : Ptr ← Ptr.add t18 8 (SInt.toInt t19)
      let t21 : Ptr ← Mem.load Ptr t20
      Mem.store t16 t21
      let t22 : Ptr ← Ptr.add l_v 1 40
      let t23 : Ptr ← Mem.load Ptr t22
      let t24 : Ptr ← Ptr.add t23 8 (SInt.toInt n_1)
      let t25 : Ptr ← Mem.load Ptr t24
      let t26 : Ptr ← Ptr.add t25 1 8
      Mem.store t26 n_1
    let t27 : I32 := n_1
    let t28 : I32 ← SInt.add t27 1
    n_1 := t28
  let t29 : Ptr ← Ptr.add l_v 1 48
  let t30 : I32 ← Mem.load I32 t29
  let t31 : I32 ← SInt.sub t30 (1 : I32)
  Mem.store t29 t31
  let t32 : Ptr := Ptr.null
  Mem.store e_v t32
  let t33 : Ptr ← Ptr.add e_v 1 8
  let t34 : I32 := (SInt.ofInt 32 (-1))
  Mem.store t33 t34
  Talloc.ta_set_parent e_v Ptr.null
  pure ()

/-- C function `list_drop`, heap.c:69.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def list_drop [Adjacency] (fuel : Nat) (l : Ptr) : M I32 := do
  let mut l_v : Ptr := l
  let t1 : Ptr ← Ptr.add l_v 1 56
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t7 : Bool := true
  if !(!(t2 != Ptr.null)) then
    let t3 : Ptr ← Ptr.add l_v 1 56
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Ptr ← Mem.load Ptr t4
    let t6 : Bool ← Ptr.ne t5 l_v
    t7 := t6
  if t7 then
    return (0 : I32)
  let t8 : Ptr ← Ptr.add l_v 1 56
  let t9 : Ptr ← Mem.load Ptr t8
  let mut e_1 : Ptr := t9
  Heap_c.list_remove fuel l_v e_1
  Talloc.ta_free e_1
  return (1 : I32)

/-- C function `item_copy`, heap.c:80.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def item_copy (fuel : Nat) (e : Ptr) : M Ptr := do
  let cl26 ← Mem.alloca 8 4
  let result : Ptr ← (do
    let mut e_v : Ptr := e
    let t1 : Ptr ← Mem.load Ptr e_v
    let t2 : Ptr ← Talloc.ta_zalloc_size t1 (88 : U64)
    let mut n_1 : Ptr := t2
    let t3 : Ptr ← Mem.load Ptr e_v
    Mem.store n_1 t3
    let t4 : Ptr ← Ptr.add n_1 1 8
    let t5 : Ptr ← Ptr.add e_v 1 8
    let t6 : I32 ← Mem.load I32 t5
    Mem.store t4 t6
    let t7 : Ptr ← Ptr.add n_1 1 32
    let t8 : Ptr ← Ptr.add e_v 1 32
    let t9 : Agg ← Mem.loadAgg t8 16 8
    Mem.storeAgg t7 t9 8
    let t10 : Ptr ← Ptr.add n_1 1 56
    let t11 : Ptr ← Ptr.add e_v 1 56
    let t12 : Nat ← Mem.loadBits t11 0 3
    let t13 : I32 ← SInt.add (UInt.toS 32 (UInt.ofNat 32 t12)) (1 : I32)
    let t14 : U32 := (SInt.toU 32 t13)
    let t15 : Nat ← Mem.storeBits t10 0 3 (UInt.toNat t14)
    let t16 : Ptr ← Ptr.add n_1 1 57
    let t17 : Ptr ← Ptr.add e_v 1 57
    let t18 : Bool ← Mem.load Bool t17
    let t19 : Bool := ((SInt.ofBool 32 (!t18)) != 0)
    Mem.store t16 t19
    let t20 : Ptr ← Ptr.add n_1 1 64
    let t21 : Ptr ← Ptr.add e_v 1 64
    let t22 : F64 ← Mem.load F64 t21
    let t23 : F64 ← F64.ofS (2 : I32)
    let t24 : F64 := (t22 * t23)
    Mem.store t20 t24
    let t25 : Ptr ← Ptr.add n_1 1 72
    Mem.undefine cl26 8
    let t27 : Ptr ← Ptr.add e_v 1 76
    let t28 : I32 ← Mem.load I32 t27
    Mem.store cl26 t28
    let t29 : Ptr ← Ptr.add e_v 1 72
    let t30 : I32 ← Mem.load I32 t29
    let t31 : Ptr ← Ptr.add cl26 1 4
    Mem.store t31 t30
    let t32 : Agg ← Mem.loadAgg cl26 8 4
    Mem.storeAgg t25 t32 4
    let t33 : Ptr ← Ptr.add n_1 1 48
    let t34 : Ptr ← Ptr.add e_v 1 48
    let t35 : Ptr ← Libc.memcpy t33 t34 (8 : U64)
    return n_1
    : M Ptr)
  Mem.popFrame [cl26]
  pure result

/-- C function `item_words`, heap.c:94.
-/
def item_words (fuel : Nat) (e : Ptr) : M I32 := do
  let mut e_v : Ptr := e
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add e_v 1 24
    let t2 : Ptr ← Mem.load Ptr t1
    let mut t7 : Bool := false
    if (t2 != Ptr.null) then
      let t3 : Ptr ← Ptr.add e_v 1 24
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      t7 := (t6 != Ptr.null)
    if !t7 then break
    let t8 : I32 ← SInt.add n_1 (1 : I32)
    n_1 := t8
  return n_1

/-- C function `item_near`, heap.c:103.
-/
def item_near (fuel : Nat) (e : Ptr) (step : I32) : M Ptr := do
  let mut e_v : Ptr := e
  let mut step_v : I32 := step
  let mut t1 : Unit := default
  if ((step_v == (SInt.ofInt 32 (-1))) || (step_v == (1 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_4 Statics.str_2 (SInt.toU 32 (105 : I32)) Statics.str_5
    t1 := ()
  let t2 : Ptr ← Ptr.add e_v 1 8
  let t3 : I32 ← Mem.load I32 t2
  let t4 : I32 ← SInt.add t3 step_v
  let mut n_1 : I32 := t4
  let mut t8 : Bool := false
  if (decide (n_1 ≥ (0 : I32))) then
    let t5 : Ptr ← Mem.load Ptr e_v
    let t6 : Ptr ← Ptr.add t5 1 48
    let t7 : I32 ← Mem.load I32 t6
    t8 := (decide (n_1 < t7))
  let mut t14 : Ptr := default
  if t8 then
    let t9 : Ptr ← Mem.load Ptr e_v
    let t10 : Ptr ← Ptr.add t9 1 40
    let t11 : Ptr ← Mem.load Ptr t10
    let t12 : Ptr ← Ptr.add t11 8 (SInt.toInt n_1)
    let t13 : Ptr ← Mem.load Ptr t12
    t14 := t13
  else
    t14 := Ptr.null
  return t14

/-- C function `ring_read`, heap.c:110.
-/
def ring_read (fuel : Nat) (r : Ptr) : M Ptr := do
  let mut r_v : Ptr := r
  let t1 : Ptr ← Ptr.add r_v 1 16
  let t2 : I32 ← Mem.load I32 t1
  if (!(t2 != 0)) then
    return Ptr.null
  let t3 : Ptr ← Mem.load Ptr r_v
  let t4 : Ptr ← Ptr.add r_v 1 12
  let t5 : I32 ← Mem.load I32 t4
  let t6 : Ptr ← Ptr.add t3 8 (SInt.toInt t5)
  let t7 : Ptr ← Mem.load Ptr t6
  let mut e_1 : Ptr := t7
  let t8 : Ptr ← Ptr.add r_v 1 12
  let t9 : Ptr ← Ptr.add r_v 1 12
  let t10 : I32 ← Mem.load I32 t9
  let t11 : I32 ← SInt.add t10 (1 : I32)
  let t12 : Ptr ← Ptr.add r_v 1 8
  let t13 : I32 ← Mem.load I32 t12
  let t14 : I32 ← SInt.rem t11 t13
  Mem.store t8 t14
  let t15 : Ptr ← Ptr.add r_v 1 16
  let t16 : I32 ← Mem.load I32 t15
  let t17 : I32 ← SInt.sub t16 (1 : I32)
  Mem.store t15 t17
  return e_1

/-- C function `list_say`, heap.c:121.
-/
def list_say [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (l : Ptr) (loud : Bool) : M Unit := do
  let mut l_v : Ptr := l
  let mut loud_v : Bool := loud
  let t1 : I32 ← Ext.pthread_mutex_lock.call l_v
  let mut t4 : Ptr := default
  if ((SInt.ofBool 32 loud_v) != 0) then
    let t2 : Ptr ← Mem.load Ptr Statics.x_stderr
    t4 := t2
  else
    let t3 : Ptr ← Mem.load Ptr Statics.x_stdout
    t4 := t3
  let mut f_1 : Ptr := t4
  let t5 : Ptr ← Ptr.add l_v 1 48
  let t6 : I32 ← Mem.load I32 t5
  let t7 : I32 ← Ext.fprintf.call f_1 Statics.str_8 [(VArg.sint "int" t6)]
  let t8 : Ptr ← Ptr.add l_v 1 64
  let t9 : F32 ← Mem.load F32 t8
  let t10 : F32 ← F32.ofS (1 : I32)
  if (decide (t9 > t10)) then
    let t11 : Ptr ← Mem.load Ptr Statics.x_stdout
    let t12 : U64 ← Ext.fwrite.call Statics.str_9 (SInt.toU 64 (3 : I32)) (SInt.toU 64 (1 : I32)) t11
    pure ()
  let t13 : I32 ← Ext.fflush.call f_1
  let t14 : I32 ← Ext.pthread_mutex_unlock.call l_v
  pure ()

/-- C function `by_index`, heap.c:132.
-/
def by_index (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let mut x_1 : Ptr := a_v
  let mut y_2 : Ptr := b_v
  let t1 : Ptr ← Mem.load Ptr x_1
  let t2 : Ptr ← Ptr.add t1 1 8
  let t3 : I32 ← Mem.load I32 t2
  let t4 : Ptr ← Mem.load Ptr y_2
  let t5 : Ptr ← Ptr.add t4 1 8
  let t6 : I32 ← Mem.load I32 t5
  let t7 : I32 ← SInt.sub t3 t6
  return t7

/-- C function `list_sort`, heap.c:138.
-/
def list_sort [Ext.qsort] (fuel : Nat) (l : Ptr) : M Unit := do
  let mut l_v : Ptr := l
  let t1 : Ptr ← Ptr.add l_v 1 40
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Ptr.add l_v 1 48
  let t4 : I32 ← Mem.load I32 t3
  Ext.qsort.call t2 (SInt.toU 64 t4) (8 : U64) (Ptr.fn "Heap_c.by_index")
  pure ()

/-- C function `points_sum`, heap.c:143.
-/
def points_sum (fuel : Nat) (p : Ptr) (num_p : I32) : M I32 := do
  let mut p_v : Ptr := p
  let mut num_p_v : I32 := num_p
  let mut s_1 : U32 := (SInt.toU 32 (0 : I32))
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_2 < num_p_v)) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add p_v 8 (SInt.toInt n_2)
      let t2 : I32 ← Mem.load I32 t1
      let t3 : Ptr ← Ptr.add p_v 8 (SInt.toInt n_2)
      let t4 : Ptr ← Ptr.add t3 1 4
      let t5 : I32 ← Mem.load I32 t4
      let t6 : U32 := (s_1 + (((SInt.toU 32 t2) * (3 : U32)) + (SInt.toU 32 t5)))
      s_1 := t6
    let t7 : I32 := n_2
    let t8 : I32 ← SInt.add t7 1
    n_2 := t8
  let t9 : U32 ← UInt.rem s_1 (SInt.toU 32 (1000 : I32))
  return (UInt.toS 32 t9)

/-- C function `point_first`, heap.c:152.
-/
def point_first (fuel : Nat) (p : Ptr) (want : I32) : M I32 := do
  let mut p_v : Ptr := p
  let mut want_v : I32 := want
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_1 < (3 : I32))) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add p_v 8 (SInt.toInt n_1)
      let t2 : I32 ← Mem.load I32 t1
      if (t2 == want_v) then
        return n_1
    let t3 : I32 := n_1
    let t4 : I32 ← SInt.add t3 1
    n_1 := t4
  return (SInt.ofInt 32 (-1))

/-- C function `item_forget`, heap.c:162.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def item_forget (fuel : Nat) (ptr : Ptr) : M Unit := do
  let mut ptr_v : Ptr := ptr
  let mut e_1 : Ptr := ptr_v
  let t1 : Ptr ← Ptr.add e_1 1 16
  let t2 : Ptr ← Mem.load Ptr t1
  Talloc.ta_free t2
  let t3 : Ptr ← Ptr.add e_1 1 16
  let t4 : Ptr := Ptr.null
  Mem.store t3 t4
  pure ()

/-- C function `show_size`, heap.c:170.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
-/
def show_size [Ext.ta_asprintf] (fuel : Nat) (x : F64) : M Ptr := do
  let mut x_v : F64 := x
  let t1 : F64 ← F64.ofS (0 : I32)
  let t2 : F64 := (if (decide (x_v < t1)) then (-x_v) else x_v)
  x_v := t2
  let t3 : Ptr ← Ext.ta_asprintf.call Ptr.null Statics.str_10 [(VArg.f64 x_v)]
  return t3

/-- C function `try_once`, heap.c:177.
-/
def try_once [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (lock : Ptr) (done : Ptr) : M I32 := do
  let mut lock_v : Ptr := lock
  let mut done_v : Ptr := done
  let t1 : I32 ← Ext.pthread_mutex_lock.call lock_v
  if (done_v != Ptr.null) then
    return (1 : I32)
  let t2 : I32 ← Ext.pthread_mutex_unlock.call lock_v
  return (0 : I32)

/-- C function `time_spent`, heap.c:187.
-/
def time_spent [Ext.clock_gettime] [Ext.pthread_getcpuclockid] [Ext.pthread_self] (fuel : Nat) (own : Bool) : M I64 := do
  let v_id_1 ← Mem.alloca 4 4
  let ts_2 ← Mem.alloca 16 8
  let result : I64 ← (do
    let mut own_v : Bool := own
    Mem.store v_id_1 (1 : I32)
    Mem.undefine ts_2 16
    let mut t3 : Bool := false
    if ((SInt.ofBool 32 own_v) != 0) then
      let t1 : U64 ← Ext.pthread_self.call
      let t2 : I32 ← Ext.pthread_getcpuclockid.call t1 v_id_1
      t3 := (t2 != (0 : I32))
    if t3 then
      return (SInt.toS 64 (SInt.ofInt 32 (-1)))
    let t4 : I32 ← Mem.load I32 v_id_1
    let t5 : I32 ← Ext.clock_gettime.call t4 ts_2
    if (t5 != (0 : I32)) then
      return (SInt.toS 64 (SInt.ofInt 32 (-1)))
    let t6 : I64 ← Mem.load I64 ts_2
    let t7 : I64 ← SInt.mul (SInt.toS 64 t6) (1000000000 : I64)
    let t8 : Ptr ← Ptr.add ts_2 1 8
    let t9 : I64 ← Mem.load I64 t8
    let t10 : I64 ← SInt.add t7 (SInt.toS 64 t9)
    return t10
    : M I64)
  Mem.popFrame [v_id_1, ts_2]
  pure result

/-- C function `name_thread`, heap.c:198.
-/
def name_thread [Ext.pthread_self] [Ext.pthread_setname_np] (fuel : Nat) (name : Ptr) : M I32 := do
  let mut name_v : Ptr := name
  let t1 : U64 ← Ext.pthread_self.call
  let t2 : I32 ← Ext.pthread_setname_np.call t1 name_v
  return (SInt.ofBool 32 (t2 == (34 : I32)))

/-- C function `home_dir`, heap.c:204.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def home_dir [Ext.getcwd] [Ext.getenv] (fuel : Nat) (v_variable : Ptr) : M Ptr := do
  let mut v_variable_v : Ptr := v_variable
  let t1 : Ptr ← Ext.getenv.call v_variable_v
  let mut dir_1 : Ptr := t1
  let t2 : Ptr ← Talloc.ta_alloc_size Ptr.null (SInt.toU 64 (8 : I32))
  let mut buf_2 : Ptr := t2
  let mut t4 : Bool := true
  if !(dir_1 != Ptr.null) then
    let t3 : Ptr ← Ext.getcwd.call buf_2 (SInt.toU 64 (8 : I32))
    t4 := (!(t3 != Ptr.null))
  if t4 then
    let t5 : Ptr ← Ptr.add buf_2 1 (SInt.toInt (0 : I32))
    let t6 : I8 := (SInt.toS 8 (63 : I32))
    Mem.store t5 t6
  return buf_2

/-- C function `tally_up`, heap.c:219.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def tally_up (fuel : Nat) (t : Ptr) : M I32 := do
  let mut t_v : Ptr := t
  let t1 : Ptr ← Ptr.add t_v 1 4
  let t2 : Bool ← Mem.load Bool t1
  if t2 then
    return (SInt.ofInt 32 (-1))
  let t3 : I32 ← Mem.load I32 t_v
  let t4 : I32 := (SInt.ofInt 32 (t3.toInt + (1 : I32).toInt))
  Mem.store t_v t4
  return t3

/-- C function `tally_spoil`, heap.c:227.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def tally_spoil (fuel : Nat) (t : Ptr) : M I32 := do
  let mut t_v : Ptr := t
  let t1 : I32 ← Mem.load I32 t_v
  let mut count_1 : I32 := t1
  let t2 : Ptr ← Libc.memset t_v (202 : I32) (8 : U64)
  return count_1

/-- C function `list_use`, heap.c:237.
-/
def list_use (fuel : Nat) (l : Ptr) : M Bool := do
  let mut l_v : Ptr := l
  let t1 : Ptr ← Mem.load Ptr Statics.g_Heap_c_in_use
  if (t1 != Ptr.null) then
    return ((0 : I32) != 0)
  Mem.store Statics.g_Heap_c_in_use l_v
  return ((1 : I32) != 0)

/-- C function `box_sum`, heap.c:256.
-/
def box_sum (fuel : Nat) (b : Ptr) : M I32 := do
  let mut b_v : Ptr := b
  let t1 : U32 ← Mem.load U32 b_v
  let mut s_1 : U32 := (if (t1 == (SInt.toU 32 (5 : I32))) then (1000 : U32) else (0 : U32))
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_2 < (3 : I32))) then break
    for _ in Once.mk do
      let t2 : Ptr ← Ptr.add b_v 1 4
      let t3 : Ptr ← Ptr.add t2 4 (SInt.toInt n_2)
      let t4 : I32 ← Mem.load I32 t3
      let t5 : U32 := (s_1 + ((SInt.toU 32 t4) * ((SInt.toU 32 n_2) + (1 : U32))))
      s_1 := t5
    let t6 : I32 := n_2
    let t7 : I32 ← SInt.add t6 1
    n_2 := t7
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t8 : Ptr ← Ptr.add b_v 1 24
    let t9 : I32 ← Mem.load I32 t8
    if !(decide (n_3 < t9)) then break
    for _ in Once.mk do
      let t10 : Ptr ← Ptr.add b_v 1 16
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : Ptr ← Ptr.add t11 8 (SInt.toInt n_3)
      let t13 : I32 ← Mem.load I32 t12
      let t14 : Ptr ← Ptr.add b_v 1 16
      let t15 : Ptr ← Mem.load Ptr t14
      let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt n_3)
      let t17 : Ptr ← Ptr.add t16 1 4
      let t18 : I32 ← Mem.load I32 t17
      let t19 : U32 := (s_1 + ((SInt.toU 32 t13) + ((3 : U32) * (SInt.toU 32 t18))))
      s_1 := t19
    let t20 : I32 := n_3
    let t21 : I32 ← SInt.add t20 1
    n_3 := t21
  let t22 : U32 ← UInt.rem s_1 (SInt.toU 32 (100000 : I32))
  return (UInt.toS 32 t22)

/-- C function `box_paint`, heap.c:266.
-/
def box_paint (fuel : Nat) (b : Ptr) (other : I32) : M U32 := do
  let mut b_v : Ptr := b
  let mut other_v : I32 := other
  let t1 : U32 ← Mem.load U32 b_v
  let mut old_1 : U32 := t1
  let t2 : U32 := (SInt.toU 32 (if (old_1 == (SInt.toU 32 (0 : I32))) then (6 : I32) else (0 : I32)))
  Mem.store b_v t2
  let t3 : Ptr ← Ptr.add b_v 1 4
  let t4 : Ptr ← Ptr.add t3 4 (SInt.toInt (1 : I32))
  Mem.store t4 other_v
  let t5 : Ptr ← Ptr.add b_v 1 28
  let t6 : I32 := (7 : I32)
  Mem.store t5 t6
  return old_1

/-- C function `take_both`, heap.c:276.
-/
def take_both [Adjacency] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : I32 ← Ext.pthread_mutex_lock.call a_v
  let t2 : Bool ← Ptr.eq a_v b_v
  if t2 then
    return (0 : I32)
  let t3 : I32 ← Ext.pthread_mutex_lock.call b_v
  let t4 : I32 ← Ext.pthread_mutex_unlock.call a_v
  return (1 : I32)

end Fix.Heap_c
