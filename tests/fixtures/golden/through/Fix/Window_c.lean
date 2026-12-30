import Achates
import Fix.Statics
import Fix.Externals
import Fix.Reader_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Window_c

/-- C function `window_fill`, window.c:11.
-/
def window_fill [Ext.Window_c_window_fill] [Ext.«int(*)(struct_stream*,void*,int)»] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add s_v 1 16
  let t4 : I64 ← Mem.load I64 t3
  let mut t6 : Bool := true
  if !(decide (t4 < (SInt.toS 64 (0 : I32)))) then
    let t5 : I64 ← Mem.load I64 p_1
    t6 := (decide (t5 < (SInt.toS 64 (0 : I32))))
  let mut t11 : Bool := true
  if !t6 then
    let t7 : Ptr ← Ptr.add s_v 1 16
    let t8 : I64 ← Mem.load I64 t7
    let t9 : I64 ← Mem.load I64 p_1
    let t10 : I64 ← SInt.sub (9223372036854775807 : I64) t9
    t11 := (decide (t8 > t10))
  if t11 then
    return (SInt.ofInt 32 (-1))
  let t12 : Ptr ← Ptr.add p_1 1 8
  let t13 : Ptr ← Mem.load Ptr t12
  let t14 : Ptr ← Ptr.add t13 1 16
  let t15 : Ptr ← Ptr.add s_v 1 16
  let t16 : I64 ← Mem.load I64 t15
  let t17 : I64 ← Mem.load I64 p_1
  let t18 : I64 ← SInt.add t16 t17
  Mem.store t14 t18
  let t19 : Ptr ← Ptr.add p_1 1 8
  let t20 : Ptr ← Mem.load Ptr t19
  let t21 : I32 ← Reader_c.stream_read_some fuel t20 buffer_v len_v
  return t21

/-- C function `window_size`, window.c:20.
-/
def window_size [Ext.Window_c_window_size] [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 8
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : I64 ← Reader_c.stream_size fuel t4
  let mut n_2 : I64 := t5
  let t6 : I64 ← Mem.load I64 p_1
  let mut t9 : I64 := default
  if (decide (n_2 < t6)) then
    t9 := (SInt.toS 64 (0 : I32))
  else
    let t7 : I64 ← Mem.load I64 p_1
    let t8 : I64 ← SInt.sub n_2 t7
    t9 := t8
  return t9

/-- C function `window_open`, window.c:27.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def window_open (fuel : Nat) (s : Ptr) (inner : Ptr) (skip : I64) : M Unit := do
  let mut s_v : Ptr := s
  let mut inner_v : Ptr := inner
  let mut skip_v : I64 := skip
  let t1 : Ptr ← Talloc.ta_zalloc_size s_v (16 : U64)
  let mut p_1 : Ptr := t1
  Mem.store p_1 skip_v
  let t2 : Ptr ← Ptr.add p_1 1 8
  Mem.store t2 inner_v
  let t3 : Ptr ← Ptr.add s_v 1 32
  Mem.store t3 p_1
  let t4 : Ptr := (Ptr.fn "Window_c.window_fill")
  Mem.store s_v t4
  let t5 : Ptr ← Ptr.add s_v 1 8
  let t6 : Ptr := (Ptr.fn "Window_c.window_size")
  Mem.store t5 t6
  pure ()

end Fix.Window_c
