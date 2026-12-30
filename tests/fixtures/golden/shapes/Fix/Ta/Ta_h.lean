import Achates
import Fix.Statics
import Fix.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Ta.Ta_h

/-- C function `ta_alloc_size`, ./ta/ta.h:7.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def ta_alloc_size (fuel : Nat) (ctx : Ptr) (size : U64) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let mut size_v : U64 := size
  let t1 : Ptr ← Libc.malloc (if (size_v != 0) then size_v else (SInt.toU 64 (1 : I32)))
  return t1

/-- C function `ta_strdup`, ./ta/ta.h:15.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
-/
def ta_strdup [Ext.strcpy] (fuel : Nat) (ctx : Ptr) (s : Ptr) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let mut s_v : Ptr := s
  let t1 : U64 ← Libc.strlen s_v
  let t2 : Ptr ← Ta.Ta_h.ta_alloc_size fuel ctx_v (t1 + (SInt.toU 64 (1 : I32)))
  let mut p_1 : Ptr := t2
  let mut t4 : Ptr := default
  if (p_1 != Ptr.null) then
    let t3 : Ptr ← Ext.strcpy.call p_1 s_v
    t4 := t3
  else
    t4 := Ptr.null
  return t4

end Fix.Ta.Ta_h
