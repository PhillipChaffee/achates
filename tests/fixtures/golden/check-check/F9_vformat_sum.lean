import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F9_vformat_sum

def heap : Heap := #[
]

def rd0 : H Ptr := do
  match ← fmtIndex with
  | 0 => do
    let p ← fmtString [37, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 1 => do
    let p ← fmtString [37, 105]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 2 => do
    let p ← fmtString [37, 53, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 3 => do
    let p ← fmtString [37, 45, 53, 100, 124]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 4 => do
    let p ← fmtString [37, 48, 53, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 5 => do
    let p ← fmtString [37, 43, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 6 => do
    let p ← fmtString [37, 32, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 7 => do
    let p ← fmtString [37, 46, 51, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 8 => do
    let p ← fmtString [37, 46, 48, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 9 => do
    let p ← fmtString [37, 104, 104, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 10 => do
    let p ← fmtString [37, 104, 100]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 11 => do
    let p ← fmtString [37, 108, 100]
    let x0 ← sint 64
    setVargs [(VArg.sint "long" x0)]
    pure p
  | 12 => do
    let p ← fmtString [37, 108, 108, 100]
    let x0 ← sint 64
    setVargs [(VArg.sint "long long" x0)]
    pure p
  | 13 => do
    let p ← fmtString [37, 117]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 14 => do
    let p ← fmtString [37, 108, 117]
    let x0 ← uint 64
    setVargs [(VArg.uint "long" x0)]
    pure p
  | 15 => do
    let p ← fmtString [37, 108, 108, 117]
    let x0 ← uint 64
    setVargs [(VArg.uint "long long" x0)]
    pure p
  | 16 => do
    let p ← fmtString [37, 122, 117]
    let x0 ← uint 64
    setVargs [(VArg.uint "long" x0)]
    pure p
  | 17 => do
    let p ← fmtString [37, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 18 => do
    let p ← fmtString [37, 88]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 19 => do
    let p ← fmtString [37, 35, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 20 => do
    let p ← fmtString [37, 48, 56, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 21 => do
    let p ← fmtString [37, 111]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 22 => do
    let p ← fmtString [37, 35, 111]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 23 => do
    let p ← fmtString [37, 48, 50, 88]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 24 => do
    let p ← fmtString [92, 117, 37, 48, 52, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 25 => do
    let p ← fmtString [37, 104, 104, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 26 => do
    let p ← fmtString [37, 104, 120]
    let x0 ← uint 32
    setVargs [(VArg.uint "int" x0)]
    pure p
  | 27 => do
    let p ← fmtString [37, 99]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 28 => do
    let p ← fmtString [92, 37, 99]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 29 => do
    let p ← fmtString [37, 51, 99, 124]
    let x0 ← sint 32
    setVargs [(VArg.sint "int" x0)]
    pure p
  | 30 => do
    let p ← fmtString [37, 115]
    let x0 ← cstr
    setVargs [(VArg.ptr "char" x0)]
    pure p
  | 31 => do
    let p ← fmtString [37, 46, 51, 115]
    let x0 ← cstr
    setVargs [(VArg.ptr "char" x0)]
    pure p
  | 32 => do
    let p ← fmtString [37, 56, 115, 124]
    let x0 ← cstr
    setVargs [(VArg.ptr "char" x0)]
    pure p
  | 33 => do
    let p ← fmtString [37, 45, 56, 115, 124]
    let x0 ← cstr
    setVargs [(VArg.ptr "char" x0)]
    pure p
  | 34 => do
    let p ← fmtString [37, 115, 37, 115]
    let x0 ← cstr
    let x1 ← cstr
    setVargs [(VArg.ptr "char" x0), (VArg.ptr "char" x1)]
    pure p
  | 35 => do
    let p ← fmtString [37, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 36 => do
    let p ← fmtString [37, 46, 50, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 37 => do
    let p ← fmtString [37, 46, 48, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 38 => do
    let p ← fmtString [37, 35, 46, 48, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 39 => do
    let p ← fmtString [37, 49, 48, 46, 51, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 40 => do
    let p ← fmtString [37, 45, 43, 49, 50, 46, 52, 102, 124]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 41 => do
    let p ← fmtString [37, 48, 49, 48, 46, 50, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 42 => do
    let p ← fmtString [37, 70]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 43 => do
    let p ← fmtString [37, 46, 49, 55, 102]
    let x0 ← f64
    setVargs [(VArg.f64 x0)]
    pure p
  | 44 => do
    let p ← fmtString [37, 115, 37, 102, 37, 115]
    let x0 ← cstr
    let x1 ← f64
    let x2 ← cstr
    setVargs [(VArg.ptr "char" x0), (VArg.f64 x1), (VArg.ptr "char" x2)]
    pure p
  | 45 => do
    let p ← fmtString [37, 42, 100]
    let x0 ← sint 32
    let x1 ← sint 32
    setVargs [(VArg.sint "int" x0), (VArg.sint "int" x1)]
    pure p
  | 46 => do
    let p ← fmtString [37, 45, 42, 100, 124]
    let x0 ← sint 32
    let x1 ← sint 32
    setVargs [(VArg.sint "int" x0), (VArg.sint "int" x1)]
    pure p
  | 47 => do
    let p ← fmtString [37, 46, 42, 100]
    let x0 ← sint 32
    let x1 ← sint 32
    setVargs [(VArg.sint "int" x0), (VArg.sint "int" x1)]
    pure p
  | 48 => do
    let p ← fmtString [37, 42, 46, 42, 115, 124]
    let x0 ← sint 32
    let x1 ← sint 32
    let x2 ← cstr
    setVargs [(VArg.sint "int" x0), (VArg.sint "int" x1), (VArg.ptr "char" x2)]
    pure p
  | 49 => do
    let p ← fmtString [37, 37]
    setVargs []
    pure p
  | 50 => do
    let p ← fmtString []
    setVargs []
    pure p
  | 51 => do
    let p ← fmtString [112, 108, 97, 105, 110, 32, 116, 101, 120, 116]
    setVargs []
    pure p
  | 52 => do
    let p ← fmtString [97, 37, 100, 98, 37, 115, 99, 37, 102, 100]
    let x0 ← sint 32
    let x1 ← cstr
    let x2 ← f64
    setVargs [(VArg.sint "int" x0), (VArg.ptr "char" x1), (VArg.f64 x2)]
    pure p
  | 53 => do
    let p ← fmtString [37, 100, 32, 37, 117, 32, 37, 120, 32, 37, 99, 32, 37, 115, 32, 37, 102]
    let x0 ← sint 32
    let x1 ← uint 32
    let x2 ← uint 32
    let x3 ← sint 32
    let x4 ← cstr
    let x5 ← f64
    setVargs [(VArg.sint "int" x0), (VArg.uint "int" x1), (VArg.uint "int" x2), (VArg.sint "int" x3), (VArg.ptr "char" x4), (VArg.f64 x5)]
    pure p
  | _ => bad "format index"

def rd1 : H Ptr := do
  vaList

def ob2 (v : U32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  match ← call (Fix.Check_c.vformat_sum 100000 a0 a1) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F9_vformat_sum
