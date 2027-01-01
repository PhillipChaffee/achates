import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F12_scan_into

def heap : Heap := #[
]

def rd0 : H Ptr := do
  cstr

def rd1 : H Ptr := do
  match ← fmtIndex with
  | 0 => do
    let p ← fmtString [37, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 1 => do
    let p ← fmtString [37, 117]
    let x0 ← slot "unsigned int" 4
    setVargs [x0]
    pure p
  | 2 => do
    let p ← fmtString [37, 120]
    let x0 ← slot "unsigned int" 4
    setVargs [x0]
    pure p
  | 3 => do
    let p ← fmtString [37, 88]
    let x0 ← slot "unsigned int" 4
    setVargs [x0]
    pure p
  | 4 => do
    let p ← fmtString [37, 111]
    let x0 ← slot "unsigned int" 4
    setVargs [x0]
    pure p
  | 5 => do
    let p ← fmtString [37, 105]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 6 => do
    let p ← fmtString [37, 108, 100]
    let x0 ← slot "long" 8
    setVargs [x0]
    pure p
  | 7 => do
    let p ← fmtString [37, 108, 117]
    let x0 ← slot "unsigned long" 8
    setVargs [x0]
    pure p
  | 8 => do
    let p ← fmtString [37, 108, 108, 100]
    let x0 ← slot "long long" 8
    setVargs [x0]
    pure p
  | 9 => do
    let p ← fmtString [37, 108, 108, 120]
    let x0 ← slot "unsigned long long" 8
    setVargs [x0]
    pure p
  | 10 => do
    let p ← fmtString [37, 104, 100]
    let x0 ← slot "short" 2
    setVargs [x0]
    pure p
  | 11 => do
    let p ← fmtString [37, 104, 117]
    let x0 ← slot "unsigned short" 2
    setVargs [x0]
    pure p
  | 12 => do
    let p ← fmtString [37, 104, 104, 100]
    let x0 ← slot "signed char" 1
    setVargs [x0]
    pure p
  | 13 => do
    let p ← fmtString [37, 104, 104, 117]
    let x0 ← slot "unsigned char" 1
    setVargs [x0]
    pure p
  | 14 => do
    let p ← fmtString [37, 122, 117]
    let x0 ← slot "unsigned long" 8
    setVargs [x0]
    pure p
  | 15 => do
    let p ← fmtString [37, 106, 100]
    let x0 ← slot "long" 8
    setVargs [x0]
    pure p
  | 16 => do
    let p ← fmtString [37, 100, 37, 110]
    let x0 ← slot "int" 4
    let x1 ← slot "int" 4
    setVargs [x0, x1]
    pure p
  | 17 => do
    let p ← fmtString [37, 117, 58, 37, 117, 37, 110]
    let x0 ← slot "unsigned int" 4
    let x1 ← slot "unsigned int" 4
    let x2 ← slot "int" 4
    setVargs [x0, x1, x2]
    pure p
  | 18 => do
    let p ← fmtString [37, 117, 58, 37, 117, 58, 37, 117, 37, 110]
    let x0 ← slot "unsigned int" 4
    let x1 ← slot "unsigned int" 4
    let x2 ← slot "unsigned int" 4
    let x3 ← slot "int" 4
    setVargs [x0, x1, x2, x3]
    pure p
  | 19 => do
    let p ← fmtString [37, 120, 46, 37, 117]
    let x0 ← slot "unsigned int" 4
    let x1 ← slot "unsigned int" 4
    setVargs [x0, x1]
    pure p
  | 20 => do
    let p ← fmtString [37, 51, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 21 => do
    let p ← fmtString [37, 50, 120, 37, 100]
    let x0 ← slot "unsigned int" 4
    let x1 ← slot "int" 4
    setVargs [x0, x1]
    pure p
  | 22 => do
    let p ← fmtString [37, 100, 32, 37, 100]
    let x0 ← slot "int" 4
    let x1 ← slot "int" 4
    setVargs [x0, x1]
    pure p
  | 23 => do
    let p ← fmtString [32, 37, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 24 => do
    let p ← fmtString [37, 100, 44, 37, 100, 44, 37, 100]
    let x0 ← slot "int" 4
    let x1 ← slot "int" 4
    let x2 ← slot "int" 4
    setVargs [x0, x1, x2]
    pure p
  | 25 => do
    let p ← fmtString [97, 98, 99, 37, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 26 => do
    let p ← fmtString [37, 37, 37, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 27 => do
    let p ← fmtString [37, 42, 100, 32, 37, 100]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 28 => do
    let p ← fmtString [37, 99]
    let x0 ← slot "char" 1
    setVargs [x0]
    pure p
  | 29 => do
    let p ← fmtString [37, 100, 37, 99]
    let x0 ← slot "int" 4
    let x1 ← slot "char" 1
    setVargs [x0, x1]
    pure p
  | 30 => do
    let p ← fmtString [37, 55, 115]
    let x0 ← slot "char" 8
    setVargs [x0]
    pure p
  | 31 => do
    let p ← fmtString [37, 55, 115, 37, 110]
    let x0 ← slot "char" 8
    let x1 ← slot "int" 4
    setVargs [x0, x1]
    pure p
  | 32 => do
    let p ← fmtString [37, 51, 115, 37, 51, 115]
    let x0 ← slot "char" 4
    let x1 ← slot "char" 4
    setVargs [x0, x1]
    pure p
  | 33 => do
    let p ← fmtString [37, 110]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 34 => do
    let p ← fmtString []
    setVargs []
    pure p
  | 35 => do
    let p ← fmtString [120, 37, 110]
    let x0 ← slot "int" 4
    setVargs [x0]
    pure p
  | 36 => do
    let p ← fmtString [37, 49, 48, 100, 37, 110]
    let x0 ← slot "int" 4
    let x1 ← slot "int" 4
    setVargs [x0, x1]
    pure p
  | _ => bad "format index"

def ob2 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd1
  let va := (← get).vargs
  match ← call (Fix.Check_c.scan_into 100000 a0 a1 va) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob2 r)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F12_scan_into
