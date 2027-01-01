import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F1_stream_bstr_open2

def heap : Heap := #[
]

def rd0 : H Ptr := do
  match ← tok with
  | "N" => pure Ptr.null
  | kind => do
    let s ← object 72
    if kind == "B" then
      let data ← bstr true
      discard (Fix.Reader_c.stream_bstr_open2 100000 s Ptr.null data : M I32)
    else if kind != "Z" then bad s!"`{kind}` is not a stream"
    opened s 32 kind
    setVal s 16 (← sint 64)
    setVal s 24 (← sint 32)
    setVal s 40 Models.nullLog
    setVal s 48 (← uint 32)
    setVal s 52 (← uint 32)
    setVal s 56 (← uint 32)
    setVal s 60 (← uint 32)
    setOwned s 64
    pure s

def ob1 (v : Ptr) : H String := do
  if v == Ptr.null then return "null"
  if !(← alive v) then return "stream(freed)"
  let mut out := "stream("
  out := out ++ " fill_buffer=" ++ (← obsFn v 0)
  out := out ++ " get_size=" ++ (← obsFn v 8)
  out := out ++ " pos=" ++ (← obsVal I64 v 16)
  out := out ++ " eof=" ++ (← obsVal I32 v 24)
  out := out ++ " priv=" ++ (← obsPriv v 32)
  out := out ++ " log=" ++ (← obsFixed v 40 Models.nullLog)
  out := out ++ " buf_start=" ++ (← obsVal U32 v 48)
  out := out ++ " buf_cur=" ++ (← obsVal U32 v 52)
  out := out ++ " buf_end=" ++ (← obsVal U32 v 56)
  out := out ++ " buffer_mask=" ++ (← obsVal U32 v 60)
  out := out ++ " buffer=" ++ (← obsOwned v 64)
  pure (out ++ ")")

def rd2 : H Ptr := do
  pure (← buffer false false).1

def rd3 : H Agg := do
  bstr true

def ob4 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd0
  let a1 ← rd2
  let a2 ← rd3
  match ← call (Fix.Reader_c.stream_bstr_open2 100000 a0 a1 a2) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob4 r)
    out := out ++ " a0=" ++ (← ob1 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F1_stream_bstr_open2
