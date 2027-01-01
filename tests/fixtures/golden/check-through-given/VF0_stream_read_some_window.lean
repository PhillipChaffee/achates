import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.VF0_stream_read_some_window

def heap : Heap := #[
]

def rd0 : H I64 := do
  sint 64

def rd1 : H Ptr := do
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

def rd2 : H Agg := do
  let mut a := Agg'.zero 16
  a := Agg'.put a 0 (← rd0)
  a := Agg'.put a 8 (← rd1)
  pure a

def rd3 : H Ptr := do
  match ← tok with
  | "N" => pure Ptr.null
  | kind => do
    let s ← object 72
    if kind == "P" then
      let a ← rd2
      let p ← (Talloc.ta_zalloc_size s (UInt.ofNat 64 16) : M Ptr)
      (Mem.storeBytes p a.bytes : M Unit)
      setVal s 32 p
      setVal s 0 (Ptr.fn "Window_c.window_fill")
      setVal s 8 (Ptr.fn "Window_c.window_size")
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

def ob4 (v : I64) : H String := do
  pure (toString v)

def ob5 (v : Ptr) : H String := do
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

def ob6 (v : Agg) : H String := do
  observe do
    let mut out := "{"
    out := out ++ (← ob4 (← (liftExcept (Agg.get I64 v 0) : M I64)))
    out := out ++ "," ++ (← ob5 (← (liftExcept (Agg.get Ptr v 8) : M Ptr)))
    pure (out ++ "}")

def ob7 (v : Ptr) : H String := do
  if v == Ptr.null then return "null"
  if !(← alive v) then return "stream(freed)"
  let mut out := "stream("
  out := out ++ " fill_buffer=" ++ (← obsWired v 0 (Ptr.fn "Window_c.window_fill"))
  out := out ++ " get_size=" ++ (← obsWired v 8 (Ptr.fn "Window_c.window_size"))
  out := out ++ " pos=" ++ (← obsVal I64 v 16)
  out := out ++ " eof=" ++ (← obsVal I32 v 24)
  out := out ++ " priv=" ++ (← obsPrivAs v 32 16 8 ob6)
  out := out ++ " log=" ++ (← obsFixed v 40 Models.nullLog)
  out := out ++ " buf_start=" ++ (← obsVal U32 v 48)
  out := out ++ " buf_cur=" ++ (← obsVal U32 v 52)
  out := out ++ " buf_end=" ++ (← obsVal U32 v 56)
  out := out ++ " buffer_mask=" ++ (← obsVal U32 v 60)
  out := out ++ " buffer=" ++ (← obsOwned v 64)
  pure (out ++ ")")

def rd8 : H Ptr := do
  pure (← buffer false false).1

def rd9 : H I32 := do
  sint 32

def ob10 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd3
  let a1 ← rd8
  let a2 ← rd9
  match ← call (Fix.Reader_c.stream_read_some 100000 a0 a1 a2) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob10 r)
    out := out ++ " a0=" ++ (← ob7 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.VF0_stream_read_some_window
