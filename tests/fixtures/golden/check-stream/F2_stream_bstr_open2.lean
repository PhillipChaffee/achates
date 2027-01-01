import Fix
import AchatesCheck
import Check.Instances

/-! Written by `achates check`; do not edit. -/

set_option linter.unusedVariables false

open Achates AchatesCheck

namespace Check.F2_stream_bstr_open2

def heap : Heap := #[
]

def rd0 : H I64 := do
  sint 64

def rd1 : H Ptr := do
  match ← tok with
  | "N" => pure Ptr.null
  | kind => do
    let s ← object 104
    if kind == "B" then
      let data ← bstr true
      discard (Fix.Stream_c.stream_bstr_open2 100000 s Ptr.null data : M I32)
    else if kind != "Z" then bad s!"`{kind}` is not a stream"
    opened s 32 kind
    setVal s 16 (← sint 64)
    setVal s 24 (← sint 32)
    setVal s 40 (← cstr)
    setBits s 48 0 1
    setBits s 48 1 1
    setBits s 48 2 3
    setVal s 56 Models.nullLog
    setVal s 72 (← sint 32)
    setVal s 76 (← uint 32)
    setVal s 80 (← uint 32)
    setVal s 84 (← uint 32)
    setVal s 88 (← uint 32)
    setOwned s 96
    pure s

def rd2 : H Ptr := do
  match ← tok with
  | "N" => pure Ptr.null
  | kind => do
    let s ← object 104
    if kind == "B" then
      let data ← bstr true
      discard (Fix.Stream_c.stream_bstr_open2 100000 s Ptr.null data : M I32)
    else if kind != "Z" then bad s!"`{kind}` is not a stream"
    opened s 32 kind
    setVal s 16 (← sint 64)
    setVal s 24 (← sint 32)
    setVal s 40 (← cstr)
    setBits s 48 0 1
    setBits s 48 1 1
    setBits s 48 2 3
    setVal s 56 Models.nullLog
    setVal s 72 (← sint 32)
    setVal s 76 (← uint 32)
    setVal s 80 (← uint 32)
    setVal s 84 (← uint 32)
    setVal s 88 (← uint 32)
    setOwned s 96
    pure s

def rd3 : H Ptr := do
  ptrList rd2

def rd4 : H I32 := do
  sint 32

def rd5 : H Ptr := do
  cstr

def rd6 : H Ptr := do
  pure Ptr.null

def rd7 : H Agg := do
  let mut a := Agg'.zero 48
  a := Agg'.put a 0 (← rd0)
  a := Agg'.put a 8 (← rd1)
  a := Agg'.put a 16 (← rd3)
  a := Agg'.put a 24 (← rd4)
  a := Agg'.put a 32 (← rd5)
  a := Agg'.put a 40 (← rd6)
  pure a

def rd8 : H Ptr := do
  match ← tok with
  | "N" => pure Ptr.null
  | kind => do
    let s ← object 104
    if kind == "P" then
      let a ← rd7
      let p ← (Talloc.ta_zalloc_size s (UInt.ofNat 64 48) : M Ptr)
      (Mem.storeBytes p a.bytes : M Unit)
      setVal s 32 p
      setVal s 0 (Ptr.fn "Stream_c.bs_fill_buffer")
      setVal s 8 (Ptr.fn "Stream_c.bs_get_size")
    else if kind != "Z" then bad s!"`{kind}` is not a stream"
    opened s 32 kind
    setVal s 16 (← sint 64)
    setVal s 24 (← sint 32)
    setVal s 40 (← cstr)
    setBits s 48 0 1
    setBits s 48 1 1
    setBits s 48 2 3
    setVal s 56 Models.nullLog
    setVal s 72 (← sint 32)
    setVal s 76 (← uint 32)
    setVal s 80 (← uint 32)
    setVal s 84 (← uint 32)
    setVal s 88 (← uint 32)
    setOwned s 96
    pure s

def ob9 (v : I64) : H String := do
  pure (toString v)

def ob10 (v : Ptr) : H String := do
  if v == Ptr.null then return "null"
  if !(← alive v) then return "stream(freed)"
  let mut out := "stream("
  out := out ++ " fill_buffer=" ++ (← obsFn v 0)
  out := out ++ " get_size=" ++ (← obsFn v 8)
  out := out ++ " pos=" ++ (← obsVal I64 v 16)
  out := out ++ " eof=" ++ (← obsVal I32 v 24)
  out := out ++ " priv=" ++ (← obsPriv v 32)
  out := out ++ " url=" ++ (← obsStr v 40)
  out := out ++ " seekable=" ++ (← obsBits v 48 0 1)
  out := out ++ " fast_skip=" ++ (← obsBits v 48 1 1)
  out := out ++ " kind=" ++ (← obsBits v 48 2 3)
  out := out ++ " log=" ++ (← obsFixed v 56 Models.nullLog)
  out := out ++ " cancel=" ++ (← obsFixed v 64 Ptr.null)
  out := out ++ " requested_buffer_size=" ++ (← obsVal I32 v 72)
  out := out ++ " buf_start=" ++ (← obsVal U32 v 76)
  out := out ++ " buf_cur=" ++ (← obsVal U32 v 80)
  out := out ++ " buf_end=" ++ (← obsVal U32 v 84)
  out := out ++ " buffer_mask=" ++ (← obsVal U32 v 88)
  out := out ++ " buffer=" ++ (← obsOwned v 96)
  pure (out ++ ")")

def ob11 (v : Ptr) : H String := do
  if v == Ptr.null then return "null"
  if !(← alive v) then return "stream(freed)"
  let mut out := "stream("
  out := out ++ " fill_buffer=" ++ (← obsFn v 0)
  out := out ++ " get_size=" ++ (← obsFn v 8)
  out := out ++ " pos=" ++ (← obsVal I64 v 16)
  out := out ++ " eof=" ++ (← obsVal I32 v 24)
  out := out ++ " priv=" ++ (← obsPriv v 32)
  out := out ++ " url=" ++ (← obsStr v 40)
  out := out ++ " seekable=" ++ (← obsBits v 48 0 1)
  out := out ++ " fast_skip=" ++ (← obsBits v 48 1 1)
  out := out ++ " kind=" ++ (← obsBits v 48 2 3)
  out := out ++ " log=" ++ (← obsFixed v 56 Models.nullLog)
  out := out ++ " cancel=" ++ (← obsFixed v 64 Ptr.null)
  out := out ++ " requested_buffer_size=" ++ (← obsVal I32 v 72)
  out := out ++ " buf_start=" ++ (← obsVal U32 v 76)
  out := out ++ " buf_cur=" ++ (← obsVal U32 v 80)
  out := out ++ " buf_end=" ++ (← obsVal U32 v 84)
  out := out ++ " buffer_mask=" ++ (← obsVal U32 v 88)
  out := out ++ " buffer=" ++ (← obsOwned v 96)
  pure (out ++ ")")

def ob12 (v : Ptr) : H String := do
  obsList v ob11

def ob13 (v : I32) : H String := do
  pure (toString v)

def ob14 (v : Ptr) : H String := do
  obsCStr v

def ob15 (v : Ptr) : H String := do
  obsPtr v

def ob16 (v : Agg) : H String := do
  observe do
    let mut out := "{"
    out := out ++ (← ob9 (← (liftExcept (Agg.get I64 v 0) : M I64)))
    out := out ++ "," ++ (← ob10 (← (liftExcept (Agg.get Ptr v 8) : M Ptr)))
    out := out ++ "," ++ (← ob12 (← (liftExcept (Agg.get Ptr v 16) : M Ptr)))
    out := out ++ "," ++ (← ob13 (← (liftExcept (Agg.get I32 v 24) : M I32)))
    out := out ++ "," ++ (← ob14 (← (liftExcept (Agg.get Ptr v 32) : M Ptr)))
    out := out ++ "," ++ (← ob15 (← (liftExcept (Agg.get Ptr v 40) : M Ptr)))
    pure (out ++ "}")

def ob17 (v : Ptr) : H String := do
  if v == Ptr.null then return "null"
  if !(← alive v) then return "stream(freed)"
  let mut out := "stream("
  out := out ++ " fill_buffer=" ++ (← obsWired v 0 (Ptr.fn "Stream_c.bs_fill_buffer"))
  out := out ++ " get_size=" ++ (← obsWired v 8 (Ptr.fn "Stream_c.bs_get_size"))
  out := out ++ " pos=" ++ (← obsVal I64 v 16)
  out := out ++ " eof=" ++ (← obsVal I32 v 24)
  out := out ++ " priv=" ++ (← obsPrivAs v 32 48 8 ob16)
  out := out ++ " url=" ++ (← obsStr v 40)
  out := out ++ " seekable=" ++ (← obsBits v 48 0 1)
  out := out ++ " fast_skip=" ++ (← obsBits v 48 1 1)
  out := out ++ " kind=" ++ (← obsBits v 48 2 3)
  out := out ++ " log=" ++ (← obsFixed v 56 Models.nullLog)
  out := out ++ " cancel=" ++ (← obsFixed v 64 Ptr.null)
  out := out ++ " requested_buffer_size=" ++ (← obsVal I32 v 72)
  out := out ++ " buf_start=" ++ (← obsVal U32 v 76)
  out := out ++ " buf_cur=" ++ (← obsVal U32 v 80)
  out := out ++ " buf_end=" ++ (← obsVal U32 v 84)
  out := out ++ " buffer_mask=" ++ (← obsVal U32 v 88)
  out := out ++ " buffer=" ++ (← obsOwned v 96)
  pure (out ++ ")")

def rd18 : H Ptr := do
  pure (← buffer false false).1

def rd19 : H Agg := do
  bstr true

def ob20 (v : I32) : H String := do
  pure (toString v)

def run : H String := do
  let a0 ← rd8
  let a1 ← rd18
  let a2 ← rd19
  match ← call (Fix.Stream_c.stream_bstr_open2 100000 a0 a1 a2) with
  | .error e => pure (renderErr e)
  | .ok r =>
    let mut out := "ok"
    out := out ++ " ret=" ++ (← ob20 r)
    out := out ++ " a0=" ++ (← ob17 a0)
    out := out ++ (← obsInputs)
    out := out ++ (← obsSlots)
    pure out

end Check.F2_stream_bstr_open2
