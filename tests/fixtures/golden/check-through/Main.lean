import Fix
import AchatesCheck
import Check.F0_bs_fill_buffer
import Check.F1_stream_bstr_open2
import Check.F2_stream_read_some
import Check.F3_stream_size
import Check.F4_window_fill
import Check.F5_window_size
import Check.F6_window_open
import Check.VF0_stream_read_some_window
import Check.VF1_stream_size_window

/-! Written by `achates check`; do not edit. -/

open Achates AchatesCheck

def pick (name : String) : Option (List (H String)) :=
  match name with
  | "F0_bs_fill_buffer" => some [Check.F0_bs_fill_buffer.run]
  | "F1_stream_bstr_open2" => some [Check.F1_stream_bstr_open2.run]
  | "F2_stream_read_some" => some [Check.F2_stream_read_some.run]
  | "F3_stream_size" => some [Check.F3_stream_size.run]
  | "F4_window_fill" => some [Check.F4_window_fill.run]
  | "F5_window_size" => some [Check.F5_window_size.run]
  | "F6_window_open" => some [Check.F6_window_open.run]
  | "VF0_stream_read_some_window" => some [Check.VF0_stream_read_some_window.run]
  | "VF1_stream_size_window" => some [Check.VF1_stream_size_window.run]
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | do
    IO.eprintln "usage: check FUNCTION INPUTS"
    return 2
  let some body := pick name | do
    IO.eprintln s!"no function {name}"
    return 2
  let m0 ← match (Fix.Statics.init.run {}) with
    | .ok (_, m) => pure m
    | .error e => do
      IO.eprintln s!"static initialisation failed: {renderErr e}"
      return 2
  let out ← IO.getStdout
  for line in ← IO.FS.lines path do
    let toks := (line.splitOn " ").filter (· != "")
    match toks with
    | idx :: rest =>
      out.putStrLn s!"{idx} {runAnswers m0 rest.toArray body}"
      out.flush
    | [] => pure ()
  return 0
