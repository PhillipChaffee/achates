import Fix
import AchatesCheck
import Check.F0_bs_fill_buffer
import Check.F1_bs_get_size
import Check.F2_stream_bstr_open2
import Check.F3_stream_read_some
import Check.F4_window_first
import Check.F5_joined_size
import Check.F6_state_of
import Check.F7_drop_or_close
import Check.F8_fill_bytes
import Check.F9_has_cancel
import Check.F10_through_outside
import Check.F11_two
import Check.F13_calls_refused

/-! Written by `achates check`; do not edit. -/

open Achates AchatesCheck

def pick (name : String) : Option (List (H String)) :=
  match name with
  | "F0_bs_fill_buffer" => some [Check.F0_bs_fill_buffer.run]
  | "F1_bs_get_size" => some [Check.F1_bs_get_size.run]
  | "F2_stream_bstr_open2" => some [Check.F2_stream_bstr_open2.run]
  | "F3_stream_read_some" => some [Check.F3_stream_read_some.run]
  | "F4_window_first" => some [Check.F4_window_first.run]
  | "F5_joined_size" => some [Check.F5_joined_size.run]
  | "F6_state_of" => some [Check.F6_state_of.run]
  | "F7_drop_or_close" => some [Check.F7_drop_or_close.run]
  | "F8_fill_bytes" => some [Check.F8_fill_bytes.run]
  | "F9_has_cancel" => some [Check.F9_has_cancel.run]
  | "F10_through_outside" => some [Check.F10_through_outside.run]
  | "F11_two" => some [Check.F11_two.run]
  | "F13_calls_refused" => some [Check.F13_calls_refused.run]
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
