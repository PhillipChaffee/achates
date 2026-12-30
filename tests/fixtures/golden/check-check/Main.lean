import Fix
import AchatesCheck
import Check.F0_clamp_add
import Check.F1_twice
import Check.F2_count_a
import Check.F3_order
import Check.F4_same
import Check.F6_half
import Check.F7_bump
import Check.F8_many_calls
import Check.F9_vformat_sum
import Check.F10_format_sum
import Check.F11_list_chars
import Check.F12_scan_into
import Check.F13_follows

/-! Written by `achates check`; do not edit. -/

open Achates AchatesCheck

def pick (name : String) : Option (List (H String)) :=
  match name with
  | "F0_clamp_add" => some [Check.F0_clamp_add.run]
  | "F1_twice" => some [Check.F1_twice.run]
  | "F2_count_a" => some [Check.F2_count_a.run]
  | "F3_order" => some [Check.F3_order.run]
  | "F4_same" => some [Check.F4_same.run]
  | "F6_half" => some [Check.F6_half.run]
  | "F7_bump" => some [Check.F7_bump.run]
  | "F8_many_calls" => some [Check.F8_many_calls.run]
  | "F9_vformat_sum" => some [Check.F9_vformat_sum.run]
  | "F10_format_sum" => some [Check.F10_format_sum.run]
  | "F11_list_chars" => some [Check.F11_list_chars.run]
  | "F12_scan_into" => some [Check.F12_scan_into.run]
  | "F13_follows" => some [@Check.F13_follows.run never, @Check.F13_follows.run always]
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
