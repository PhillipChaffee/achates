import Fix
import AchatesCheck
import Check.F0_list_remove
import Check.F1_list_drop
import Check.F2_item_copy
import Check.F3_item_words
import Check.F4_item_near
import Check.F5_ring_read
import Check.F6_list_say
import Check.F7_by_index
import Check.F8_list_sort
import Check.F9_points_sum
import Check.F10_point_first
import Check.F11_item_forget
import Check.F12_show_size
import Check.F13_try_once
import Check.F14_time_spent
import Check.F15_name_thread
import Check.F16_home_dir
import Check.F17_tally_up
import Check.F18_tally_spoil
import Check.F19_list_use
import Check.F20_box_sum
import Check.F21_box_paint
import Check.F22_take_both

/-! Written by `achates check`; do not edit. -/

open Achates AchatesCheck

def pick (name : String) : Option (List (H String)) :=
  match name with
  | "F0_list_remove" => some [@Check.F0_list_remove.run never, @Check.F0_list_remove.run always]
  | "F1_list_drop" => some [@Check.F1_list_drop.run never, @Check.F1_list_drop.run always]
  | "F2_item_copy" => some (eitherZero [Check.F2_item_copy.run])
  | "F3_item_words" => some [Check.F3_item_words.run]
  | "F4_item_near" => some [Check.F4_item_near.run]
  | "F5_ring_read" => some [Check.F5_ring_read.run]
  | "F6_list_say" => some [Check.F6_list_say.run]
  | "F7_by_index" => some [Check.F7_by_index.run]
  | "F8_list_sort" => some [Check.F8_list_sort.run]
  | "F9_points_sum" => some [Check.F9_points_sum.run]
  | "F10_point_first" => some [Check.F10_point_first.run]
  | "F11_item_forget" => some [Check.F11_item_forget.run]
  | "F12_show_size" => some (eitherZero [Check.F12_show_size.run])
  | "F13_try_once" => some [Check.F13_try_once.run]
  | "F14_time_spent" => some [Check.F14_time_spent.run]
  | "F15_name_thread" => some [Check.F15_name_thread.run]
  | "F16_home_dir" => some [Check.F16_home_dir.run]
  | "F17_tally_up" => some [Check.F17_tally_up.run]
  | "F18_tally_spoil" => some [Check.F18_tally_spoil.run]
  | "F19_list_use" => some [Check.F19_list_use.run]
  | "F20_box_sum" => some [Check.F20_box_sum.run]
  | "F21_box_paint" => some [Check.F21_box_paint.run]
  | "F22_take_both" => some [@Check.F22_take_both.run never, @Check.F22_take_both.run always]
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [name, path] := args | do
    IO.eprintln "usage: check FUNCTION INPUTS"
    return 2
  let some body := pick name | do
    IO.eprintln s!"no function {name}"
    return 2
  let m0 ← match ((do Fix.Statics.init; AchatesCheck.Terminal.open [(Fix.Statics.x_stderr, 2), (Fix.Statics.x_stdout, 1)]).run {}) with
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
