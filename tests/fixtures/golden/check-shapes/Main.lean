import Fix
import AchatesCheck
import Check.F0_bstr_size
import Check.F1_bstr_rest
import Check.F2_c_length
import Check.F3_after_first
import Check.F4_pair_sum
import Check.F5_pair_set
import Check.F6_read_through
import Check.F7_next_color
import Check.F8_mode_level
import Check.F9_half
import Check.F10_scaled
import Check.F11_both
import Check.F12_widen
import Check.F13_count_strings
import Check.F14_skip_spaces
import Check.F15_clear_slot
import Check.F16_no_object
import Check.F20_raw_pointer
import Check.F21_void_record
import Check.F24_offset_of_b
import Check.F25_held
import Check.F26_opaque_null
import Check.F29_copy_name
import Check.F30_new_block
import Check.F31_block_via
import Check.F32_never_defined
import Check.F33_with_dead_branch
import Check.F40_ta_alloc_size
import Check.F41_ta_strdup

/-! Written by `achates check`; do not edit. -/

open Achates AchatesCheck

def pick (name : String) : Option (List (H String)) :=
  match name with
  | "F0_bstr_size" => some [Check.F0_bstr_size.run]
  | "F1_bstr_rest" => some [Check.F1_bstr_rest.run]
  | "F2_c_length" => some [Check.F2_c_length.run]
  | "F3_after_first" => some [Check.F3_after_first.run]
  | "F4_pair_sum" => some [Check.F4_pair_sum.run]
  | "F5_pair_set" => some [Check.F5_pair_set.run]
  | "F6_read_through" => some [Check.F6_read_through.run]
  | "F7_next_color" => some [Check.F7_next_color.run]
  | "F8_mode_level" => some [Check.F8_mode_level.run]
  | "F9_half" => some [Check.F9_half.run]
  | "F10_scaled" => some [Check.F10_scaled.run]
  | "F11_both" => some [Check.F11_both.run]
  | "F12_widen" => some [Check.F12_widen.run]
  | "F13_count_strings" => some [Check.F13_count_strings.run]
  | "F14_skip_spaces" => some [Check.F14_skip_spaces.run]
  | "F15_clear_slot" => some [Check.F15_clear_slot.run]
  | "F16_no_object" => some [Check.F16_no_object.run]
  | "F20_raw_pointer" => some [Check.F20_raw_pointer.run]
  | "F21_void_record" => some [Check.F21_void_record.run]
  | "F24_offset_of_b" => some [Check.F24_offset_of_b.run]
  | "F25_held" => some [Check.F25_held.run]
  | "F26_opaque_null" => some [Check.F26_opaque_null.run]
  | "F29_copy_name" => some [Check.F29_copy_name.run]
  | "F30_new_block" => some [Check.F30_new_block.run]
  | "F31_block_via" => some [Check.F31_block_via.run]
  | "F32_never_defined" => some [Check.F32_never_defined.run]
  | "F33_with_dead_branch" => some [Check.F33_with_dead_branch.run]
  | "F40_ta_alloc_size" => some [Check.F40_ta_alloc_size.run]
  | "F41_ta_strdup" => some [Check.F41_ta_strdup.run]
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
