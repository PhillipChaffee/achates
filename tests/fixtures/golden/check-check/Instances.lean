import Fix
import AchatesCheck

/-! What `achates check` supplies for the functions the emitted code
takes as parameters. Written by `achates check`; do not edit. -/

open Achates

instance : Fix.Ext.vsnprintf := ⟨AchatesCheck.Printf.vsnprintf⟩
instance : Fix.Ext.vsscanf := ⟨AchatesCheck.Scanf.vsscanf⟩
