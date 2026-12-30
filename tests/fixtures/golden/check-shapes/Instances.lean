import Fix
import AchatesCheck

/-! What `achates check` supplies for the functions the emitted code
takes as parameters. Written by `achates check`; do not edit. -/

open Achates

instance : Fix.Ext.«int(*)(int)» := ⟨fun _ _ => unsupported "the check has no model of int(*)(int)"⟩
instance : Fix.Ext.strcpy := ⟨fun _ _ => unsupported "the check has no model of strcpy"⟩
