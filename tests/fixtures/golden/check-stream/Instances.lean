import Fix
import AchatesCheck

/-! What `achates check` supplies for the functions the emitted code
takes as parameters. Written by `achates check`; do not edit. -/

open Achates

instance : Fix.Ext.«int(*)(struct_stream*,void*,int)» := ⟨fun _ _ _ _ => unsupported "the check has no model of int(*)(struct_stream*,void*,int)"⟩
instance : Fix.Ext.«long(*)(struct_stream*)» := ⟨fun _ _ => unsupported "the check has no model of long(*)(struct_stream*)"⟩
instance : Fix.Ext.mp_msg := ⟨AchatesCheck.Models.mp_msg⟩
instance : Fix.Ext.outside := ⟨fun _ => unsupported "the check has no model of outside"⟩
instance : Fix.Ext.unsequenced := ⟨fun _ => unsupported "unsequenced is not emitted"⟩
