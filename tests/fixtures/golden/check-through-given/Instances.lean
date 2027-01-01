import Fix
import AchatesCheck

/-! What `achates check` supplies for the functions the emitted code
takes as parameters. Written by `achates check`; do not edit. -/

open Achates

instance : Fix.Ext.«int(*)(struct_stream*,void*,int)» := ⟨fun _ _ _ _ => unsupported "the check has no model of int(*)(struct_stream*,void*,int)"⟩
instance : Fix.Ext.«long(*)(struct_stream*)» := ⟨fun _ _ => unsupported "the check has no model of long(*)(struct_stream*)"⟩
structure Group0 where
  f0 : Ptr → Ptr → I32 → M I32
def group0 : Nat → Group0
  | 0 => ⟨fun _ _ _ => unsupported "calls through pointers nested deeper than the check follows"⟩
  | d + 1 =>
    let r := group0 d
    letI : Fix.Ext.Window_c_window_fill := ⟨r.f0⟩
    ⟨Fix.Window_c.window_fill 100000⟩
instance : Fix.Ext.Window_c_window_fill := ⟨(group0 8).f0⟩
structure Group1 where
  f0 : Ptr → M I64
def group1 : Nat → Group1
  | 0 => ⟨fun _ => unsupported "calls through pointers nested deeper than the check follows"⟩
  | d + 1 =>
    let r := group1 d
    letI : Fix.Ext.Window_c_window_size := ⟨r.f0⟩
    ⟨Fix.Window_c.window_size 100000⟩
instance : Fix.Ext.Window_c_window_size := ⟨(group1 8).f0⟩
