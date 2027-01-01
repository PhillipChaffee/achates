import Fix
import AchatesCheck

/-! What `achates check` supplies for the functions the emitted code
takes as parameters. Written by `achates check`; do not edit. -/

open Achates

instance : Fix.Ext.clock_gettime := ⟨AchatesCheck.Outside.clock_gettime⟩
instance : Fix.Ext.fflush := ⟨AchatesCheck.Terminal.fflush⟩
instance : Fix.Ext.fprintf := ⟨AchatesCheck.Terminal.fprintf⟩
instance : Fix.Ext.fwrite := ⟨AchatesCheck.Terminal.fwrite⟩
instance : Fix.Ext.getcwd := ⟨AchatesCheck.Outside.getcwd⟩
instance : Fix.Ext.getenv := ⟨AchatesCheck.Outside.getenv⟩
instance : Fix.Ext.pthread_getcpuclockid := ⟨AchatesCheck.Outside.pthread_getcpuclockid⟩
instance : Fix.Ext.pthread_mutex_lock := ⟨AchatesCheck.Outside.pthread_mutex_lock⟩
instance : Fix.Ext.pthread_mutex_unlock := ⟨AchatesCheck.Outside.pthread_mutex_unlock⟩
instance : Fix.Ext.pthread_self := ⟨AchatesCheck.Outside.pthread_self⟩
instance : Fix.Ext.pthread_setname_np := ⟨AchatesCheck.Outside.pthread_setname_np⟩
instance : Fix.Ext.qsort := ⟨AchatesCheck.Outside.qsort fun f a b => match f with
  | .fn "Heap_c.by_index" => Fix.Heap_c.by_index 100000 a b
  | _ => unsupported "qsort with a comparison the check has no definition of"⟩
instance : Fix.Ext.ta_asprintf := ⟨AchatesCheck.Outside.ta_asprintf⟩
