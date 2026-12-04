import Equiv.Tables
import MiscRec

/-! The static byte strings of `misc/` as `Region`/`IsCStr` facts, each
proved from `StaticsReady` by `static_region`. -/

set_option maxRecDepth 8192
set_option Elab.async false

namespace Equiv.Tab

/-- The literal "\r\n" of `bstr_strip_linebreaks`. -/
theorem str_19 (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.Region m Misc.Statics.str_19 [13#u8, 10#u8, 0#u8] := by
  static_region h

/-- The same as the C string of the port's argument. -/
theorem str_19_cstr (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.IsCStr m Misc.Statics.str_19
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [13#u8, 10#u8])) := by
  static_region h

/-- The literal "\n" of `bstr_strip_linebreaks`. -/
theorem str_20 (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.Region m Misc.Statics.str_20 [10#u8, 0#u8] := by
  static_region h

theorem str_20_cstr (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.IsCStr m Misc.Statics.str_20
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [10#u8])) := by
  static_region h

/-- `static const char mp_path_separators[]` against the port's constant. -/
theorem mp_path_separators (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.Region m (.obj 15 0) (rmpv_misc.path_utils.MP_PATH_SEPARATORS.val ++ [0#u8]) := by
  static_region h

theorem mp_path_separators_cstr (m : Achates.Mem) (h : Equiv.StaticsReady m) :
    Equiv.IsCStr m Misc.Statics.g_Misc_Path_utils_c_mp_path_separators
      rmpv_misc.path_utils.MP_PATH_SEPARATORS := by
  static_region h

end Equiv.Tab
#print axioms Equiv.Tab.str_19
#print axioms Equiv.Tab.str_19_cstr
#print axioms Equiv.Tab.str_20
#print axioms Equiv.Tab.str_20_cstr
#print axioms Equiv.Tab.mp_path_separators
#print axioms Equiv.Tab.mp_path_separators_cstr
