import Achates
import Fix.Statics
import Fix.Externals
import Fix.Rare_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Rare_too_c

/-- C function `unit_of_too`, rare_too.c:5.
-/
def unit_of_too [Ext.Rare_h_depends_on_unit] (fuel : Nat) (x : I32) : M I32 := do
  let mut x_v : I32 := x
  let t1 : I32 ← Ext.Rare_h_depends_on_unit.call x_v
  let t2 : I32 ← Rare_h.same_everywhere fuel x_v
  let t3 : I32 ← SInt.add t1 t2
  return t3

end Fix.Rare_too_c
