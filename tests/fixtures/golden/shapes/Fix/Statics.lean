import Achates

/-! Objects with static storage: string literals and file-scope variables.
Emitted by Achates from C; do not edit. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Fix.Statics


/-- Allocates and initialises every static object; run it before any emitted function. -/
def init : M Unit := do
  pure ()

end Fix.Statics
