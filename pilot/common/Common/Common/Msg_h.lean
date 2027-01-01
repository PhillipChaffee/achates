import Achates
import Common.Statics
import Common.Externals
import Common.Common.Msg_c.Part2

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Msg_h

/-- C function `mp_msg_test`, ../.mpv/common/msg.h:63.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
-/
def mp_msg_test [Ext.bstr_eatstart] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] (fuel : Nat) (log : Ptr) (lev : I32) : M Bool := do
  let mut log_v : Ptr := log
  let mut lev_v : I32 := lev
  let t1 : I32 ← Common.Msg_c.mp_msg_level fuel log_v
  return ((SInt.ofBool 32 (decide (lev_v ≤ t1))) != 0)

end Common.Common.Msg_h
