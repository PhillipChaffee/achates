import Achates
import Stream.Statics
import Stream.Externals

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Common.Av_common_c

/-- C function `mp_set_avdict`, ../.mpv/common/av_common.c:319.
-/
def mp_set_avdict [Ext.av_dict_set] (fuel : Nat) (dict : Ptr) (kv : Ptr) : M Unit := do
  let mut dict_v : Ptr := dict
  let mut kv_v : Ptr := kv
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let mut t4 : Bool := false
    if (kv_v != Ptr.null) then
      let t1 : I32 ← SInt.mul n_1 (2 : I32)
      let t2 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t1)
      let t3 : Ptr ← Mem.load Ptr t2
      t4 := (t3 != Ptr.null)
    if !t4 then break
    for _ in Once.mk do
      let t5 : I32 ← SInt.mul n_1 (2 : I32)
      let t6 : I32 ← SInt.add t5 (0 : I32)
      let t7 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t6)
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : I32 ← SInt.mul n_1 (2 : I32)
      let t10 : I32 ← SInt.add t9 (1 : I32)
      let t11 : Ptr ← Ptr.add kv_v 8 (SInt.toInt t10)
      let t12 : Ptr ← Mem.load Ptr t11
      let t13 : I32 ← Ext.av_dict_set.call dict_v t8 t12 (0 : I32)
      pure ()
    let t14 : I32 := n_1
    let t15 : I32 ← SInt.add t14 1
    n_1 := t15
  pure ()

end Stream.Common.Av_common_c
