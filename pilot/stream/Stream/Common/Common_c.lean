import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Common.Common_c

/-- C function `mp_append_utf8_bstr`, ../.mpv/common/common.c:228.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_append_utf8_bstr [Ext.av_log2] (fuel : Nat) (talloc_ctx : Ptr) (buf : Ptr) (codepoint : U32) : M Unit := do
  let data_1 ← Mem.alloca 8 1
  let tmp_2 ← Mem.alloca 1 1
  let bytes_4 ← Mem.alloca 4 4
  let shift_5 ← Mem.alloca 4 4
  let cl32 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut buf_v : Ptr := buf
    let mut codepoint_v : U32 := codepoint
    Mem.undefine data_1 8
    Mem.undefine tmp_2 1
    let mut output_3 : Ptr := data_1
    Mem.undefine bytes_4 4
    Mem.undefine shift_5 4
    let mut v_in_6 : U32 := codepoint_v
    if (decide (v_in_6 < (SInt.toU 32 (128 : I32)))) then
      let t1 : U8 := (UInt.toU 8 v_in_6)
      Mem.store tmp_2 t1
      let t2 : Ptr := output_3
      let t3 : Ptr ← Ptr.add t2 1 1
      output_3 := t3
      let t4 : U8 ← Mem.load U8 tmp_2
      let t5 : I8 := (UInt.toS 8 t4)
      Mem.store t2 t5
    else
      let t6 : I32 ← Ext.av_log2.call v_in_6
      let t7 : I32 ← SInt.add t6 (4 : I32)
      let t8 : I32 ← SInt.div t7 (5 : I32)
      Mem.store bytes_4 t8
      let t9 : I32 ← Mem.load I32 bytes_4
      let t10 : I32 ← SInt.sub t9 (1 : I32)
      let t11 : I32 ← SInt.mul t10 (6 : I32)
      Mem.store shift_5 t11
      let t12 : I32 ← Mem.load I32 bytes_4
      let t13 : I32 ← SInt.shr (256 : I32) (SInt.toInt t12)
      let t14 : I32 ← SInt.sub (256 : I32) t13
      let t15 : I32 ← Mem.load I32 shift_5
      let t16 : U32 ← UInt.shr v_in_6 (SInt.toInt t15)
      let t17 : U8 := (UInt.toU 8 (UInt.bor (SInt.toU 32 t14) t16))
      Mem.store tmp_2 t17
      let t18 : Ptr := output_3
      let t19 : Ptr ← Ptr.add t18 1 1
      output_3 := t19
      let t20 : U8 ← Mem.load U8 tmp_2
      let t21 : I8 := (UInt.toS 8 t20)
      Mem.store t18 t21
      for _ in Fuel.mk fuel do
        let t22 : I32 ← Mem.load I32 shift_5
        if !(decide (t22 ≥ (6 : I32))) then break
        let t23 : I32 ← Mem.load I32 shift_5
        let t24 : I32 ← SInt.sub t23 (6 : I32)
        Mem.store shift_5 t24
        let t25 : I32 ← Mem.load I32 shift_5
        let t26 : U32 ← UInt.shr v_in_6 (SInt.toInt t25)
        let t27 : U8 := (UInt.toU 8 (UInt.bor (SInt.toU 32 (128 : I32)) (UInt.band t26 (SInt.toU 32 (63 : I32)))))
        Mem.store tmp_2 t27
        let t28 : Ptr := output_3
        let t29 : Ptr ← Ptr.add t28 1 1
        output_3 := t29
        let t30 : U8 ← Mem.load U8 tmp_2
        let t31 : I8 := (UInt.toS 8 t30)
        Mem.store t28 t31
    Mem.undefine cl32 16
    Mem.store cl32 data_1
    let t33 : I64 ← Ptr.diff output_3 data_1 1
    let t34 : Ptr ← Ptr.add cl32 1 8
    Mem.store t34 (SInt.toU 64 t33)
    let t35 : Agg ← Mem.loadAgg cl32 16 8
    Misc.Bstr_c.bstr_xappend fuel talloc_ctx_v buf_v t35
    pure ()
    : M Unit)
  Mem.popFrame [data_1, tmp_2, bytes_4, shift_5, cl32]
  pure result

end Stream.Common.Common_c
