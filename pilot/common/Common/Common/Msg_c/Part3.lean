import Achates
import Common.Statics
import Common.Externals
import Common.Misc.Bstr_c.Part2

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Msg_c

/-- C function `mp_msg_sanitize`, ../.mpv/common/msg.c:575.
-/
def mp_msg_sanitize (fuel : Nat) (text : Ptr) (allow_sgr : Bool) : M Unit := do
  let mut text_v : Ptr := text
  let mut allow_sgr_v : Bool := allow_sgr
  let mut i_1 : U64 := (SInt.toU 64 (0 : I32))
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add text_v 1 8
    let t2 : U64 ← Mem.load U64 t1
    if !(decide (i_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr text_v
      let t4 : Ptr ← Ptr.add t3 1 (UInt.toInt i_1)
      let t5 : U8 ← Mem.load U8 t4
      let mut ch_2 : U8 := t5
      let mut t8 : Bool := false
      if (((SInt.ofBool 32 allow_sgr_v) != 0) && ((UInt.toS 32 ch_2) == (27 : I32))) then
        let t6 : Ptr ← Ptr.add text_v 1 8
        let t7 : U64 ← Mem.load U64 t6
        t8 := (decide ((i_1 + (SInt.toU 64 (2 : I32))) < t7))
      let mut t12 : Bool := false
      if t8 then
        let t9 : Ptr ← Mem.load Ptr text_v
        let t10 : Ptr ← Ptr.add t9 1 (UInt.toInt (i_1 + (SInt.toU 64 (1 : I32))))
        let t11 : U8 ← Mem.load U8 t10
        t12 := ((UInt.toS 32 t11) == (91 : I32))
      if t12 then
        let mut j_3 : U64 := (i_1 + (SInt.toU 64 (2 : I32)))
        let mut sgr_4 : Bool := ((0 : I32) != 0)
        for _ in Fuel.mk fuel do
          let t13 : Ptr ← Ptr.add text_v 1 8
          let t14 : U64 ← Mem.load U64 t13
          if !(decide (j_3 < t14)) then break
          let t15 : Ptr ← Mem.load Ptr text_v
          let t16 : Ptr ← Ptr.add t15 1 (UInt.toInt j_3)
          let t17 : U8 ← Mem.load U8 t16
          let mut c_5 : U8 := t17
          if ((UInt.toS 32 c_5) == (109 : I32)) then
            let t18 : Bool := ((1 : I32) != 0)
            sgr_4 := t18
            i_1 := j_3
            break
          else
            if ((((decide ((UInt.toS 32 c_5) ≥ (48 : I32))) && (decide ((UInt.toS 32 c_5) ≤ (57 : I32)))) || ((UInt.toS 32 c_5) == (59 : I32))) || ((UInt.toS 32 c_5) == (58 : I32))) then
              let t19 : U64 := j_3
              let t20 : U64 := (t19 + 1)
              j_3 := t20
            else
              break
        if (!sgr_4) then
          let t21 : Ptr ← Mem.load Ptr text_v
          let t22 : Ptr ← Ptr.add t21 1 (UInt.toInt i_1)
          let t23 : U8 := (SInt.toU 8 (63 : I32))
          Mem.store t22 t23
        break
      let t24 : I32 ← Misc.Bstr_c.bstr_parse_utf8_code_length fuel ch_2
      let mut len_6 : I32 := t24
      if (len_6 == (1 : I32)) then
        if (((UInt.toS 32 ch_2) == (127 : I32)) || ((((decide ((UInt.toS 32 ch_2) < (32 : I32))) && ((UInt.toS 32 ch_2) != (9 : I32))) && ((UInt.toS 32 ch_2) != (10 : I32))) && ((UInt.toS 32 ch_2) != (13 : I32)))) then
          let t25 : Ptr ← Mem.load Ptr text_v
          let t26 : Ptr ← Ptr.add t25 1 (UInt.toInt i_1)
          let t27 : U8 := (SInt.toU 8 (63 : I32))
          Mem.store t26 t27
        break
      let mut t30 : Bool := false
      if ((UInt.toS 32 ch_2) == (194 : I32)) then
        let t28 : Ptr ← Ptr.add text_v 1 8
        let t29 : U64 ← Mem.load U64 t28
        t30 := (decide ((i_1 + (SInt.toU 64 (1 : I32))) < t29))
      let mut t34 : Bool := false
      if t30 then
        let t31 : Ptr ← Mem.load Ptr text_v
        let t32 : Ptr ← Ptr.add t31 1 (UInt.toInt (i_1 + (SInt.toU 64 (1 : I32))))
        let t33 : U8 ← Mem.load U8 t32
        t34 := ((SInt.band (UInt.toS 32 t33) (192 : I32)) == (128 : I32))
      if t34 then
        let t35 : Ptr ← Mem.load Ptr text_v
        let t36 : Ptr ← Ptr.add t35 1 (UInt.toInt (i_1 + (SInt.toU 64 (1 : I32))))
        let t37 : U8 ← Mem.load U8 t36
        let mut c1_7 : U8 := t37
        if ((((decide ((UInt.toS 32 c1_7) ≥ (128 : I32))) && (decide ((UInt.toS 32 c1_7) ≤ (159 : I32)))) && ((UInt.toS 32 c1_7) != (145 : I32))) && ((UInt.toS 32 c1_7) != (146 : I32))) then
          let t38 : Ptr ← Mem.load Ptr text_v
          let t39 : Ptr ← Ptr.add t38 1 (UInt.toInt i_1)
          let t40 : U8 := (SInt.toU 8 (63 : I32))
          Mem.store t39 t40
          let t41 : Ptr ← Mem.load Ptr text_v
          let t42 : Ptr ← Ptr.add t41 1 (UInt.toInt (i_1 + (SInt.toU 64 (1 : I32))))
          let t43 : U8 := (SInt.toU 8 (63 : I32))
          Mem.store t42 t43
        let t44 : U64 := i_1
        let t45 : U64 := (t44 + 1)
        i_1 := t45
        break
      let mut t48 : Bool := false
      if ((decide (len_6 ≥ (2 : I32))) && (decide ((UInt.toS 32 ch_2) ≥ (194 : I32)))) then
        let t46 : Ptr ← Ptr.add text_v 1 8
        let t47 : U64 ← Mem.load U64 t46
        t48 := (decide ((i_1 + (SInt.toU 64 len_6)) ≤ t47))
      if t48 then
        let mut valid_8 : Bool := ((1 : I32) != 0)
        let mut n_9 : I32 := (1 : I32)
        for _ in Fuel.mk fuel do
          if !(decide (n_9 < len_6)) then break
          for _ in Once.mk do
            let t49 : Ptr ← Mem.load Ptr text_v
            let t50 : Ptr ← Ptr.add t49 1 (UInt.toInt (i_1 + (SInt.toU 64 n_9)))
            let t51 : U8 ← Mem.load U8 t50
            let t52 : Bool := ((SInt.band (SInt.ofBool 32 valid_8) (SInt.ofBool 32 ((SInt.band (UInt.toS 32 t51) (192 : I32)) == (128 : I32)))) != 0)
            valid_8 := t52
          let t53 : I32 := n_9
          let t54 : I32 ← SInt.add t53 1
          n_9 := t54
        if valid_8 then
          let t55 : I32 ← SInt.sub len_6 (1 : I32)
          let t56 : U64 := (i_1 + (SInt.toU 64 t55))
          i_1 := t56
          break
      if (decide ((UInt.toS 32 ch_2) ≤ (159 : I32))) then
        let t57 : Ptr ← Mem.load Ptr text_v
        let t58 : Ptr ← Ptr.add t57 1 (UInt.toInt i_1)
        let t59 : U8 := (SInt.toU 8 (63 : I32))
        Mem.store t58 t59
    let t60 : U64 := i_1
    let t61 : U64 := (t60 + 1)
    i_1 := t61
  pure ()

end Common.Common.Msg_c
