import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h.Part2
import Stream.Misc.Ctype_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Misc.Path_utils_c

/-- C function `mp_is_url`, ../.mpv/misc/path_utils.c:289.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def mp_is_url (fuel : Nat) (path : Agg) : M Bool := do
  let path_p ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg path_p path 8
    let t1 : Agg ← Mem.loadAgg path_p 16 8
    let t2 : I32 ← Misc.Bstr_h.bstr_find0 fuel t1 Statics.str_156
    let mut proto_1 : I32 := t2
    if (decide (proto_1 < (1 : I32))) then
      return ((0 : I32) != 0)
    let mut i_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (i_2 < proto_1)) then break
      for _ in Once.mk do
        let t3 : Ptr ← Mem.load Ptr path_p
        let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt i_2)
        let t5 : U8 ← Mem.load U8 t4
        let mut c_3 : U8 := t5
        let mut t7 : Bool := false
        if (i_2 == (0 : I32)) then
          let t6 : I32 ← Misc.Ctype_h.mp_isalpha fuel (UInt.toS 8 c_3)
          t7 := (!(t6 != 0))
        let mut t9 : Bool := true
        if !t7 then
          let t8 : I32 ← Misc.Ctype_h.mp_isalnum fuel (UInt.toS 8 c_3)
          t9 := ((((!(t8 != 0)) && ((UInt.toS 32 c_3) != (46 : I32))) && ((UInt.toS 32 c_3) != (45 : I32))) && ((UInt.toS 32 c_3) != (43 : I32)))
        if t9 then
          return ((0 : I32) != 0)
      let t10 : I32 := i_2
      let t11 : I32 ← SInt.add t10 1
      i_2 := t11
    return ((1 : I32) != 0)
    : M Bool)
  Mem.popFrame [path_p]
  pure result

/-- C function `mp_split_proto`, ../.mpv/misc/path_utils.c:309.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def mp_split_proto [Ext.bstr_split_tok] (fuel : Nat) (path : Agg) (out_url : Ptr) : M Agg := do
  let path_p ← Mem.alloca 16 8
  let r_1 ← Mem.alloca 16 8
  let cl3 ← Mem.alloca 16 8
  let cl7 ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg path_p path 8
    let mut out_url_v : Ptr := out_url
    let t1 : Agg ← Mem.loadAgg path_p 16 8
    let t2 : Bool ← Misc.Path_utils_c.mp_is_url fuel t1
    if (!t2) then
      Mem.undefine cl3 16
      Mem.store cl3 Ptr.null
      let t4 : Ptr ← Ptr.add cl3 1 8
      Mem.zero t4 8
      let t5 : Agg ← Mem.loadAgg cl3 16 8
      return t5
    Mem.undefine r_1 16
    let t6 : Agg ← Mem.loadAgg path_p 16 8
    let mut t9 : Ptr := default
    if (out_url_v != Ptr.null) then
      t9 := out_url_v
    else
      Mem.undefine cl7 16
      Mem.store cl7 Ptr.null
      let t8 : Ptr ← Ptr.add cl7 1 8
      Mem.zero t8 8
      t9 := cl7
    let t10 : Bool ← Ext.bstr_split_tok.call t6 Statics.str_156 r_1 t9
    let t11 : Agg ← Mem.loadAgg r_1 16 8
    return t11
    : M Agg)
  Mem.popFrame [path_p, r_1, cl3, cl7]
  pure result

end Stream.Misc.Path_utils_c
