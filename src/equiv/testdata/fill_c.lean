/-! Test data: a C function that decodes pairs of bytes of a `bstr` into a
talloc array it allocates before the loop (`bstr_decode_hex`,
`misc/bstr.c`), as `achates emit` writes it, and the functions it calls,
cut short. -/
namespace Misc.Ta.Ta_h

def ta_oom_p (fuel : Nat) (p : Ptr) : M Ptr := do
  let mut p_v : Ptr := p
  if (!(p_v != Ptr.null)) then
    Libc.abort
  return p_v

end Misc.Ta.Ta_h

namespace Misc.Misc.Bstr_c

def h_to_i (fuel : Nat) (c : U8) : M I32 := do
  let mut c_v : U8 := c
  return (SInt.ofInt 32 (-1))

def bstr_splice (fuel : Nat) (str : Agg) (start : I32) (v_end : I32) : M Agg := do
  pure str

def bstr_decode_hex (fuel : Nat) (talloc_ctx : Ptr) (hex : Agg) (out : Ptr) : M Bool := do
  let hex_p ← Mem.alloca 16 8
  let cl27 ← Mem.alloca 16 8
  let result : Bool ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    Mem.storeAgg hex_p hex 8
    let mut out_v : Ptr := out
    if (!(out_v != Ptr.null)) then
      return ((0 : I32) != 0)
    let t1 : Ptr ← Ptr.add hex_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let t3 : U64 ← UInt.div t2 (SInt.toU 64 (2 : I32))
    let t4 : U64 ← Talloc.ta_calc_array_size (1 : U64) t3
    let t5 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v t4
    let t6 : Ptr ← Talloc.ta_dbg_set_loc t5 Statics.str_25
    let t7 : Ptr ← Ta.Ta_h.ta_oom_p fuel t6
    let mut arr_1 : Ptr := t7
    let mut len_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t8 : Ptr ← Ptr.add hex_p 1 8
      let t9 : U64 ← Mem.load U64 t8
      if !(decide (t9 ≥ (SInt.toU 64 (2 : I32)))) then break
      let t10 : Ptr ← Mem.load Ptr hex_p
      let t11 : Ptr ← Ptr.add t10 1 (SInt.toInt (0 : I32))
      let t12 : U8 ← Mem.load U8 t11
      let t13 : I32 ← Misc.Bstr_c.h_to_i fuel t12
      let mut a_3 : I32 := t13
      let t14 : Ptr ← Mem.load Ptr hex_p
      let t15 : Ptr ← Ptr.add t14 1 (SInt.toInt (1 : I32))
      let t16 : U8 ← Mem.load U8 t15
      let t17 : I32 ← Misc.Bstr_c.h_to_i fuel t16
      let mut b_4 : I32 := t17
      let t18 : Agg ← Mem.loadAgg hex_p 16 8
      let t19 : Ptr ← Ptr.add hex_p 1 8
      let t20 : U64 ← Mem.load U64 t19
      let t21 : Agg ← Misc.Bstr_c.bstr_splice fuel t18 (2 : I32) (UInt.toS 32 t20)
      Mem.storeAgg hex_p t21 8
      if ((decide (a_3 < (0 : I32))) || (decide (b_4 < (0 : I32)))) then
        Talloc.ta_free arr_1
        return ((0 : I32) != 0)
      let t22 : I32 := len_2
      let t23 : I32 ← SInt.add t22 1
      len_2 := t23
      let t24 : Ptr ← Ptr.add arr_1 1 (SInt.toInt t22)
      let t25 : I32 ← SInt.shl a_3 (SInt.toInt (4 : I32))
      let t26 : I8 := (SInt.toS 8 (SInt.bor t25 b_4))
      Mem.store t24 t26
    Mem.undefine cl27 16
    Mem.store cl27 arr_1
    let t28 : Ptr ← Ptr.add cl27 1 8
    Mem.store t28 (SInt.toU 64 len_2)
    let t29 : Agg ← Mem.loadAgg cl27 16 8
    Mem.storeAgg out_v t29 8
    return ((1 : I32) != 0)
    : M Bool)
  Mem.popFrame [hex_p, cl27]
  pure result

end Misc.Misc.Bstr_c
