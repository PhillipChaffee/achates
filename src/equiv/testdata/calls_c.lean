/-! Test data: a C loop whose passes are calls, as `achates emit` writes it
(`bstr_find`, `misc/bstr.c`), and the functions it calls. -/
namespace Misc.Misc.Bstr_h

def bstr_startswith (fuel : Nat) (str : Agg) (v_prefix : Agg) : M Bool := do
  let str_p ← Mem.alloca 16 8
  let v_prefix_p ← Mem.alloca 16 8
  let result : Bool ← (do
    Mem.storeAgg str_p str 8
    Mem.storeAgg v_prefix_p v_prefix 8
    let t1 : Ptr ← Ptr.add str_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    let t3 : Ptr ← Ptr.add v_prefix_p 1 8
    let t4 : U64 ← Mem.load U64 t3
    if (decide (t2 < t4)) then
      return ((0 : I32) != 0)
    let t5 : Ptr ← Mem.load Ptr str_p
    let t6 : Ptr ← Mem.load Ptr v_prefix_p
    let t7 : Ptr ← Ptr.add v_prefix_p 1 8
    let t8 : U64 ← Mem.load U64 t7
    let t9 : I32 ← Libc.memcmp t5 t6 t8
    return ((SInt.ofBool 32 (!(t9 != 0))) != 0)
    : M Bool)
  Mem.popFrame [str_p, v_prefix_p]
  pure result

end Misc.Misc.Bstr_h
namespace Misc.Misc.Bstr_c

def bstr_splice (fuel : Nat) (str : Agg) (start : I32) (v_end : I32) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut start_v : I32 := start
    let mut v_end_v : I32 := v_end
    let t1 : Ptr ← Ptr.add str_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      let t3 : Agg ← Mem.loadAgg str_p 16 8
      return t3
    if (decide (start_v < (0 : I32))) then
      let t4 : Ptr ← Ptr.add str_p 1 8
      let t5 : U64 ← Mem.load U64 t4
      let t6 : I32 := (UInt.toS 32 ((SInt.toU 64 start_v) + t5))
      start_v := t6
    if (decide (v_end_v < (0 : I32))) then
      let t7 : Ptr ← Ptr.add str_p 1 8
      let t8 : U64 ← Mem.load U64 t7
      let t9 : I32 := (UInt.toS 32 ((SInt.toU 64 v_end_v) + t8))
      v_end_v := t9
    let t10 : Ptr ← Ptr.add str_p 1 8
    let t11 : U64 ← Mem.load U64 t10
    let mut t14 : U64 := default
    if (decide ((SInt.toU 64 v_end_v) > t11)) then
      let t12 : Ptr ← Ptr.add str_p 1 8
      let t13 : U64 ← Mem.load U64 t12
      t14 := t13
    else
      t14 := (SInt.toU 64 v_end_v)
    let t15 : I32 := (UInt.toS 32 t14)
    v_end_v := t15
    let t16 : I32 := (if (decide (start_v > (0 : I32))) then start_v else (0 : I32))
    start_v := t16
    let t17 : I32 := (if (decide (v_end_v > start_v)) then v_end_v else start_v)
    v_end_v := t17
    let t18 : Ptr ← Mem.load Ptr str_p
    let t19 : Ptr ← Ptr.add t18 1 (SInt.toInt start_v)
    Mem.store str_p t19
    let t20 : Ptr ← Ptr.add str_p 1 8
    let t21 : I32 ← SInt.sub v_end_v start_v
    let t22 : U64 := (SInt.toU 64 t21)
    Mem.store t20 t22
    let t23 : Agg ← Mem.loadAgg str_p 16 8
    return t23
    : M Agg)
  Mem.popFrame [str_p]
  pure result

def bstr_find (fuel : Nat) (haystack : Agg) (needle : Agg) : M I32 := do
  let haystack_p ← Mem.alloca 16 8
  let needle_p ← Mem.alloca 16 8
  let result : I32 ← (do
    Mem.storeAgg haystack_p haystack 8
    Mem.storeAgg needle_p needle 8
    let mut i_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add haystack_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      if !(decide ((SInt.toU 64 i_1) < t2)) then break
      for _ in Once.mk do
        let t3 : Agg ← Mem.loadAgg haystack_p 16 8
        let t4 : Ptr ← Ptr.add haystack_p 1 8
        let t5 : U64 ← Mem.load U64 t4
        let t6 : Agg ← Misc.Bstr_c.bstr_splice fuel t3 i_1 (UInt.toS 32 t5)
        let t7 : Agg ← Mem.loadAgg needle_p 16 8
        let t8 : Bool ← Misc.Bstr_h.bstr_startswith fuel t6 t7
        if t8 then
          return i_1
      let t9 : I32 := i_1
      let t10 : I32 ← SInt.add t9 1
      i_1 := t10
    return (SInt.ofInt 32 (-1))
    : M I32)
  Mem.popFrame [haystack_p, needle_p]
  pure result

end Misc.Misc.Bstr_c
