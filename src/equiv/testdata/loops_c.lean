/-! Test data: C functions as `achates emit` writes them (`misc/bstr.c`), and
two variants no loop template takes. -/
namespace Misc
namespace Misc.Bstr_c

def bstrcspn (fuel : Nat) (str : Agg) (reject : Ptr) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let i_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut reject_v : Ptr := reject
    Mem.undefine i_1 4
    let t1 : I32 := (0 : I32)
    Mem.store i_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 i_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 i_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr reject_v (UInt.toS 32 t8)
        if (t9 != Ptr.null) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 i_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store i_1 t12
    let t13 : I32 ← Mem.load I32 i_1
    return t13
    : M I32)
  Mem.popFrame [str_p, i_1]
  pure result

def bstrspn (fuel : Nat) (str : Agg) (accept : Ptr) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let i_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut accept_v : Ptr := accept
    Mem.undefine i_1 4
    let t1 : I32 := (0 : I32)
    Mem.store i_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 i_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 i_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr accept_v (UInt.toS 32 t8)
        if (!(t9 != Ptr.null)) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 i_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store i_1 t12
    let t13 : I32 ← Mem.load I32 i_1
    return t13
    : M I32)
  Mem.popFrame [str_p, i_1]
  pure result

def bstr_lstrip (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add str_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      let mut t6 : Bool := false
      if (t2 != 0) then
        let t3 : Ptr ← Mem.load Ptr str_p
        let t4 : U8 ← Mem.load U8 t3
        let t5 : I32 ← Misc.Ctype_h.mp_isspace fuel (UInt.toS 8 t4)
        t6 := (t5 != 0)
      if !t6 then break
      let t7 : Ptr ← Mem.load Ptr str_p
      let t8 : Ptr ← Ptr.add t7 1 1
      Mem.store str_p t8
      let t9 : Ptr ← Ptr.add str_p 1 8
      let t10 : U64 ← Mem.load U64 t9
      let t11 : U64 := (t10 - 1)
      Mem.store t9 t11
    let t12 : Agg ← Mem.loadAgg str_p 16 8
    return t12
    : M Agg)
  Mem.popFrame [str_p]
  pure result

def bstr_strip (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let t1 : Agg ← Mem.loadAgg str_p 16 8
    let t2 : Agg ← Misc.Bstr_c.bstr_lstrip fuel t1
    Mem.storeAgg str_p t2 8
    for _ in Fuel.mk fuel do
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      let mut t11 : Bool := false
      if (t4 != 0) then
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : Ptr ← Ptr.add str_p 1 8
        let t7 : U64 ← Mem.load U64 t6
        let t8 : Ptr ← Ptr.add t5 1 (UInt.toInt (t7 - (SInt.toU 64 (1 : I32))))
        let t9 : U8 ← Mem.load U8 t8
        let t10 : I32 ← Misc.Ctype_h.mp_isspace fuel (UInt.toS 8 t9)
        t11 := (t10 != 0)
      if !t11 then break
      let t12 : Ptr ← Ptr.add str_p 1 8
      let t13 : U64 ← Mem.load U64 t12
      let t14 : U64 := (t13 - 1)
      Mem.store t12 t14
    let t15 : Agg ← Mem.loadAgg str_p 16 8
    return t15
    : M Agg)
  Mem.popFrame [str_p]
  pure result

def two_loops (fuel : Nat) (str : Agg) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add str_p 1 8
      let t2 : U64 ← Mem.load U64 t1
      let mut t6 : Bool := false
      if (t2 != 0) then
        let t3 : Ptr ← Mem.load Ptr str_p
        let t4 : U8 ← Mem.load U8 t3
        let t5 : I32 ← Misc.Ctype_h.mp_isspace fuel (UInt.toS 8 t4)
        t6 := (t5 != 0)
      if !t6 then break
      let t7 : Ptr ← Mem.load Ptr str_p
      let t8 : Ptr ← Ptr.add t7 1 1
      Mem.store str_p t8
      let t9 : Ptr ← Ptr.add str_p 1 8
      let t10 : U64 ← Mem.load U64 t9
      let t11 : U64 := (t10 - 1)
      Mem.store t9 t11
    for _ in Fuel.mk fuel do
      break
    let t12 : Agg ← Mem.loadAgg str_p 16 8
    return t12
    : M Agg)
  Mem.popFrame [str_p]
  pure result

def count_and_write (fuel : Nat) (str : Agg) (accept : Ptr) : M I32 := do
  let str_p ← Mem.alloca 16 8
  let i_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    Mem.storeAgg str_p str 8
    let mut accept_v : Ptr := accept
    Mem.undefine i_1 4
    let t1 : I32 := (0 : I32)
    Mem.store i_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 i_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 i_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr accept_v (UInt.toS 32 t8)
        if (!(t9 != Ptr.null)) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 i_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store i_1 t12
      Mem.store str_p t5
    let t13 : I32 ← Mem.load I32 i_1
    return t13
    : M I32)
  Mem.popFrame [str_p, i_1]
  pure result

def bstr_split (fuel : Nat) (str : Agg) (sep : Ptr) (rest : Ptr) : M Agg := do
  let str_p ← Mem.alloca 16 8
  let start_1 ← Mem.alloca 4 4
  let result : Agg ← (do
    Mem.storeAgg str_p str 8
    let mut sep_v : Ptr := sep
    let mut rest_v : Ptr := rest
    Mem.undefine start_1 4
    let t1 : I32 := (0 : I32)
    Mem.store start_1 t1
    for _ in Fuel.mk fuel do
      let t2 : I32 ← Mem.load I32 start_1
      let t3 : Ptr ← Ptr.add str_p 1 8
      let t4 : U64 ← Mem.load U64 t3
      if !(decide ((SInt.toU 64 t2) < t4)) then break
      let mut j10 := false
      for _ in Once.mk do
        let t5 : Ptr ← Mem.load Ptr str_p
        let t6 : I32 ← Mem.load I32 start_1
        let t7 : Ptr ← Ptr.add t5 1 (SInt.toInt t6)
        let t8 : U8 ← Mem.load U8 t7
        let t9 : Ptr ← Libc.strchr sep_v (UInt.toS 32 t8)
        if (!(t9 != Ptr.null)) then
          j10 := true
          break
      if j10 then break
      let t11 : I32 ← Mem.load I32 start_1
      let t12 : I32 ← SInt.add t11 1
      Mem.store start_1 t12
    let t13 : Agg ← Mem.loadAgg str_p 16 8
    let t14 : I32 ← Mem.load I32 start_1
    let t15 : Agg ← Misc.Bstr_h.bstr_cut fuel t13 t14
    Mem.storeAgg str_p t15 8
    let t16 : Agg ← Mem.loadAgg str_p 16 8
    let t17 : I32 ← Misc.Bstr_c.bstrcspn fuel t16 sep_v
    let mut v_end_2 : I32 := t17
    if (rest_v != Ptr.null) then
      let t18 : Agg ← Mem.loadAgg str_p 16 8
      let t19 : Agg ← Misc.Bstr_h.bstr_cut fuel t18 v_end_2
      Mem.storeAgg rest_v t19 8
    let t20 : Agg ← Mem.loadAgg str_p 16 8
    let t21 : Agg ← Misc.Bstr_c.bstr_splice fuel t20 (0 : I32) v_end_2
    return t21
    : M Agg)
  Mem.popFrame [str_p, start_1]
  pure result

end Misc.Bstr_c
end Misc
