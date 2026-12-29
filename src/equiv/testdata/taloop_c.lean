/-! Test data: a C loop that grows a talloc buffer by calls, as `achates
emit` writes it (`add_indent`, `misc/json.c`), the functions it calls, and
a count that goes down (`add_dedent`, made up), which the template does not
take. -/
namespace Misc.Misc.Bstr_h

def bstr0 (fuel : Nat) (s : Ptr) : M Agg := do
  let cl1 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut s_v : Ptr := s
    Mem.undefine cl1 16
    Mem.store cl1 s_v
    let mut t3 : U64 := default
    if (s_v != Ptr.null) then
      let t2 : U64 ← Libc.strlen s_v
      t3 := t2
    else
      t3 := (SInt.toU 64 (0 : I32))
    let t4 : Ptr ← Ptr.add cl1 1 8
    Mem.store t4 t3
    let t5 : Agg ← Mem.loadAgg cl1 16 8
    return t5
    : M Agg)
  Mem.popFrame [cl1]
  pure result

end Misc.Misc.Bstr_h
namespace Misc.Misc.Bstr_c

def resize_append (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (append_min : U64) : M Unit := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut s_v : Ptr := s
  let mut append_min_v : U64 := append_min
  let t1 : Ptr ← Mem.load Ptr s_v
  let t2 : U64 ← Talloc.ta_get_size t1
  let mut size_1 : U64 := t2
  let t3 : Ptr ← Ptr.add s_v 1 8
  let t4 : U64 ← Mem.load U64 t3
  let mut t5 : Unit := default
  if (decide (t4 ≤ size_1)) then
    t5 := ()
  else
    Libc.«__assert_fail» Statics.str_21 Statics.str_22 (SInt.toU 32 (364 : I32)) Statics.str_23
    t5 := ()
  let t6 : Ptr ← Ptr.add s_v 1 8
  let t7 : U64 ← Mem.load U64 t6
  if (decide (append_min_v > (size_1 - t7))) then
    if (decide (append_min_v < size_1)) then
      append_min_v := size_1
    let t8 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
    let mut t10 : Bool := true
    if !(decide (size_1 ≥ t8)) then
      let t9 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
      t10 := (decide (append_min_v ≥ t9))
    if t10 then
      Libc.abort
    let t11 : Ptr ← Mem.load Ptr s_v
    let t12 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v t11 (size_1 + append_min_v)
    let t13 : Ptr ← Talloc.ta_dbg_set_loc t12 Statics.str_24
    Mem.store s_v t13
  pure ()

def bstr_xappend (fuel : Nat) (talloc_ctx : Ptr) (s : Ptr) (append : Agg) : M Unit := do
  let append_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    Mem.storeAgg append_p append 8
    let t1 : Ptr ← Ptr.add append_p 1 8
    let t2 : U64 ← Mem.load U64 t1
    if (!(t2 != 0)) then
      return ()
    let t3 : Ptr ← Ptr.add append_p 1 8
    let t4 : U64 ← Mem.load U64 t3
    Misc.Bstr_c.resize_append fuel talloc_ctx_v s_v (t4 + (SInt.toU 64 (1 : I32)))
    let t5 : Ptr ← Mem.load Ptr s_v
    let t6 : Ptr ← Ptr.add s_v 1 8
    let t7 : U64 ← Mem.load U64 t6
    let t8 : Ptr ← Ptr.add t5 1 (UInt.toInt t7)
    let t9 : Ptr ← Mem.load Ptr append_p
    let t10 : Ptr ← Ptr.add append_p 1 8
    let t11 : U64 ← Mem.load U64 t10
    let t12 : Ptr ← Libc.memmove t8 t9 t11
    let t13 : Ptr ← Ptr.add s_v 1 8
    let t14 : U64 ← Mem.load U64 t13
    let t15 : Ptr ← Ptr.add append_p 1 8
    let t16 : U64 ← Mem.load U64 t15
    let t17 : U64 := (t14 + t16)
    Mem.store t13 t17
    let t18 : Ptr ← Mem.load Ptr s_v
    let t19 : Ptr ← Ptr.add s_v 1 8
    let t20 : U64 ← Mem.load U64 t19
    let t21 : Ptr ← Ptr.add t18 1 (UInt.toInt t20)
    let t22 : U8 := (SInt.toU 8 (0 : I32))
    Mem.store t21 t22
    pure ()
    : M Unit)
  Mem.popFrame [append_p]
  pure result

end Misc.Misc.Bstr_c
namespace Misc.Misc.Json_c

def add_indent (fuel : Nat) (b : Ptr) (indent : I32) : M Unit := do
  let mut b_v : Ptr := b
  let mut indent_v : I32 := indent
  if (decide (indent_v < (0 : I32))) then
    return ()
  let t1 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_20
  Misc.Bstr_c.bstr_xappend fuel Ptr.null b_v t1
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_1 < indent_v)) then break
    for _ in Once.mk do
      let t2 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_95
      Misc.Bstr_c.bstr_xappend fuel Ptr.null b_v t2
    let t3 : I32 := n_1
    let t4 : I32 ← SInt.add t3 1
    n_1 := t4
  pure ()

def add_dedent (fuel : Nat) (b : Ptr) (indent : I32) : M Unit := do
  let mut b_v : Ptr := b
  let mut indent_v : I32 := indent
  let mut n_1 : I32 := indent_v
  for _ in Fuel.mk fuel do
    if !(decide ((0 : I32) < n_1)) then break
    for _ in Once.mk do
      let t2 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_95
      Misc.Bstr_c.bstr_xappend fuel Ptr.null b_v t2
    let t3 : I32 := n_1
    let t4 : I32 ← SInt.sub t3 1
    n_1 := t4
  pure ()

end Misc.Misc.Json_c
