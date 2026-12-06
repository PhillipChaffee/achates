/-! Test data: a C function as `achates emit` writes it (`stream/cookies.c`),
and two variants the allocation template does not take. -/
namespace Stream
namespace Stream.Cookies_c

def col_dup (fuel : Nat) (talloc_ctx : Ptr) (src : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut src_v : Ptr := src
  let mut length_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add src_v 1 (SInt.toInt length_1)
    let t2 : I8 ← Mem.load I8 t1
    if !(decide ((SInt.toS 32 t2) > (31 : I32))) then break
    let t3 : I32 := length_1
    let t4 : I32 ← SInt.add t3 1
    length_1 := t4
  let t5 : Ptr ← Talloc.ta_xstrndup talloc_ctx_v src_v (SInt.toU 64 length_1)
  return t5

def two_counters (fuel : Nat) (talloc_ctx : Ptr) (src : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut src_v : Ptr := src
  let mut length_1 : I32 := (0 : I32)
  let mut seen_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add src_v 1 (SInt.toInt length_1)
    let t2 : I8 ← Mem.load I8 t1
    if !(decide ((SInt.toS 32 t2) > (31 : I32))) then break
    let t3 : I32 := length_1
    let t4 : I32 ← SInt.add t3 1
    length_1 := t4
    seen_1 := t4
  let t5 : Ptr ← Talloc.ta_xstrndup talloc_ctx_v src_v (SInt.toU 64 length_1)
  return t5

def with_local (fuel : Nat) (talloc_ctx : Ptr) (src : Ptr) : M Ptr := do
  let length_1 ← Mem.alloca 4 4
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut src_v : Ptr := src
    Mem.store length_1 (0 : I32)
    for _ in Fuel.mk fuel do
      let t0 : I32 ← Mem.load I32 length_1
      let t1 : Ptr ← Ptr.add src_v 1 (SInt.toInt t0)
      let t2 : I8 ← Mem.load I8 t1
      if !(decide ((SInt.toS 32 t2) > (31 : I32))) then break
      let t4 : I32 ← SInt.add t0 1
      Mem.store length_1 t4
    let t6 : I32 ← Mem.load I32 length_1
    let t5 : Ptr ← Talloc.ta_xstrndup talloc_ctx_v src_v (SInt.toU 64 t6)
    pure t5)
  Mem.popFrame [length_1]
  pure result

end Stream.Cookies_c
end Stream
