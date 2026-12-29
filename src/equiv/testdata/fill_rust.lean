/-! Test data: the port's `bstr_decode_hex` and its loop, as Aeneas
writes them. -/
namespace rmpv_misc

def bstr.bstr_decode_hex_loop
  (hex : Slice Std.U8) (arr : alloc.vec.Vec Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len hex
  if i >= 2#usize
  then
    let i1 ← Slice.index_usize hex 0#usize
    let a ← bstr.h_to_i i1
    let i2 ← Slice.index_usize hex 1#usize
    let b ← bstr.h_to_i i2
    let i3 := Slice.len hex
    let i4 ← lift (UScalar.hcast .I32 i3)
    let hex1 ← bstr.bstr_splice hex 2#i32 i4
    if a < 0#i32
    then ok none
    else
      if b < 0#i32
      then ok none
      else
        let i5 ← a <<< 4#i32
        let i6 ← lift (i5 ||| b)
        let i7 ← lift (IScalar.hcast .U8 i6)
        let arr1 ← alloc.vec.Vec.push arr i7
        bstr.bstr_decode_hex_loop hex1 arr1
  else ok (some arr)
partial_fixpoint

/-- [rmpv_misc::bstr::bstr_decode_hex]:
    Source: 'crates/misc/src/bstr.rs', lines 601:0-618:1
    Visibility: public -/
def bstr.bstr_decode_hex
  (hex : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len hex
  let i1 ← i / 2#usize
  let arr := alloc.vec.Vec.with_capacity Std.U8 i1
  bstr.bstr_decode_hex_loop hex arr

end rmpv_misc
