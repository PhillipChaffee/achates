/-! Test data: the port's `mp_append_utf8_bstr`, its loop and `mp_log2`,
as Aeneas writes them. -/
namespace rmpv_misc

def common.mp_log2 (v : Std.U32) : Result Std.U32 := do
  if v = 0#u32
  then ok 0#u32
  else let i ← lift (core.num.U32.leading_zeros v)
       31#u32 - i

def common.mp_append_utf8_bstr_loop
  (codepoint : Std.U32) (data : Array Std.U8 8#usize) (n : Std.Usize)
  (shift : Std.U32) :
  Result ((Array Std.U8 8#usize) × Std.Usize)
  := do
  if shift >= 6#u32
  then
    let shift1 ← shift - 6#u32
    let i ← codepoint >>> shift1
    let i1 ← lift (i &&& 63#u32)
    let i2 ← lift (128#u32 ||| i1)
    let i3 ← lift (UScalar.cast .U8 i2)
    let a ← Array.update data n i3
    let n1 ← n + 1#usize
    common.mp_append_utf8_bstr_loop codepoint a n1 shift1
  else ok (data, n)
partial_fixpoint

def common.mp_append_utf8_bstr
  (buf : alloc.vec.Vec Std.U8) (codepoint : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let data := Array.repeat 8#usize 0#u8
  if codepoint < 128#u32
  then
    let i ← lift (UScalar.cast .U8 codepoint)
    let data1 ← Array.update data 0#usize i
    let n ← 0#usize + 1#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) data1
        { «end» := n }
    bstr.bstr_xappend buf s
  else
    let i ← lift (codepoint ||| 1#u32)
    let i1 ← common.mp_log2 i
    let i2 ← i1 + 4#u32
    let bytes ← i2 / 5#u32
    let i3 ← bytes - 1#u32
    let shift ← i3 * 6#u32
    let i4 ← 256#u32 >>> bytes
    let i5 ← 256#u32 - i4
    let i6 ← codepoint >>> shift
    let i7 ← lift (i5 ||| i6)
    let i8 ← lift (UScalar.cast .U8 i7)
    let a ← Array.update data 0#usize i8
    let n ← 0#usize + 1#usize
    let (data1, n1) ← common.mp_append_utf8_bstr_loop codepoint a n shift
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) data1
        { «end» := n1 }
    bstr.bstr_xappend buf s

end rmpv_misc
