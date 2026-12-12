/-! Test data: the port of the same function as Aeneas writes it. -/
namespace rmpv_misc

def bstr.check_decoded_utf8
  (codepoint : Std.U32) (bytes : Std.I32) : Result Std.I32 := do
  if codepoint > 1114111#u32
  then ok bstr.BSTR_DECODE_OUT_OF_RANGE
  else
    if codepoint >= 55296#u32
    then
      if codepoint <= 57343#u32
      then ok bstr.BSTR_DECODE_OUT_OF_RANGE
      else
        let min ←
          if bytes = 2#i32
          then ok 128#u32
          else do
               let i ← 5#i32 * bytes
               let i1 ← i - 4#i32
               1#u32 <<< i1
        if codepoint < min
        then ok bstr.BSTR_DECODE_OVERLONG_ENCODING
        else ok (UScalar.hcast .I32 codepoint)
    else
      let min ←
        if bytes = 2#i32
        then ok 128#u32
        else do
             let i ← 5#i32 * bytes
             let i1 ← i - 4#i32
             1#u32 <<< i1
      if codepoint < min
      then ok bstr.BSTR_DECODE_OVERLONG_ENCODING
      else ok (UScalar.hcast .I32 codepoint)

/-- [rmpv_misc::bstr::decode_utf8_sequence]: loop 0:
    Source: 'crates/misc/src/bstr.rs', lines 373:4-381:5 -/
@[rust_loop]
def bstr.decode_utf8_sequence_loop
  (s : Slice Std.U8) (bytes : Std.I32) (codepoint : Std.U32) (pos : Std.Usize)
  (n : Std.I32) (truncated : Bool) :
  Result (Std.U32 × Std.Usize × Bool)
  := do
  if truncated
  then ok (codepoint, pos, truncated)
  else
    if n < bytes
    then
      let i := Slice.len s
      if pos = i
      then bstr.decode_utf8_sequence_loop s bytes codepoint pos n true
      else
        let i1 ← Slice.index_usize s pos
        let i2 ← lift (UScalar.cast .U32 i1)
        let i3 ← lift (i2 &&& 192#u32)
        if i3 != 128#u32
        then bstr.decode_utf8_sequence_loop s bytes codepoint pos n true
        else
          let i4 ← codepoint <<< 6#i32
          let i5 ← lift (UScalar.cast .U32 i1)
          let i6 ← lift (~~~ 192#u32)
          let i7 ← lift (i5 &&& i6)
          let codepoint1 ← lift (i4 ||| i7)
          let pos1 ← pos + 1#usize
          let n1 ← n + 1#i32
          bstr.decode_utf8_sequence_loop s bytes codepoint1 pos1 n1 truncated
    else ok (codepoint, pos, truncated)
partial_fixpoint

/-- [rmpv_misc::bstr::decode_utf8_sequence]:
    Source: 'crates/misc/src/bstr.rs', lines 364:0-386:1 -/
def bstr.decode_utf8_sequence
  (s : Slice Std.U8) (first : Std.U32) : Result (Std.I32 × Std.Usize) := do
  let i ← lift (UScalar.cast .U8 first)
  let bytes ← bstr.bstr_parse_utf8_code_length i
  if bytes < 1#i32
  then ok (bstr.BSTR_DECODE_OUT_OF_RANGE, 1#usize)
  else
    let i1 ← 127#u32 >>> bytes
    let codepoint ← lift (first &&& i1)
    let (codepoint1, pos, truncated) ←
      bstr.decode_utf8_sequence_loop s bytes codepoint 1#usize 1#i32 false
    if truncated
    then ok (bstr.BSTR_DECODE_TRUNCATED_SEQUENCE, pos)
    else let i2 ← bstr.check_decoded_utf8 codepoint1 bytes
         ok (i2, pos)

/-- [rmpv_misc::bstr::bstr_decode_partial_utf8]:
    Source: 'crates/misc/src/bstr.rs', lines 349:0-359:1
    Visibility: public -/
def bstr.bstr_decode_partial_utf8
  (s : Slice Std.U8) : Result (Std.I32 × (Slice Std.U8)) := do
  let b ← core.slice.Slice.is_empty s
  if b
  then ok ((-1)#i32, s)
  else
    let i ← Slice.index_usize s 0#usize
    let first ← lift (UScalar.cast .U32 i)
    if first < 128#u32
    then
      let i1 ← lift (UScalar.hcast .I32 first)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
          { start := 1#usize }
      ok (i1, s1)
    else
      let (res, pos) ← bstr.decode_utf8_sequence s first
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
          { start := pos }
      ok (res, s1)

end rmpv_misc
