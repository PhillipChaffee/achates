/-! Test data: the port of the same function as Aeneas writes it. -/
namespace rmpv_misc

@[rust_loop]
def bstr.bstr_find_loop
  (haystack : Slice Std.U8) (needle : Slice Std.U8) (i : Std.I32) :
  Result Std.I32
  := do
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 := Slice.len haystack
  if i1 < i2
  then
    let i3 := Slice.len haystack
    let i4 ← lift (UScalar.hcast .I32 i3)
    let s ← bstr.bstr_splice haystack i i4
    let b ← bstr.bstr_startswith s needle
    if b
    then ok i
    else let i5 ← i + 1#i32
         bstr.bstr_find_loop haystack needle i5
  else ok (-1)#i32
partial_fixpoint

/-- [rmpv_misc::bstr::bstr_find]:
    Source: 'crates/misc/src/bstr.rs', lines 139:0-148:1
    Visibility: public -/
@[reducible]
def bstr.bstr_find
  (haystack : Slice Std.U8) (needle : Slice Std.U8) : Result Std.I32 := do
  bstr.bstr_find_loop haystack needle 0#i32

end rmpv_misc
