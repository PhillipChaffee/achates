/-! Test data: the port of the same functions as Aeneas writes it. -/
namespace rmpv_misc

def bstr.bstr_xappend
  (s : alloc.vec.Vec Std.U8) (append : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← core.slice.Slice.is_empty append
  if b
  then ok s
  else
    let i := Slice.len append
    let i1 ← i + 1#usize
    bstr.resize_append i1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s append

@[rust_loop]
def json.add_indent_loop
  (b : alloc.vec.Vec Std.U8) (indent : Std.I32) (n : Std.I32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if n < indent
  then
    let s ← lift (Array.to_slice (Array.make 1#usize [ 32#u8 ]))
    let b1 ← bstr.bstr_xappend b s
    let n1 ← n + 1#i32
    json.add_indent_loop b1 indent n1
  else ok b
partial_fixpoint

def json.add_indent
  (b : alloc.vec.Vec Std.U8) (indent : Std.I32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if indent < 0#i32
  then ok b
  else
    let s ← lift (Array.to_slice (Array.make 1#usize [ 10#u8 ]))
    let b1 ← bstr.bstr_xappend b s
    json.add_indent_loop b1 indent 0#i32

end rmpv_misc
