/-! Test data: the port of `col_dup` as Aeneas writes it, and its helper. -/
namespace rmpv_stream

def cookies.above_31 (c : Std.U8) : Result Bool := do
  let i ← lift (UScalar.hcast .I8 c)
  ok (i > 31#i8)

@[rust_loop]
def cookies.col_dup_loop
  (src : Slice Std.U8) (length : Std.Usize) : Result Std.Usize := do
  let i ← rmpv_misc.clib.cstr_at src length
  let b ← cookies.above_31 i
  if b
  then let length1 ← length + 1#usize
       cookies.col_dup_loop src length1
  else ok length
partial_fixpoint

def cookies.col_dup (src : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let length ← cookies.col_dup_loop src 0#usize
  rmpv_misc.clib.strndup src length

end rmpv_stream
