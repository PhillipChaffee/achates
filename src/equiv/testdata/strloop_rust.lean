/-! Test data: the port of the same function as Aeneas writes it. -/
namespace rmpv_misc

@[rust_loop]
def bstr.bstr_find_in_list0_loop
  (s : Slice Std.U8) (strings : Slice (alloc.vec.Vec Std.U8))
  (case_sensitive : Bool) (n : Std.I32) :
  Result Std.I32
  := do
  let i ← lift (IScalar.hcast .Usize n)
  let i1 := Slice.len strings
  if i < i1
  then
    let order ←
      if case_sensitive
      then
        do
        let i2 ← lift (IScalar.hcast .Usize n)
        let v ← Slice.index_usize strings i2
        let s1 := alloc.vec.Vec.deref v
        bstr.bstrcmp0 s s1
      else
        do
        let i2 ← lift (IScalar.hcast .Usize n)
        let v ← Slice.index_usize strings i2
        let s1 := alloc.vec.Vec.deref v
        bstr.bstrcasecmp0 s s1
    if order = 0#i32
    then ok n
    else
      let n1 ← n + 1#i32
      bstr.bstr_find_in_list0_loop s strings case_sensitive n1
  else ok (-1)#i32
partial_fixpoint

@[reducible]
def bstr.bstr_find_in_list0
  (s : Slice Std.U8) (strings : Slice (alloc.vec.Vec Std.U8))
  (case_sensitive : Bool) :
  Result Std.I32
  := do
  bstr.bstr_find_in_list0_loop s strings case_sensitive 0#i32

end rmpv_misc
