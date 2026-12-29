namespace rmpv_misc

/-- The port's `vsnprintf`, cut short. -/
def cprintf.vsnprintf (fmt : Slice Std.U8) (args : Slice cprintf.PrintfArg) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) cprintf.PrintfError) := do
  fail .panic

/-- [rmpv_misc::bstr::resize_append]:
    Source: 'crates/misc/src/bstr.rs', lines 506:0-509:1 -/
def bstr.resize_append (append_min : Std.Usize) : Result Unit := do
  let i ← core.num.Usize.MAX / 2#usize
  massert (append_min < i)

/-- [rmpv_misc::bstr::bstr_xappend_vasprintf]:
    Source: 'crates/misc/src/bstr.rs', lines 548:0-565:1
    Visibility: public -/
def bstr.bstr_xappend_vasprintf
  (s : alloc.vec.Vec Std.U8) (fmt : Slice Std.U8)
  (args : Slice cprintf.PrintfArg) :
  Result ((core.result.Result Std.I32 cprintf.PrintfError) × (alloc.vec.Vec
    Std.U8))
  := do
  let r ← cprintf.vsnprintf fmt args
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let size := alloc.vec.Vec.len val
    let i ← size + 1#usize
    bstr.resize_append i
    let s1 := alloc.vec.Vec.deref val
    let s2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s s1
    let i1 ← lift (UScalar.hcast .I32 size)
    ok (core.result.Result.Ok i1, s2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Std.I32 (core.convert.FromSame cprintf.PrintfError) residual
    ok (r1, s)

/-- [rmpv_misc::bstr::bstr_xappend_asprintf]:
    Source: 'crates/misc/src/bstr.rs', lines 532:0-538:1
    Visibility: public -/
def bstr.bstr_xappend_asprintf
  (s : alloc.vec.Vec Std.U8) (fmt : Slice Std.U8)
  (args : Slice cprintf.PrintfArg) :
  Result ((core.result.Result Std.I32 cprintf.PrintfError) × (alloc.vec.Vec
    Std.U8))
  := do
  bstr.bstr_xappend_vasprintf s fmt args

end rmpv_misc
