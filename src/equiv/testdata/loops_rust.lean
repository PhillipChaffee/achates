/-! Test data: the ports of the same functions as Aeneas writes them. -/
namespace rmpv_misc

def bstr.bstrcspn_loop
  (s : Slice Std.U8) (reject : Slice Std.U8) (i : Std.I32) :
  Result Std.I32
  := do
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 := Slice.len s
  if i1 < i2
  then
    let i3 ← lift (IScalar.hcast .Usize i)
    let i4 ← Slice.index_usize s i3
    let o ← clib.strchr reject i4
    let b := core.option.Option.is_some o
    if b
    then ok i
    else let i5 ← i + 1#i32
         bstr.bstrcspn_loop s reject i5
  else ok i
partial_fixpoint

def bstr.bstrcspn
  (s : Slice Std.U8) (reject : Slice Std.U8) : Result Std.I32 := do
  bstr.bstrcspn_loop s reject 0#i32

def bstr.bstrspn_loop
  (s : Slice Std.U8) (accept : Slice Std.U8) (i : Std.I32) :
  Result Std.I32
  := do
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 := Slice.len s
  if i1 < i2
  then
    let i3 ← lift (IScalar.hcast .Usize i)
    let i4 ← Slice.index_usize s i3
    let o ← clib.strchr accept i4
    let b := core.option.Option.is_none o
    if b
    then ok i
    else let i5 ← i + 1#i32
         bstr.bstrspn_loop s accept i5
  else ok i
partial_fixpoint

def bstr.bstrspn
  (s : Slice Std.U8) (accept : Slice Std.U8) : Result Std.I32 := do
  bstr.bstrspn_loop s accept 0#i32

def bstr.bstr_lstrip_loop
  (s : Slice Std.U8) (i : Std.Usize) : Result Std.Usize := do
  let i1 := Slice.len s
  if i < i1
  then
    let i2 ← Slice.index_usize s i
    let b ← ctype.mp_isspace i2
    if b
    then let i3 ← i + 1#usize
         bstr.bstr_lstrip_loop s i3
    else ok i
  else ok i
partial_fixpoint

def bstr.bstr_lstrip (s : Slice Std.U8) : Result (Slice Std.U8) := do
  let i ← bstr.bstr_lstrip_loop s 0#usize
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    Std.U8) s { start := i }

def bstr.bstr_strip_loop
  (s : Slice Std.U8) (len : Std.Usize) : Result Std.Usize := do
  if len != 0#usize
  then
    let i ← len - 1#usize
    let i1 ← Slice.index_usize s i
    let b ← ctype.mp_isspace i1
    if b
    then bstr.bstr_strip_loop s i
    else ok len
  else ok len
partial_fixpoint

def bstr.bstr_strip (s : Slice Std.U8) : Result (Slice Std.U8) := do
  let s1 ← bstr.bstr_lstrip s
  let len := Slice.len s1
  let len1 ← bstr.bstr_strip_loop s1 len
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s1 { «end» := len1 }

def bstr.bstr_split_loop
  (s : Slice Std.U8) (sep : Slice Std.U8) (start : Std.I32) :
  Result Std.I32
  := do
  let i ← lift (IScalar.hcast .Usize start)
  let i1 := Slice.len s
  if i < i1
  then
    let i2 ← lift (IScalar.hcast .Usize start)
    let i3 ← Slice.index_usize s i2
    let o ← clib.strchr sep i3
    let b := core.option.Option.is_none o
    if b
    then ok start
    else let start1 ← start + 1#i32
         bstr.bstr_split_loop s sep start1
  else ok start
partial_fixpoint

def bstr.bstr_split
  (s : Slice Std.U8) (sep : Slice Std.U8) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let start ← bstr.bstr_split_loop s sep 0#i32
  let s1 ← bstr.bstr_cut s start
  let «end» ← bstr.bstrcspn s1 sep
  let rest ← bstr.bstr_cut s1 «end»
  let s2 ← bstr.bstr_splice s1 0#i32 «end»
  ok (s2, rest)

end rmpv_misc
