/-! Test data: the port of the same function after its digit and byte
    branches moved into helpers (`cmp_numbers`, `cmp_bytes`), as Aeneas
    writes it. -/
namespace rmpv_misc

/-- [rmpv_misc::natural_sort::skip_zeros]: loop 0:
    Source: 'crates/misc/src/natural_sort.rs', lines 8:4-10:5 -/
@[rust_loop]
def natural_sort.skip_zeros_loop
  («name» : Slice Std.U8) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← clib.cstr_at «name» i
  if i1 = 48#u8
  then let i2 ← i + 1#usize
       natural_sort.skip_zeros_loop «name» i2
  else ok i
partial_fixpoint

/-- [rmpv_misc::natural_sort::skip_zeros]:
    Source: 'crates/misc/src/natural_sort.rs', lines 6:0-12:1 -/
@[reducible]
def natural_sort.skip_zeros
  («name» : Slice Std.U8) (start : Std.Usize) : Result Std.Usize := do
  natural_sort.skip_zeros_loop «name» start

/-- [rmpv_misc::natural_sort::skip_digits]: loop 0:
    Source: 'crates/misc/src/natural_sort.rs', lines 16:4-18:5 -/
@[rust_loop]
def natural_sort.skip_digits_loop
  («name» : Slice Std.U8) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← clib.cstr_at «name» i
  let b ← ctype.mp_isdigit i1
  if b
  then let i2 ← i + 1#usize
       natural_sort.skip_digits_loop «name» i2
  else ok i
partial_fixpoint

/-- [rmpv_misc::natural_sort::skip_digits]:
    Source: 'crates/misc/src/natural_sort.rs', lines 14:0-20:1 -/
@[reducible]
def natural_sort.skip_digits
  («name» : Slice Std.U8) (start : Std.Usize) : Result Std.Usize := do
  natural_sort.skip_digits_loop «name» start

/-- [rmpv_misc::natural_sort::cmp_digit_runs]: loop 0:
    Source: 'crates/misc/src/natural_sort.rs', lines 28:4-38:5 -/
@[rust_loop]
def natural_sort.cmp_digit_runs_loop
  (name1 : Slice Std.U8) (end1 : Std.Usize) (name2 : Slice Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (ret : Std.I32) :
  Result Std.I32
  := do
  if ret = 0#i32
  then
    if i1 < end1
    then
      let a ← clib.cstr_at name1 i1
      let b ← clib.cstr_at name2 i2
      let ret1 ←
        if a < b
        then ok (-1)#i32
        else if a > b
             then ok 1#i32
             else ok ret
      let i11 ← i1 + 1#usize
      let i21 ← i2 + 1#usize
      natural_sort.cmp_digit_runs_loop name1 end1 name2 i11 i21 ret1
    else ok ret
  else ok ret
partial_fixpoint

/-- [rmpv_misc::natural_sort::cmp_digit_runs]:
    Source: 'crates/misc/src/natural_sort.rs', lines 24:0-40:1 -/
@[reducible]
def natural_sort.cmp_digit_runs
  (name1 : Slice Std.U8) (start1 : Std.Usize) (end1 : Std.Usize)
  (name2 : Slice Std.U8) (start2 : Std.Usize) :
  Result Std.I32
  := do
  natural_sort.cmp_digit_runs_loop name1 end1 name2 start1 start2 0#i32

/-- [rmpv_misc::natural_sort::cmp_numbers]:
    Source: 'crates/misc/src/natural_sort.rs', lines 45:0-57:1 -/
def natural_sort.cmp_numbers
  (name1 : Slice Std.U8) (i1 : Std.Usize) (name2 : Slice Std.U8)
  (i2 : Std.Usize) :
  Result (Std.I32 × Std.Usize × Std.Usize)
  := do
  let i11 ← natural_sort.skip_zeros name1 i1
  let i21 ← natural_sort.skip_zeros name2 i2
  let end1 ← natural_sort.skip_digits name1 i11
  let end2 ← natural_sort.skip_digits name2 i21
  let i ← end1 - i11
  let i3 ← end2 - i21
  if i < i3
  then ok ((-1)#i32, end1, end2)
  else
    if i > i3
    then ok (1#i32, end1, end2)
    else
      let i4 ← natural_sort.cmp_digit_runs name1 i11 end1 name2 i21
      ok (i4, end1, end2)

/-- [rmpv_misc::natural_sort::cmp_bytes]:
    Source: 'crates/misc/src/natural_sort.rs', lines 60:0-68:1 -/
def natural_sort.cmp_bytes (a : Std.U8) (b : Std.U8) : Result Std.I32 := do
  if a < b
  then ok (-1)#i32
  else if a > b
       then ok 1#i32
       else ok 0#i32

/-- [rmpv_misc::natural_sort::mp_natural_sort_cmp]: loop 0:
    Source: 'crates/misc/src/natural_sort.rs', lines 75:4-102:1
    Visibility: public -/
@[rust_loop]
def natural_sort.mp_natural_sort_cmp_loop
  (name1 : Slice Std.U8) (name2 : Slice Std.U8) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result Std.I32
  := do
  let i ← clib.cstr_at name1 i1
  if i != 0#u8
  then
    let i3 ← clib.cstr_at name2 i2
    if i3 != 0#u8
    then
      let b ← ctype.mp_isdigit i
      if b
      then
        let b1 ← ctype.mp_isdigit i3
        if b1
        then
          let (ret, end1, end2) ← natural_sort.cmp_numbers name1 i1 name2 i2
          if ret != 0#i32
          then ok ret
          else natural_sort.mp_natural_sort_cmp_loop name1 name2 end1 end2
        else
          let i4 ← ctype.mp_tolower i
          let i5 ← ctype.mp_tolower i3
          let ret ← natural_sort.cmp_bytes i4 i5
          if ret != 0#i32
          then ok ret
          else
            let i11 ← i1 + 1#usize
            let i21 ← i2 + 1#usize
            natural_sort.mp_natural_sort_cmp_loop name1 name2 i11 i21
      else
        let i4 ← ctype.mp_tolower i
        let i5 ← ctype.mp_tolower i3
        let ret ← natural_sort.cmp_bytes i4 i5
        if ret != 0#i32
        then ok ret
        else
          let i11 ← i1 + 1#usize
          let i21 ← i2 + 1#usize
          natural_sort.mp_natural_sort_cmp_loop name1 name2 i11 i21
    else
      if i3 != 0#u8
      then ok (-1)#i32
      else if i != 0#u8
           then ok 1#i32
           else ok 0#i32
  else
    let i3 ← clib.cstr_at name2 i2
    if i3 != 0#u8
    then ok (-1)#i32
    else if i != 0#u8
         then ok 1#i32
         else ok 0#i32
partial_fixpoint

/-- [rmpv_misc::natural_sort::mp_natural_sort_cmp]:
    Source: 'crates/misc/src/natural_sort.rs', lines 72:0-102:1
    Visibility: public -/
@[reducible]
def natural_sort.mp_natural_sort_cmp
  (name1 : Slice Std.U8) (name2 : Slice Std.U8) : Result Std.I32 := do
  natural_sort.mp_natural_sort_cmp_loop name1 name2 0#usize 0#usize

end rmpv_misc
