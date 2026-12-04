/-! Test data: the port of `fix.c`, as Aeneas would write it. -/
namespace rmpv_misc

def fix.add_one (x : Std.I32) : Result Std.I32 := do
  x + 1#i32

def fix.twice_plus (x : Std.I32) : Result Std.I32 := do
  let a ← fix.add_one x
  let b ← fix.add_one x
  a + b

def fix.is_small (x : Std.I32) : Result Bool := do
  ok (x < 10#i32)

def fix.pick (x : Std.I32) : Result Std.I32 := do
  if x > 0#i32
  then ok x
  else (-x)

def fix.from_table (i : Std.I32) : Result Std.I32 := do
  let j ← lift (i &&& 3#i32)
  Array.index_usize TABLE j

@[rust_loop]
def fix.sum_to_loop (n : Std.I32) (s : Std.I32) (i : Std.I32) : Result Std.I32 := do
  if i < n
  then
    let s1 ← s + i
    let i1 ← i + 1#i32
    fix.sum_to_loop n s1 i1
  else ok s
partial_fixpoint

def fix.sum_to (n : Std.I32) : Result Std.I32 := do
  fix.sum_to_loop n 0#i32 0#i32

axiom fix.declared_only (x : Std.I32) : Result Std.I32

def fix2.wrong_name (x : Std.I32) : Result Std.I32 := do
  x - 1#i32

def fix.apply (f : Std.I32 -> Result Std.I32) (x : Std.I32) : Result Std.I32 := do
  f x

def fix.low_byte (v : Std.U32) : Result Std.U8 := do
  ok (UScalar.cast .U8 v)

def fix.blen (s : Slice Std.U8) : Result Std.Usize := do
  ok (Slice.len s)

end rmpv_misc
