/-! `bstr_strip_linebreaks` as generated is false. This file checks the
arithmetic of the counterexample; it does not run the two functions on a
memory holding the string.

Input: a string of `len = 2^31 + 2` bytes that ends in "\r\n" (or of
`2^31 + 1` bytes that ends in "\n" without "\r" before it).

C calls `bstr_splice(str, 0, -2)`. The port calls
`bstr_splice(s, 0, s.len().wrapping_sub(2) as i32)`. The two `end`
arguments differ, and `bstr_splice` treats a negative `end` as counted from
the end, so when `(len - 2) as i32` is itself negative the port adds `len` a
second time.

* C: `end = (int)((size_t)-2 + len) = -2^31`; `(size_t)end > len`, so
  `end = (int)len = -2^31 + 2`; `end = max(end, start = 0) = 0`. The result
  has length 0. No step is undefined in the model.
* Rust: `end = (len - 2) as i32 = -2^31 < 0`, so
  `end = (end as usize + len) as i32 = 2`; `2 ≤ len`; `max(2, 0) = 2`. The
  result is `s[0..2]`, of length 2.

`IsBstr m' r y` asks the C length field to equal `y.length`: 0 against 2.
The Rust port is the side that differs from the C source (it should pass
`-2` and `-1`). -/

namespace Equiv.Wip.Tables

/-- The length of the string, as a `size_t`. -/
def len : BitVec 64 := 2 ^ 31 + 2

/-- `bstr_splice`'s `end` after its two adjustments, from the `end` passed. -/
def spliceEnd (e : BitVec 32) : BitVec 32 :=
  let e1 := if e.slt 0 then (e.signExtend 64 + len).setWidth 32 else e
  let e2 := if (e1.signExtend 64).ult len then e1 else
    if e1.signExtend 64 = len then e1 else len.setWidth 32
  if (0 : BitVec 32).slt e2 then e2 else 0

/-- C passes `-2`: the result has length 0. -/
theorem c_end : spliceEnd (-2) = 0 := by decide

/-- The port passes `(len - 2) as i32`: the result has length 2. -/
theorem rust_end : spliceEnd ((len - 2).setWidth 32) = 2 := by decide

end Equiv.Wip.Tables
#print axioms Equiv.Wip.Tables.c_end
#print axioms Equiv.Wip.Tables.rust_end
