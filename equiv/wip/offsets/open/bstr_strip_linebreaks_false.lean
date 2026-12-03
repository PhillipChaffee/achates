/-!
`bstr_strip_linebreaks` is false as stated: the two sides return different
values on a string of 2^31 + 2 bytes that ends in "\r\n" (and on one of
2^31 + 1 bytes that ends in "\n").

The C side calls `bstr_splice(str, 0, -2)`. The port calls
`bstr_splice(s, 0, (s.len() - 2) as i32)`. For a length `L` with
`L - 2 < 2^31` these agree: C adds `L` to the negative `end`, the port
passes the sum. For `L = 2^31 + 2` they do not:

* C: `end = (int)(-2 + L) = -2^31`; `(size_t)end > L`, so `end = (int)L`,
  which is negative; `end = max(end, 0) = 0`. The result has length 0.
* Port: the argument is `(L - 2) as i32 = -2^31`, which is negative, so the
  port's `bstr_splice` adds `L` again: `end = 2`. `2 <= L`, so the result is
  `s[0..2]`, of length 2.

The C side returns a value (no undefined behaviour: the pointer moves by 0
and `0 - 0` does not overflow), so `Equiv.Agree` asks for `IsBstr` of the C
result (length 0) with the port's result (length 2), which does not hold.

Below, the numbers of both sides, each checked by `decide`. This is the
arithmetic only, not a proof of the negation of the generated statement.
-/

namespace Equiv.StripLinebreaksFalse

/-- The length of the string. -/
def L : Nat := 2 ^ 31 + 2

/-! The C side, `bstr_splice(str, 0, -2)`. -/

/-- `end += str.len`, for `end = -2`. -/
def cEnd1 : BitVec 32 := BitVec.setWidth 32 (BitVec.signExtend 64 (-2#32) + BitVec.ofNat 64 L)
example : cEnd1.toInt = -2 ^ 31 := by decide
/-- `(size_t)end > str.len`: the minimum is `str.len`. -/
example : (BitVec.signExtend 64 cEnd1).toNat > L := by decide
/-- `end = (int)str.len`. -/
def cEnd2 : BitVec 32 := BitVec.setWidth 32 (BitVec.ofNat 64 L)
/-- It is negative, so `end = MPMAX(end, start) = 0`: length `0 - 0`. -/
example : cEnd2.toInt < 0 := by decide

/-! The port, `bstr_splice(s, 0, (s.len() - 2) as i32)`, with a 64-bit
`usize`. -/

/-- The argument `end`. -/
def rArg : BitVec 32 := BitVec.setWidth 32 (BitVec.ofNat 64 L - 2#64)
example : rArg.toInt < 0 := by decide
/-- `end = (end as usize).wrapping_add(s.len()) as i32`. -/
def rEnd1 : BitVec 32 := BitVec.setWidth 32 (BitVec.signExtend 64 rArg + BitVec.ofNat 64 L)
example : rEnd1 = 2#32 := by decide
/-- `end as usize > s.len()` is false: `end` stays 2, the result is `s[0..2]`. -/
example : ¬ (BitVec.signExtend 64 rEnd1).toNat > L := by decide

/-! The same with a 32-bit `usize`. -/

def rArg32 : BitVec 32 := BitVec.ofNat 32 L - 2#32
example : rArg32.toInt < 0 := by decide
example : rArg32 + BitVec.ofNat 32 L = 2#32 := by decide

end Equiv.StripLinebreaksFalse
