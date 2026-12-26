import Equiv.Host

/-!
# A number's first six hexadecimal digits, printed

`mp_mkostemps` (`misc/io_utils.c`) names a file with six characters that it
prints into a buffer of seven bytes: `mp_tprintf (7, "%06zx", v)`, where
mpv's macro makes the buffer and `mp_tprintf_buf` (`common/common.c`) hands
it to `vsnprintf`. The port computes the six characters
(`io_utils::mkostemps_name`).

* `Contract.tprintfName`: the contract of `mp_tprintf_buf` for this one
  call.
-/

namespace Equiv.Contract
open Achates

/-- The bytes of `"%06zx"`. -/
def nameFormat : List Aeneas.Std.U8 := [37#u8, 48#u8, 54#u8, 122#u8, 120#u8]

/-- `mp_tprintf_buf (buf, 7, "%06zx", v)` against the port's function `g`,
which gives the six characters: handed seven writable bytes at `buf`, apart
from the format, the C callee returns `buf`, leaves there the port's six
characters, none of them a NUL, and then a NUL, and writes no other byte.

C's `vsnprintf` pads the number to six digits and cuts what does not fit in
the buffer, so of a number of more digits the first six are left.
`docs/research/contract-check/tprintf_name_check.rs` checks it against glibc
and the port. -/
def tprintfName (f : Ptr → U64 → Ptr → List VArg → M Ptr)
    (g : Aeneas.Std.U64 → Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 6#usize)) : Prop :=
  ∀ (m : Mem) (buf fmt : Ptr) (v : U64),
    Host.Writable m buf 7 1 → Region m fmt (nameFormat ++ [⟨0⟩]) → ApartAt buf 7 fmt 6 →
    Equal (fun r m' y => UnchangedIn m m' [(buf, 7)] ∧ r = buf ∧
        Region m' buf (y.val ++ [⟨0⟩]) ∧ ∀ c ∈ y.val, c ≠ ⟨0⟩)
      (fun _ => f buf (7 : U64) fmt [.uint "long" v]) m (g ⟨v.bv⟩)

end Equiv.Contract
