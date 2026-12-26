import Equiv.Basic
/-!
# Bytes at a pointer that may be NULL

`mp_save_to_file (path, data, size)` takes some bytes and their number,
and mpv's callers pass it an empty `bstr`, whose `start` is NULL. The port
takes one slice.
-/
namespace Equiv

/-- In `m`, the bytes `bs` are at `p`, or `p` is NULL and there are none. -/
def BytesAt (m : Achates.Mem) (p : Achates.Ptr) (bs : List Aeneas.Std.U8) : Prop :=
  Region m p bs ∨ (p = .null ∧ bs = [])

end Equiv
