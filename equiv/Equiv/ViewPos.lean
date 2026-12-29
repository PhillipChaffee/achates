import Equiv.BstrRef
import Equiv.Struct
/-!
# A pointer into a `bstr` argument that the C side may store

`term_disp_width (bstr str, int max_width, const unsigned char **cut_pos)`
stores through `cut_pos` a pointer into the bytes of `str` where it stops
before their end, and leaves the caller's pointer alone where it does not.
The port takes and returns the position as a number: the offset of the
pointer from the start of the bytes, or the number it was given
(`src/equiv/viewpos.rs`).
-/
open Achates
namespace Equiv

/-- `p` points to 8 bytes the C side may write a pointer into: in a live
block it may write, aligned as a pointer. -/
def PtrSlot (m : Mem) (p : Ptr) : Prop :=
  ∃ b o, p = .obj b o ∧ AccessOk m b o 8 8 true

/-- What the call leaves at `p`: nothing written, in all of the caller's
memory, where the port returns the position `x` it was given; or the
pointer to the byte at the position `y` the port returns, counted from the
start of the bytes of `v`. -/
def PosAfter (m m' : Mem) (p : Ptr) (v : Agg) (x y : Aeneas.Std.Usize) : Prop :=
  (Unchanged m m' ∧ y = x) ∨
    ∃ b o, Agg.get Ptr v 0 = .ok (.obj b o) ∧ FieldIs m' p 0 Ptr (.obj b (o + (y.val : Int)))

end Equiv
