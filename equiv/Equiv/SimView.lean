import Equiv.SimFrame
import Equiv.LoopLibc

/-!
# Views of the caller's bytes inside a function that leaves them alone

The steps of `Equiv/SimFrame.lean` read a function's locals. These read
the caller's memory through a view (`IsBstr`, `Region`): a byte of it, a
pointer moved inside it, the distance of two pointers into it. Every fact
about a view is a fact about the memory `m` at the function's call, so it
stays as it is while the function runs.
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n j : Nat} {fr : List Slot}

theorem St.load_byte (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Nat} (hi : i < bs.length) :
    (Mem.load U8 (.obj b (o + (i : Int)))).run M = .ok (Loop.cU8 bs[i], M) := by
  have h := Loop.rg_load hr hS.world.old (i : Int) (Int.natCast_nonneg i) (by simpa using hi)
  simpa only [Int.toNat_natCast] using h

/-- `St.load_byte` at the view's first byte. -/
theorem St.load_byte0 (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) (hi : 0 < bs.length) :
    (Mem.load U8 (.obj b o)).run M = .ok (Loop.cU8 bs[0], M) := by
  have h := hS.load_byte hr hi
  simpa only [Int.ofNat_zero, Int.natCast_zero, Int.add_zero] using h

theorem St.add_view (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Int} (h0 : 0 ≤ i)
    (h1 : i ≤ bs.length) : (Ptr.add (.obj b o) 1 i).run M = .ok (.obj b (o + i), M) := by
  have h := Loop.rg_add0 hr hS.world.old 1 i (by omega) (by omega)
  simpa only [Int.natCast_one, Int.mul_one] using h

/-- A C string of the caller's, inside the function. -/
theorem St.cstr (hS : St (Still m n) m.blocks.size fr M) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) : IsCStr M p s := hS.region h

/-- `p - q` for `p` that is `i` bytes past `q`, inside a view that starts
at `q`. -/
theorem St.diff_view (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Nat} (hi : i < 2 ^ 63) :
    (Ptr.diff (.obj b (o + (i : Int))) (.obj b o) 1).run M = .ok (SInt.ofInt 64 (i : Int), M) := by
  rw [Loop.run_diff_rg hr hS.world.old i, if_neg (by omega)]

/-- C's `(size_t)` of a pointer difference that is a count. -/
theorem toU_diff (k : Nat) : SInt.toU 64 (SInt.ofInt 64 (k : Int)) = UInt.ofNat 64 k := by
  show (⟨BitVec.ofInt 64 (BitVec.ofInt 64 (k : Int)).toInt⟩ : U64) = ⟨BitVec.ofNat 64 k⟩
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]

end

end Equiv
