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
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Int} (h0 : 0 ≤ i)
    (hi : i.toNat < bs.length) :
    (Mem.load U8 (.obj b (o + i))).run M = .ok (Loop.cU8 bs[i.toNat], M) :=
  Loop.rg_load hr hS.world.old i h0 hi

/-- `St.load_byte` at the view's first byte. -/
theorem St.load_byte0 (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) (hi : 0 < bs.length) :
    (Mem.load U8 (.obj b o)).run M = .ok (Loop.cU8 bs[0], M) := by
  have h := hS.load_byte hr (Int.le_refl 0) hi
  simpa only [Int.add_zero, Int.toNat_zero] using h

/-- `&p[0]`. -/
theorem St.add_view0 (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) :
    (Ptr.add (.obj b o) 1 (SInt.toInt (0 : I32))).run M = .ok (.obj b o, M) := by
  have h := Loop.rg_add0 hr hS.world.old 1 0 (by omega) (by omega)
  have h0 : SInt.toInt (0 : I32) = 0 := by decide
  rw [h0]
  simpa only [Int.zero_mul, Int.mul_zero, Int.add_zero] using h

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

/-- The value C makes of a pointer to a string and a length, as a view of
the string's first bytes. -/
theorem isBstr_prefix {m : Mem} {v : Agg} {p : Ptr} {k : Nat} {bs : List Aeneas.Std.U8}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hsz : v.bytes.size = 16)
    (hp : Agg.get Ptr v 0 = .ok p) (hn : Agg.get U64 v 8 = .ok (UInt.ofNat 64 k))
    (hr : Region m p bs) (hk : k ≤ bs.length) (hy : y.val = bs.take k) : IsBstr m v y := by
  have hl : y.length = k := by
    simp only [Aeneas.Std.Slice.length, hy, List.length_take]
    omega
  obtain ⟨b, o, rfl⟩ := region_obj hr
  exact ⟨hsz, _, hp, by rw [hl]; exact hn, by rw [hy]; exact Loop.region_take hr k⟩

/-- C's `(size_t)` of a pointer difference that is a count. -/
theorem toU_diff (k : Nat) : SInt.toU 64 (SInt.ofInt 64 (k : Int)) = UInt.ofNat 64 k := by
  show (⟨BitVec.ofInt 64 (BitVec.ofInt 64 (k : Int)).toInt⟩ : U64) = ⟨BitVec.ofNat 64 k⟩
  rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]

end

end Equiv
