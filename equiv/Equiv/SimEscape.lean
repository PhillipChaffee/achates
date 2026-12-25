import Equiv.SimRegrow
import Equiv.SimFill

/-!
# An escape taken off a `bstr` and appended to a talloc buffer

`mp_parse_escape (talloc_ctx, dst, code)` reads an escape at the start of
`*code`, appends the bytes it stands for to the buffer of `*dst`, and
moves `*code` past it. Its world is `Regrow` (`Equiv/SimRegrow.lean`).

The port's side is followed first. The statement's hypothesis that the
port returns a vector within the bound (`h_<dst>_room`) names what the
port returned, and the script takes that equation apart as the C side
goes: at a test, by the branch the C side took (`Sim.ite` and a lemma that
relates the two conditions); at a call, by the equation of the port's
call (`bind_ok_inv`), which is also what the callee's theorem needs to
know that the port's call returned (`Sim.call_ok`). So the C side steps
alone, and at the end the port's result is a term the state's world was
built for.
-/

namespace Equiv
open Achates

/-! ## The port's side, from its result -/

theorem ok_inj {α : Type} {a b : α} (h : (Aeneas.Std.Result.ok a) = .ok b) : a = b := by
  simp only [Aeneas.Std.Result.ok.injEq] at h
  exact h

/-! ## Tests -/

/-- `s.len < 1`. -/
theorem len_empty_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    decide (UInt.ofNat 64 s.length < SInt.toU 64 (1 : I32)) = true ↔ s.length = 0 := by
  rw [decide_eq_true_iff]
  show (UInt.ofNat 64 s.length).toNat < (SInt.toU 64 (1 : I32)).toNat ↔ _
  rw [uint64_toNat (length_lt s)]
  have : (SInt.toU 64 (1 : I32)).toNat = 1 := by decide
  omega

/-- `s.len >= c` for a constant `c`. -/
theorem len_ge_test {s : Aeneas.Std.Slice Aeneas.Std.U8} {c : I32} {u : Aeneas.Std.Usize}
    (h : (SInt.toU 64 c).toNat = u.val) :
    decide (UInt.ofNat 64 s.length ≥ SInt.toU 64 c) = true ↔ Aeneas.Std.Slice.len s ≥ u := by
  rw [decide_eq_true_iff]
  show (SInt.toU 64 c).toNat ≤ (UInt.ofNat 64 s.length).toNat ↔ u.val ≤ (Aeneas.Std.Slice.len s).val
  rw [uint64_toNat (length_lt s), h, Loop.slice_len_val]

/-- A byte of a view against a character constant. -/
theorem byte_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    (UInt.toS 32 (Loop.cU8 x) == c) = decide (x = u) := by
  rw [c_sbeq, c_utoS, h]
  show decide (x.bv.setWidth 32 = u.bv.setWidth 32) = decide (x = u)
  congr 1
  refine propext ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  apply Aeneas.Std.UScalar.eq_of_val_eq
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth] at h2
  have hx := x.bv.isLt
  have hu := u.bv.isLt
  show x.bv.toNat = u.bv.toNat
  omega

/-- A local `char` against 0, as the port's byte against 0. -/
theorem char_ne_test {c : I8} {u : Aeneas.Std.U8} (h : u.bv = c.bv) :
    (c != 0) = (u != 0#u8) := by
  rw [c_sbne, r_ubne]
  show (!decide (c.bv = 0#8)) = !decide (u.bv = 0#8)
  rw [h]

end Equiv
