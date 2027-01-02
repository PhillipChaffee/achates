import Equiv.Assert
import Equiv.Gcd
import Equiv.Sim
import Equiv.SimTactic
import Equiv.SimCtr
import Equiv.MatchPort
/-!
# `mp_gcd` and `mp_lcm`

Both call FFmpeg's `av_gcd` (`Equiv/Gcd.lean`) and compute with 64 bits. The
second divides by what it returns; a divisor of 0 is undefined in C.
-/
namespace Equiv.Gcd
open Achates

/-- A 64-bit quotient C defines is the port's. -/
theorem div_ok {a b c : I64} (h : SInt.div a b = .ok c) :
    (i64 a / i64 b : Aeneas.Std.Result Aeneas.Std.I64) = .ok (i64 c) := by
  unfold SInt.div at h
  split at h
  · cases h
  rename_i h0
  unfold SInt.checked at h
  split at h
  · rename_i hr
    cases h
    have h0' : ((i64 b).val != 0) = true := by
      rw [bne_iff_ne]
      exact h0
    have hm : ¬ ((i64 a).val = Aeneas.Std.IScalar.min .I64 ∧ (i64 b).val = -1) := by
      rintro ⟨h1, h2⟩
      have h1' : a.toInt = -(2 ^ 63) := by rw [show a.toInt = (i64 a).val from rfl, h1]; simp [Aeneas.Std.I64.min_def, Aeneas.Std.I64.numBits]
      have h2' : b.toInt = -1 := h2
      rw [h1', h2'] at hr
      exact absurd hr (by decide)
    change Aeneas.Std.IScalar.div (i64 a) (i64 b) = _
    unfold Aeneas.Std.IScalar.div
    rw [ite_eq_left h0', ite_eq_left (by simpa using hm)]
    refine congrArg (fun z : BitVec 64 => Aeneas.Std.Result.ok (⟨z⟩ : Aeneas.Std.I64)) ?_
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv]
    exact (BitVec.toInt_ofInt _).symm
  · cases h

/-- A 64-bit product C defines is the port's. -/
theorem mul_ok {a b c : I64} (h : SInt.mul a b = .ok c) :
    (i64 a * i64 b : Aeneas.Std.Result Aeneas.Std.I64) = .ok (i64 c) := by
  rw [c_smul] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_imul]
    exact ite_eq_right hn

/-- A failed `assert` of both sides. -/
theorem asserted {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {init : M Unit}
    {k : Nat → Unit → M α} {m : Mem} {r : Aeneas.Std.Result γ} {n1 n2 n3 : Nat} {line : U32}
    (hs : StaticsReady init m) (h1 : StaticStr init n1) (h2 : StaticStr init n2)
    (h3 : StaticStr init n3) {e : Aeneas.Std.Error} (hr : r = .fail e) :
    Sim P (fun f => Libc.«__assert_fail» (.obj n1 0) (.obj n2 0) line (.obj n3 0) >>= k f) m r := by
  obtain ⟨x, y, z, hx⟩ := run_assert_fail line rfl rfl rfl (h1.at hs) (h2.at hs) (h3.at hs)
  exact Or.inr (Or.inr ⟨0, fun _ _ => ⟨_, run_bind_of_err hx, trivial⟩, _, hr⟩)

/-- An assertion of the port's that holds. -/
theorem passes {γ : Type} {b : Bool} {k : Unit → Aeneas.Std.Result γ} (h : b = true) :
    Aeneas.Std.bind (Aeneas.Std.massert (b = true)) k = k () := by
  rw [h, Aeneas.Std.massert, ite_eq_left rfl, Aeneas.Std.bind_ok]

/-- An assertion of the port's that does not. -/
theorem fails {γ : Type} {b : Bool} {k : Unit → Aeneas.Std.Result γ} (h : b = false) :
    Aeneas.Std.bind (Aeneas.Std.massert (b = true)) k = .fail .assertionFailure := by
  rw [h, Aeneas.Std.massert, ite_eq_right Bool.false_ne_true, Aeneas.Std.bind_fail]

/-- The port's test of an `int` against 0. -/
theorem nonzero (v : I32) : (i32 v != 0#i32) = (v != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  exact not_congr (i32_eq_iff v 0)

end Equiv.Gcd
