import Equiv.SplitPort
import Equiv.Regrow

/-!
# The length of decoded hex digits

`bstr_decode_hex` gives one byte for two digits: what the port's result
measures (`decode_len`), for a caller that goes on with the length.
-/
namespace Equiv
open Aeneas.Std

/-- A small `usize` as an `int`. -/
theorem hcast_small {z : Usize} (h : z.val < 2 ^ 31) : (UScalar.hcast .I32 z : I32).val = z.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `bstr_splice (s, 2, s.len)` drops two bytes. -/
theorem splice_two {s r : Slice U8}
    (h : rmpv_misc.bstr.bstr_splice s 2#i32 (UScalar.hcast .I32 (Slice.len s)) = .ok r)
    (h2 : 2 ≤ s.val.length) (hs : s.val.length < 2 ^ 31) : r.val.length = s.val.length - 2 := by
  have hh := hcast_hcast_len s hs
  have hv : ((UScalar.hcast .I32 (Slice.len s) : I32)).val = s.val.length := by
    have hl : (Slice.len s).val = s.val.length := Loop.slice_len_val s
    rw [hcast_small (by omega), hl]
  generalize (UScalar.hcast .I32 (Slice.len s) : I32) = n at h hh hv
  unfold rmpv_misc.bstr.bstr_splice at h
  obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  have hb0 : b = false := by
    rw [← hb]
    exact decide_eq_false (by show ¬ s.val.length = 0; omega)
  subst hb0
  have hz : (2#i32 : I32) > 0#i32 := by decide
  have hle : ¬ IScalar.hcast .Usize (2#i32 : I32) > Slice.len s :=
    not_past (by decide) (by show (2 : Int) ≤ _; omega)
  have hgt : n > 2#i32 ∨ n = 2#i32 := by
    by_cases h' : n > 2#i32
    · exact .inl h'
    · refine .inr (IScalar.eq_of_val_eq ?_)
      have h1 : ¬ (2#i32 : I32).val < n.val := h'
      have h3 : (2#i32 : I32).val = 2 := rfl
      omega
  have hend : (if n > 2#i32 then (.ok n : Result I32) else .ok 2#i32) = .ok n := by
    rcases hgt with h' | h'
    · rw [ite_eq_left h']
    · rw [h']; split <;> rfl
  have h0 : 0 ≤ n.val := by omega
  simp only [ite_eq_right (not_neg h0), ite_eq_right (not_past (s := s) h0 (by omega)), ite_eq_left hz,
    ite_eq_right (not_neg (n := 2#i32) (by decide)), ite_eq_right hle, Aeneas.Std.lift,
    Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false, hend] at h
  have e2 : (IScalar.hcast .Usize (2#i32 : I32)).val = 2 := by
    have := (hcast_usize_val (2#i32 : I32) (by decide)).1 (by decide)
    have h3 : (2#i32 : I32).val = 2 := rfl
    omega
  have en : (IScalar.hcast .Usize n).val = s.val.length := by
    have := (hcast_usize_val n (by decide)).1 h0
    omega
  obtain ⟨r', hr', hrv⟩ := slice_range_ok s (IScalar.hcast .Usize (2#i32 : I32))
    (IScalar.hcast .Usize n) (by omega) (by omega)
  obtain rfl : r' = r := Result.ok_injective (hr'.symm.trans h)
  rw [hrv, List.length_take, List.length_drop]
  omega

theorem decode_loop_len (n : Nat) : ∀ {s : Slice U8} {a v : alloc.vec.Vec U8},
    s.val.length ≤ n → s.val.length < 2 ^ 31 →
    rmpv_misc.bstr.bstr_decode_hex_loop s a = .ok (some v) →
    v.val.length = a.val.length + s.val.length / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s a v hn hs h
    rw [rmpv_misc.bstr.bstr_decode_hex_loop] at h
    by_cases h2 : 2 ≤ s.val.length
    · rw [if_pos (by show (2#usize : Usize).val ≤ _; exact h2)] at h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨a1, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨b1, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨i4, h4, h⟩ := Equiv.bind_eq_ok h
      cases Result.ok_injective h4
      obtain ⟨s2, hs2, h⟩ := Equiv.bind_eq_ok h
      have hl := splice_two hs2 h2 hs
      split at h
      · simp at h
      split at h
      · simp at h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨x, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨a2, ha2, h⟩ := Equiv.bind_eq_ok h
      have hp : a2.val.length = a.val.length + 1 := by
        unfold alloc.vec.Vec.push at ha2
        dsimp only at ha2
        split at ha2
        · cases Result.ok_injective ha2
          simp [alloc.vec.Vec.from_val]
        · simp at ha2
      have := ih s2.val.length (by omega) (Nat.le_refl _) (by omega) h
      omega
    · rw [if_neg (by show ¬ (2#usize : Usize).val ≤ _; exact h2)] at h
      cases Result.ok_injective h
      omega

/-- The bytes `bstr_decode_hex` gives are half as many as the digits. -/
theorem decode_len {s : Slice U8} {v : alloc.vec.Vec U8} (hs : s.val.length < 2 ^ 31)
    (h : rmpv_misc.bstr.bstr_decode_hex s = .ok (some v)) :
    v.val.length = s.val.length / 2 := by
  unfold rmpv_misc.bstr.bstr_decode_hex at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  have := decode_loop_len _ (Nat.le_refl _) hs h
  have h0 : ∀ i : Usize, (alloc.vec.Vec.with_capacity U8 i).val.length = 0 := fun i => by
    simp [alloc.vec.Vec.with_capacity]
  rw [this, h0]
  omega

end Equiv
