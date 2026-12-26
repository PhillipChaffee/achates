import Equiv.SimUtf8
import Equiv.SimFill
import Equiv.PortLen

/-!
# The length of a sanitized string

`bstr_sanitize_utf8_latin1` writes two bytes for each byte that is not
UTF-8 and copies the others: at most twice the bytes, for a caller that
goes on with the result.
-/
namespace Equiv.SanitizeLen
open Aeneas.Std rmpv_misc

theorem add_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x - y : Result (UScalar ty)) = .ok z) :
    x.val = z.val + y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact e.2.1

/-- What `extend_from_slice` leaves. -/
theorem extend_len {v w : alloc.vec.Vec U8} {s : Slice U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok w) :
    w.val.length = v.val.length + s.val.length := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [list_clone_u8, result_bind_ok] at h
    cases Result.ok_injective h
    rw [alloc.vec.Vec.from_val, List.length_append]
  · exact absurd h fail_not_ok

theorem xappend_len {v w : alloc.vec.Vec U8} {s : Slice U8} (h : bstr.bstr_xappend v s = .ok w) :
    w.val.length = v.val.length + s.val.length := by
  unfold bstr.bstr_xappend at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases Result.ok_injective hb
  split at h
  · rename_i he
    cases Result.ok_injective h
    have : s.val.length = 0 := of_decide_eq_true he
    omega
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact extend_len h

theorem decode_fail {s next : Slice U8} {r : I32} (h : bstr.bstr_decode_utf8 s = .ok (r, next))
    (h0 : r.val < 0) : next = s := by
  unfold bstr.bstr_decode_utf8 at h
  obtain ⟨⟨r', n'⟩, -, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hn
    cases Result.ok_injective h
    have : (0#i32 : I32).val ≤ r.val := hn
    have k : (0#i32 : I32).val = 0 := rfl
    omega
  · cases Result.ok_injective h
    rfl

theorem loop_len (n : Nat) : ∀ {s left : Slice U8} {new v : alloc.vec.Vec U8} {b b' : Bool}
    {o o' : Usize}, s.val.length < 2 ^ 20 → left.val.length ≤ n → new.val.length ≤ 2 * o.val →
    (b = true → 0 < new.val.length ∧ 0 < s.val.length) →
    bstr.bstr_sanitize_utf8_latin1_loop s new b left o = .ok (v, b', o') →
    v.val.length ≤ 2 * o'.val ∧ (b' = true → 0 < v.val.length ∧ 0 < s.val.length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s left new v b b' o o' hsz hn hv hb h
    rw [bstr.bstr_sanitize_utf8_latin1_loop.eq_def] at h
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective he
    split at h
    · cases Result.ok_injective h
      exact ⟨hv, hb⟩
    rename_i hne
    have hne : left.val.length ≠ 0 := fun h => hne (decide_eq_true h)
    obtain ⟨⟨r, next⟩, hd, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · rename_i hr
      have hr : r.val < 0 := hr
      have hnx : next.val.length = left.val.length := by rw [decode_fail hd hr]
      obtain ⟨pos, h0, h⟩ := bind_eq_ok h
      obtain ⟨s1, h1, h⟩ := bind_eq_ok h
      obtain ⟨new1, h2, h⟩ := bind_eq_ok h
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨i3, h3, h⟩ := bind_eq_ok h
      cases Result.ok_injective h3
      obtain ⟨new2, h4, h⟩ := bind_eq_ok h
      obtain ⟨left1, h5, h⟩ := bind_eq_ok h
      obtain ⟨o1, h6, h⟩ := bind_eq_ok h
      have e6 := add_ok h6
      have e0 := sub_ok h0
      rw [Loop.slice_len_val, Loop.slice_len_val] at e0
      have e1 := xappend_len h2
      have e5 := index_from_len h5
      have k1 : (1#usize : Usize).val = 1 := rfl
      have er : s1.val.length = pos.val - o.val ∧ o.val ≤ pos.val ∧ pos.val ≤ s.val.length := by
        simp only [core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeUsizeSlice.index] at h1
        split at h1
        · rename_i hle
          cases Result.ok_injective h1
          rw [Slice.from_val]
          simp only [List.slice, List.length_take, List.length_drop]
          have h1 : o.val ≤ pos.val := hle.1
          have h2 : pos.val ≤ s.val.length := hle.2
          omega
        · simp at h1
      obtain ⟨w, hw, x, hx, hx1, hx2⟩ := putc_ok new1 i2 (by omega)
      cases Result.ok_injective (hw.symm.trans h4)
      have e4 : new2.val.length = new1.val.length + x.length := by rw [hx, List.length_append]
      exact ih left1.val.length (by omega) hsz (Nat.le_refl _) (by omega) (fun _ => by omega) h
    · rename_i hr
      have hr : ¬ r.val < 0 := hr
      have := decode_utf8_lt hd (by omega)
      exact ih next.val.length (by omega) hsz (Nat.le_refl _) hv hb h

/-- `bstr_sanitize_utf8_latin1` at most doubles the string, and gives none
where there is nothing to replace. -/
theorem sanitize_len {s : Slice U8} {v : alloc.vec.Vec U8} (hs : s.val.length < 2 ^ 20)
    (h : bstr.bstr_sanitize_utf8_latin1 s = .ok (some v)) :
    v.val.length ≤ 2 * s.val.length ∧ 0 < v.val.length ∧ 0 < s.val.length := by
  unfold bstr.bstr_sanitize_utf8_latin1 at h
  obtain ⟨⟨new, rep, o⟩, hl, h⟩ := bind_eq_ok h
  have h1 := loop_len _ hs (Nat.le_refl _) (by simp) (fun h => absurd h Bool.false_ne_true) hl
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · rename_i hr
    have h0 := h1.2 hr
    split at h
    · obtain ⟨s1, h2, h⟩ := bind_eq_ok h
      obtain ⟨new1, h3, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have := index_from_len h2
      have := xappend_len h3
      omega
    · rename_i hne
      cases Result.ok_injective h
      have : o.val = s.val.length := by simpa using hne
      omega
  · simp at h

/-- The same of `mp_iconv_to_utf8`. -/
theorem iconv_len {s cp : Slice U8} {f : I32} {v : alloc.vec.Vec U8}
    (hs : s.val.length < 2 ^ 20) (h : charset_conv.mp_iconv_to_utf8 s cp f = .ok (some v)) :
    v.val.length ≤ 2 * s.val.length ∧ 0 < v.val.length ∧ 0 < s.val.length := by
  unfold charset_conv.mp_iconv_to_utf8 at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  · exact sanitize_len hs h

end Equiv.SanitizeLen
