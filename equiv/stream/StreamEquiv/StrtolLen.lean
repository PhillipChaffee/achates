import Equiv.CookiePort

/-!
# How far `strtol` reads

The port's model of `strtol` takes no more bytes than the string has, so C's
`*endptr` points into the string or at its NUL.
-/

namespace Equiv.StreamGen
open Aeneas.Std rmpv_stream Equiv.Cookies

theorem cat_in {s : List U8} {i : Nat} (h : Loop.cat s i ≠ 0#u8) : i < s.length :=
  Nat.lt_of_not_ge fun hc => h (Loop.cat_ge hc)

theorem space_ne {c : U8} (h : rmpv_stream.rmpv_misc.clib.isspace c = .ok true) : c ≠ 0#u8 := by
  rintro rfl
  revert h
  unfold rmpv_stream.rmpv_misc.clib.isspace
  simp

theorem sign_loop_le {s : Slice U8} : ∀ (n : Nat) (i j : Usize), s.length - i.val ≤ n → i.val ≤ s.length →
    rmpv_stream.rmpv_misc.clib.scan_sign_loop s i = .ok j → j.val ≤ s.length := by
  intro n
  induction n with
  | zero =>
    intro i j hn hi h
    rw [rmpv_stream.rmpv_misc.clib.scan_sign_loop.eq_def, cstr_at_eq, bind_ok, Loop.cat_ge (show s.val.length ≤ i.val by
      have : s.val.length = s.length := rfl
      omega)] at h
    rw [show rmpv_stream.rmpv_misc.clib.isspace 0#u8 = .ok false by unfold rmpv_stream.rmpv_misc.clib.isspace; simp, bind_ok] at h
    cases Result.ok_injective h
    exact hi
  | succ n ih =>
    intro i j hn hi h
    rw [rmpv_stream.rmpv_misc.clib.scan_sign_loop.eq_def, cstr_at_eq, bind_ok] at h
    obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
    cases b with
    | false => cases Result.ok_injective h; exact hi
    | true =>
      obtain ⟨i1, h1, h⟩ := Equiv.bind_eq_ok h
      have e := Equiv.Cookies.add_ok h1
      have e1 : (1#usize : Usize).val = 1 := rfl
      have := cat_in (space_ne hb)
      have : s.val.length = s.length := rfl
      exact ih i1 j (by omega) (by omega) h

theorem sign_le {s : Slice U8} {y : Bool × Usize} (h : rmpv_stream.rmpv_misc.clib.scan_sign s = .ok y) :
    y.2.val ≤ s.length := by
  unfold rmpv_stream.rmpv_misc.clib.scan_sign at h
  obtain ⟨i, h1, h⟩ := Equiv.bind_eq_ok h
  have hi := sign_loop_le _ _ _ (Nat.le_refl _) (Nat.zero_le _) h1
  rw [cstr_at_eq, bind_ok] at h
  have e1 : (1#usize : Usize).val = 1 := rfl
  have hl : s.val.length = s.length := rfl
  split at h
  · rename_i hc
    obtain ⟨i2, h2, h⟩ := Equiv.bind_eq_ok h
    cases Result.ok_injective h
    have := cat_in (s := s.val) (i := i.val) (by rw [hc]; decide)
    have := Equiv.Cookies.add_ok h2
    show i2.val ≤ _
    omega
  · rename_i hc
    obtain ⟨i2, h2, h⟩ := Equiv.bind_eq_ok h
    cases Result.ok_injective h
    have := cat_in (s := s.val) (i := i.val) (by rw [hc]; decide)
    have := Equiv.Cookies.add_ok h2
    show i2.val ≤ _
    omega
  · cases Result.ok_injective h
    exact hi

theorem lower_zero : rmpv_stream.rmpv_misc.clib.tolower 0#u8 = .ok 0#u8 := by
  unfold rmpv_stream.rmpv_misc.clib.tolower
  simp

theorem prefix_ne {c l : U8} {p : I32} (hl : l ≠ 0#u8) (h : rmpv_stream.rmpv_misc.clib.is_prefix c l 0#i32 p = .ok true) :
    c ≠ 0#u8 := by
  rintro rfl
  unfold rmpv_stream.rmpv_misc.clib.is_prefix at h
  rw [if_pos rfl, lower_zero, bind_ok] at h
  have := Result.ok_injective h
  simp at this
  exact hl this.symm

/-- The base is one of four, and the digits start in the string. -/
theorem base_le {s : Slice U8} {i : Usize} {y : I32 × Usize × Bool} (hi : i.val ≤ s.length)
    (h : rmpv_stream.rmpv_misc.clib.scan_base_prefix s i 0#i32 true = .ok y) :
    y.2.1.val ≤ s.length ∧ (y.1 = 10#i32 ∨ y.1 = 16#i32 ∨ y.1 = 2#i32 ∨ y.1 = 8#i32) := by
  have e1 : (1#usize : Usize).val = 1 := rfl
  have e2 : (2#usize : Usize).val = 2 := rfl
  have hl : s.val.length = s.length := rfl
  unfold rmpv_stream.rmpv_misc.clib.scan_base_prefix at h
  rw [cstr_at_eq, bind_ok] at h
  split at h
  · rw [if_pos rfl] at h
    cases Result.ok_injective h
    exact ⟨hi, .inl rfl⟩
  · obtain ⟨i2, h2, h⟩ := Equiv.bind_eq_ok h
    rw [cstr_at_eq, bind_ok] at h
    have e := Equiv.Cookies.add_ok h2
    obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
    cases b with
    | true =>
      have := cat_in (prefix_ne (by decide) hb)
      obtain ⟨i3, h3, h⟩ := Equiv.bind_eq_ok h
      have := Equiv.Cookies.add_ok h3
      cases Result.ok_injective h
      exact ⟨show i3.val ≤ _ by omega, .inr (.inl rfl)⟩
    | false =>
      rw [if_neg (by decide), if_pos rfl] at h
      obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
      cases b with
      | true =>
        have := cat_in (prefix_ne (by decide) hb)
        obtain ⟨i3, h3, h⟩ := Equiv.bind_eq_ok h
        have := Equiv.Cookies.add_ok h3
        cases Result.ok_injective h
        exact ⟨show i3.val ≤ _ by omega, .inr (.inr (.inl rfl))⟩
      | false =>
        rw [if_neg (by decide), if_pos rfl] at h
        cases Result.ok_injective h
        exact ⟨hi, .inr (.inr (.inr rfl))⟩

theorem digit_zero : rmpv_stream.rmpv_misc.clib.digit_value 0#u8 = .ok 36#u32 := by
  unfold rmpv_stream.rmpv_misc.clib.digit_value
  simp

theorem digits_loop_le {s : Slice U8} {b : U32} {c l : U64} (hb : b.val ≤ 36) :
    ∀ (n : Nat) (i : Usize) (a : U64) (o : Bool) (y : U64 × Usize × Bool), s.length - i.val ≤ n →
      i.val ≤ s.length → rmpv_stream.rmpv_misc.clib.scan_digits_loop s b c l i a o = .ok y → y.2.1.val ≤ s.length := by
  have hstop : 36#u32 ≥ b := hb
  have hl : s.val.length = s.length := rfl
  intro n
  induction n with
  | zero =>
    intro i a o y hn hi h
    rw [rmpv_stream.rmpv_misc.clib.scan_digits_loop.eq_def, cstr_at_eq, bind_ok, Loop.cat_ge (by omega), digit_zero,
      bind_ok, if_pos hstop] at h
    cases Result.ok_injective h
    exact hi
  | succ n ih =>
    intro i a o y hn hi h
    rw [rmpv_stream.rmpv_misc.clib.scan_digits_loop.eq_def, cstr_at_eq, bind_ok] at h
    obtain ⟨d, hd, h⟩ := Equiv.bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact hi
    · rename_i hc
      have hlt : i.val < s.val.length := cat_in fun h0 => by
        rw [h0, digit_zero] at hd
        cases Result.ok_injective hd
        exact hc hstop
      obtain ⟨⟨a1, o1⟩, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨i1, h1, h⟩ := Equiv.bind_eq_ok h
      have e := Equiv.Cookies.add_ok h1
      have e1 : (1#usize : Usize).val = 1 := rfl
      exact ih i1 a1 o1 y (by omega) (by omega) h

/-- What `strtol` takes of a string, for the base 0. -/
theorem strtoll_le {s : Slice U8} {r : rmpv_stream.rmpv_misc.clib.Strtoll} (h : rmpv_stream.rmpv_misc.clib.strtoll s 0#i32 = .ok r) :
    r.consumed.val ≤ s.length := by
  unfold rmpv_stream.rmpv_misc.clib.strtoll at h
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h
  obtain ⟨⟨ng, a, n, o⟩, h1, h⟩ := Equiv.bind_eq_ok h
  have hn : n.val ≤ s.length := by
    unfold rmpv_stream.rmpv_misc.clib.scan_integer at h1
    obtain ⟨⟨ng', i⟩, h2, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨⟨b1, i1, pf⟩, h3, h1⟩ := Equiv.bind_eq_ok h1
    obtain ⟨hi1, hb⟩ := base_le (sign_le h2) h3
    simp only [lift, bind_ok] at h1
    obtain ⟨⟨a', e, o'⟩, h4, h1⟩ := Equiv.bind_eq_ok h1
    have he : e.val ≤ s.length := by
      unfold rmpv_stream.rmpv_misc.clib.scan_digits at h4
      simp only [lift, bind_ok] at h4
      obtain ⟨c, -, h4⟩ := Equiv.bind_eq_ok h4
      obtain ⟨l, -, h4⟩ := Equiv.bind_eq_ok h4
      refine digits_loop_le ?_ _ _ _ _ _ (Nat.le_refl _) hi1 h4
      rcases hb with hb | hb | hb | hb <;> (dsimp only at hb; subst hb; decide)
    dsimp only at hi1 he
    change (if e = i1 then (if pf = true then _ else _) else _) = _ at h1
    by_cases hc : e = i1
    · rw [if_pos hc] at h1
      cases pf
      rotate_left
      · obtain ⟨c, h5, h1⟩ := Equiv.bind_eq_ok h1
        cases Result.ok_injective h1
        have := Equiv.SanitizeLen.sub_ok h5
        omega
      · cases Result.ok_injective h1
        exact Nat.zero_le _
    · rw [if_neg hc] at h1
      cases Result.ok_injective h1
      exact he
  obtain ⟨lim, -, h⟩ := Equiv.bind_eq_ok h
  simp only [lift, bind_ok] at h
  repeat' split at h
  all_goals (cases Result.ok_injective h; exact hn)

end Equiv.StreamGen
