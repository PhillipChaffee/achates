import Equiv.EscapePort

/-!
# What the port's `bstr_split` returns

Facts of the port alone, for a function that takes a string apart at a
separator (`mp_match_lang`, `Equiv/SimParts.lean`). What `bstr_split`
returns lies in its argument: some bytes, the part, then the rest
(`split_read`). So the parts of a string, one after another, are ranges of
that string, which is how the port keeps them, and each split of a string
that is not empty leaves a shorter one, which is the measure of the loop.
-/

namespace Equiv
open Aeneas.Std

/-- `&s[a..]` with `a` in range. -/
theorem slice_from_ok_val {s r : Slice U8} {a : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := a } = .ok r) : r.val = s.val.drop a.val := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp [Slice.drop]
  · exact absurd h fail_not_ok

/-- `&s[a..b]` with both in range. -/
theorem slice_range_ok (s : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ s.val.length) :
    ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = .ok r ∧ r.val = (s.val.drop a.val).take (b.val - a.val) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨hab, hb⟩]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-- A sum that a `usize` holds. -/
theorem usize_sum_ok {a b : Usize} (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b : Result Usize) = .ok c ∧ c.val = a.val + b.val := by
  refine Equiv.spec_exists (UScalar.add_spec ?_)
  rw [UScalar.max_def]
  simp only [Usize.max, Usize.numBits] at h
  omega

theorem not_neg {n : I32} (h : 0 ≤ n.val) : ¬ n < 0#i32 := by
  show ¬ n.val < (0#i32 : I32).val
  have : (0#i32 : I32).val = 0 := rfl
  omega

theorem not_past {s : Slice U8} {n : I32} (h0 : 0 ≤ n.val) (hn : n.val ≤ s.val.length) :
    ¬ IScalar.hcast .Usize n > Slice.len s := by
  show ¬ (Slice.len s).val < (IScalar.hcast .Usize n).val
  rw [(hcast_usize_val n (by decide)).1 h0, Loop.slice_len_val]
  omega

/-- `bstr_cut` of a count that is in the view drops as many bytes. -/
theorem cut_val {s r : Slice U8} {n : I32} (h : rmpv_misc.bstr.bstr_cut s n = .ok r)
    (h0 : 0 ≤ n.val) (hn : n.val ≤ s.val.length) : r.val = s.val.drop n.val.toNat := by
  unfold rmpv_misc.bstr.bstr_cut at h
  simp only [ite_eq_right (not_neg h0), ite_eq_right (not_past h0 hn), Aeneas.Std.lift,
    Aeneas.Std.bind_ok] at h
  have hv := (hcast_usize_val n (by decide)).1 h0
  rw [slice_from_ok_val h]
  exact congrArg (fun k => s.val.drop k) (by omega)

/-- `bstr_splice` of the bytes up to a count that is in the view. -/
theorem splice_val {s r : Slice U8} {n : I32} (h : rmpv_misc.bstr.bstr_splice s 0#i32 n = .ok r)
    (h0 : 0 ≤ n.val) (hn : n.val ≤ s.val.length) : r.val = s.val.take n.val.toNat := by
  unfold rmpv_misc.bstr.bstr_splice at h
  obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  split at h
  · rename_i hb'
    rw [← hb, decide_eq_true_iff] at hb'
    cases Result.ok_injective h
    rw [List.length_eq_zero_iff.mp (show s.val.length = 0 from hb'), List.take_nil]
  have hz : ¬ (0#i32 : I32) > 0#i32 := by decide
  have hle : ¬ IScalar.hcast .Usize (0#i32 : I32) > Slice.len s :=
    not_past (by decide) (by simp)
  simp only [ite_eq_right (not_neg h0), ite_eq_right (not_past h0 hn), ite_eq_right hz,
    ite_eq_right (not_neg (n := 0#i32) (by decide)), ite_eq_right hle, Aeneas.Std.lift,
    Aeneas.Std.bind_ok] at h
  have hv := (hcast_usize_val n (by decide)).1 h0
  have h00 : (0#i32 : I32).val = 0 := rfl
  have e0 : (IScalar.hcast .Usize (0#i32 : I32)).val = 0 := by
    have := (hcast_usize_val (0#i32 : I32) (by decide)).1 (by decide)
    omega
  have hend : (if n > 0#i32 then (.ok n : Result I32) else .ok 0#i32) = .ok n := by
    split
    · rfl
    · rename_i hng
      have h1 : ¬ (0#i32 : I32).val < n.val := hng
      have h2 : n.val = (0#i32 : I32).val := by omega
      rw [IScalar.eq_of_val_eq h2]
  rw [hend, Aeneas.Std.bind_ok] at h
  have h1 : (IScalar.hcast .Usize (0#i32 : I32)).val ≤ (IScalar.hcast .Usize n).val := by
    rw [e0]
    exact Nat.zero_le _
  have h2 : (IScalar.hcast .Usize n).val ≤ s.val.length := by
    have := hv
    omega
  obtain ⟨r', hr', hrv⟩ := slice_range_ok s _ _ h1 h2
  obtain rfl : r' = r := Result.ok_injective (hr'.symm.trans h)
  rw [hrv, e0, List.drop_zero, Nat.sub_zero]
  exact congrArg (fun k => s.val.take k) (by omega)

theorem i32_succ {a b : I32} (h : (a + 1#i32 : Result I32) = .ok b) : b.val = a.val + 1 := by
  have h' := @IScalar.add_equiv _ a 1#i32
  rw [h, Result.match.ok] at h'
  have : (1#i32 : I32).val = 1 := rfl
  omega

theorem index_lt {s : Slice U8} {i : I32} (h0 : 0 ≤ i.val)
    (h : IScalar.hcast .Usize i < Slice.len s) : i.val < s.val.length := by
  have h1 : (IScalar.hcast .Usize i).val < (Slice.len s).val := h
  rw [Loop.slice_len_val] at h1
  have := (hcast_usize_val i (by decide)).1 h0
  omega

/-- The two loops of `bstr_split` stop where they stand or go on by one:
over the separators, and up to the next. -/
theorem split_loop_range {s sep : Slice U8} : ∀ k (i j : I32), s.val.length - i.val.toNat = k →
    0 ≤ i.val → i.val ≤ s.val.length → rmpv_misc.bstr.bstr_split_loop s sep i = .ok j →
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j hk h0 hi h
    rw [rmpv_misc.bstr.bstr_split_loop.eq_1] at h
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    split at h
    · rename_i hlt
      have hlt := index_lt h0 hlt
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact ⟨le_refl _, hi⟩
      · obtain ⟨i1, h1, h⟩ := Equiv.bind_eq_ok h
        have h1 := i32_succ h1
        have := ih _ (by omega) i1 j rfl (by omega) (by omega) h
        omega
    · cases Result.ok_injective h
      exact ⟨le_refl _, hi⟩

theorem cspn_loop_range {s sep : Slice U8} : ∀ k (i j : I32), s.val.length - i.val.toNat = k →
    0 ≤ i.val → i.val ≤ s.val.length → rmpv_misc.bstr.bstrcspn_loop s sep i = .ok j →
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i j hk h0 hi h
    rw [rmpv_misc.bstr.bstrcspn_loop.eq_1] at h
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    split at h
    · rename_i hlt
      have hlt := index_lt h0 hlt
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact ⟨le_refl _, hi⟩
      · obtain ⟨i1, h1, h⟩ := Equiv.bind_eq_ok h
        have h1 := i32_succ h1
        have := ih _ (by omega) i1 j rfl (by omega) (by omega) h
        omega
    · cases Result.ok_injective h
      exact ⟨le_refl _, hi⟩

/-- A string that does not start with a separator has a first part that is
not empty. -/
theorem split_moves {s sep : Slice U8} {j : I32} (hs : 0 < s.val.length)
    (h1 : rmpv_misc.bstr.bstr_split_loop s sep 0#i32 = .ok 0#i32)
    (h2 : rmpv_misc.bstr.bstrcspn s sep = .ok j) : 0 < j.val := by
  have h00 : (0#i32 : I32).val = 0 := rfl
  unfold rmpv_misc.bstr.bstrcspn at h2
  rw [rmpv_misc.bstr.bstr_split_loop.eq_1] at h1
  rw [rmpv_misc.bstr.bstrcspn_loop.eq_1] at h2
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h1 h2
  have hlt : IScalar.hcast .Usize (0#i32 : I32) < Slice.len s := by
    show (IScalar.hcast .Usize (0#i32 : I32)).val < (Slice.len s).val
    have := (hcast_usize_val (0#i32 : I32) (by decide)).1 (by decide)
    rw [Loop.slice_len_val]
    omega
  rw [ite_eq_left hlt] at h1 h2
  obtain ⟨c, hc, h1⟩ := Equiv.bind_eq_ok h1
  rw [hc, Aeneas.Std.bind_ok] at h2
  obtain ⟨o, ho, h1⟩ := Equiv.bind_eq_ok h1
  rw [ho, Aeneas.Std.bind_ok] at h2
  have next : ∀ {r : I32}, (0#i32 + 1#i32 : Result I32) = .ok r → r.val = 1 := fun h => by
    have := i32_succ h
    omega
  cases o with
  | some p =>
    rw [ite_eq_right (by simp [core.option.Option.is_none])] at h1
    obtain ⟨i1, hi1, h1⟩ := Equiv.bind_eq_ok h1
    have := next hi1
    have := split_loop_range _ i1 _ rfl (by omega) (by omega) h1
    omega
  | none =>
    rw [ite_eq_right (by simp [core.option.Option.is_some])] at h2
    obtain ⟨i1, hi1, h2⟩ := Equiv.bind_eq_ok h2
    have := next hi1
    have := cspn_loop_range _ i1 _ rfl (by omega) (by omega) h2
    omega

/-- What `bstr_split` returns: after some bytes of the string, `k` of them,
the part, then the rest, which is shorter than the string. -/
theorem split_read {s sep a b : Slice U8} (h : rmpv_misc.bstr.bstr_split s sep = .ok (a, b)) :
    ∃ k, k + a.val.length + b.val.length = s.val.length ∧
      a.val = (s.val.drop k).take a.val.length ∧ b.val = s.val.drop (k + a.val.length) ∧
      (0 < s.val.length → b.val.length < s.val.length) := by
  have h00 : (0#i32 : I32).val = 0 := rfl
  unfold rmpv_misc.bstr.bstr_split at h
  obtain ⟨i, hi, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨j, hj, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨r, hr, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨a', ha, h⟩ := Equiv.bind_eq_ok h
  cases Result.ok_injective h
  have hri := split_loop_range _ _ _ rfl (by omega) (by omega) hi
  have hv1 := cut_val hs1 (by omega) hri.2
  have hrj := cspn_loop_range _ _ _ rfl (by omega) (by omega) hj
  have hvb := cut_val hr (by omega) hrj.2
  have hva := splice_val ha (by omega) hrj.2
  have hl1 : s1.val.length = s.val.length - i.val.toNat := by rw [hv1, List.length_drop]
  have hla : a.val.length = j.val.toNat := by
    rw [hva, List.length_take]
    omega
  have hlb : b.val.length = s1.val.length - j.val.toNat := by rw [hvb, List.length_drop]
  refine ⟨i.val.toNat, by omega, by rw [hla, ← hv1, hva], ?_, fun hpos => ?_⟩
  · rw [hvb, hv1, List.drop_drop, hla]
  · rcases Nat.eq_zero_or_pos i.val.toNat with hz | hp
    · have hi0 : i = 0#i32 := IScalar.eq_of_val_eq (by omega)
      subst hi0
      have hss : s1 = s := (Slice.eq_iff _ _).mpr (by rw [hv1, hz, List.drop_zero])
      subst hss
      have := split_moves hpos hi hj
      omega
    · omega

end Equiv
