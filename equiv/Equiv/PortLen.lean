import Equiv.SimGrown
/-!
# The port's views are no longer than what they view

A caller of `bstr_split_tok` or `bstr_strip` that asks for a short argument
needs its parts short as well (`split_tok_left`, `strip_len`; the right part
is `split_tok_len` of `Equiv/SimGrown.lean`).
-/
namespace Equiv

theorem port_to_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s { «end» := i } =
        .ok y) : y.length ≤ s.length := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    show (Aeneas.Std.Slice.from _ _).val.length ≤ s.val.length
    rw [Aeneas.Std.Slice.from_val]
    simp only [List.slice, List.length_take, List.length_drop]
    omega
  · simp at h

theorem port_range_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {i j : Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) s
        { start := i, «end» := j } = .ok y) : y.length ≤ s.length := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    show (Aeneas.Std.Slice.from _ _).val.length ≤ s.val.length
    rw [Aeneas.Std.Slice.from_val]
    simp only [List.slice, List.length_take, List.length_drop]
    omega
  · simp at h

theorem splice_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {a b : Aeneas.Std.I32}
    (h : rmpv_misc.bstr.bstr_splice s a b = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_splice at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    exact Nat.le_refl _
  · repeat obtain ⟨_, -, h⟩ := bind_eq_ok h
    dsimp only at h
    split at h
    · exact port_from_len h
    · repeat obtain ⟨_, -, h⟩ := bind_eq_ok h
      exact port_range_len h

theorem split_tok_left {s t : Aeneas.Std.Slice Aeneas.Std.U8}
    {y : Bool × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_split_tok s t = .ok y) : y.2.1.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_split_tok at h
  repeat (first
    | (obtain ⟨_, h1, h⟩ := bind_eq_ok h; have h2 := splice_len h1)
    | (obtain ⟨_, -, h⟩ := bind_eq_ok h))
  cases Aeneas.Std.Result.ok_injective h
  exact h2

theorem strip_len {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_strip s = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_strip rmpv_misc.bstr.bstr_lstrip at h
  obtain ⟨s1, h1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact Nat.le_trans (port_to_len h) (port_from_len h1)

theorem bstr0_len {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr0 s = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr0 rmpv_misc.clib.cstr at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact port_to_len h

theorem bstr_cut_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {n : Aeneas.Std.I32}
    (h : rmpv_misc.bstr.bstr_cut s n = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_cut at h
  repeat (first | exact port_from_len h | obtain ⟨_, -, h⟩ := bind_eq_ok h)

theorem split_tok_right {s t : Aeneas.Std.Slice Aeneas.Std.U8}
    {y : Bool × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_split_tok s t = .ok y) : y.2.2.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_split_tok at h
  repeat (first
    | (obtain ⟨_, h1, h⟩ := bind_eq_ok h; have h2 := bstr_cut_len h1)
    | (obtain ⟨_, -, h⟩ := bind_eq_ok h))
  cases Aeneas.Std.Result.ok_injective h
  exact h2

end Equiv
