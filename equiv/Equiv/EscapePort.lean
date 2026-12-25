import Equiv.LoopFrame
import Equiv.Measure
import Equiv.SimEscape
import Equiv.SimUtf8
import Equiv.TaLoop

/-!
# What the port's escape functions return

Facts of the port alone, for the callers of `mp_parse_escape`
(`Equiv/SimUnescape.lean`): the vector only grows, an escape that was read
appended at least one byte, and what is left of the code is no longer than
the code was. A loop over the escapes of a string has its measure from the
last, and from the first two that its buffer stays within the bound of the
vector the port returned, and is no NULL once an escape was read.
-/

namespace Equiv
open Aeneas.Std

theorem append_val {v w : alloc.vec.Vec U8} {s : Slice U8}
    (h : rmpv_misc.bstr.bstr_xappend v s = .ok w) : w.val = v.val ++ s.val := by
  unfold rmpv_misc.bstr.bstr_xappend at h
  obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  split at h
  · rename_i hb'
    rw [← hb, decide_eq_true_iff] at hb'
    cases Result.ok_injective h
    rw [List.length_eq_zero_iff.mp (show s.val.length = 0 from hb'), List.append_nil]
  · obtain ⟨i, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    unfold alloc.vec.Vec.extend_from_slice at h
    split at h
    · simp only [list_clone_u8, result_bind_ok] at h
      cases Result.ok_injective h
      simp
    · exact absurd h fail_not_ok

theorem append_len {v w : alloc.vec.Vec U8} {s : Slice U8}
    (h : rmpv_misc.bstr.bstr_xappend v s = .ok w) :
    w.val.length = v.val.length + s.val.length := by
  rw [append_val h, List.length_append]

/-- `bstr_cut` drops bytes. -/
theorem cut_len_le {s r : Slice U8} {n : I32} (h : rmpv_misc.bstr.bstr_cut s n = .ok r) :
    r.val.length ≤ s.val.length := by
  unfold rmpv_misc.bstr.bstr_cut at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  have := index_from_len h
  omega

/-- `bstr_cut` of a count that is in the view drops as many bytes. -/
theorem cut_len {s r : Slice U8} {n : I32} (h : rmpv_misc.bstr.bstr_cut s n = .ok r)
    (h0 : 0 ≤ n.val) (hn : n.val ≤ s.val.length) : r.val.length + n.val = s.val.length := by
  unfold rmpv_misc.bstr.bstr_cut at h
  have hv := (hcast_usize_val n (by decide)).1 h0
  have h1 : ¬ n < 0#i32 := by
    show ¬ n.val < (0#i32 : I32).val
    have : (0#i32 : I32).val = 0 := rfl
    omega
  have h2 : ¬ IScalar.hcast .Usize n > Slice.len s := by
    show ¬ (Slice.len s).val < (IScalar.hcast .Usize n).val
    rw [hv, Loop.slice_len_val]
    omega
  simp only [ite_eq_right h1, ite_eq_right h2, Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  have := index_from_len h
  rw [hv] at this
  omega

/-- The encoding loop of `mp_append_utf8_bstr` only counts up. -/
theorem utf8_loop_len (cp : U32) : ∀ x : Array U8 8#usize × Usize × U32, ∀ y,
    rmpv_misc.common.mp_append_utf8_bstr_loop cp x.1 x.2.1 x.2.2 = .ok y →
      x.2.1.val ≤ y.2.val := by
  intro x
  induction hx : x.2.2.val using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    obtain ⟨a, n, sh⟩ := x
    intro y h
    dsimp only at hx h ⊢
    rw [rmpv_misc.common.mp_append_utf8_bstr_loop.eq_1] at h
    split at h
    · obtain ⟨sh1, hsh, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨a1, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := Equiv.bind_eq_ok h
      have h1 := uadd_val hn1
      have h2 : sh.val = sh1.val + 6 := by
        have h' := @UScalar.sub_equiv _ sh 6#u32
        rw [hsh, Result.match.ok] at h'
        have : (6#u32 : U32).val = 6 := rfl
        omega
      have := ih sh1.val (by omega) ⟨a1, n1, sh1⟩ rfl y h
      dsimp only at this
      omega
    · cases Result.ok_injective h
      exact Nat.le_refl _

/-- `mp_append_utf8_bstr` appends at least one byte. -/
theorem utf8_grows {v w : alloc.vec.Vec U8} {cp : U32}
    (h : rmpv_misc.common.mp_append_utf8_bstr v cp = .ok w) : v.val.length < w.val.length := by
  have key : ∀ {d : Array U8 8#usize} {e : Usize} {s : Slice U8},
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) d { «end» := e } = .ok s →
      1 ≤ e.val → rmpv_misc.bstr.bstr_xappend v s = .ok w → v.val.length < w.val.length := by
    intro d e s hs he hw
    obtain ⟨h1, h2⟩ := r_index_to_ok hs
    have h3 := append_len hw
    rw [h1, List.length_take] at h3
    omega
  have one : ∀ {n : Usize}, (0#usize + 1#usize : Result Usize) = .ok n → 1 ≤ n.val := by
    intro n hn
    have := uadd_val hn
    have h1 : (1#usize : Usize).val = 1 := rfl
    omega
  unfold rmpv_misc.common.mp_append_utf8_bstr at h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨n, hn, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨s, hs, h⟩ := Equiv.bind_eq_ok h
    exact key hs (one hn) h
  · iterate 12 obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨n, hn, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨⟨d, k⟩, hl, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨s, hs, h⟩ := Equiv.bind_eq_ok h
    exact key hs (Nat.le_trans (one hn) (utf8_loop_len cp ⟨_, n, _⟩ _ hl)) h

/-- What a caller of `mp_parse_escape` knows of its result: the vector only
grows, and where an escape was read, at least one byte was appended and at
least one byte of the code was taken. -/
def EscapeRead (v : alloc.vec.Vec U8) (s : Slice U8)
    (y : (Bool × Slice U8) × alloc.vec.Vec U8) : Prop :=
  v.val.length ≤ y.2.val.length ∧ y.1.2.val.length ≤ s.val.length ∧
    (y.1.1 = true → v.val.length < y.2.val.length ∧ y.1.2.val.length < s.val.length)

theorem escapeRead_none {v : alloc.vec.Vec U8} {s r : Slice U8}
    (h : r.val.length ≤ s.val.length) : EscapeRead v s ((false, r), v) :=
  ⟨Nat.le_refl _, h, nofun⟩

theorem escapeRead_some {v w : alloc.vec.Vec U8} {s s1 r : Slice U8} {n : I32}
    (hv : v.val.length < w.val.length) (hc : rmpv_misc.bstr.bstr_cut s1 n = .ok r)
    (hs : s1.val.length ≤ s.val.length) (h0 : 0 < n.val) (hn : n.val ≤ s1.val.length) :
    EscapeRead v s ((true, r), w) := by
  have := cut_len hc (by omega) hn
  exact ⟨Nat.le_of_lt hv, by dsimp only; omega, fun _ => ⟨hv, by dsimp only; omega⟩⟩

theorem byte_grows {v w : alloc.vec.Vec U8} {u : U8}
    {h1 : [u].length = (1#usize : Usize).val}
    (h : rmpv_misc.bstr.bstr_xappend v (Array.to_slice (Array.make 1#usize [u] h1)) = .ok w) :
    v.val.length < w.val.length := by
  have := append_len h
  have h2 : (Array.to_slice (Array.make 1#usize [u] h1)).val.length = 1 := rfl
  omega

theorem parse_hex_read {v : alloc.vec.Vec U8} {s : Slice U8} {y}
    (h : rmpv_misc.common.parse_hex_escape v s = .ok y) (hs : 3 ≤ s.val.length) :
    EscapeRead v s y := by
  unfold rmpv_misc.common.parse_hex_escape at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    obtain ⟨w, hw, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨r, hr, h⟩ := Equiv.bind_eq_ok h
    cases Result.ok_injective h
    exact escapeRead_some (byte_grows hw) hr (Nat.le_refl _) (by decide) (by simpa using hs)
  · cases Result.ok_injective h
    exact escapeRead_none (Nat.le_refl _)

theorem parse_pair_read {v : alloc.vec.Vec U8} {s : Slice U8} {c : U32} {y}
    (h : rmpv_misc.common.parse_surrogate_pair v s c = .ok y) : EscapeRead v s y := by
  unfold rmpv_misc.common.parse_surrogate_pair at h
  dsimp only at h
  obtain ⟨i1, hi1, h⟩ := Equiv.bind_eq_ok h
  have hv : i1.val = 11 := uadd_val hi1
  split at h
  · cases Result.ok_injective h
    exact escapeRead_none (Nat.le_refl _)
  · rename_i hlt
    have h11 : 11 ≤ s.val.length := by
      have h1 : ¬ (Slice.len s).val < i1.val := hlt
      rw [Loop.slice_len_val, hv] at h1
      omega
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact escapeRead_none (Nat.le_refl _)
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact escapeRead_none (Nat.le_refl _)
    obtain ⟨i4, hi4, h⟩ := Equiv.bind_eq_ok h
    have h6 : i4.val = 6 := iadd_ok hi4
    obtain ⟨s1, hs1, h⟩ := Equiv.bind_eq_ok h
    have hl1 := cut_len hs1 (by omega) (by omega)
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    split at h
    · split at h
      · cases Result.ok_injective h
        exact escapeRead_none (by omega)
      split at h
      · cases Result.ok_injective h
        exact escapeRead_none (by omega)
      iterate 5 obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨w, hw, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨r, hr, h⟩ := Equiv.bind_eq_ok h
      cases Result.ok_injective h
      have h5 : (5#i32 : I32).val = 5 := rfl
      exact escapeRead_some (utf8_grows hw) hr (by omega) (by decide) (by omega)
    · cases Result.ok_injective h
      exact escapeRead_none (by omega)

theorem parse_unicode_read {v : alloc.vec.Vec U8} {s : Slice U8} {y}
    (h : rmpv_misc.common.parse_unicode_escape v s = .ok y) (hs : 5 ≤ s.val.length) :
    EscapeRead v s y := by
  have hput : ∀ {c : U32}, (do
      let dst1 ← rmpv_misc.common.mp_append_utf8_bstr v c
      let s1 ← rmpv_misc.bstr.bstr_cut s 5#i32
      Result.ok ((true, s1), dst1)) = .ok y → EscapeRead v s y := by
    intro c h
    obtain ⟨w, hw, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨r, hr, h⟩ := Equiv.bind_eq_ok h
    cases Result.ok_injective h
    have h5 : (5#i32 : I32).val = 5 := rfl
    exact escapeRead_some (utf8_grows hw) hr (Nat.le_refl _) (by decide) (by omega)
  unfold rmpv_misc.common.parse_unicode_escape at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  · split at h
    · cases Result.ok_injective h
      exact escapeRead_none (Nat.le_refl _)
    split at h
    · split at h
      · exact parse_pair_read h
      · exact hput h
    · exact hput h
  · cases Result.ok_injective h
    exact escapeRead_none (Nat.le_refl _)

theorem parse_escape_read {v : alloc.vec.Vec U8} {s : Slice U8} {y}
    (h : rmpv_misc.common.mp_parse_escape v s = .ok y) : EscapeRead v s y := by
  unfold rmpv_misc.common.mp_parse_escape at h
  obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  split at h
  · cases Result.ok_injective h
    exact escapeRead_none (Nat.le_refl _)
  rename_i hb'
  have hpos : 0 < s.val.length := by
    rw [← hb, decide_eq_true_iff] at hb'
    exact Nat.pos_of_ne_zero hb'
  have hge : ∀ {u : Usize}, Slice.len s ≥ u → u.val ≤ s.val.length := by
    intro u hu
    have h1 : u.val ≤ (Slice.len s).val := hu
    rwa [Loop.slice_len_val] at h1
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    obtain ⟨w, hw, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨r, hr, h⟩ := Equiv.bind_eq_ok h
    cases Result.ok_injective h
    have h1 : (1#i32 : I32).val = 1 := rfl
    exact escapeRead_some (byte_grows hw) hr (Nat.le_refl _) (by decide) (by omega)
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact parse_hex_read h (hge (u := 3#usize) (by assumption))
    | exact parse_unicode_read h (hge (u := 5#usize) (by assumption))
    | (cases Result.ok_injective h; exact escapeRead_none (Nat.le_refl _))

/-! ## The loop over the escapes of a string -/

section
variable {v : alloc.vec.Vec U8} {t : Slice U8} {cur : Usize}
  {res : alloc.vec.Vec U8 × Slice U8 × Usize × Bool}

/-- The loop is done: what it returns is its state. -/
theorem escapes_done {ok1 : Bool}
    (h : rmpv_misc.common.mp_append_escaped_string_loop v t cur ok1 true = .ok res) :
    res = (v, t, cur, ok1) := by
  rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1, ite_eq_left rfl] at h
  exact (Result.ok_injective h).symm

/-- At the end of the view, or at a quote. -/
theorem escapes_stop
    (h : rmpv_misc.common.mp_append_escaped_string_loop v t cur true false = .ok res)
    (hc : t.val.length ≤ cur.val ∨ ∃ hi : cur.val < t.val.length, t.val[cur.val] = 34#u8) :
    res = (v, t, cur, true) := by
  rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1, ite_eq_right (by decide)] at h
  dsimp only at h
  split at h
  · exact escapes_done h
  · rename_i hlt
    have hlt' : cur.val < t.val.length := by
      have h1 : ¬ (Slice.len t).val ≤ cur.val := hlt
      rw [Loop.slice_len_val] at h1
      omega
    rcases hc with hc | ⟨hi, hc⟩
    · omega
    · rw [Equiv.index_at rfl hi, Aeneas.Std.bind_ok, ite_eq_left hc] at h
      exact escapes_done h

/-- At a byte that is neither the quote nor the backslash. -/
theorem escapes_next
    (h : rmpv_misc.common.mp_append_escaped_string_loop v t cur true false = .ok res)
    (hi : cur.val < t.val.length) (h1 : ¬ t.val[cur.val] = 34#u8) (h2 : ¬ t.val[cur.val] = 92#u8) :
    ∃ cur1 : Usize, cur1.val = cur.val + 1 ∧
      rmpv_misc.common.mp_append_escaped_string_loop v t cur1 true false = .ok res := by
  rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1, ite_eq_right (by decide)] at h
  dsimp only at h
  split at h
  · rename_i hge
    have h1 : (Slice.len t).val ≤ cur.val := hge
    rw [Loop.slice_len_val] at h1
    omega
  · rw [Equiv.index_at rfl hi, Aeneas.Std.bind_ok, ite_eq_right h1, ite_eq_right h2] at h
    obtain ⟨cur1, hc, h⟩ := Equiv.bind_eq_ok h
    exact ⟨cur1, uadd_val hc, h⟩

/-- At a backslash: the bytes before it are appended, and the escape after
it is read. -/
theorem escapes_escape
    (h : rmpv_misc.common.mp_append_escaped_string_loop v t cur true false = .ok res)
    (hi : cur.val < t.val.length) (h2 : t.val[cur.val] = 92#u8) :
    ∃ s v1 i4 t1 good rest v2,
      rmpv_misc.bstr.bstr_splice t 0#i32 (UScalar.hcast .I32 cur) = .ok s ∧
      rmpv_misc.bstr.bstr_xappend v s = .ok v1 ∧
      (UScalar.hcast .I32 cur + 1#i32 : Result I32) = .ok i4 ∧
      rmpv_misc.bstr.bstr_cut t i4 = .ok t1 ∧
      rmpv_misc.common.mp_parse_escape v1 t1 = .ok ((good, rest), v2) ∧
      rmpv_misc.common.mp_append_escaped_string_loop v2 rest 0#usize good (!good) = .ok res := by
  rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1, ite_eq_right (by decide)] at h
  dsimp only at h
  split at h
  · rename_i hge
    have h1 : (Slice.len t).val ≤ cur.val := hge
    rw [Loop.slice_len_val] at h1
    omega
  · rw [Equiv.index_at rfl hi, Aeneas.Std.bind_ok, ite_eq_right (by rw [h2]; decide),
      ite_eq_left h2] at h
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    obtain ⟨s, hs, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨t1, ht1, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨⟨⟨good, rest⟩, v2⟩, hp, h⟩ := Equiv.bind_eq_ok h
    refine ⟨s, v1, i4, t1, good, rest, v2, hs, hv1, hi4, ht1, hp, ?_⟩
    cases good <;> simpa using h

end

/-- The loop only appends. -/
theorem escapes_len : ∀ x : alloc.vec.Vec U8 × Slice U8 × Usize × Bool × Bool, ∀ y,
    rmpv_misc.common.mp_append_escaped_string_loop x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = .ok y →
      x.1.val.length ≤ y.1.val.length := by
  intro x
  -- A step drops a byte of the view, or moves on in it.
  induction hx : (if x.2.2.2.2 then 0 else
      x.2.1.val.length * x.2.1.val.length + (x.2.1.val.length - x.2.2.1.val) + 1)
    using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    obtain ⟨v, t, cur, ok1, done1⟩ := x
    intro y h
    dsimp only at hx h ⊢
    cases done1 with
    | true => rw [escapes_done h]
    | false =>
      simp only [Bool.false_eq_true, if_false] at hx
      rw [rmpv_misc.common.mp_append_escaped_string_loop.eq_1, ite_eq_right (by decide)] at h
      dsimp only at h
      split at h
      · rw [escapes_done h]
      rename_i hlt
      have hlt' : cur.val < t.val.length := by
        have h1 : ¬ (Slice.len t).val ≤ cur.val := hlt
        rw [Loop.slice_len_val] at h1
        omega
      obtain ⟨b, -, h⟩ := Equiv.bind_eq_ok h
      split at h
      · rw [escapes_done h]
      split at h
      · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
        obtain ⟨s, -, h⟩ := Equiv.bind_eq_ok h
        obtain ⟨v1, hv1, h⟩ := Equiv.bind_eq_ok h
        obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
        obtain ⟨t1, ht1, h⟩ := Equiv.bind_eq_ok h
        obtain ⟨⟨⟨good, rest⟩, v2⟩, hp, h⟩ := Equiv.bind_eq_ok h
        obtain ⟨h1, -, h3⟩ := parse_escape_read hp
        have h4 := append_len hv1
        have h5 := cut_len_le ht1
        dsimp only at h1 h3
        cases good with
        | true =>
          have h6 := (h3 rfl).2
          change rmpv_misc.common.mp_append_escaped_string_loop v2 rest 0#usize ok1 false = _ at h
          have h7 := ih _ ?_ ⟨v2, rest, 0#usize, ok1, false⟩ rfl y h
          · dsimp only at h7
            omega
          · simp only [Bool.false_eq_true, if_false]
            have h8 : rest.val.length + 1 ≤ t.val.length := by omega
            have h9 := Nat.mul_le_mul h8 h8
            have h10 : (rest.val.length + 1) * (rest.val.length + 1) =
              rest.val.length * rest.val.length + 2 * rest.val.length + 1 := by ring
            omega
        | false =>
          change rmpv_misc.common.mp_append_escaped_string_loop v2 rest 0#usize false true = _ at h
          rw [escapes_done h]
          dsimp only
          omega
      · obtain ⟨cur1, hc, h⟩ := Equiv.bind_eq_ok h
        have h1 : cur1.val = cur.val + 1 := uadd_val hc
        have h7 := ih _ ?_ ⟨v, t, cur1, ok1, false⟩ rfl y h
        · exact h7
        · simp only [Bool.false_eq_true, if_false]
          omega

end Equiv
