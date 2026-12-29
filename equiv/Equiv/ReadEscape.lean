import Equiv.ReadStr
import Equiv.EscapePort

/-!
# The function that reads the escapes, for a string's reader

`sim_read_quoted` (`Equiv/ReadStr.lean`) asks `EscapeSpec` of the function
that reads the escapes. `escapeSpec_of` gives it from that function's
theorem, stated with the NUL after the buffer's bytes
(`Equiv/TaEnded.lean`): from an empty buffer it leaves one that is ended,
and that is no NULL where it returned true, since an escape appends a byte.
-/

namespace Equiv
open Aeneas Aeneas.Std

/-- With an escape ahead, the port's loop that ends well has appended a
byte. -/
theorem escapes_grow (n : Nat) (v : alloc.vec.Vec U8) (t : Slice U8) (cur : Usize)
    (h1 : EscapeFirst t.val) (h2 : ∀ j (h : j < t.val.length), j < cur.val → t.val[j] ≠ 92#u8)
    (hn : t.val.length - cur.val ≤ n) {v1 : alloc.vec.Vec U8} {t1 : Slice U8} {cur1 : Usize}
    (h : rmpv_misc.common.mp_append_escaped_string_loop v t cur true false =
      .ok (v1, t1, cur1, true)) : v.val.length < v1.val.length := by
  induction n generalizing cur with
  | zero =>
    obtain ⟨k, hk, hb, -⟩ := h1
    exact absurd hb (h2 k hk (by omega))
  | succ n ih =>
    have hlt : cur.val < t.val.length := by
      obtain ⟨k, hk, hb, -⟩ := h1
      exact Nat.lt_of_not_le fun hle => h2 k hk (by omega) hb
    by_cases hq : t.val[cur.val] = 34#u8
    · obtain ⟨k, hk, hb, h34⟩ := h1
      have hck : cur.val < k := by
        rcases Nat.lt_trichotomy cur.val k with h | h | h
        · exact h
        · subst h
          rw [hb] at hq
          exact absurd hq (by decide)
        · exact absurd hb (h2 k hk h)
      exact absurd hq (h34 _ hck)
    by_cases hs : t.val[cur.val] = 92#u8
    · obtain ⟨s, w, i4, u, good, rest, w2, -, hw, -, -, hp, hl⟩ := escapes_escape h hlt hs
      have hlw := append_len hw
      have hlw2 := escapes_len (w2, rest, 0#usize, good, !good) _ hl
      dsimp only at hlw2
      cases good with
      | false =>
        have := escapes_done hl
        simp at this
      | true =>
        have := ((parse_escape_read hp).2.2 rfl).1
        dsimp only at this
        omega
    · obtain ⟨cur', hcur, hl⟩ := escapes_next h hlt hq hs
      refine ih cur' (fun j hj hlt' => ?_) (by omega) hl
      by_cases he : j = cur.val
      · subst he
        exact hs
      · exact h2 j hj (by omega)

/-- The port gives a text of a string that has an escape. -/
theorem escaped_pos {v w : alloc.vec.Vec U8} {s rest : Slice U8} (hs : EscapeFirst s.val)
    (h : rmpv_misc.common.mp_append_escaped_string v s = .ok (some rest, w)) :
    0 < w.val.length := by
  unfold rmpv_misc.common.mp_append_escaped_string at h
  obtain ⟨⟨v1, t1, cur1, ok1⟩, hl, h⟩ := Equiv.bind_eq_ok h
  cases ok1 with
  | false => cases Equiv.ok_inj (h : Result.ok (none, v1) = _)
  | true =>
    have hlt := escapes_grow _ v s 0#usize hs (fun _ _ h => absurd h (Nat.not_lt_zero _))
      (Nat.le_refl _) hl
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok (f := fun _ => _) h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨w', hw, h⟩ := Equiv.bind_eq_ok h
    cases Equiv.ok_inj h
    have := append_len hw
    omega

end Equiv

namespace Equiv.Read
open Achates

/-- `EscapeSpec` of a C function against the port's reader of escapes, from
its theorem. -/
theorem escapeSpec_of {init : Achates.M Unit} {fx : Nat → Ptr → Ptr → Ptr → Achates.M Bool}
    (h : ∀ (m : Mem) (_ : StaticsReady init m) (ctx : Ptr) (_ : TallocParent m ctx) (dst q : Ptr)
      (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (_ : TaBstr m dst q v.val) (src : Ptr)
      (s : Aeneas.Std.Slice Aeneas.Std.U8) (_ : BstrIn m src s) (_ : TaApartRef m dst q src)
      (_ : TaFits m q v.val.length) (_ : TaRoom v.val)
      (_ : ∃ y, rmpv_misc.common.mp_append_escaped_string v s = .ok y ∧ TaRoom y.2.val)
      (_ : NotStatic init dst) (_ : NotStatic init src) (_ : OtherBlock ctx q)
      (_ : q ≠ Ptr.null ∨ EscapeFirst s.val),
      Equal (fun r m' y => TaGrownIn m m' dst q [(src, 16)] ∧
          OrNull (fun r => r = false ∧ BstrIn m' src s) (fun r v => r = true ∧ BstrIn m' src v) r
            y.1 ∧
          ∃ q', TaBstr m' dst q' y.2.val ∧ TaFits m' q' y.2.val.length ∧
            TaFreshEnd m m' q v.val.length q' y.2.val.length)
        (fun fuel => fx fuel ctx dst src) m (rmpv_misc.common.mp_append_escaped_string v s)) :
    EscapeSpec init fx rmpv_misc.common.mp_append_escaped_string := by
  intro m ctx dst src s hst hp hb hs ha hr hd hsr he
  obtain ⟨n, hn⟩ := h m hst ctx hp dst .null (Aeneas.Std.alloc.vec.Vec.new _) hb src s hs ha
    (taFits_null _ _) (show (0 : Nat) < _ by decide) hr hd hsr (fun _ _ _ _ _ h => nomatch h)
    (.inr he)
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨r, m', hc, ⟨y1, w⟩, hy, hG, hn, q', hB, -, hF, hE⟩ | h | h
  rotate_left
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  refine .inl ⟨r, m', hc, (y1, w), hy, ?_⟩
  have hend := hE (taEnd_null _ _)
  cases y1 with
  | none =>
    obtain ⟨rfl, -⟩ := hn
    exact ⟨hG, rfl, q', nofun, hB, hF⟩
  | some rest =>
    obtain ⟨rfl, -⟩ := hn
    exact ⟨hG, rfl, q', fun _ => ⟨taBuf_ne_null hB.2.2.2.1 (escaped_pos he hy), hend⟩, hB, hF⟩

end Equiv.Read
