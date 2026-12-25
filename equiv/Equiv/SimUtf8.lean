import Equiv.SimOut
import Equiv.SimPort

/-!
# A loop on the way out of a loop, which the port wrote as a function

`bstr_validate_utf8` decodes one character after another. At the first
that is not valid it looks at the bytes there once more, in a second loop,
to tell a sequence cut off by the end of the string from a wrong one, and
returns either way. The port has that second loop in a function of its own
(`validate_cutoff`).

So the outer loop is `Sim.loop_same`: a round decodes a character, and
goes on from the rest, which is shorter (`decode_utf8_lt`), or leaves the
function. The way out is loop-free but for the inner loop, which is
`Sim.loop_both` against the port's function: C returns from inside it, and
the port's function returns that value, which is never 0, or 0 where C
goes on after the loop.
-/

namespace Equiv
open Achates

/-! ## The port's decoder moves on -/

open Aeneas.Std in
/-- The decoder's loop never moves its position back. -/
theorem decode_loop_le (s : Aeneas.Std.Slice Aeneas.Std.U8) (bytes : Aeneas.Std.I32) :
    ∀ (k : Nat) (cp : Aeneas.Std.U32) (pos : Aeneas.Std.Usize) (n : Aeneas.Std.I32) (tr : Bool),
      2 * (bytes.val - n.val).toNat + (!tr).toNat < k → ∀ r,
      rmpv_misc.bstr.decode_utf8_sequence_loop s bytes cp pos n tr = .ok r →
      pos.val ≤ r.2.1.val := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro cp pos n tr hk r h
    rw [rmpv_misc.bstr.decode_utf8_sequence_loop.eq_1] at h
    cases tr with
    | true =>
      simp only [if_true, Result.ok.injEq] at h
      subst h
      exact Nat.le_refl _
    | false =>
      have hk' : 2 * (bytes.val - n.val).toNat + 1 < k + 1 := hk
      simp only [Bool.false_eq_true, if_false] at h
      split at h
      · rename_i hlt
        have hlt' : n.val < bytes.val := hlt
        have hrec : ∀ cp' pos', rmpv_misc.bstr.decode_utf8_sequence_loop s bytes cp' pos' n true =
            .ok r → pos'.val ≤ r.2.1.val := fun cp' pos' =>
          ih cp' pos' n true (show 2 * (bytes.val - n.val).toNat + 0 < k by omega) r
        split at h
        · exact hrec _ _ h
        · obtain ⟨i1, -, h⟩ := bind_eq_ok h
          simp only [lift, Aeneas.Std.bind_ok] at h
          split at h
          · exact hrec _ _ h
          · obtain ⟨i4, -, h⟩ := bind_eq_ok h
            obtain ⟨pos1, hpos, h⟩ := bind_eq_ok h
            obtain ⟨n1, hn, h⟩ := bind_eq_ok h
            have h1 : pos1.val = pos.val + 1 := by
              have h' := UScalar.add_equiv pos 1#usize
              rw [hpos, Result.match.ok] at h'
              exact h'.2.1
            have h2 : n1.val = n.val + 1 := iadd_ok hn
            have h3 := ih _ pos1 n1 false
              (show 2 * (bytes.val - n1.val).toNat + 1 < k by omega) r h
            omega
      · simp only [Result.ok.injEq] at h
        subst h
        exact Nat.le_refl _

open Aeneas.Std in
/-- A sequence takes one byte at least. -/
theorem decode_sequence_pos {s : Aeneas.Std.Slice Aeneas.Std.U8} {first : Aeneas.Std.U32}
    {r : Aeneas.Std.I32 × Aeneas.Std.Usize}
    (h : rmpv_misc.bstr.decode_utf8_sequence s first = .ok r) : 1 ≤ r.2.val := by
  unfold rmpv_misc.bstr.decode_utf8_sequence at h
  simp only [lift, Aeneas.Std.bind_ok] at h
  obtain ⟨bytes, -, h⟩ := bind_eq_ok h
  split at h
  · simp only [Result.ok.injEq] at h
    subst h
    exact Nat.le_refl _
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨cp1, pos, tr⟩, hl, h⟩ := bind_eq_ok h
    have hle : 1 ≤ pos.val := decode_loop_le s bytes _ _ _ _ _ (Nat.lt_succ_self _) _ hl
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · simp only [Result.ok.injEq] at h
      subst h
      exact hle
    · obtain ⟨i2, -, h⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h
      subst h
      exact hle

open Aeneas.Std in
/-- `&s[i..]` that returns: `i` bytes fewer. -/
theorem index_from_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Aeneas.Std.U8) s { start := i } = .ok y) : y.val.length + i.val = s.val.length := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    at h
  split at h
  · rename_i hle
    simp only [Result.ok.injEq] at h
    subst h
    have hle' : i.val ≤ s.val.length := hle
    rw [drop_val, List.length_drop]
    exact Nat.sub_add_cancel hle'
  · exact absurd h (by simp)

open Aeneas.Std in
/-- A character decoded from the front of a string leaves fewer bytes. -/
theorem decode_utf8_lt {s next : Aeneas.Std.Slice Aeneas.Std.U8} {r : Aeneas.Std.I32}
    (h : rmpv_misc.bstr.bstr_decode_utf8 s = .ok (r, next)) (h0 : 0 ≤ r.val) :
    next.val.length < s.val.length := by
  unfold rmpv_misc.bstr.bstr_decode_utf8 at h
  obtain ⟨⟨r', n'⟩, hp, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hr : r' = r ∧ (0 ≤ r.val → n' = next) := by
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, fun _ => h.2⟩
    · rename_i hn
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      refine ⟨h.1, fun h1 => absurd ?_ hn⟩
      rw [h.1]
      exact h1
  obtain ⟨rfl, hn⟩ := hr
  obtain rfl := hn h0
  clear hn h
  unfold rmpv_misc.bstr.bstr_decode_partial_utf8 at hp
  simp only [core.slice.Slice.is_empty, lift, Aeneas.Std.bind_ok, decide_eq_true_eq] at hp
  split at hp
  · simp only [Result.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    exact absurd h0 (by decide)
  · rename_i hne
    have hne' : s.val.length ≠ 0 := hne
    obtain ⟨i, -, hp⟩ := bind_eq_ok hp
    split at hp
    · obtain ⟨s1, hs, hp⟩ := bind_eq_ok hp
      simp only [Result.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      have h1 := index_from_len hs
      have h2 : (1#usize : Usize).val = 1 := rfl
      omega
    · obtain ⟨⟨res, pos⟩, hd, hp⟩ := bind_eq_ok hp
      simp only [Aeneas.Std.uncurry_apply_pair] at hp
      obtain ⟨s1, hs, hp⟩ := bind_eq_ok hp
      simp only [Result.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      have h1 : 1 ≤ pos.val := decode_sequence_pos hd
      have h2 := index_from_len hs
      omega

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that decodes its `bstr` argument character by character, and
tells at the first wrong byte whether the string was cut off there. `h` is
the argument's hypothesis and `s` the port's slice; `hd` is the theorem of
the decoder, which moves the function's local on, `hl` that of the length
its first byte gives a sequence. `r` is the port's loop and `rc` the loop
of the port's function for the way out. -/
macro "sim_validate " h:ident s:ident &" decode " hd:ident &" length " hl:ident
    &" port " r:ident &" cutoff " rc:ident : tactic => do
  let r1 := mkIdent (r.getId ++ `eq_1)
  let c1 := mkIdent (rc.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    have hv_size := ($h).1
    sim_unfold
    sim_begin
    sim_lines
    refine Equiv.Sim.loop_same (rf := $r) (s := $s)
      (fun M t => ∃ v, Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS v] M ∧
        Equiv.IsBstr m v t)
      (fun t => t.val.length)
      (fun b M p => ∃ v o u, b = (o, u) ∧
        Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS v] M ∧
        p = .ok (Equiv.i32 (o.getD 0)))
      ⟨_, hS, hview⟩ ?_ ?_
    · rintro M t ⟨v, hS, hv⟩
      have hvv := hv
      obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := hv
      obtain ⟨_, _, rfl⟩ := Equiv.region_obj h_reg
      refine Equiv.Sim.port ($r1 t) ?_
      sim_port []
      sim_lines
      sim_if (Equiv.len_zero_test (Equiv.length_lt _))
      · -- The end of the string.
        sim_lines
        exact Equiv.Round.done ⟨v, _, _, rfl, hS, rfl⟩
      have hpos : 0 < t.val.length := Nat.pos_of_ne_zero hq
      sim_lines
      sim_call $hd
      rintro c _ ⟨c', t'⟩ hdec ⟨hU, hcc, hok, hneg⟩
      obtain rfl : c' = Equiv.i32 c := hcc
      sim_port []
      sim_if (Equiv.i32_neg_test _)
      · -- A wrong byte, or the string cut off.
        obtain ⟨hU', ht⟩ := hneg (of_decide_eq_true hc)
        obtain rfl : t = t' := ht.symm
        replace hS := hS.call hU'
        sim_port [Equiv.index_at (i := 0#usize) (k := 0) rfl hpos]
        sim_lines
        sim_call $hl
        rintro n _ _ - ⟨hU2, rfl⟩
        replace hS := hS.call hU2
        sim_if (Equiv.i32_gt_test _ _)
        · sim_lines
          sim_if (Equiv.len_lt_test rfl)
          · refine Equiv.Sim.loop_both (rf := $rc t (Equiv.i32 n)) (s := 1#i32)
              (fun b M p => ∃ k, b = (none, k) ∧ p = Equiv.i32 k ∧ 1 ≤ Achates.SInt.toInt k ∧
                Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS v] M)
              (fun p => (Achates.SInt.toInt n - p.val).toNat)
              (fun b M y => ∃ o k, b = (o, k) ∧
                Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS v] M ∧
                (o = none ∧ y = 0#i32 ∨ ∃ x, o = some x ∧ y = Equiv.i32 x ∧ y ≠ 0#i32))
              ⟨_, rfl, rfl, by decide, hS⟩ ?_ ?_
            · rintro _ M _ ⟨k, rfl, rfl, h1, hS⟩
              refine Equiv.Sim.port ($c1 _ _ _) ?_
              sim_port []
              sim_if (Equiv.i32_not_lt_test _ _)
              · sim_lines
                exact Equiv.Round.done ⟨_, rfl, _, _, rfl, hS, Or.inl ⟨rfl, rfl⟩⟩
              have hkn : Achates.SInt.toInt k < Achates.SInt.toInt n := hq
              have h0 : 0 ≤ Achates.SInt.toInt k := by omega
              sim_lines
              sim_if (Equiv.index_ge_test _ h0)
              · -- The end of the string comes before the end of the sequence.
                have hle : t.length ≤ (Achates.SInt.toInt k).toNat := by
                  rw [← Equiv.hcast_index h0]
                  exact Nat.le_trans (Nat.le_of_eq (Equiv.Loop.slice_len_val t).symm) hq
                sim_lines
                exact Equiv.Round.done ⟨_, congrArg _ (Equiv.neg_missing _ _), _, _, rfl, hS,
                  Or.inr ⟨_, rfl, rfl, Equiv.neg_missing_ne h0 hle hkn⟩⟩
              have hlt : (Achates.SInt.toInt k).toNat < t.val.length := by
                rw [← Equiv.hcast_index h0, ← Equiv.Loop.slice_len_val]
                exact Nat.lt_of_not_le hq
              sim_port [Equiv.index_at (Equiv.hcast_index h0) hlt]
              sim_lines
              sim_if (Equiv.band_ne_test _ _ _)
              · -- A byte that does not go on with the sequence.
                sim_lines
                exact Equiv.Round.done ⟨_, rfl, _, _, rfl, hS, Or.inl ⟨rfl, rfl⟩⟩
              sim_lines
              have hadd : (Equiv.i32 k + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) =
                  .ok (Equiv.i32 x) := Equiv.i32_add hx
              have hval := (Equiv.sadd_int hx).1
              rw [show (1 : Achates.I32).toInt = 1 from rfl] at hval
              exact Equiv.Round.yield (Equiv.i32 x) (by simp only [hadd, Aeneas.Std.bind_ok])
                ⟨_, rfl, rfl, by omega, hS⟩
                (show (Achates.SInt.toInt n - Achates.SInt.toInt x).toNat <
                  (Achates.SInt.toInt n - Achates.SInt.toInt k).toNat by omega)
            · rintro _ M y - ⟨_, k, rfl, hS, ⟨rfl, rfl⟩ | ⟨x, rfl, rfl, hne⟩⟩
              · sim_lines
                exact Equiv.Round.done ⟨v, _, _, rfl, hS, ite_eq_right (by decide)⟩
              · sim_lines
                exact Equiv.Round.done ⟨v, _, _, rfl, hS, ite_eq_left (bne_iff_ne.mpr hne)⟩
          · sim_lines
            exact Equiv.Round.done ⟨v, _, _, rfl, hS, rfl⟩
        · sim_lines
          exact Equiv.Round.done ⟨v, _, _, rfl, hS, rfl⟩
      · -- A character: on with the rest.
        have hnonneg : ¬ Achates.SInt.toInt c < 0 := fun h => hc (decide_eq_true h)
        obtain ⟨hB, hV⟩ := hok (by omega)
        obtain ⟨v', hS', hv'⟩ := hS.call_out rfl hU hB hV hvv
        sim_lines
        exact Equiv.Round.yield t' rfl ⟨rfl, v', hS', hv'⟩
          (Equiv.decode_utf8_lt hdec (show 0 ≤ Achates.SInt.toInt c by omega))
    · rintro _ M ⟨v, _ | x, _, rfl, hS, hr⟩
      all_goals
        sim_lines
        exact hS.left rfl hr fun M' hU => ⟨hU, rfl⟩))

end Equiv
