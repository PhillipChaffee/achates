import Equiv.BstrRef
import Equiv.LoopTactic
/-!
# A callee given NULL for the rest of its argument

`bstrtoll(s, &rest, base)` stores what is left of `s` in `*rest` where
`rest` is not NULL. The port returns the rest always, and its caller drops
it. So where C's caller passes NULL, the port still cuts the string, and
the two sides are equal only if that never fails (`cut_total`).
`null_rest_leaf` closes such a path.
-/
namespace Equiv
open Aeneas.Std (Slice U8 I32 Usize lift Result UScalar IScalar)

/-- The end of the port's `bstr_cut`: the bytes from `k`, or none. -/
theorem cut_from (s : Slice U8) (k : I32) (hk : 0 ≤ k.val) :
    ∃ y, (do
      let i ← lift (IScalar.hcast .Usize k)
      let i1 := Slice.len s
      let n2 ←
        if i > i1
        then let i2 := Slice.len s
             Result.ok (UScalar.hcast .I32 i2)
        else Result.ok k
      let i2 ← lift (IScalar.hcast .Usize n2)
      Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
        { start := i2 }) = Result.ok y := by
  have hc : ∀ l : I32, 0 ≤ l.val → (IScalar.hcast .Usize l).val = l.val.toNat := fun l h => by
    rw [Loop.hcast_usize l h, UScalar.ofNatCore_val_eq]
  simp only [lift, Aeneas.Std.bind_ok]
  split
  · rename_i h
    have h1 : (IScalar.hcast .Usize k).val > s.val.length := h
    have hkm := k.hmax
    simp only [Aeneas.Std.IScalarTy.numBits] at hkm
    rw [hc k hk] at h1
    have h2 : (UScalar.hcast .I32 (Slice.len s) : I32).val = (s.val.length : Int) := by
      rw [show (UScalar.hcast .I32 (Slice.len s) : I32).val =
        ((Slice.len s).bv.setWidth 32).toInt from rfl]
      have h3 : (Slice.len s).bv.toNat = s.val.length := by simp
      rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, h3, Int.bmod_def]
      split <;> omega
    have h4 : (IScalar.hcast .Usize (UScalar.hcast .I32 (Slice.len s) : I32)).val ≤
        s.val.length := by
      rw [hc _ (by omega), h2]
      omega
    simp only [Aeneas.Std.bind_ok]
    exact ⟨_, Equiv.index_from_ok _ _ h4⟩
  · rename_i h
    have h4 : ¬ (IScalar.hcast .Usize k).val > s.val.length := h
    simp only [Aeneas.Std.bind_ok]
    exact ⟨_, Equiv.index_from_ok _ _ (Nat.not_lt.mp h4)⟩

/-- The port's `bstr_cut` never fails: the bytes from `n`, or from the end
where `n` is negative, moved into the string. -/
theorem cut_total (s : Slice U8) (n : I32) :
    ∃ y, (do
      let n1 ←
        if n < 0#i32
        then
          do
          let i ← lift (IScalar.hcast .Usize n)
          let i1 := Slice.len s
          let i2 ← lift (Aeneas.Std.core.num.Usize.wrapping_add i i1)
          let n2 ← lift (UScalar.hcast .I32 i2)
          if n2 < 0#i32
          then Result.ok 0#i32
          else Result.ok n2
        else Result.ok n
      let i ← lift (IScalar.hcast .Usize n1)
      let i1 := Slice.len s
      let n2 ←
        if i > i1
        then let i2 := Slice.len s
             Result.ok (UScalar.hcast .I32 i2)
        else Result.ok n1
      let i2 ← lift (IScalar.hcast .Usize n2)
      Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
        { start := i2 }) = Result.ok y := by
  split
  · simp only [lift, Aeneas.Std.bind_ok]
    split
    · simpa only [lift, Aeneas.Std.bind_ok] using cut_from s 0#i32 (by decide)
    · rename_i h
      simpa only [lift, Aeneas.Std.bind_ok] using cut_from s _ (Int.not_lt.mp h)
  · rename_i h
    simpa only [lift, Aeneas.Std.bind_ok] using cut_from s _ (Int.not_lt.mp h)

/-- A path where only the port has the rest. -/
theorem Agree.dropped {α β γ : Type} {R : α → Achates.Mem → β × γ → Prop} {a : α} {m : Achates.Mem}
    {cut : Result γ} {v : β} (hc : ∃ y, cut = .ok y) (h : ∀ y, R a m (v, y)) :
    Agree R (.ok (a, m)) (do let y ← cut; Result.ok (v, y)) := by
  obtain ⟨y, hy⟩ := hc
  rw [hy, Aeneas.Std.bind_ok]
  exact Equiv.agree_ok_ok.mpr (h y)

/-- The end of a function with three locals, whose last call left its
caller's memory as it was. -/
theorem unchanged_pop3 {m m' : Achates.Mem} {b0 b1 b2 : Achates.Block}
    (h : Unchanged { m with blocks := ((m.blocks.push b0).push b1).push b2 } m') :
    Unchanged m { m' with blocks := ((m'.blocks.modify m.blocks.size kill).modify
      (m.blocks.size + 1) kill).modify (m.blocks.size + 1 + 1) kill } := by
  refine Loop.unchanged_of_but (Loop.but_kill (Loop.but_kill (Loop.but_kill
    (Loop.but_trans ?_ h) ?_) ?_) ?_) <;> try omega
  refine Loop.but_push (Loop.but_push (Loop.but_push (Loop.but_refl _ _) ?_) ?_) ?_ <;>
    simp only [Array.size_push, List.mem_cons, true_or, or_true]

/-- Closes a path whose last step is the port's `bstr_cut` of the bytes the
C side does not return. -/
macro "null_rest_leaf" : tactic => `(tactic| (
  refine Equiv.Agree.dropped (Equiv.cut_total _ _) fun _ => ⟨?_, rfl⟩
  exact Equiv.unchanged_pop3 (by assumption)))

end Equiv
