import Equiv.Heap
import Equiv.Alloc
import Equiv.SimTactic
import Equiv.SimHandOn

/-!
# A callee that makes one allocation

`Grown` says of a callee's new blocks that they are under the parent it was
given, and not which one a pointer it returned is in, or that there is one.
`OneMade W M M' nb s` says that the call left one live block of its own, `nb`,
of which `s` holds, and wrote no block but those of `W`. `Holding` is the
world (`St`) of such a function once it has made its allocation.
-/

namespace Equiv
open Achates

structure OneMade (W : Nat → Prop) (M M' : Mem) (nb : Nat) (s : Slot) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  same : ∀ i, i < M.blocks.size → ¬ W i → M'.blocks[i]? = M.blocks[i]?
  kept : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk →
    ∃ d, M'.blocks[i]? = some { blk with data := d }
  at_new : M.blocks.size ≤ nb
  holds : ∃ blk, M'.blocks[nb]? = some blk ∧ s blk
  dead : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → i ≠ nb → M'.blocks[i]? = some blk →
    blk.live = false

section
variable {m M M' : Mem} {n b nb : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot}
  {s : Slot} {W : Nat → Prop}

theorem OneMade.grew {p : Nat} (h : OneMade W M M' nb s) (hp : InTree M b p)
    (hs : ∀ blk, s blk → blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some p) :
    HeapGrew b W M M' := by
  refine ⟨h.size, h.same, h.kept, fun i blk hi hb hl => ?_⟩
  by_cases hn : i = nb
  · subst hn
    obtain ⟨blk', hb', h'⟩ := h.holds
    obtain rfl := Option.some.inj (hb'.symm.trans hb)
    obtain ⟨h1, h2, h3⟩ := hs _ h'
    exact .inr ⟨h1, h2, p, h3, hp⟩
  · rw [h.dead i blk hi hn hb] at hl
    cases hl

theorem Heap.made_new (h : Heap m n b R E M) (hs : M.blocks.size ≤ nb) :
    (m.blocks.size + n ≤ nb ∧ ¬ R.far nb) ∧ ∀ e ∈ E, e.1 ≠ nb := by
  have := h.size
  refine ⟨⟨by omega, fun hf => by have := (h.far_new _ hf).2; omega⟩, fun e he hne => ?_⟩
  obtain ⟨-, blk, hb, -⟩ := h.ents e he
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- The state after a callee that made one allocation. -/
theorem St.one_made {p : Nat} (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (h : OneMade (fun _ => False) M M' nb s) (hp : InTree M b p)
    (hs : ∀ blk, s blk → blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some p) :
    St (Heap m n b R (E ++ [(nb, s)])) m.blocks.size fr M' := by
  have h1 := hS.heap_grew hn (h.grew hp hs)
  obtain ⟨h2, h3⟩ := hS.world.made_new h.at_new
  exact h1.heap hn (h1.world.know h2 h3 h.holds) fun _ _ _ => rfl

/-- As `St.one_made`, for one that wrote the local `j` too. -/
theorem St.one_made_in {p j : Nat} {t t' : Slot} (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : fr[j]? = some t)
    (h : OneMade (fun i => i = m.blocks.size + j) M M' nb s) (hp : InTree M b p)
    (hs : ∀ blk, s blk → blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some p)
    (ht : ∀ blk, M'.blocks[m.blocks.size + j]? = some blk → t' blk) :
    St (Heap m n b R (E ++ [(nb, s)])) m.blocks.size (fr.set j t') M' := by
  have h1 := hS.heap_grew_in hn hj (h.grew hp hs) ht
  obtain ⟨h2, h3⟩ := hS.world.made_new h.at_new
  exact h1.heap (by simpa using hn) (h1.world.know h2 h3 h.holds) fun _ _ _ => rfl

end

/-! ## Inside such a function -/

/-- The memory of a function called at `m`, with `n` locals, that has made
the allocation `nb`, of which `s` holds. -/
structure Holding (m : Mem) (n nb : Nat) (s : Slot) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  at_new : m.blocks.size + n ≤ nb
  holds : ∃ blk, M.blocks[nb]? = some blk ∧ s blk
  dead : ∀ (i : Nat) (blk : Block), m.blocks.size + n ≤ i → i ≠ nb → M.blocks[i]? = some blk →
    blk.live = false
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → i < m.blocks.size + n →
    M.blocks[i]? = some blk → blk.parent = none

section
variable {m M M' : Mem} {n nb : Nat} {s s' : Slot} {fr : List Slot}

theorem Holding.modify {j : Nat} (h : Holding m n nb s M) (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Holding m n nb s { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hget : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  have := h.at_new
  obtain ⟨blk, hb, hs⟩ := h.holds
  refine ⟨by simpa using h.size, fun i hi => (hget i (by omega)).trans (h.old i hi), h.at_new,
    ⟨blk, (hget nb (by omega)).trans hb, hs⟩, fun i blk hi hn hb =>
      h.dead i blk hi hn ((hget i (by omega)).symm.trans hb), fun i blk h1 h2 hb => ?_⟩
  by_cases hi : i = m.blocks.size + j
  · subst hi
    simp only [Array.getElem?_modify, if_pos] at hb
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (congrArg Block.parent (hd x hx)).trans (h.bare _ x h1 h2 hx)
  · exact h.bare i blk h1 h2 ((hget i hi).symm.trans hb)

theorem Holding.call (h : Holding m n nb s M) (hU : Unchanged M M') : Holding m n nb s M' := by
  have hsz := h.size
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  obtain ⟨blk, hb, hs⟩ := h.holds
  refine ⟨Nat.le_trans h.size hU.1, fun i hi => (hold i (by omega)).trans (h.old i hi), h.at_new,
    ⟨blk, (hold nb (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hs⟩, fun i blk hi hn hb => ?_,
    fun i blk h1 h2 hb => h.bare i blk h1 h2 ((hold i (by omega)).symm.trans hb)⟩
  by_cases hM : i < M.blocks.size
  · exact h.dead i blk hi hn ((hold i hM).symm.trans hb)
  · obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i h1 (by omega)

instance : Quiet (Holding m n nb s) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.size, fun h => h.old, fun h hU => h.call hU⟩

/-- The state once the allocation is made. -/
theorem St.hold (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) {x : Block}
    (hs : s x) : St (Holding m n M.blocks.size s) m.blocks.size fr
      { M with blocks := M.blocks.push x } := by
  have hsz := hS.world.size
  have hget : ∀ i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, if_neg (by omega)]
  refine ⟨⟨by simp; omega, fun i hi => (hget i (by omega)).trans (hS.world.old i hi), by omega,
    ⟨x, by simp, hs⟩, fun i blk hi hne hb => ?_, fun i blk h1 h2 hb =>
      hS.world.bare i blk h1 ((hget i (by omega)).symm.trans hb)⟩, fun j t hj => ?_,
    fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · have hlt : i < M.blocks.size := by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      simp only [Array.size_push] at this
      omega
    omega
  · obtain ⟨blk, hb, ht⟩ := hS.slots j t hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨blk, (hget _ (by omega)).trans hb, ht⟩

/-- A write into the allocation. -/
theorem St.hold_put (hS : St (Holding m n nb s) m.blocks.size fr M) (hn : fr.length = n)
    {f : Block → Block} (hs : ∀ blk, s blk → s' (f blk)) :
    St (Holding m n nb s') m.blocks.size fr { M with blocks := M.blocks.modify nb f } := by
  have h := hS.world
  have hnb := h.at_new
  have hget : ∀ i, i ≠ nb → (M.blocks.modify nb f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  obtain ⟨blk, hb, h1⟩ := h.holds
  refine ⟨⟨by simpa using h.size, fun i hi => (hget i (by omega)).trans (h.old i hi), hnb,
    ⟨f blk, by simp [Array.getElem?_modify, hb], hs _ h1⟩, fun i blk hi hne hb =>
      h.dead i blk hi hne ((hget i hne).symm.trans hb), fun i blk h1 h2 hb =>
      h.bare i blk h1 h2 ((hget i (by omega)).symm.trans hb)⟩, fun j t hj => ?_,
    fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  obtain ⟨blk, hb, ht⟩ := hS.slots j t hj
  have := (List.getElem?_eq_some_iff.mp hj).1
  exact ⟨blk, (hget _ (by omega)).trans hb, ht⟩

/-- The allocation freed. -/
theorem St.hold_free (hS : St (Holding m n nb s) m.blocks.size fr M) (hn : fr.length = n)
    (hp : ParentsIn m) (hs : ∀ blk, s blk → blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧
      ∀ q, blk.parent = some q → q < m.blocks.size) :
    ∃ M', (Talloc.ta_free (.obj nb 0)).run M = .ok ((), M') ∧ St (Still m n) m.blocks.size fr M' := by
  have h := hS.world
  have hnb := h.at_new
  obtain ⟨blk, hb, h1⟩ := h.holds
  obtain ⟨h2, h3, h4, h5⟩ := hs _ h1
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hbo : blockOf M nb = blk := blockOf_eq hb
  have hleaf : TaLeaf M nb := by
    refine ⟨by rw [hbo]; exact h3, by rw [hbo]; exact h4, fun k hk hl _ q hq => ?_⟩
    have hx := Array.getElem?_eq_getElem hk
    by_cases h6 : k < m.blocks.size
    · obtain ⟨_, he⟩ := Array.getElem?_eq_some_iff.mp ((h.old k h6).symm.trans hx)
      have := hp k h6 (by rw [he]; exact hl) q (by rw [he]; exact hq)
      omega
    · by_cases h7 : k < m.blocks.size + n
      · rw [h.bare k _ (by omega) h7 hx] at hq; cases hq
      · by_cases h8 : k = nb
        · subst h8
          obtain rfl := Option.some.inj (hb.symm.trans hx)
          have := h5 q hq
          omega
        · rw [h.dead k _ (by omega) h8 hx] at hl; cases hl
  have hget : ∀ k, k ≠ nb → (M.blocks.modify nb kill)[k]? = M.blocks[k]? := fun k hk => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hk)]
  refine ⟨_, run_ta_free_leaf hleaf hlt (by rw [(Array.getElem?_eq_some_iff.mp hb).2]; exact h2),
    ⟨by simpa using h.size, fun i hi => (hget i (by omega)).trans (h.old i hi),
      fun i x hi hx => ?_, fun _ h => h⟩, fun j t hj => ?_, fun M j f hj _ hW =>
      hW.modify (hn ▸ hj) f⟩
  · by_cases hi' : i = nb
    · subst hi'
      simp only [Array.getElem?_modify, if_pos] at hx
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
    · exact h.dead i x hi hi' ((hget i hi').symm.trans hx)
  · obtain ⟨x, hx, ht⟩ := hS.slots j t hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hget _ (by omega)).trans hx, ht⟩

/-- The end of the function. -/
theorem St.hold_left {α γ : Type} {Q : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Holding m n nb s) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', OneMade (fun _ => False) m M' nb s → Q a M' y) : Left ps Q a M r := by
  subst hps
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  have h1 := hW.size
  have h2 := hW.at_new
  have hsame : ∀ i, ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) → M'.blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [hget, ite_eq_right hi]
  obtain ⟨blk, hb, hs⟩ := hW.holds
  refine ⟨y, hr, M', hrun, h M' ⟨by omega, fun i hi _ => (hsame i (by omega)).trans (hW.old i hi),
    fun i blk hb => ⟨blk.data, ?_⟩, by omega, ⟨blk, (hsame nb (by omega)).trans hb, hs⟩,
    fun i blk hi hne hb => ?_⟩⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ((hsame i (by omega)).trans (hW.old i this)).trans hb
  · by_cases hl : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [hget, ite_eq_left hl] at hb
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    · exact hW.dead i blk (by omega) hne ((hsame i hl).symm.trans hb)

/-- The last write of such a function, of a struct value through a pointer it
was given, and its end. -/
theorem St.hold_out {o : Nat} {v : Agg} {q : Array MByte → Prop}
    (hS : St (Holding m n nb s) m.blocks.size fr M) (hn : fr.length = n)
    (ho : ∃ blk, m.blocks[o]? = some blk ∧ slotS 16 8 q blk) (hv : v.bytes.size = 16) :
    ∃ M1, (Mem.storeAgg (.obj o 0) v 8).run M = .ok ((), M1) ∧
      ∀ {α γ : Type} {Q : α → Mem → γ → Prop} {ps : List Ptr} {a : α} {r : Aeneas.Std.Result γ}
        {y : γ}, ps = localsOf m.blocks.size n → r = .ok y →
        (∀ M', OneMade (fun i => i = o) m M' nb s →
          (∀ blk, M'.blocks[o]? = some blk → aggS v blk) → Q a M' y) → Left ps Q a M1 r := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := ho
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have h := hS.world
  have hbM : M.blocks[o]? = some blk := (h.old o hlt).trans hb
  have hnb := h.at_new
  let f : Block → Block := fun blk => { blk with data := write blk.data (0 : Int).toNat v.bytes }
  have hget : ∀ (X : Mem) i, i ≠ o → (X.blocks.modify o f)[i]? = X.blocks[i]? := fun X i hi => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  refine ⟨_, run_storeBytes hbM hl (le_refl _) (by rw [hv, hsz]; decide) hro (.inr ⟨rfl, by rw [hal]⟩),
    fun hps hr hQ => ?_⟩
  have hS1 : St (Holding { m with blocks := m.blocks.modify o f } n nb s)
      ({ m with blocks := m.blocks.modify o f } : Mem).blocks.size fr
      { M with blocks := M.blocks.modify o f } := by
    obtain ⟨x, hx, hsx⟩ := h.holds
    refine ⟨⟨by simpa using h.size, fun i hi => ?_, by simpa using hnb,
      ⟨x, (hget M nb (by omega)).trans hx, hsx⟩, fun i y hi hne hy => ?_, fun i y h1 h2 hy => ?_⟩,
      fun j t hj => ?_, fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
    · simp only [Array.size_modify] at hi
      show (M.blocks.modify o f)[i]? = (m.blocks.modify o f)[i]?
      rw [Array.getElem?_modify, Array.getElem?_modify, h.old i hi]
    · simp only [Array.size_modify] at hi
      exact h.dead i y hi hne ((hget M i (by omega)).symm.trans hy)
    · simp only [Array.size_modify] at h1 h2
      exact h.bare i y h1 h2 ((hget M i (by omega)).symm.trans hy)
    · obtain ⟨y, hy, ht⟩ := hS.slots j t hj
      simp only [Array.size_modify]
      exact ⟨y, (hget M _ (by omega)).trans hy, ht⟩
  refine hS1.hold_left (by simpa using hps) hr fun M' hM => hQ M' ⟨by simpa using hM.size,
    fun i hi hne => (hM.same i (by simpa using hi) id).trans (hget m i hne), fun i y hy => ?_,
    by simpa using hM.at_new, hM.holds, fun i y hi => hM.dead i y (by simpa using hi)⟩ fun y hy => ?_
  · by_cases hi : i = o
    · subst hi
      obtain rfl := Option.some.inj (hb.symm.trans hy)
      obtain ⟨d, hd⟩ := hM.kept i (f blk) (by simp [Array.getElem?_modify, hb])
      exact ⟨d, hd⟩
    · exact hM.kept i y ((hget m i hi).trans hy)
  · have h1 := (hM.same o (by simpa using hlt) id).symm.trans hy
    have h2 : (m.blocks.modify o f)[o]? = some (f blk) := by simp [Array.getElem?_modify, hb]
    obtain rfl := Option.some.inj (h2.symm.trans h1)
    exact ⟨hl, hro, hal, (size_write _ _ _).trans hsz, Loop.write_all _ _ (by rw [hv, hsz])⟩

end

end Equiv
