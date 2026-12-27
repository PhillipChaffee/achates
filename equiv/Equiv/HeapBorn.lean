import Equiv.Heap
import Equiv.Closing
import Equiv.FileHost

/-!
# A function that makes a struct, fills it, and keeps it or frees it

`Heap` (`Equiv/Heap.lean`) is the world of a function that is handed the
struct. Here the function makes it itself: `Heap.born` is the world after
`ta_zalloc_size (NULL, ..)`, `Heap.free_all` the end of one that gives up and
calls `talloc_free` on it: nothing it made is left but the world's own memory
(`WorldGrown`).
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)}

/-- A function that has no locals in memory. -/
theorem Heap.st (h : Heap m 0 b R E M) : St (Heap m 0 b R E) m.blocks.size [] M :=
  ⟨h, fun j s hj => by simp at hj, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The world once the struct is made: a new root. -/
theorem Heap.born (hp : ParentsIn m) (hU : Unchanged m M) {x : Block} {s : Slot} (hs : s x)
    (hk : x.kind = .talloc) (hd : x.dtor = none) (hx : x.parent = none) :
    Heap m 0 M.blocks.size ⟨[], fun _ => False, fun _ => False⟩ [(M.blocks.size, s)]
      { M with blocks := M.blocks.push x } := by
  have hM := hp.unchanged hU
  have hsz := hU.1
  have hget : ∀ i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, if_neg (by omega)]
  refine ⟨by simp; omega, ⟨.inr (by omega), by simp, fun h => h⟩, fun i hi => absurd hi (by simp),
    fun i hi _ => (hget i (by omega)).trans ((hU.2.1 i hi).trans (Array.getElem?_eq_getElem hi).symm),
    fun e he => ?_, by simp, fun i blk hi hb hl => ?_, fun i hi hl q hq => ?_, fun i blk h1 h2 => by omega,
    fun i hi => hi.elim, fun i _ _ hi => hi.elim⟩
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨.inr (by simpa using hsz), fun h => h⟩, x, by simp, hs⟩
  · by_cases h : i < M.blocks.size
    · obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp ((hget i h).symm.trans hb)
      rw [hU.2.2 i h1 (by omega)] at hl
      cases hl
    · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
      simp only [Array.size_push] at hlt
      obtain rfl : i = M.blocks.size := by omega
      simp only [Array.getElem?_push_size, Option.some.injEq] at hb
      subst hb
      exact .inr (.inl ⟨hk, .inl hd, .root⟩)
  · have hb := Array.getElem?_eq_getElem hi
    simp only [Array.size_push] at hi ⊢
    by_cases h : i < M.blocks.size
    · obtain ⟨h1, he⟩ := Array.getElem?_eq_some_iff.mp ((hget i h).symm.trans hb)
      have := hM i h1 (by rw [he]; exact hl) q (by rw [he]; exact hq)
      omega
    · obtain rfl : i = M.blocks.size := by omega
      simp only [Array.getElem?_push_size, Option.some.injEq] at hb
      rw [← hb, hx] at hq
      cases hq

/-- Where the function was handed no block to change, the struct is its own,
and so is each block of its tree. -/
theorem Heap.root_new (h : Heap m 0 b R E M) (ho : R.own = []) : m.blocks.size ≤ b := by
  rcases h.root.1 with h | h
  · rw [ho] at h; cases h
  · exact h

theorem Heap.tree_new (h : Heap m 0 b R E M) (ho : R.own = []) (hp : ParentsIn m) {i : Nat}
    (hi : InTree M b i) : m.blocks.size ≤ i := by
  induction hi with
  | root => exact h.root_new ho
  | @child i j blk hb hl _ hq _ ih =>
    by_contra hlt
    have hi : i < m.blocks.size := Nat.lt_of_not_le hlt
    obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp
      ((h.old i hi (by rw [ho]; exact List.not_mem_nil)).symm.trans hb)
    have := hp i h1 hl j hq
    omega

/-- What the blocks of the struct's tree are to `ta_free_run`. -/
theorem Heap.taTree (h : Heap m 0 b R E M) (ho : R.own = []) (hp : ParentsIn m)
    (hl : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc)
    (h1 : ∀ i j, R.dt i → R.dt j → i = j) (h2 : ¬ R.dt b)
    (h3 : ∀ i blk d, R.dt i → M.blocks[i]? = some blk → blk.dtor = some d → d = aesPrivDtor ∧ AesHeld M i) :
    TaTree M b := by
  have hdt : ∀ i blk, InTree M b i → M.blocks[i]? = some blk → blk.dtor.isSome = true → R.dt i := by
    intro i blk hi hbk hd
    obtain ⟨x, hx, hxl, -⟩ := inTree_block hl hi
    obtain rfl := Option.some.inj (hx.symm.trans hbk)
    rcases h.new i x (h.tree_new ho hp hi) hx hxl with ⟨hw, -⟩ | ⟨-, hd', -⟩ | hf
    · rw [hw.2.2] at hd; cases hd
    · exact hd'.resolve_left fun h => by rw [h] at hd; cases hd
    · exact absurd hf (h.not_far hi)
  refine ⟨hl, fun i j bi bj hi hj hbi hbj hdi hdj => h1 i j (hdt i bi hi hbi hdi) (hdt j bj hj hbj hdj),
    fun i blk d hi hbk hd => ?_⟩
  have := hdt i blk hi hbk (by rw [hd]; rfl)
  exact ⟨fun he => h2 (he ▸ this), h3 i blk d this hbk hd⟩

/-- `talloc_free` of the struct, by a function that wraps no other: what is
left of all it made is the world's. -/
theorem Heap.free_all (h : Heap m 0 b R E M) (ho : R.own = []) (hp : ParentsIn m) (hf : ∀ i, ¬ R.far i)
    (hl : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc)
    (h1 : ∀ i j, R.dt i → R.dt j → i = j) (h2 : ¬ R.dt b)
    (h3 : ∀ i blk d, R.dt i → M.blocks[i]? = some blk → blk.dtor = some d → d = aesPrivDtor ∧ AesHeld M i)
    {run : Ptr → Ptr → Achates.M Unit}
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M)) :
    (∃ M', (Talloc.ta_free_run run (.obj b 0)).run M = .ok ((), M') ∧ Host.WorldGrown m M' ∧ ParentsIn M') ∨
      ∃ e, (Talloc.ta_free_run run (.obj b 0)).run M = .error e ∧ Undefined e := by
  have hb := h.root.2.1
  refine (run_free_closed (h.taTree ho hp hl h1 h2 h3) (closed_of_freed (freed_refl M) hb (by simp))
    (by simp) hrun).imp_left ?_
  rintro ⟨M', hM, hF⟩
  have hsz := h.size
  refine ⟨M', hM, ⟨Nat.le_trans h.size hF.1, fun i hi => ?_, fun i blk hi hbk hlv => ?_⟩, fun i hi hlv q hq => ?_⟩
  · have hi' : ∀ r ∈ [b], ¬ InTree M r i := fun r hr ht => by
      obtain rfl := List.mem_singleton.mp hr
      exact absurd (h.tree_new ho hp ht) (by omega)
    rw [hF.2.1 i (by omega) hi', h.old i hi (by rw [ho]; exact List.not_mem_nil), Array.getElem?_eq_getElem hi]
  · obtain ⟨hbM, hn⟩ := freed_live hF hbk hlv
    rcases h.new i blk hi hbM hlv with hw | ⟨-, -, ht⟩ | hf'
    · exact hw
    · exact absurd ht (hn b (by simp))
    · exact absurd hf' (hf i)
  · obtain ⟨hbM, -⟩ := freed_live hF (Array.getElem?_eq_getElem hi) hlv
    obtain ⟨h4, h5⟩ := Array.getElem?_eq_some_iff.mp hbM
    exact Nat.lt_of_lt_of_le (h.parents i h4 (by rw [h5]; exact hlv) q (by rw [h5]; exact hq)) hF.1

end

end Equiv
