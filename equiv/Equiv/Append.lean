import Equiv.SimView
import Equiv.SimGrow
import Equiv.Freed
import Equiv.TreeApart

/-!
# A function with locals that appends to its caller's talloc buffer

`write_json_str (b, str)` has three locals `struct bstr` and calls
`bstr_xappend (NULL, b, ..)` many times. `TaChain` (`Equiv/TaLoop.lean`)
says what a caller of such calls knows between two of them, but asks that
each live block the function made is a talloc allocation, which a local is
not.

`Grow init m p q n q1 v M` is the world (`Equiv/SimFrame.lean`) of a
function called at `m` with `n` locals: with the locals ended
(`popped`), `TaChain` holds. So the function's end is immediate
(`St.pop_grow`), a write into a local keeps the world (`Grow.modify`), and
a callee's theorem moves it on (`Grow.quiet`, `Grow.call`), because a
callee keeps the blocks of its caller's locals.

`Kept p q m M` is what the function knows of the rest of its caller's
memory: each live block of `m` but that of the `struct bstr` and that of
its buffer holds the same bytes in `M`.
-/

namespace Equiv
open Achates

/-! ## Blocks that are as they were -/

/-- `TaBstr` and what goes with it, in a memory whose blocks at the
`struct bstr` and at the buffer are as they were. -/
theorem taBstr_at {M M' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8}
    (hp : ∀ b, parentOf p = some b → M'.blocks[b]? = M.blocks[b]?)
    (hq : ∀ b, parentOf q = some b → M'.blocks[b]? = M.blocks[b]?) (h : TaBstr M p q v) :
    TaBstr M' p q v := by
  obtain ⟨⟨b, o, rfl, ha⟩, h0, h8, hb, ho⟩ := h
  have hpb := hp b rfl
  refine ⟨⟨b, o, rfl, ?_⟩, ?_, ?_, taBuf_at hq hb, ho⟩
  · unfold AccessOk at ha ⊢
    rw [hpb]
    exact ha
  · obtain ⟨blk, h1, h2⟩ := Tree.fieldIs_blk.mp h0
    exact Tree.fieldIs_blk.mpr ⟨blk, hpb.trans h1, h2⟩
  · obtain ⟨blk, h1, h2⟩ := Tree.fieldIs_blk.mp h8
    exact Tree.fieldIs_blk.mpr ⟨blk, hpb.trans h1, h2⟩

/-- The block of the `struct bstr`, and that of its buffer, are live. -/
theorem TaBstr.live_p {M : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaBstr M p q v) {b : Nat}
    (hb : parentOf p = some b) : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true := by
  obtain ⟨b', o, blk, rfl, h1, -, h2, -⟩ := BstrSlot.elim h.1
  cases hb
  exact ⟨blk, h1, h2⟩

theorem TaBuf.live_q {M : Mem} {q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf M q v) {b : Nat}
    (hb : parentOf q = some b) :
    ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc := by
  rcases h with ⟨rfl, -⟩ | ⟨⟨b', blk, rfl, h1, h2, h3, -⟩, -⟩
  · cases hb
  · cases hb
    exact ⟨blk, h1, h2, h3⟩

/-- The chain of a buffer in a memory that keeps the first memory's blocks
and every live one, and has no other live block. -/
theorem taChain_live {init : M Unit} {m M M' : Mem} {p q q1 : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m M p q q1 v) (hm : StaticsReady init m) (hsz : M.blocks.size ≤
        M'.blocks.size)
    (hs : ∀ i blk, M.blocks[i]? = some blk → (i < m.blocks.size ∨ blk.live = true) →
      M'.blocks[i]? = some blk)
    (hd : ∀ i blk, m.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      M.blocks[i]? = some blk) : TaChain init m M' p q q1 v := by
  obtain ⟨⟨m0, h0, hx⟩, hg, hb, hf, hr⟩ := h
  have hpb : ∀ b, parentOf p = some b → M'.blocks[b]? = M.blocks[b]? := fun b hp => by
    obtain ⟨blk, h1, h2⟩ := hb.live_p hp
    rw [h1]
    exact hs b blk h1 (.inr h2)
  have hqb : ∀ b, parentOf q1 = some b → M'.blocks[b]? = M.blocks[b]? := fun b hq => by
    obtain ⟨blk, h1, h2, -⟩ := TaBuf.live_q hb.2.2.2.1 hq
    rw [h1]
    exact hs b blk h1 (.inr h2)
  have hold : ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    have hi' : i < M.blocks.size := Nat.lt_of_lt_of_le hi hg.1
    rw [Array.getElem?_eq_getElem hi']
    exact hs i _ (Array.getElem?_eq_getElem hi') (.inl hi)
  have hle : m0.blocks.size ≤ m.blocks.size := by
    obtain ⟨m1, h1, hx1⟩ := hm
    rw [h0] at h1
    cases h1
    exact hx1.1
  refine ⟨⟨m0, h0, Nat.le_trans hx.1 hsz, fun i hi =>
    (hold i (Nat.lt_of_lt_of_le hi hle)).trans (hx.2 i hi)⟩, ⟨Nat.le_trans hg.1 hsz, fun i hi hq =>
        ?_,
    fun i hi hc hl => ?_⟩, taBstr_at hpb hqb hb, taFits_at hqb hf, hr⟩
  · rw [hold i hi]
    exact hg.2.1 i hi hq
  · have hb' := Array.getElem?_eq_getElem hi
    by_cases him : i < m.blocks.size
    · rw [hold i him] at hb'
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hb'
      rw [← he] at hl ⊢
      exact hg.2.2 i hlt hc hl
    · have := hd i _ (by omega) hb' hl
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp this
      rw [← he] at hl ⊢
      exact hg.2.2 i hlt (.inl (by omega)) hl

/-! ## The world of the function -/

/-- `M` with the locals of a function called at a memory of `k` blocks, `n`
of them, ended. -/
def popped (k n : Nat) (M : Mem) : Mem := killAll M ((List.range n).map (k + ·))

theorem popped_size (k n : Nat) (M : Mem) : (popped k n M).blocks.size = M.blocks.size :=
  killAll_size _ _

theorem popped_get (k n : Nat) (M : Mem) (i : Nat) : (popped k n M).blocks[i]? =
    if k ≤ i ∧ i < k + n then (M.blocks[i]?).map kill else M.blocks[i]? := by
  unfold popped
  rw [killAll_get]
  congr 1
  simp only [List.mem_map, List.mem_range, eq_iff_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨i - k, by omega, by omega⟩

theorem run_popFrame_popped (k n : Nat) (M : Mem) :
    (Mem.popFrame (localsOf k n)).run M = .ok ((), popped k n M) := by
  have := run_popFrame_map M ((List.range n).map (k + ·))
  rwa [List.map_map] at this

/-- The world of a function called at `m`, with `n` locals, that appends to
the talloc buffer of the `struct bstr` at `p`: with the locals ended, the
buffer went from `q` to `q1` and holds `v` (`TaChain`). -/
structure Grow (init : M Unit) (m : Mem) (p q : Ptr) (n : Nat) (q1 : Ptr)
    (v : List Aeneas.Std.U8) (M : Mem) : Prop where
  start : StaticsReady init m
  size : m.blocks.size + n ≤ M.blocks.size
  chain : TaChain init m (popped m.blocks.size n M) p q q1 v

section
variable {init : M Unit} {m M M' : Mem} {p q q1 q2 : Ptr} {n : Nat} {v w : List Aeneas.Std.U8}
  {fr : List Slot}

theorem popped_live {k n i : Nat} {M : Mem} {blk : Block}
    (h : (popped k n M).blocks[i]? = some blk) (hl : blk.live = true) :
    M.blocks[i]? = some blk ∧ ¬ (k ≤ i ∧ i < k + n) := by
  rw [popped_get] at h
  split at h
  · cases hb : M.blocks[i]? with
    | none => rw [hb] at h; cases h
    | some b => rw [hb] at h; cases h; cases hl
  · exact ⟨h, ‹_›⟩

/-- The world where the memory changed in no live block but the locals. -/
theorem Grow.live (h : Grow init m p q n q1 v M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i blk, ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) → M.blocks[i]? = some blk →
      (i < m.blocks.size ∨ blk.live = true) → M'.blocks[i]? = some blk)
    (hd : ∀ i blk, m.blocks.size + n ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      M.blocks[i]? = some blk) : Grow init m p q n q1 v M' := by
  refine ⟨h.start, Nat.le_trans h.size hsz, taChain_live h.chain h.start
    (by rwa [popped_size, popped_size]) (fun i blk hb hc => ?_) (fun i blk hi hb hl => ?_)⟩
  · have hn : ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) := by
      rcases hc with hc | hc
      · omega
      · exact (popped_live hb hc).2
    rw [popped_get, ite_eq_right hn] at hb ⊢
    exact hs i blk hn hb hc
  · obtain ⟨hb', hn⟩ := popped_live hb hl
    rw [popped_get, ite_eq_right hn]
    exact hd i blk (by omega) hb' hl

theorem Grow.modify (h : Grow init m p q n q1 v M) {j : Nat} (hj : j < n) (f : Block → Block) :
    Grow init m p q n q1 v { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hg : ∀ i, ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
  exact h.live (by simp) (fun i blk hi hb _ => (hg i hi).trans hb)
    (fun i blk hi hb _ => (hg i (by omega)).symm.trans hb)

/-- After a callee that leaves its caller's memory as it is. -/
theorem Grow.quiet (h : Grow init m p q n q1 v M) (hU : Unchanged M M') :
    Grow init m p q n q1 v M' := by
  have ho := sameOld_of_unchanged hU
  refine h.live hU.1 (fun i blk _ hb _ => sameOld_get ho hb) (fun i blk _ hb hl => ?_)
  by_cases hi : i < M.blocks.size
  · rw [← ho i hi]; exact hb
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [hU.2.2 i hlt (by omega)] at hl
    cases hl

/-- A block the buffer's chain knows is none of the locals. -/
theorem Grow.block_p (h : Grow init m p q n q1 v M) {b : Nat} (hb : parentOf p = some b) :
    M.blocks[b]? = (popped m.blocks.size n M).blocks[b]? ∧
      ¬ (m.blocks.size ≤ b ∧ b < m.blocks.size + n) := by
  obtain ⟨blk, h1, h2⟩ := h.chain.bstr.live_p hb
  obtain ⟨h3, h4⟩ := popped_live h1 h2
  exact ⟨h3.trans h1.symm, h4⟩

theorem Grow.block_q (h : Grow init m p q n q1 v M) {b : Nat} (hb : parentOf q1 = some b) :
    M.blocks[b]? = (popped m.blocks.size n M).blocks[b]? ∧
      ¬ (m.blocks.size ≤ b ∧ b < m.blocks.size + n) := by
  obtain ⟨blk, h1, h2, -⟩ := TaBuf.live_q h.chain.bstr.2.2.2.1 hb
  obtain ⟨h3, h4⟩ := popped_live h1 h2
  exact ⟨h3.trans h1.symm, h4⟩

/-- What the next callee asks of the buffer. -/
theorem Grow.bstr (h : Grow init m p q n q1 v M) : TaBstr M p q1 v :=
  taBstr_at (fun _ hb => (h.block_p hb).1) (fun _ hb => (h.block_q hb).1) h.chain.bstr

theorem Grow.fits (h : Grow init m p q n q1 v M) : TaFits M q1 v.length :=
  taFits_at (fun _ hb => (h.block_q hb).1) h.chain.fits

theorem Grow.statics (h : Grow init m p q n q1 v M) : StaticsReady init M := by
  obtain ⟨m0, h0, hx⟩ := h.chain.statics
  have hle : m0.blocks.size ≤ m.blocks.size := by
    obtain ⟨m1, h1, hx1⟩ := h.start
    rw [h0] at h1
    cases h1
    exact hx1.1
  refine ⟨m0, h0, by have := hx.1; rwa [popped_size] at this, fun i hi => ?_⟩
  have := hx.2 i hi
  rwa [popped_get, ite_eq_right (by omega)] at this

/-- `popped m.blocks.size n M'`, where the ended locals name the parents they
named in `P`: `Grow.call` asks the callee's theorem of it, which says of a
live block alone that its parent may be the buffer's new block. -/
private def asIn (k n : Nat) (P M' : Mem) : Mem :=
  { popped k n M' with blocks := (popped k n M').blocks.mapIdx fun i blk =>
      if k ≤ i ∧ i < k + n then { blk with parent := (P.blocks[i]?).bind (·.parent) } else blk }

private theorem asIn_size (k n : Nat) (P M' : Mem) :
    (asIn k n P M').blocks.size = M'.blocks.size := by
  simp only [asIn, Array.size_mapIdx, popped_size]

private theorem asIn_get (k n : Nat) (P M' : Mem) (i : Nat) : (asIn k n P M').blocks[i]? =
    if k ≤ i ∧ i < k + n then (M'.blocks[i]?).map fun blk =>
      { kill blk with parent := (P.blocks[i]?).bind (·.parent) } else M'.blocks[i]? := by
  simp only [asIn, Array.getElem?_mapIdx, popped_get]
  split
  · rw [Option.map_map]; rfl
  · simp

/-- After a callee that grew the buffer. -/
theorem Grow.call (h : Grow init m p q n q1 v M) (hk : Keeps init) (hp : NotStatic init p)
    (hg : TaGrown M M' p q1) (hb : TaBstr M' p q2 w) (hf : TaFits M' q2 w.length)
    (hr : TaFresh M q1 q2) : Grow init m p q n q2 w M' := by
  have hq2 : ∀ b, parentOf q2 = some b → ¬ (m.blocks.size ≤ b ∧ b < m.blocks.size + n) := by
    intro b hb'
    rcases hr with rfl | hr
    · exact (h.block_q hb').2
    · cases q2 with
      | obj b2 o2 =>
        cases hb'
        have := hr _ _ rfl
        have := h.size
        omega
      | _ => cases hb'
  let X := asIn m.blocks.size n (popped m.blocks.size n M) M'
  have hX : ∀ i, ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) →
      X.blocks[i]? = M'.blocks[i]? := fun i hi => by rw [asIn_get, ite_eq_right hi]
  have h1 : TaBstr X p q2 w :=
    taBstr_at (fun b hb' => hX b (h.block_p hb').2) (fun b hb' => hX b (hq2 b hb')) hb
  have hc : TaChain init m X p q q2 w := by
    refine taChain_step h.chain hk hp ⟨?_, ?_, ?_⟩ h1
      (taFits_at (fun b hb' => hX b (hq2 b hb')) hf) ?_
    · rw [popped_size, asIn_size]
      exact hg.1
    · intro i hi hq
      have hi' : i < M.blocks.size := by rwa [popped_size] at hi
      obtain ⟨blk', hb', l, r, a, k, d, s, x, par⟩ := hg.2.1 i hi' hq
      have e := popped_get m.blocks.size n M i
      have e' := Array.getElem?_eq_getElem hi
      rw [asIn_get, hb', e', popped_size]
      rw [e', Array.getElem?_eq_getElem hi'] at e
      split at e
      · rename_i hc
        rw [ite_eq_left hc]
        simp only [Option.map_some, Option.some.injEq] at e
        refine ⟨_, rfl, ?_⟩
        rw [e]
        exact ⟨rfl, r, a, k, d, rfl, fun _ _ => rfl, .inl rfl⟩
      · rename_i hc
        rw [ite_eq_right hc]
        simp only [Option.some.injEq] at e
        rw [e]
        exact ⟨blk', rfl, l, r, a, k, d, s, x, par⟩
    · intro i hi hc hl
      have hi' : i < M'.blocks.size := by rwa [asIn_size] at hi
      have h2 := asIn_get m.blocks.size n (popped m.blocks.size n M) M' i
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at h2
      split at h2
      · simp only [Option.map_some, Option.some.injEq] at h2
        rw [h2] at hl
        cases hl
      · simp only [Option.some.injEq] at h2
        rw [h2] at hl ⊢
        rw [popped_size] at hc
        exact hg.2.2 i hi' hc hl
    · rcases hr with hr | hr
      · exact .inl hr
      · exact .inr fun b o he => by rw [popped_size]; exact hr b o he
  refine ⟨h.start, Nat.le_trans h.size hg.1, taChain_live hc h.start
    (by rw [asIn_size, popped_size]) (fun i blk hb' hl => ?_)
    (fun i blk _ hb' hl => ?_)⟩
  · by_cases hn : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [asIn_get, ite_eq_left hn] at hb'
      obtain ⟨b1, -, rfl⟩ := Option.map_eq_some_iff.mp hb'
      rcases hl with hl | hl
      · omega
      · cases hl
    · rw [popped_get, ite_eq_right hn, ← hX i hn]
      exact hb'
  · obtain ⟨h2, hn⟩ := popped_live hb' hl
    rw [hX i hn]
    exact h2

end

end Equiv
