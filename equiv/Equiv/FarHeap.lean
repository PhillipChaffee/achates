import Equiv.Freed
import Equiv.Heap

/-!
# A function with a talloc tree of its own beside the struct it fills

`stream_lavf.c`'s `open_f` fills the `struct stream` it is given and
allocates under it (`Equiv/Heap.lean`), and keeps the texts it needs for a
moment under `talloc_new (NULL)`, which it frees before it returns. The
blocks of that tree are `far` ones of the world `Heap`: this module has the
steps that make them and free them.

* `Heap.far_step`: a step that may make, change or free far blocks;
* `TempAt t F M`: `t` is the root of the tree, and the live blocks of `F` are
  `t` and allocations under it;
* `HeapT`: the world `Heap` with such a tree;
* `St.temp_new`, `St.temp_text`, `St.temp_free`: the tree's start, an
  allocation in it, its end.
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n b t : Nat} {ow : List Nat} {F F' D : Nat → Prop} {E : List (Nat × Slot)}

/-- A step that may make, change or end the blocks of `F`; `F'` holds the
live ones after it. -/
theorem Heap.far_step (h : Heap m n b ⟨ow, F, D⟩ E M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hmeta : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → ¬ F i →
      ∃ d, M'.blocks[i]? = some { blk with data := d })
    (hsame : ∀ i, i < M.blocks.size → ¬ F i → ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) →
      M'.blocks[i]? = M.blocks[i]?)
    (hnew : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk →
      blk.live = true → (WorldBlock blk ∧ blk.parent = none) ∨
        (blk.kind = .talloc ∧ blk.dtor = none ∧ ∃ p, blk.parent = some p ∧ InTree M b p) ∨ F' i)
    (hF : ∀ i, F' i → i < M'.blocks.size ∧ (F i ∨ M.blocks.size ≤ i))
    (hleft : ∀ i blk, F i → M'.blocks[i]? = some blk → blk.live = true → F' i)
    (hup : ∀ i blk p, F' i → M'.blocks[i]? = some blk → blk.live = true → blk.parent = some p →
      F' p) : Heap m n b ⟨ow, F', D⟩ E M' := by
  have hs := h.size
  have hfar : ∀ i, i < M.blocks.size → ¬ F i → ¬ F' i := fun i hi hf h' =>
    (hF i h').2.elim hf (by omega)
  have holdF : ∀ i, i < m.blocks.size + n → ¬ F i := fun i hi hf => by
    have := (h.far_new i hf).1
    omega
  have htree : ∀ {i}, InTree M b i → InTree M' b i := by
    intro i hi
    induction hi with
    | root => exact .root
    | @child a c x hx hl hk hp hc ih =>
      obtain ⟨d, hd⟩ := hmeta a x hx (h.not_far (.child hx hl hk hp hc))
      exact .child hd hl hk hp ih
  refine ⟨Nat.le_trans hs hsz, ⟨h.root.1, Nat.lt_of_lt_of_le h.root.2.1 hsz,
      hfar b h.root.2.1 h.root.2.2⟩,
    fun i hi => ⟨(h.own i hi).1, htree (h.own i hi).2.1, fun blk hb => ?_⟩,
    fun i hi hb => (hsame i (by omega) (holdF i (by omega)) (by omega)).trans (h.old i hi hb),
    fun e he => ?_, h.apart, fun i blk hi hb hl => ?_,
    fun i hi hl q hq => ?_, fun i blk h1 h2 hb => ?_, fun i hi => ⟨?_, (hF i hi).1⟩,
    fun i blk p hi hb hl hp => hup i blk p hi hb hl hp⟩
  · have hM : i < M.blocks.size := by have := (h.own i hi).1; omega
    obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM) (holdF i (by have := (h.own i hi).1; omega))
    obtain rfl := Option.some.inj (hb.symm.trans hd)
    exact ((h.own i hi).2.2 M.blocks[i] (Array.getElem?_eq_getElem hM) : _)
  · obtain ⟨h1, blk, h2, h3⟩ := h.ents e he
    have hlt := (Array.getElem?_eq_some_iff.mp h2).1
    have := h.not_local h1.1
    exact ⟨⟨h1.1, hfar _ hlt h1.2⟩, blk, (hsame _ hlt h1.2 (by omega)).trans h2, h3⟩
  · by_cases hM : i < M.blocks.size
    · by_cases hf : F i
      · exact .inr (.inr (hleft i blk hf hb hl))
      · obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM) hf
        obtain rfl := Option.some.inj (hb.symm.trans hd)
        rcases h.new i _ hi (Array.getElem?_eq_getElem hM) hl with hw | ⟨h1, h2, h3⟩ | hf'
        · exact .inl hw
        · exact .inr (.inl ⟨h1, h2, htree h3⟩)
        · exact absurd hf' hf
    · rcases hnew i blk (by omega) hb hl with hw | ⟨h1, h2, p, h3, h4⟩ | hf
      · exact .inl hw
      · exact .inr (.inl ⟨h1, .inl h2, .child hb hl h1 h3 (htree h4)⟩)
      · exact .inr (.inr hf)
  · have hb := Array.getElem?_eq_getElem hi
    by_cases hf' : F' i
    · exact (hF q (hup i _ q hf' hb hl hq)).1
    by_cases hM : i < M.blocks.size
    · have hf : ¬ F i := fun hf => hf' (hleft i _ hf hb hl)
      obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM) hf
      have he := Option.some.inj (hb.symm.trans hd)
      rw [he] at hl hq
      exact Nat.lt_of_lt_of_le (h.parents i hM hl q hq) hsz
    · rcases hnew i _ (by omega) hb hl with ⟨-, hp⟩ | ⟨-, -, p, h3, h4⟩ | hf
      · rw [hp] at hq; cases hq
      · rw [h3] at hq
        cases hq
        exact Nat.lt_of_lt_of_le (h4.lt h.root.2.1) hsz
      · exact absurd hf hf'
  · have hM : i < M.blocks.size := by omega
    obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM) (holdF i h2)
    obtain rfl := Option.some.inj (hb.symm.trans hd)
    exact (h.stack i M.blocks[i] h1 h2 (Array.getElem?_eq_getElem hM) : _)
  · rcases (hF i hi).2 with hf | hf
    · exact (h.far_new i hf).1
    · omega

/-- `t` is the root of a talloc tree with no destructor, and each live block
of `F` is `t` or an allocation right under it. -/
def TempAt (t : Nat) (F : Nat → Prop) (M : Mem) : Prop :=
  F t ∧ (∃ blk, M.blocks[t]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧
    blk.parent = none) ∧
  ∀ i blk, F i → M.blocks[i]? = some blk → blk.live = true → i = t ∨
    (blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some t)

theorem TempAt.same (h : TempAt t F M) (hs : ∀ i, F i → M'.blocks[i]? = M.blocks[i]?) : TempAt t F M' :=
  ⟨h.1, h.2.1.imp fun _ h' => ⟨(hs t h.1).trans h'.1, h'.2⟩, fun i blk hi hb hl =>
    h.2.2 i blk hi ((hs i hi).symm.trans hb) hl⟩

/-- The world of a function that fills the struct `b` and has the tree of
`t`, whose blocks are those of `F`. -/
structure HeapT (m : Mem) (n b t : Nat) (F : Nat → Prop) (E : List (Nat × Slot)) (M : Mem) : Prop where
  heap : Heap m n b ⟨[b], F, fun _ => False⟩ E M
  temp : TempAt t F M

variable {fr fr' : List Slot} {E' : List (Nat × Slot)}

theorem HeapT.modify_local (h : HeapT m n b t F E M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    HeapT m n b t F E { M with blocks := M.blocks.modify (m.blocks.size + j) f } :=
  ⟨h.heap.modify_local hj hd, h.temp.same fun i hi => by
    have := (h.heap.far_new i hi).1
    rw [Array.getElem?_modify, if_neg (by omega)]⟩

theorem St.heapT (hn : fr.length = n) (hW : HeapT m n b t F E M)
    (hs : ∀ (j : Nat) (s : Slot), fr[j]? = some s → ∃ blk, M.blocks[m.blocks.size + j]? = some blk ∧ s blk) :
    St (HeapT m n b t F E) m.blocks.size fr M :=
  ⟨hW, hs, fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩

/-- What the tree's world knows without the tree. -/
theorem St.heap_of (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) :
    St (Heap m n b ⟨[b], F, fun _ => False⟩ E) m.blocks.size fr M :=
  ⟨hS.world.heap, hS.slots, fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩

/-- A step of `Equiv/Heap.lean` that left the tree as it was. -/
theorem St.with_temp (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr'.length = n)
    (hS' : St (Heap m n b ⟨[b], F, fun _ => False⟩ E') m.blocks.size fr' M')
    (hs : ∀ i, F i → M'.blocks[i]? = M.blocks[i]?) :
    St (HeapT m n b t F E') m.blocks.size fr' M' :=
  St.heapT hn ⟨hS'.world, hS.world.temp.same hs⟩ hS'.slots

/-- A callee that wrote no local. -/
theorem St.temp_grew (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hg : HeapGrew b (fun _ => False) M M') : St (HeapT m n b t F E) m.blocks.size fr M' :=
  hS.with_temp hn ((hS.heap_of hn).heap_grew hn hg) fun i hi =>
    hg.same i (hS.world.heap.far_new i hi).2 id

/-- A callee that wrote the local `j`. -/
theorem St.temp_grew_in {j : Nat} {s s' : Slot} (hS : St (HeapT m n b t F E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : fr[j]? = some s) (hg : HeapGrew b (fun i => i = m.blocks.size + j) M M')
    (hs : ∀ blk, M'.blocks[m.blocks.size + j]? = some blk → s' blk) :
    St (HeapT m n b t F E) m.blocks.size (fr.set j s') M' :=
  hS.with_temp (by rw [List.length_set]; exact hn) ((hS.heap_of hn).heap_grew_in hn hj hg hs) fun i hi =>
    hg.same i (hS.world.heap.far_new i hi).2 fun e => by
      have := (hS.world.heap.far_new i hi).1
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega

/-- A callee that wrote the locals `j` and `j'`. -/
theorem St.temp_grew_two {j j' : Nat} {s s' u u' : Slot} (hS : St (HeapT m n b t F E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : fr[j]? = some s) (hj' : fr[j']? = some u)
    (hg : HeapGrew b (fun i => i = m.blocks.size + j ∨ i = m.blocks.size + j') M M')
    (hs : ∀ blk, M'.blocks[m.blocks.size + j]? = some blk → s' blk)
    (hu : ∀ blk, M'.blocks[m.blocks.size + j']? = some blk → u' blk) :
    St (HeapT m n b t F E) m.blocks.size ((fr.set j s').set j' u') M' := by
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  have hjn' : j' < n := hn ▸ (List.getElem?_eq_some_iff.mp hj').1
  have hsz := hS.world.heap.size
  refine St.heapT (by simp only [List.length_set]; exact hn)
    ⟨hS.world.heap.grew hg fun i hi => by omega, hS.world.temp.same fun i hi => ?_⟩ fun i w hi => ?_
  · have := hS.world.heap.far_new i hi
    exact hg.same i this.2 (by omega)
  · rw [List.getElem?_set] at hi
    by_cases h : j' = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by rw [List.length_set]; omega)] at hi
      cases hi
      obtain ⟨blk, hb, -⟩ := hS.slots _ _ hj'
      obtain ⟨d, hd⟩ := hg.kept _ blk hb
      exact ⟨_, hd, hu _ hd⟩
    rw [ite_eq_right h, List.getElem?_set] at hi
    by_cases h' : j = i
    · subst h'
      rw [ite_eq_left rfl, ite_eq_left (by omega)] at hi
      cases hi
      obtain ⟨blk, hb, -⟩ := hS.slots _ _ hj
      obtain ⟨d, hd⟩ := hg.kept _ blk hb
      exact ⟨_, hd, hs _ hd⟩
    · rw [ite_eq_right h'] at hi
      obtain ⟨blk, hb, ht⟩ := hS.slots i w hi
      have := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨blk, (hg.same _ (by omega) (by omega)).trans hb, ht⟩

/-- `talloc_new (NULL)`. -/
theorem St.temp_new (hS : St (Heap m n b ⟨[b], fun _ => False, fun _ => False⟩ E) m.blocks.size fr M)
    (hn : fr.length = n) {x : Block} (hl : x.live = true) (hk : x.kind = .talloc) (hd : x.dtor = none)
    (hp : x.parent = none) :
    St (HeapT m n b M.blocks.size (fun i => i = M.blocks.size) E) m.blocks.size fr
      { M with blocks := M.blocks.push x } := by
  have hsz := hS.world.size
  have hget : ∀ i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, if_neg (by omega)]
  have hat : (M.blocks.push x)[M.blocks.size]? = some x := by simp
  refine St.heapT hn ⟨hS.world.far_step (by simp) (fun i blk hb _ => ⟨blk.data, (hget i
      (Array.getElem?_eq_some_iff.mp hb).1).trans hb⟩) (fun i hi _ _ => hget i hi)
      (fun i blk hi hb _ => .inr (.inr ?_)) (fun i hi => by subst hi; simp) (fun _ _ h => h.elim)
      (fun i blk p hi hb _ hq => ?_), rfl, ⟨x, hat, hl, hk, hd, hp⟩, fun i _ hi _ _ => .inl hi⟩
    fun j s hj => ?_
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    show i = M.blocks.size
    omega
  · subst hi
    rw [hat] at hb
    cases hb
    rw [hp] at hq
    cases hq
  · have := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨blk, hb, h⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ (by omega)).trans hb, h⟩

/-- An allocation in the tree. -/
theorem St.temp_text (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) {x : Block}
    (hk : x.kind = .talloc) (hd : x.dtor = none) (hp : x.parent = some t) :
    St (HeapT m n b t (fun i => F i ∨ i = M.blocks.size) E) m.blocks.size fr
      { M with blocks := M.blocks.push x } := by
  have hsz := hS.world.heap.size
  have hget : ∀ i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, if_neg (by omega)]
  have hat : (M.blocks.push x)[M.blocks.size]? = some x := by simp
  have hT := hS.world.temp
  have hlt := fun i hi => (hS.world.heap.far_new i hi).2
  refine St.heapT hn ⟨hS.world.heap.far_step (by simp) (fun i blk hb _ => ⟨blk.data, (hget i
      (Array.getElem?_eq_some_iff.mp hb).1).trans hb⟩) (fun i hi _ _ => hget i hi)
      (fun i blk hi hb _ => .inr (.inr (.inr ?_))) (fun i hi => ?_) (fun _ _ h _ _ => .inl h)
      (fun i blk p hi hb hl hq => ?_), .inl hT.1, ?_, fun i blk hi hb hl => ?_⟩ fun j s hj => ?_
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · rcases hi with hi | hi
    · have := hlt i hi
      exact ⟨by simp; omega, .inl hi⟩
    · subst hi
      simp
  · rcases hi with hi | hi
    · rw [hget i (hlt i hi)] at hb
      exact .inl (hS.world.heap.far_up i blk p hi hb hl hq)
    · subst hi
      rw [hat] at hb
      cases hb
      rw [hp] at hq
      cases hq
      exact .inl hT.1
  · exact hT.2.1.imp fun _ h => ⟨(hget t (hlt t hT.1)).trans h.1, h.2⟩
  · rcases hi with hi | hi
    · rw [hget i (hlt i hi)] at hb
      exact hT.2.2 i blk hi hb hl
    · subst hi
      rw [hat] at hb
      cases hb
      exact .inr ⟨hk, hd, hp⟩
  · have := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨blk, hb, h⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ (by omega)).trans hb, h⟩

theorem HeapT.parent (h : HeapT m n b t F E M) : TallocParent M (.obj t 0) := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h.temp.2.1
  exact .inr ⟨_, blk, rfl, h1, h2, h3⟩

/-- `talloc_free` of the tree. -/
theorem St.temp_free (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) (hb : ∀ blk, M.blocks[b]? = some blk → blk.parent = none) :
    ∃ M', (Talloc.ta_free (.obj t 0)).run M = .ok ((), M') ∧
      St (Heap m n b ⟨[b], fun _ => False, fun _ => False⟩ E) m.blocks.size fr M' := by
  obtain ⟨hF, ⟨tb, htb, hl, hk, hd, hp⟩, hall⟩ := hS.world.temp
  have hW := hS.world.heap
  have hsz := hW.size
  have hlt := (hW.far_new t hF).2
  -- What is under the root is of the tree.
  have hT : ∀ i, InTree M t i → F i := fun i hi => by
    induction hi with
    | root => exact hF
    | @child i q x hx hxl hxk hxp _ ih =>
      have hq := (hW.far_new q ih).1
      by_cases e1 : i < m.blocks.size
      · by_cases e2 : i = b
        · subst e2
          rw [hb x hx] at hxp
          cases hxp
        · have hx' := (hW.old i e1 (by simpa using e2)).symm.trans hx
          obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hx'
          have := hm i hlt' hxl q hxp
          omega
      by_cases e2 : i < m.blocks.size + n
      · rw [hW.stack i x (by omega) e2 hx] at hxp
        cases hxp
      · rcases hW.new i x (by omega) hx hxl with ⟨-, h⟩ | ⟨-, -, h⟩ | h
        · rw [h] at hxp
          cases hxp
        · cases h with
          | root =>
            rw [hb x hx] at hxp
            cases hxp
          | child hx' _ _ hp' h' =>
            cases hx.symm.trans hx'
            cases hxp.symm.trans hp'
            exact absurd ih (hW.not_far h')
        · exact h
  have hin : ∀ i blk, F i → M.blocks[i]? = some blk → blk.live = true → InTree M t i := fun i blk hi hb' hl' => by
    rcases hall i blk hi hb' hl' with rfl | ⟨h1, -, h2⟩
    · exact .root
    · exact .child hb' hl' h1 h2 .root
  have hrun : (Talloc.ta_free (.obj t 0)).run M = .ok ((), killAll M (Talloc.descendants M t)) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨_, tb, rfl, htb, hl, hk⟩), except_bind_ok]
    refine run_freeBlocks _ fun i hi' x hx => ?_
    have hi' := (mem_descendants hlt).mp hi'
    obtain ⟨y, hy, hyl, -⟩ := inTree_block ⟨tb, htb, hl, hk⟩ hi'
    cases hx.symm.trans hy
    rcases hall i x (hT i hi') hx hyl with rfl | ⟨-, h, -⟩
    · cases htb.symm.trans hx
      exact hd
    · exact h
  have hget : ∀ i, ¬ F i → (killAll M (Talloc.descendants M t)).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [killAll_get, if_neg fun h => hi (hT i ((mem_descendants hlt).mp h))]
  refine ⟨_, hrun, hW.far_step (by rw [killAll_size]) (fun i blk hx hf => ⟨blk.data, (hget i hf).trans hx⟩)
    (fun i _ hf _ => hget i hf) (fun i blk hi hx _ => ?_) (fun _ h => h.elim) (fun i blk hf hx hxl => ?_)
    (fun _ _ _ h => h.elim), fun j s hj => ?_, fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩
  · have := (Array.getElem?_eq_some_iff.mp hx).1
    rw [killAll_size] at this
    omega
  · rw [killAll_get] at hx
    split at hx
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      cases hxl
    · rename_i h
      exact absurd ((mem_descendants hlt).mpr (hin i blk hf hx hxl)) h
  · have := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨blk, hb', h⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ fun hf => by have := (hW.far_new _ hf).1; omega).trans hb', h⟩

end

end Equiv
