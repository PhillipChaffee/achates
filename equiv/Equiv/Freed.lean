import Achates.Destructor
import Equiv.Alloc
import Equiv.Copy
import Equiv.Dtor
/-!
# Freeing a talloc tree

`talloc_free` frees an allocation and everything under it, and runs the
destructor of each block that has one. The frames of the other modules say
that a call keeps every block of the memory before it, which is false of a
function that frees a stream.

* `InTree m r i`: the block `i` is in the talloc tree of the block `r`: what
  `talloc_free` of `r` frees (`mem_descendants`: the model's
  `Talloc.descendants`).
* `Freed m m' rs`: the frame of a call that frees the trees of the blocks
  `rs`: every other block of the memory before it is the same after it, and
  the blocks of those trees, and any the call made, are no longer live.
* `TaTree m b`: `b` is an allocation that `talloc_free` can free: at most one
  block of its tree has a destructor, which is `stream_aes_ctr.c`'s
  `priv_destructor` and is not `b`'s own.
* `run_free_closed`: `Talloc.ta_free_run` of such a tree returns, and what
  the call before it did (`Closed`) and it make `Freed`.

Only the proofs of the functions that free a stream import this module.
-/

namespace Equiv
open Achates

/-! ## The tree of a block -/

/-- The block `i` of `m` is in the talloc tree of the block `r`: it is `r`,
or a live talloc allocation whose parent is in the tree. -/
inductive InTree (m : Mem) (r : Nat) : Nat → Prop
  | root : InTree m r r
  | child {i j : Nat} {blk : Block} (hb : m.blocks[i]? = some blk) (hl : blk.live = true)
      (hk : blk.kind = .talloc) (hp : blk.parent = some j) (hj : InTree m r j) : InTree m r i

/-- One pass of `Talloc.descendants` over the blocks of `m`: the blocks of
`acc` and the live talloc allocations whose parent is among them. -/
def treeStep (m : Mem) (acc : List Nat) : List Nat :=
  (List.range m.blocks.size).filter fun i =>
    acc.contains i || (match m.blocks[i]? with
      | some blk => blk.live && blk.kind == .talloc && (match blk.parent with
        | some par => acc.contains par
        | none => false)
      | none => false)

theorem mem_treeStep {m : Mem} {acc : List Nat} {i : Nat} :
    i ∈ treeStep m acc ↔ i < m.blocks.size ∧ (i ∈ acc ∨ ∃ blk j, m.blocks[i]? = some blk ∧
      blk.live = true ∧ blk.kind = .talloc ∧ blk.parent = some j ∧ j ∈ acc) := by
  unfold treeStep
  rw [List.mem_filter, List.mem_range]
  refine and_congr_right fun hi => ?_
  rw [Bool.or_eq_true, List.contains_iff_mem]
  refine or_congr_right ?_
  rw [Array.getElem?_eq_getElem hi]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hl, hk⟩, hp⟩ := h
    cases hq : (m.blocks[i]'hi).parent with
    | none => rw [hq] at hp; cases hp
    | some j =>
      rw [hq] at hp
      exact ⟨_, j, rfl, hl, hk, hq, List.contains_iff_mem.mp hp⟩
  · rintro ⟨blk, j, hb, hl, hk, hp, hj⟩
    cases Option.some.inj hb
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨hl, hk⟩, ?_⟩
    rw [hp]
    exact List.contains_iff_mem.mpr hj

theorem treeStep_mono {m : Mem} {a b : List Nat} (h : ∀ i ∈ a, i ∈ b) :
    ∀ i ∈ treeStep m a, i ∈ treeStep m b := by
  intro i hi
  rw [mem_treeStep] at hi ⊢
  obtain ⟨hlt, h1 | ⟨blk, j, hb, hl, hk, hp, hj⟩⟩ := hi
  · exact ⟨hlt, .inl (h i h1)⟩
  · exact ⟨hlt, .inr ⟨blk, j, hb, hl, hk, hp, h j hj⟩⟩

theorem foldl_iterate {α β : Type} (f : α → α) (l : List β) (a : α) :
    l.foldl (fun acc _ => f acc) a = f^[l.length] a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => exact ih (f a)

theorem descendants_eq (m : Mem) (r : Nat) :
    Talloc.descendants m r = (treeStep m)^[m.blocks.size] [r] := by
  have h := foldl_iterate (treeStep m) (List.range m.blocks.size) [r]
  rw [List.length_range] at h
  unfold Talloc.descendants
  exact h

/-- What the first `k` passes from `[r]` give: no block twice, only blocks of
`m`, `r` among them; and either one more pass adds none, or there are more
than `k` of them. -/
theorem tree_passes {m : Mem} {r : Nat} (hr : r < m.blocks.size) (k : Nat) :
    ((treeStep m)^[k] [r]).Nodup ∧ (∀ i ∈ (treeStep m)^[k] [r], i < m.blocks.size) ∧
      r ∈ (treeStep m)^[k] [r] ∧
      ((∀ i ∈ treeStep m ((treeStep m)^[k] [r]), i ∈ (treeStep m)^[k] [r]) ∨
        k + 1 ≤ ((treeStep m)^[k] [r]).length) := by
  induction k with
  | zero =>
    refine ⟨List.nodup_singleton r, fun i hi => ?_, List.mem_singleton.mpr rfl, .inr (Nat.le_refl 1)⟩
    cases List.mem_singleton.mp hi
    exact hr
  | succ k ih =>
    obtain ⟨hn, hlt, hm, hc⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨List.Nodup.filter _ List.nodup_range, fun i hi => (mem_treeStep.mp hi).1,
      mem_treeStep.mpr ⟨hr, .inl hm⟩, ?_⟩
    by_cases hs : ∀ i ∈ treeStep m ((treeStep m)^[k] [r]), i ∈ (treeStep m)^[k] [r]
    · exact .inl (treeStep_mono hs)
    · right
      have hk := hc.resolve_left hs
      have ⟨i, hi, hni⟩ : ∃ i ∈ treeStep m ((treeStep m)^[k] [r]), i ∉ (treeStep m)^[k] [r] := by
        by_contra hno
        exact hs fun i hi => by
          by_contra hni
          exact hno ⟨i, hi, hni⟩
      have hsub : i :: (treeStep m)^[k] [r] ⊆ treeStep m ((treeStep m)^[k] [r]) := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact mem_treeStep.mpr ⟨hlt j hj, .inl hj⟩
      have hle := ((List.nodup_cons.mpr ⟨hni, hn⟩).subperm hsub).length_le
      rw [List.length_cons] at hle
      omega

theorem passes_inTree {m : Mem} {r : Nat} (k : Nat) :
    ∀ i ∈ (treeStep m)^[k] [r], InTree m r i := by
  induction k with
  | zero =>
    intro i hi
    cases List.mem_singleton.mp hi
    exact .root
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', mem_treeStep] at hi
    obtain ⟨-, h | ⟨blk, j, hb, hl, hk, hp, hj⟩⟩ := hi
    · exact ih i h
    · exact .child hb hl hk hp (ih j hj)

/-- `Talloc.descendants` lists the blocks of the tree. -/
theorem mem_descendants {m : Mem} {r i : Nat} (hr : r < m.blocks.size) :
    i ∈ Talloc.descendants m r ↔ InTree m r i := by
  rw [descendants_eq]
  refine ⟨passes_inTree _ i, fun h => ?_⟩
  obtain ⟨hn, hlt, hm, hc⟩ := tree_passes hr m.blocks.size
  have hfix : ∀ i ∈ treeStep m ((treeStep m)^[m.blocks.size] [r]),
      i ∈ (treeStep m)^[m.blocks.size] [r] := by
    refine hc.resolve_right fun hlen => ?_
    have := (hn.subperm fun i hi => List.mem_range.mpr (hlt i hi)).length_le
    rw [List.length_range] at this
    omega
  induction h with
  | root => exact hm
  | child hb hl hk hp _ ih =>
    exact hfix _ (mem_treeStep.mpr ⟨(Array.getElem?_eq_some_iff.mp hb).1,
      .inr ⟨_, _, hb, hl, hk, hp, ih⟩⟩)

theorem nodup_descendants {m : Mem} {r : Nat} (hr : r < m.blocks.size) :
    (Talloc.descendants m r).Nodup := by
  rw [descendants_eq]
  exact (tree_passes hr m.blocks.size).1

/-- A tree is the same in a memory that keeps what makes each of its blocks
one of it. -/
theorem inTree_congr {m m' : Mem} {r : Nat}
    (h : ∀ i blk, InTree m r i → m.blocks[i]? = some blk → blk.live = true → blk.kind = .talloc →
      ∃ blk', m'.blocks[i]? = some blk' ∧ blk'.live = true ∧ blk'.kind = .talloc ∧
        blk'.parent = blk.parent) {i : Nat} (hi : InTree m r i) : InTree m' r i := by
  induction hi with
  | root => exact .root
  | child hb hl hk hp hj ih =>
    obtain ⟨blk', hb', hl', hk', hp'⟩ := h _ _ (.child hb hl hk hp hj) hb hl hk
    exact .child hb' hl' hk' (hp'.trans hp) ih

/-- Every block of the tree of a live talloc allocation is one. -/
theorem inTree_block {m : Mem} {r : Nat}
    (hr : ∃ blk, m.blocks[r]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc) {i : Nat}
    (hi : InTree m r i) : ∃ blk, m.blocks[i]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc := by
  cases hi with
  | root => exact hr
  | child hb hl hk _ _ => exact ⟨_, hb, hl, hk⟩

/-! ## The frame of a call that frees trees -/

/-- `m'` is `m` after a call that freed the talloc trees of the blocks `rs`:
every other block of `m` is in `m'` as it was; the blocks of those trees,
and every block after `m`'s, are not live. -/
def Freed (m m' : Mem) (rs : List Nat) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i, i < m.blocks.size → (∀ r ∈ rs, ¬ InTree m r i) → m'.blocks[i]? = m.blocks[i]?) ∧
  (∀ i blk, m'.blocks[i]? = some blk → (m.blocks.size ≤ i ∨ ∃ r ∈ rs, InTree m r i) →
    blk.live = false)

theorem freed_refl (m : Mem) : Freed m m [] :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun i blk hb h => by
    rcases h with h | ⟨r, hr, -⟩
    · have := (Array.getElem?_eq_some_iff.mp hb).1
      omega
    · cases hr⟩

theorem freed_of_unchanged {m m' : Mem} (h : Unchanged m m') : Freed m m' [] := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi _ => by rw [h2 i hi, Array.getElem?_eq_getElem hi], fun i blk hb h => ?_⟩
  rcases h with h | ⟨r, hr, -⟩
  · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [← he]
    exact h3 i hlt h
  · cases hr

/-- A block that is live after the call is one of the memory before it, as it
was, and in none of the trees the call freed. -/
theorem freed_live {m m' : Mem} {rs : List Nat} (h : Freed m m' rs) {i : Nat} {blk : Block}
    (hb : m'.blocks[i]? = some blk) (hl : blk.live = true) :
    m.blocks[i]? = some blk ∧ ∀ r ∈ rs, ¬ InTree m r i := by
  have hi : i < m.blocks.size := by
    by_contra hn
    have := h.2.2 i blk hb (.inl (Nat.le_of_not_lt hn))
    rw [hl] at this
    cases this
  have hr : ∀ r ∈ rs, ¬ InTree m r i := by
    intro r hr ht
    have := h.2.2 i blk hb (.inr ⟨r, hr, ht⟩)
    rw [hl] at this
    cases this
  exact ⟨(h.2.1 i hi hr).symm.trans hb, hr⟩

/-- Two calls, the second of which frees trees that the first left as they
were. -/
theorem freed_trans {m m1 m2 : Mem} {rs rs' : List Nat} (h : Freed m m1 rs) (h' : Freed m1 m2 rs')
    (ht : ∀ r ∈ rs', ∀ i, InTree m1 r i ↔ InTree m r i) : Freed m m2 (rs ++ rs') := by
  refine ⟨Nat.le_trans h.1 h'.1, fun i hi hn => ?_, fun i blk hb hc => ?_⟩
  · have h1 := h.2.1 i hi fun r hr => hn r (List.mem_append.mpr (.inl hr))
    have h2 := h'.2.1 i (Nat.lt_of_lt_of_le hi h.1) fun r hr hr' =>
      hn r (List.mem_append.mpr (.inr hr)) ((ht r hr i).mp hr')
    exact h2.trans h1
  · by_cases hd : m1.blocks.size ≤ i ∨ ∃ r ∈ rs', InTree m1 r i
    · exact h'.2.2 i blk hb hd
    · have hlt : i < m1.blocks.size := Nat.lt_of_not_le fun hle => hd (.inl hle)
      have he := h'.2.1 i hlt fun r hr hr' => hd (.inr ⟨r, hr, hr'⟩)
      refine h.2.2 i blk (he.symm.trans hb) ?_
      rcases hc with hc | ⟨r, hr, hi⟩
      · exact .inl hc
      · rcases List.mem_append.mp hr with hr | hr
        · exact .inr ⟨r, hr, hi⟩
        · exact absurd (.inr ⟨r, hr, (ht r hr i).mpr hi⟩) hd

/-! ## `ta_free_run` -/

/-- `m` with the blocks `bs` ended, as `Talloc.freeBlocks` ends them. -/
def killAll (m : Mem) (bs : List Nat) : Mem :=
  { m with blocks := bs.foldl (fun acc b => acc.modify b kill) m.blocks }

theorem foldl_kill_size (bs : List Nat) (blocks : Array Block) :
    (bs.foldl (fun acc b => acc.modify b kill) blocks).size = blocks.size := by
  induction bs generalizing blocks with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, Array.size_modify]

theorem foldl_kill_get (bs : List Nat) (blocks : Array Block) (i : Nat) :
    (bs.foldl (fun acc b => acc.modify b kill) blocks)[i]? =
      if i ∈ bs then (blocks[i]?).map kill else blocks[i]? := by
  induction bs generalizing blocks with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ih, Array.getElem?_modify]
    by_cases hb : b = i
    · subst hb
      cases blocks[b]? <;> simp [kill]
    · have hb' : ¬ i = b := fun h => hb h.symm
      simp [hb, hb']

theorem killAll_size (m : Mem) (bs : List Nat) : (killAll m bs).blocks.size = m.blocks.size :=
  foldl_kill_size bs m.blocks

theorem killAll_get (m : Mem) (bs : List Nat) (i : Nat) :
    (killAll m bs).blocks[i]? = if i ∈ bs then (m.blocks[i]?).map kill else m.blocks[i]? :=
  foldl_kill_get bs m.blocks i

theorem run_popFrame_map (m : Mem) (bs : List Nat) :
    (Mem.popFrame (bs.map fun b => .obj b 0)).run m = .ok ((), killAll m bs) := by
  rw [s_popFrame, List.foldl_map]
  rfl

/-- `Talloc.freeBlocks` of blocks without a destructor ends them. -/
theorem run_freeBlocks {m : Mem} {bs : List Nat} (what : String)
    (h : ∀ i ∈ bs, ∀ blk, m.blocks[i]? = some blk → blk.dtor = none) :
    (Talloc.freeBlocks what bs).run m = .ok ((), killAll m bs) := by
  have hd : (bs.any fun b => (m.blocks[b]?.bind (·.dtor)).isSome) = false := by
    rw [List.any_eq_false]
    intro i hi
    cases hb : m.blocks[i]? with
    | none => simp
    | some blk => simp [h i hi blk hb]
  unfold Talloc.freeBlocks
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    pure, Except.pure, hd, Bool.false_eq_true, ite_false]
  exact run_popFrame_map m bs

theorem mem_destructors {m : Mem} {bs : List Nat} {i : Nat} {d : Ptr} :
    (i, d) ∈ Talloc.destructors m bs ↔ i ∈ bs ∧ ∃ blk, m.blocks[i]? = some blk ∧ blk.dtor = some d := by
  unfold Talloc.destructors
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, h⟩
    cases hm : m.blocks[b]? with
    | none => rw [hm] at h; cases h
    | some blk =>
      rw [hm] at h
      cases hd : blk.dtor with
      | none => simp [hd] at h
      | some e =>
        simp only [hd, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hb, blk, hm, hd⟩
  · rintro ⟨hb, blk, hm, hd⟩
    exact ⟨i, hb, by simp [hm, hd]⟩

theorem destructors_fst (m : Mem) (bs : List Nat) :
    ((Talloc.destructors m bs).map Prod.fst).Sublist bs := by
  induction bs with
  | nil => exact List.Sublist.refl _
  | cons b bs ih =>
    unfold Talloc.destructors at ih ⊢
    rw [List.filterMap_cons]
    cases hd : (m.blocks[b]?.bind (·.dtor)) with
    | none => simpa only [hd, Option.map_none] using ih.cons b
    | some d => simpa only [hd, Option.map_some, List.map_cons] using ih.cons_cons b

/-- `Talloc.ta_free_run` of a tree at most one of whose blocks has a
destructor, which returns and writes no byte: the tree is freed. Where the
destructor's C is undefined, so is the call's. -/
theorem run_ta_free_run {m : Mem} {b : Nat} {run : Ptr → Ptr → M Unit}
    (hr : ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc)
    (h1 : ∀ i j bi bj, InTree m b i → InTree m b j → m.blocks[i]? = some bi →
      m.blocks[j]? = some bj → bi.dtor.isSome = true → bj.dtor.isSome = true → i = j)
    (hrun : ∀ i blk d, InTree m b i → m.blocks[i]? = some blk → blk.dtor = some d →
      QuietRun m ((run d (.obj i 0)).run m)) :
    (∃ m', (Talloc.ta_free_run run (.obj b 0)).run m = .ok ((), m') ∧ Freed m m' [b]) ∨
      ∃ e, (Talloc.ta_free_run run (.obj b 0)).run m = .error e ∧ Undefined e := by
  obtain ⟨blk, hb, hl, hk⟩ := id hr
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hblock : (Talloc.block "ta_free" (.obj b 0)).run m = .ok (some b, m) :=
    run_block (.inr ⟨b, blk, rfl, hb, hl, hk⟩) _
  have hmem := fun i => mem_descendants (i := i) hlt
  have hstart : (Talloc.ta_free_run run (.obj b 0)).run m =
      (match Talloc.destructors m (Talloc.descendants m b) with
        | [] => Talloc.freeBlocks "ta_free" (Talloc.descendants m b)
        | [(i, d)] => do
          run d (.obj i 0)
          Talloc.ta_set_destructor (.obj i 0) .null
          Talloc.freeBlocks "ta_free" (Talloc.descendants (← get) b)
        | _ => unsupported "ta_free of a tree with two destructors" : M Unit).run m := by
    unfold Talloc.ta_free_run
    rw [StateT.run_bind, hblock, except_bind_ok]
    show (match Talloc.destructors m (Talloc.descendants m b) with
      | [] => do Talloc.freeBlocks "ta_free" (Talloc.descendants (← get) b)
      | [(i, d)] => do
        run d (.obj i 0)
        Talloc.ta_set_destructor (.obj i 0) .null
        Talloc.freeBlocks "ta_free" (Talloc.descendants (← get) b)
      | _ => unsupported "ta_free of a tree with two destructors" : M Unit).run m = _
    rcases Talloc.destructors m (Talloc.descendants m b) with _ | ⟨⟨i, d⟩, _ | ⟨_, _⟩⟩ <;> rfl
  rw [hstart]
  rcases hds : Talloc.destructors m (Talloc.descendants m b) with _ | ⟨⟨i, d⟩, _ | ⟨⟨j, e⟩, rest⟩⟩
  · -- No destructor in the tree.
    have hno : ∀ i ∈ Talloc.descendants m b, ∀ x, m.blocks[i]? = some x → x.dtor = none := by
      intro i hi x hx
      cases hd : x.dtor with
      | none => rfl
      | some d =>
        have := mem_destructors.mpr ⟨hi, x, hx, hd⟩
        rw [hds] at this
        cases this
    refine .inl ⟨_, run_freeBlocks _ hno, by rw [killAll_size], fun i hi hn => ?_,
      fun i x hx hc => ?_⟩
    · rw [killAll_get, if_neg]
      exact fun h => hn b (List.mem_singleton.mpr rfl) ((hmem i).mp h)
    · rw [killAll_get] at hx
      have hin : i ∈ Talloc.descendants m b := by
        rcases hc with hc | ⟨r, hr, hi⟩
        · exfalso
          split at hx
          · cases hm : m.blocks[i]? with
            | none => rw [hm] at hx; cases hx
            | some y => have := (Array.getElem?_eq_some_iff.mp hm).1; omega
          · have := (Array.getElem?_eq_some_iff.mp hx).1; omega
        · cases List.mem_singleton.mp hr
          exact (hmem i).mpr hi
      rw [if_pos hin] at hx
      cases hm : m.blocks[i]? with
      | none => rw [hm] at hx; cases hx
      | some y => rw [hm] at hx; cases hx; rfl
  · -- One destructor: it runs, and the tree has none after it.
    have hid : (i, d) ∈ Talloc.destructors m (Talloc.descendants m b) := by
      rw [hds]; exact List.mem_singleton.mpr rfl
    obtain ⟨hi, bi, hbi, hdi⟩ := mem_destructors.mp hid
    have hti := (hmem i).mp hi
    have hcode : ∀ x, (run d (.obj i 0)).run m = x →
        (do
          run d (.obj i 0)
          Talloc.ta_set_destructor (.obj i 0) .null
          Talloc.freeBlocks "ta_free" (Talloc.descendants (← get) b) : M Unit).run m =
        x >>= fun r => (Talloc.ta_set_destructor (.obj i 0) .null >>= fun _ =>
          (get : M Mem) >>= fun M =>
            Talloc.freeBlocks "ta_free" (Talloc.descendants M b) : M Unit).run r.2 := by
      rintro _ rfl
      rfl
    rcases hrun i bi d hti hbi hdi with ⟨m1, hm1, hu⟩ | ⟨e, he, hue⟩
    swap
    · exact .inr ⟨e, (hcode _ he).trans rfl, hue⟩
    have hilt : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hbi).1
    have hsame : ∀ j, j < m.blocks.size → m1.blocks[j]? = m.blocks[j]? := fun j hj => by
      rw [hu.2.1 j hj, Array.getElem?_eq_getElem hj]
    have hdead : ∀ j x, m.blocks.size ≤ j → m1.blocks[j]? = some x → x.live = false := by
      intro j x hj hx
      obtain ⟨hjl, he⟩ := Array.getElem?_eq_some_iff.mp hx
      rw [← he]; exact hu.2.2 j hjl hj
    obtain ⟨bi', hbi', hli, hki⟩ := inTree_block hr hti
    cases hbi.symm.trans hbi'
    let m2 : Mem := { m1 with blocks := m1.blocks.modify i fun x => { x with dtor := none } }
    have hset : (Talloc.ta_set_destructor (.obj i 0) .null).run m1 = .ok ((), m2) := by
      unfold Talloc.ta_set_destructor
      rw [StateT.run_bind, run_block (.inr ⟨i, bi, rfl, (hsame i hilt).trans hbi, hli, hki⟩) _,
        except_bind_ok]
      rfl
    have hget : ∀ j, m2.blocks[j]? =
        if i = j then (m1.blocks[j]?).map (fun x => { x with dtor := none }) else m1.blocks[j]? :=
      fun j => by simp only [m2, Array.getElem?_modify]
    have hsize : m2.blocks.size = m1.blocks.size := by simp [m2]
    have htree : ∀ j, InTree m2 b j ↔ InTree m b j := by
      intro j
      constructor
      · refine inTree_congr fun j x _ hx hxl hxk => ?_
        rw [hget] at hx
        have hj : j < m.blocks.size := by
          by_contra hn
          split at hx
          · rename_i hij; omega
          · have := hdead j x (Nat.le_of_not_lt hn) hx
            rw [hxl] at this; cases this
        rw [hsame j hj] at hx
        split at hx
        · cases hm : m.blocks[j]? with
          | none => rw [hm] at hx; cases hx
          | some y =>
            rw [hm] at hx
            cases hx
            exact ⟨y, rfl, hxl, hxk, rfl⟩
        · exact ⟨x, hx, hxl, hxk, rfl⟩
      · refine inTree_congr fun j x _ hx hxl hxk => ?_
        have hj := (Array.getElem?_eq_some_iff.mp hx).1
        by_cases hij : i = j
        · exact ⟨{ x with dtor := none }, by rw [hget, if_pos hij, hsame j hj, hx]; rfl, hxl, hxk, rfl⟩
        · exact ⟨x, by rw [hget, if_neg hij, hsame j hj, hx], hxl, hxk, rfl⟩
    have hlt2 : b < m2.blocks.size := by rw [hsize]; exact Nat.lt_of_lt_of_le hlt hu.1
    have hmem2 : ∀ j, j ∈ Talloc.descendants m2 b ↔ InTree m b j := fun j =>
      (mem_descendants hlt2).trans (htree j)
    have hno : ∀ j ∈ Talloc.descendants m2 b, ∀ x, m2.blocks[j]? = some x → x.dtor = none := by
      intro j hj x hx
      rw [hget] at hx
      by_cases hij : i = j
      · rw [if_pos hij] at hx
        cases hm : m1.blocks[j]? with
        | none => rw [hm] at hx; cases hx
        | some y => rw [hm] at hx; cases hx; rfl
      · rw [if_neg hij] at hx
        have htj := (hmem2 j).mp hj
        obtain ⟨y, hy, -, -⟩ := inTree_block hr htj
        have hjl := (Array.getElem?_eq_some_iff.mp hy).1
        rw [hsame j hjl] at hx
        cases hd : x.dtor with
        | none => rfl
        | some e =>
          exact absurd (h1 i j bi x hti htj hbi hx (by rw [hdi]; rfl) (by rw [hd]; rfl)) hij
    refine .inl ⟨killAll m2 (Talloc.descendants m2 b), ?_, ?_, fun j hj hn => ?_,
      fun j x hx hc => ?_⟩
    · refine (hcode _ hm1).trans ?_
      rw [except_bind_ok, StateT.run_bind, hset, except_bind_ok]
      exact run_freeBlocks _ hno
    · rw [killAll_size, hsize]; exact hu.1
    · have hnt : ¬ InTree m b j := hn b (List.mem_singleton.mpr rfl)
      rw [killAll_get, if_neg (fun h => hnt ((hmem2 j).mp h)), hget,
        if_neg (fun h : i = j => hnt (h ▸ hti)), hsame j hj]
    · rw [killAll_get] at hx
      split at hx
      · cases hm : m2.blocks[j]? with
        | none => rw [hm] at hx; cases hx
        | some y => rw [hm] at hx; cases hx; rfl
      · rename_i hnin
        have hle : m.blocks.size ≤ j := by
          rcases hc with hc | ⟨r, hr', hj⟩
          · exact hc
          · cases List.mem_singleton.mp hr'
            exact absurd ((hmem2 j).mpr hj) hnin
        rw [hget, if_neg (by omega)] at hx
        exact hdead j x hle hx
  · -- Two destructors: `h1` rules it out.
    exfalso
    have hsub := destructors_fst m (Talloc.descendants m b)
    rw [hds] at hsub
    have hnd := (nodup_descendants hlt).sublist hsub
    have hi : (i, d) ∈ Talloc.destructors m (Talloc.descendants m b) := by rw [hds]; simp
    have hj : (j, e) ∈ Talloc.destructors m (Talloc.descendants m b) := by rw [hds]; simp
    obtain ⟨hi, bi, hbi, hdi⟩ := mem_destructors.mp hi
    obtain ⟨hj, bj, hbj, hdj⟩ := mem_destructors.mp hj
    have he := h1 i j bi bj ((hmem i).mp hi) ((hmem j).mp hj) hbi hbj (by rw [hdi]; rfl)
      (by rw [hdj]; rfl)
    subst he
    simp at hnd

/-! ## What `talloc_free` can free -/

/-- `b` is a live talloc allocation that `talloc_free` frees in the C model
and in C alike: of the blocks of its tree at most one has a destructor,
which is `stream_aes_ctr.c`'s `priv_destructor` on a block other than `b`,
with what it frees in its byte 8 (`AesHeld`). A stream's tree has this: only
the record of `stream_aes_ctr.c` has a destructor, and a stream has one
record. -/
def TaTree (m : Mem) (b : Nat) : Prop :=
  (∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc) ∧
  (∀ i j bi bj, InTree m b i → InTree m b j → m.blocks[i]? = some bi → m.blocks[j]? = some bj →
    bi.dtor.isSome = true → bj.dtor.isSome = true → i = j) ∧
  (∀ i blk d, InTree m b i → m.blocks[i]? = some blk → blk.dtor = some d →
    i ≠ b ∧ d = aesPrivDtor ∧ AesHeld m i)

theorem taTree_lt {m : Mem} {b : Nat} (h : TaTree m b) : b < m.blocks.size := by
  obtain ⟨⟨blk, hb, -⟩, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- `m1` is `m` after the closing function of the struct at the start of the
block `b`, which may have written that block's bytes, and freed the trees of
`rs`. -/
def Closed (m m1 : Mem) (b : Nat) (rs : List Nat) : Prop :=
  m.blocks.size ≤ m1.blocks.size ∧
  (∀ i, i < m.blocks.size → i ≠ b → (∀ r ∈ rs, ¬ InTree m r i) → m1.blocks[i]? = m.blocks[i]?) ∧
  (∃ blk blk1, m.blocks[b]? = some blk ∧ m1.blocks[b]? = some blk1 ∧ blk1.live = blk.live ∧
    blk1.kind = blk.kind ∧ blk1.parent = blk.parent ∧ blk1.dtor = blk.dtor) ∧
  (∀ i blk, m1.blocks[i]? = some blk → (m.blocks.size ≤ i ∨ ∃ r ∈ rs, InTree m r i) →
    blk.live = false)

/-- A closing function whose theorem says that it writes the struct's own
bytes alone. -/
theorem closed_of_unchangedIn {m m1 : Mem} {b n : Nat} (h : UnchangedIn m m1 [(.obj b 0, n)])
    (hb : b < m.blocks.size) : Closed m m1 b [] := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi hne _ => ?_, ?_, fun i blk hi hc => ?_⟩
  · obtain ⟨blk', hb', he, hs, hd⟩ := h2 i hi
    rw [hb', Array.getElem?_eq_getElem hi]
    have hdata : blk'.data = m.blocks[i].data := by
      apply Array.ext_getElem?
      intro j
      refine hd j fun r hr => ?_
      cases List.mem_singleton.mp hr
      exact .inl hne
    rw [← he, ← hdata]
  · obtain ⟨blk', hb', he, -⟩ := h2 b hb
    have hm := congrArg (fun x : Block => (x.live, x.kind, x.parent, x.dtor)) he
    simp only [Prod.mk.injEq] at hm
    exact ⟨m.blocks[b], blk', Array.getElem?_eq_getElem hb, hb', hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · rcases hc with hc | ⟨r, hr, -⟩
    · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hi
      rw [← he]; exact h3 i hlt hc
    · cases hr

/-- A closing function that frees trees `b` is in none of. -/
theorem closed_of_freed {m m1 : Mem} {b : Nat} {rs : List Nat} (h : Freed m m1 rs)
    (hb : b < m.blocks.size) (hn : ∀ r ∈ rs, ¬ InTree m r b) : Closed m m1 b rs := by
  refine ⟨h.1, fun i hi _ hr => h.2.1 i hi hr, ?_, h.2.2⟩
  have he := h.2.1 b hb hn
  rw [Array.getElem?_eq_getElem hb] at he
  exact ⟨m.blocks[b], m.blocks[b], Array.getElem?_eq_getElem hb, he, rfl, rfl, rfl, rfl⟩

/-- `talloc_free` of `b` after its closing function: the trees that function
freed and `b`'s own are freed, and nothing else changes; or the destructor's C
is undefined. -/
theorem run_free_closed {m m1 : Mem} {b : Nat} {rs : List Nat} {run : Ptr → Ptr → M Unit}
    (ht : TaTree m b) (hc : Closed m m1 b rs)
    (hd : ∀ i, InTree m b i → ∀ r ∈ rs, ¬ InTree m r i)
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M)) :
    (∃ m', (Talloc.ta_free_run run (.obj b 0)).run m1 = .ok ((), m') ∧ Freed m m' (b :: rs)) ∨
      ∃ e, (Talloc.ta_free_run run (.obj b 0)).run m1 = .error e ∧ Undefined e := by
  obtain ⟨⟨blk, hb, hl, hk⟩, h1, h2⟩ := ht
  obtain ⟨hs, hsame, ⟨blk0, blk1, hb0, hb1, hl1, hk1, hp1, hd1⟩, hdead⟩ := hc
  cases hb.symm.trans hb0
  have hblt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  -- A block of the tree is the same in `m1`, but for the bytes of `b`.
  have hmeta : ∀ i x, InTree m b i → m.blocks[i]? = some x → ∃ y, m1.blocks[i]? = some y ∧
      y.live = x.live ∧ y.kind = x.kind ∧ y.parent = x.parent ∧ y.dtor = x.dtor ∧
      (i ≠ b → m1.blocks[i]? = m.blocks[i]?) := by
    intro i x hi hx
    by_cases hib : i = b
    · subst hib
      cases hb.symm.trans hx
      exact ⟨blk1, hb1, hl1, hk1, hp1, hd1, fun h => absurd rfl h⟩
    · have he := hsame i (Array.getElem?_eq_some_iff.mp hx).1 hib (hd i hi)
      exact ⟨x, he.trans hx, rfl, rfl, rfl, rfl, fun _ => he⟩
  have hback : ∀ (i : Nat) (y : Block), m1.blocks[i]? = some y → y.live = true →
      ∃ x : Block, m.blocks[i]? = some x ∧
      x.live = true ∧ x.kind = y.kind ∧ x.parent = y.parent := by
    intro i y hy hyl
    have hn : ¬ (m.blocks.size ≤ i ∨ ∃ r ∈ rs, InTree m r i) := fun h => by
      have := hdead i y hy h
      rw [hyl] at this; cases this
    have hi : i < m.blocks.size := Nat.lt_of_not_le fun h => hn (.inl h)
    by_cases hib : i = b
    · subst hib
      cases hb1.symm.trans hy
      exact ⟨blk, hb, hl, hk1.symm, hp1.symm⟩
    · have he := hsame i hi hib fun r hr ht => hn (.inr ⟨r, hr, ht⟩)
      exact ⟨y, he.symm.trans hy, hyl, rfl, rfl⟩
  have htree : ∀ i, InTree m1 b i ↔ InTree m b i := by
    intro i
    constructor
    · refine inTree_congr fun i y _ hy hyl hyk => ?_
      obtain ⟨x, hx, hxl, hxk, hxp⟩ := hback i y hy hyl
      exact ⟨x, hx, hxl, hxk.trans hyk, hxp⟩
    · refine inTree_congr fun i x hi hx hxl hxk => ?_
      obtain ⟨y, hy, hyl, hyk, hyp, -⟩ := hmeta i x hi hx
      exact ⟨y, hy, hyl.trans hxl, hyk.trans hxk, hyp⟩
  have hmeta' : ∀ i y, InTree m1 b i → m1.blocks[i]? = some y → ∃ x, m.blocks[i]? = some x ∧
      y.dtor = x.dtor ∧ (i ≠ b → m1.blocks[i]? = m.blocks[i]?) := by
    intro i y hi hy
    obtain ⟨x, hx, -, -⟩ := inTree_block ⟨blk, hb, hl, hk⟩ ((htree i).mp hi)
    obtain ⟨y', hy', -, -, -, hd', he⟩ := hmeta i x ((htree i).mp hi) hx
    cases hy.symm.trans hy'
    exact ⟨x, hx, hd', he⟩
  refine (run_ta_free_run (m := m1) (b := b) (run := run)
    ⟨blk1, hb1, hl1.trans hl, hk1.trans hk⟩
    (by
      intro i j bi bj hi hj hbi hbj hdi hdj
      obtain ⟨x, hx, hxd, -⟩ := hmeta' i bi hi hbi
      obtain ⟨y, hy, hyd, -⟩ := hmeta' j bj hj hbj
      exact h1 i j x y ((htree i).mp hi) ((htree j).mp hj) hx hy (hxd ▸ hdi) (hyd ▸ hdj))
    (by
      intro i y d hi hy hyd
      obtain ⟨x, hx, hxd, he⟩ := hmeta' i y hi hy
      obtain ⟨hib, rfl, v, hv, hout⟩ := h2 i x d ((htree i).mp hi) hx (hxd ▸ hyd)
      refine hrun m1 i ⟨v, ?_, hout⟩
      obtain ⟨q, hq, hl'⟩ := hv
      obtain ⟨b', off, hbo, rfl, -⟩ := run_add_ok_obj hq
      cases hbo
      have hloc := he hib
      exact ⟨_, by rw [run_add_local hloc, hq]; rfl, by rw [run_load_local hloc, hl']; rfl⟩)).imp_left ?_
  rintro ⟨m', hm', hf⟩
  refine ⟨m', hm', Nat.le_trans hs hf.1, fun i hi hn => ?_, fun i x hx hc => ?_⟩
  · have hib : i ≠ b := fun h => hn b (List.mem_cons_self ..) (h ▸ .root)
    have hnb : ¬ InTree m1 b i := fun h => hn b (List.mem_cons_self ..) ((htree i).mp h)
    have h3 := hf.2.1 i (Nat.lt_of_lt_of_le hi hs) fun r hr => by
      cases List.mem_singleton.mp hr; exact hnb
    exact h3.trans (hsame i hi hib fun r hr => hn r (List.mem_cons_of_mem _ hr))
  · by_cases hin : m1.blocks.size ≤ i ∨ ∃ r ∈ [b], InTree m1 r i
    · exact hf.2.2 i x hx hin
    · have hlt : i < m1.blocks.size := Nat.lt_of_not_le fun h => hin (.inl h)
      have hnb : ¬ InTree m1 b i := fun h => hin (.inr ⟨b, List.mem_singleton.mpr rfl, h⟩)
      have he := hf.2.1 i hlt fun r hr => by
        cases List.mem_singleton.mp hr; exact hnb
      refine hdead i x (he.symm.trans hx) ?_
      rcases hc with hc | ⟨r, hr, ht⟩
      · exact .inl hc
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd ((htree i).mpr ht) hnb
        · exact .inr ⟨r, hr, ht⟩

end Equiv
