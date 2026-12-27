import Equiv.SimStolen
import Equiv.SimMade
import Equiv.Tags
import Equiv.Freed
import Equiv.Host
import Equiv.Dups
import Equiv.SimTextCopy
import Equiv.Ring
import Equiv.SimNames
import Equiv.NullBstr

/-!
# A function with a talloc context of its own

`mp_parse_content_disposition` (`stream/network.c`) allocates its working
strings under `tmp = talloc_new (NULL)`, returns a copy of one of them under
its caller's context, and frees `tmp`. The state between two of its steps has
the world `Scratch par m n`, where the context is the first block after the
`n` locals:

* the caller's blocks are as they were at the call from `m`;
* each other live block past the locals is a talloc allocation with no
  destructor, in the context's tree (`InTree`), or under `par`, or with no
  parent: what a callee's theorem says it may leave (`GrownOrLoose`).

`St.scratch_free` is the end: the tree goes, and every other block stays.
-/

set_option linter.unusedVariables false
namespace Equiv
open Achates

/-- The world of a function called at `m`, with `n` locals and then a talloc
context of its own, which gives its caller blocks under `par`. -/
structure Scratch (par : Option Nat) (m : Mem) (n : Nat) (M : Mem) : Prop where
  size : m.blocks.size + n < M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  locals : ∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + n → M.blocks[i]? = some blk →
    blk.parent = none
  tmp : ∃ blk, M.blocks[m.blocks.size + n]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.dtor = none ∧ blk.parent = none
  kids : ∀ i blk, m.blocks.size + n < i → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ blk.dtor = none ∧
      (blk.parent = none ∨ blk.parent = par ∨ InTree M (m.blocks.size + n) i)
  parents : ParentsIn m
  ctx : ∀ p, par = some p → p < m.blocks.size

section
variable {par : Option Nat} {m M M' : Mem} {n : Nat} {fr : List Slot}

/-- The context's tree holds none of the caller's blocks and no local. -/
theorem Scratch.above (h : Scratch par m n M) {i : Nat} (hi : InTree M (m.blocks.size + n) i) :
    m.blocks.size + n ≤ i := by
  induction hi with
  | root => exact Nat.le_refl _
  | child hb hl hk hp _ ih =>
    rename_i i j x _
    by_contra e
    by_cases e1 : i < m.blocks.size
    · have := Tags.parentsIn_iff.mp h.parents i x j ((h.old i e1).symm.trans hb) hl hp
      omega
    · rw [h.locals i x (by omega) (by omega) hb] at hp
      cases hp

/-- The tree of a memory whose blocks from the context on are as they were. -/
theorem Scratch.tree (h : Scratch par m n M)
    (hs : ∀ i, m.blocks.size + n ≤ i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) {i : Nat}
    (hi : InTree M (m.blocks.size + n) i) : InTree M' (m.blocks.size + n) i := by
  induction hi with
  | root => exact .root
  | child hb hl hk hp hj ih =>
    have := (Array.getElem?_eq_some_iff.mp hb).1
    exact .child ((hs _ (h.above (.child hb hl hk hp hj)) this).trans hb) hl hk hp ih

/-- A step that changes no block but the bytes of the locals, and adds blocks
of the kinds the world has. -/
theorem Scratch.step (h : Scratch par m n M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i, i < M.blocks.size → (i < m.blocks.size ∨ m.blocks.size + n ≤ i) →
      M'.blocks[i]? = M.blocks[i]?)
    (hl : ∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + n → M'.blocks[i]? = some blk →
      blk.parent = none)
    (hnew : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc ∧ blk.dtor = none ∧
        (blk.parent = none ∨ blk.parent = par ∨ InTree M' (m.blocks.size + n) i)) :
    Scratch par m n M' := by
  have h1 := h.size
  refine ⟨by omega, fun i hi => (hs i (by omega) (.inl hi)).trans (h.old i hi), hl, ?_,
    fun i blk hi hb hlv => ?_, h.parents, h.ctx⟩
  · rw [hs _ h1 (.inr (Nat.le_refl _))]
    exact h.tmp
  · by_cases e : i < M.blocks.size
    · obtain ⟨g1, g2, g3⟩ := h.kids i blk hi ((hs i e (.inr (by omega))).symm.trans hb) hlv
      exact ⟨g1, g2, g3.imp_right fun g => g.imp_right fun g =>
        h.tree (fun j hj hj' => hs j hj' (.inr hj)) g⟩
    · exact hnew i blk (by omega) hb hlv

theorem Scratch.modify (h : Scratch par m n M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Scratch par m n { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hget : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  refine h.step (by simp only [Array.size_modify]; omega) (fun i _ hi => hget i (by omega))
    (fun i blk hi hi' hb => ?_) fun i blk hi hb _ => ?_
  · by_cases e : i = m.blocks.size + j
    · subst e
      rw [Array.getElem?_modify, if_pos rfl] at hb
      cases hm : M.blocks[m.blocks.size + j]? with
      | none => rw [hm] at hb; cases hb
      | some x =>
        rw [hm] at hb
        cases hb
        exact (congrArg Block.parent (hd x hm)).trans (h.locals _ x hi hi' hm)
    · exact h.locals i blk hi hi' ((hget i e).symm.trans hb)
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_modify] at this
    omega

theorem Scratch.call (h : Scratch par m n M) (hU : Unchanged M M') : Scratch par m n M' := by
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  have h1 := h.size
  refine h.step hU.1 (fun i hi _ => hold i hi)
    (fun i blk hi hi' hb => h.locals i blk hi hi' ((hold i (by omega)).symm.trans hb))
    fun i blk hi hb hl => ?_
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  rw [hU.2.2 i hlt hi] at hl
  cases hl

instance : Quiet (Scratch par m n) m :=
  ⟨fun h => by have := h.size; omega, fun h => h.old, fun h hU => h.call hU⟩

/-- Each live block names as its parent, if it has one, a block the memory
holds. -/
theorem Scratch.parentsIn (h : Scratch par m n M) : ParentsIn M :=
  Tags.parentsIn_iff.mpr fun i blk p hb hl hp => by
    have h1 := h.size
    by_cases e : i < m.blocks.size
    · have := Tags.parentsIn_iff.mp h.parents i blk p ((h.old i e).symm.trans hb) hl hp
      omega
    by_cases e1 : i < m.blocks.size + n
    · rw [h.locals i blk (by omega) e1 hb] at hp
      cases hp
    obtain ⟨x, hx, hxl, hxk, -, hxp⟩ := h.tmp
    by_cases e2 : i = m.blocks.size + n
    · subst e2
      cases hx.symm.trans hb
      rw [hxp] at hp
      cases hp
    obtain ⟨-, -, g | g | g⟩ := h.kids i blk (by omega) hb hl
    · rw [g] at hp
      cases hp
    · have := h.ctx p (g.symm.trans hp)
      omega
    · cases g with
      | root => exact absurd rfl e2
      | child hb' _ _ hp' hj =>
        cases hb'.symm.trans hb
        cases hp'.symm.trans hp
        obtain ⟨y, hy, -⟩ := inTree_block ⟨x, hx, hxl, hxk⟩ hj
        exact (Array.getElem?_eq_some_iff.mp hy).1

theorem Scratch.parent (h : Scratch par m n M) : TallocParent M (.obj (m.blocks.size + n) 0) := by
  obtain ⟨x, hx, hl, hk, -⟩ := h.tmp
  exact .inr ⟨_, x, rfl, hx, hl, hk⟩

/-- The state after a step that changed no block. -/
theorem St.scratch (hS : St (Scratch par m n) m.blocks.size fr M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?)
    (hnew : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc ∧ blk.dtor = none ∧
        (blk.parent = none ∨ blk.parent = par ∨ InTree M' (m.blocks.size + n) i)) :
    St (Scratch par m n) m.blocks.size fr M' :=
  ⟨hS.world.step hsz (fun i hi _ => hs i hi) (fun i blk hi hi' hb =>
      hS.world.locals i blk hi hi' ((hs i (by have := hS.world.size; omega)).symm.trans hb)) hnew,
    fun j s hj => by
      obtain ⟨blk, hb, h⟩ := hS.slots j s hj
      exact ⟨blk, (hs _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, h⟩, hS.keep⟩

theorem same_of_kept (h : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i]) {i : Nat}
    (hi : i < M.blocks.size) : M'.blocks[i]? = M.blocks[i]? := by
  rw [h i hi, Array.getElem?_eq_getElem hi]

/-- The state after a callee that allocates under the context, or leaves an
allocation under nothing. -/
theorem St.scratch_loose (hS : St (Scratch par m n) m.blocks.size fr M)
    (hG : GrownOrLoose M M' (.obj (m.blocks.size + n) 0)) :
    St (Scratch par m n) m.blocks.size fr M' :=
  hS.scratch hG.1 (fun i hi => same_of_kept hG.2.1 hi) fun i blk hi hb hl => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨h1, h2, h3⟩ := hG.2.2 i hlt hi hl
    exact ⟨h1, h3, h2.symm.imp_right fun h => .inr (.child hb hl h1 h .root)⟩

/-- `Grown` with what the callee's run says of destructors. -/
theorem Grown.bare {ctx : Ptr} {q : Option Nat} (hK : KinStep q M.blocks.size M M')
    (hG : Grown M M' ctx) : AllBare M.blocks.size M' :=
  hK.bare (fun i hi ⟨blk, hb, hl⟩ => ⟨blk, (same_of_kept hG.2.1 hi).trans hb, hl⟩)
    fun i blk hi hb _ _ => by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega

/-- The state after a callee that allocates under the context. -/
theorem St.scratch_grown (hS : St (Scratch par m n) m.blocks.size fr M)
    (hG : Grown M M' (.obj (m.blocks.size + n) 0)) (hB : AllBare M.blocks.size M') :
    St (Scratch par m n) m.blocks.size fr M' :=
  hS.scratch hG.1 (fun i hi => same_of_kept hG.2.1 hi) fun i blk hi hb hl => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨h1, h2⟩ := hG.2.2 i hlt hi hl
    exact ⟨h1, hB i _ hi hb hl h1, .inr (.inr (.child hb hl h1 h2 .root))⟩

/-- The state after a callee that allocates under the caller's context. -/
theorem St.scratch_given (hS : St (Scratch par m n) m.blocks.size fr M) {ctx : Ptr}
    (hc : parentOf ctx = par) (hG : Grown M M' ctx) (hB : AllBare M.blocks.size M') :
    St (Scratch par m n) m.blocks.size fr M' :=
  hS.scratch hG.1 (fun i hi => same_of_kept hG.2.1 hi) fun i blk hi hb hl => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨h1, h2⟩ := hG.2.2 i hlt hi hl
    exact ⟨h1, hB i _ hi hb hl h1, .inr (.inl (h2.trans hc))⟩

/-- The state after `mp_get_config_group (tmp, ..)`. -/
theorem St.scratch_copy (hS : St (Scratch par m n) m.blocks.size fr M) {r : Ptr}
    (hK : Host.KeptBlocks M M') (hN : Host.NewTree M M' (.obj (m.blocks.size + n) 0) r) :
    St (Scratch par m n) m.blocks.size fr M' := by
  obtain ⟨b, x, -, h1, h2, h3, h4, h5⟩ := hN
  have hb : InTree M' (m.blocks.size + n) b := .child h2 h3 (h5 b x h1 h2 h3).1 h4 .root
  refine hS.scratch hK.1 (fun i hi => same_of_kept hK.2 hi) fun i blk hi hb' hl => ?_
  obtain ⟨g1, g2, g3⟩ := h5 i blk hi hb' hl
  refine ⟨g1, g2, .inr (.inr ?_)⟩
  rcases g3 with rfl | g3
  · exact hb
  · exact .child hb' hl g1 g3 hb

/-- `tmp = talloc_new (NULL)`, the first call of the function. -/
theorem St.scratch_start (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) {ctx : Ptr} (hc : TallocParent m ctx) :
    ∃ M', (Talloc.ta_new_context .null).run M = .ok (.obj (m.blocks.size + n) 0, M') ∧
      St (Scratch (parentOf ctx) m n) m.blocks.size fr M' := by
  have hsz := hS.world.size
  have hpar := St.parents hS hm
  refine ⟨_, by
    unfold Talloc.ta_new_context
    rw [run_ta_alloc_size (tallocParent_null M) _ (by decide), hsz], ?_⟩
  have hget : ∀ (x : Block) i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? :=
    fun x i hi => by rw [Array.getElem?_push, if_neg (by omega)]
  refine ⟨⟨by simp only [Array.size_push]; omega, fun i hi => (hget _ i (by omega)).trans
      (hS.world.old i hi), fun i blk hi hi' hb => ?_, ⟨_, by rw [← hsz]; exact Array.getElem?_push_size,
      rfl, rfl, rfl, rfl⟩, fun i blk hi hb _ => ?_, hm, fun p hp => parentOf_lt hc p hp⟩,
    fun j s hj => ?_, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · have hlt : i < M.blocks.size := by omega
    exact hS.world.bare i blk hi ((hget _ i hlt).symm.trans hb)
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · obtain ⟨blk, hb, h⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, h⟩

/-- `talloc_free (tmp)`: its tree goes, and every other block stays. -/
theorem St.scratch_free (hS : St (Scratch par m n) m.blocks.size fr M) (hn : fr.length = n) :
    ∃ M', (Talloc.ta_free (.obj (m.blocks.size + n) 0)).run M = .ok ((), M') ∧
      St (Loosely par m n) m.blocks.size fr M' ∧
      ∀ i, ¬ InTree M (m.blocks.size + n) i → M'.blocks[i]? = M.blocks[i]? := by
  have hW := hS.world
  have h1 := hW.size
  obtain ⟨x, hx, hl, hk, hd, hp⟩ := hW.tmp
  have hrun : (Talloc.ta_free (.obj (m.blocks.size + n) 0)).run M =
      .ok ((), killAll M (Talloc.descendants M (m.blocks.size + n))) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨_, x, rfl, hx, hl, hk⟩), except_bind_ok]
    refine run_freeBlocks _ fun i hi' y hy => ?_
    have hi' := (mem_descendants h1).mp hi'
    obtain ⟨z, hz, hzl, -⟩ := inTree_block ⟨x, hx, hl, hk⟩ hi'
    cases hy.symm.trans hz
    by_cases e : i = m.blocks.size + n
    · subst e
      cases hx.symm.trans hy
      exact hd
    · have := hW.above hi'
      exact (hW.kids i y (by omega) hy hzl).2.1
  have hget : ∀ i, ¬ InTree M (m.blocks.size + n) i →
      (killAll M (Talloc.descendants M (m.blocks.size + n))).blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [killAll_get, if_neg fun h => hi ((mem_descendants h1).mp h)]
  refine ⟨_, hrun, ⟨⟨by rw [killAll_size]; omega, fun i hi => (hget i fun h => by
      have := hW.above h; omega).trans (hW.old i hi), fun i blk hi hb hlv => ?_,
      fun _ h1 h2 => by rw [h1] at h2; cases h2⟩, fun j s hj => ?_, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩, hget⟩
  · by_cases e : InTree M (m.blocks.size + n) i
    · rw [killAll_get, if_pos ((mem_descendants h1).mpr e)] at hb
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hb; cases hb
      | some y => rw [hM] at hb; cases hb; cases hlv
    · rw [hget i e] at hb
      have e1 : i ≠ m.blocks.size + n := fun h => e (h ▸ .root)
      obtain ⟨g1, g2, g | g | g⟩ := hW.kids i blk (by omega) hb hlv
      · exact ⟨g1, .inr g, g2⟩
      · exact ⟨g1, .inl g, g2⟩
      · exact absurd g e
  · obtain ⟨blk, hb, h⟩ := hS.slots j s hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨blk, (hget _ fun h => by have := hW.above h; omega).trans hb, h⟩

/-- A block under the caller's context is not in the tree. -/
theorem Scratch.given (h : Scratch par m n M) {i : Nat} {blk : Block} (hi : i ≠ m.blocks.size + n)
    (hb : M.blocks[i]? = some blk) (hp : blk.parent = par) : ¬ InTree M (m.blocks.size + n) i := by
  intro hT
  cases hT with
  | root => exact hi rfl
  | child hb' _ _ hp' hj =>
    cases hb'.symm.trans hb
    have := h.ctx _ (hp.symm.trans hp')
    have := h.above hj
    omega

/-! ## What the caller's structs hold -/

theorem CStrField.kept {p : Ptr} {o : Int} {s : List Aeneas.Std.U8} (h : CStrField m p o s)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) : CStrField M p o s := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, h1.frame hf, region_frame h2 hf⟩

theorem OptCStrField.kept {p : Ptr} {o : Int} {s : Option (List Aeneas.Std.U8)}
    (h : OptCStrField m p o s) (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) :
    OptCStrField M p o s := by
  cases s with
  | none => exact FieldIs.frame h hf
  | some s => exact CStrField.kept h hf

theorem BitsAre.kept {p : Ptr} {j : Int} {s w k : Nat} (h : BitsAre m p j s w k)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) : BitsAre M p j s w k := by
  obtain ⟨t, ht, hl⟩ := h
  obtain ⟨b, o, rfl, -, hok⟩ := run_add_ok_obj ht
  obtain ⟨blk, hb, -⟩ := addOk_live hok
  have hbM := hf b (Array.getElem?_eq_some_iff.mp hb).1
  have hok' : AddOk M b o 1 j := by
    unfold AddOk at hok ⊢
    rw [hbM]
    exact hok
  obtain ⟨_, _, he, rfl, -⟩ := run_add_ok_obj ht
  cases he
  refine ⟨_, s_add hok', ?_⟩
  rw [run_loadBits_local hbM, hl]
  rfl

/-- The stream's ring is freed alone still, where the blocks a function of
this world may leave are not under it. -/
theorem Scratch.ring (h : Scratch par m n M) {p : Ptr} {o : Int} {s : List Aeneas.Std.U8}
    {k mask : Nat} (hr : RingField m p o s k mask)
    (hp : ∀ b, FieldIs m p o Ptr (.obj b 0) → par ≠ some b) : RingField M p o s k mask := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
  have hb : b < m.blocks.size := by
    obtain ⟨_, _, blk, he, hb, -⟩ := h2
    cases he
    exact (Array.getElem?_eq_some_iff.mp hb).1
  have hbo : blockOf M b = blockOf m b := by unfold blockOf; rw [h.old b hb]
  refine ⟨b, h1.frame h.old, region_frame h2 h.old, by rw [hbo]; exact h3, h4, h5,
    by rw [hbo]; exact h6, by rw [hbo]; exact h7, fun i hi hl hk q hq => ⟨?_, ?_⟩⟩
  · exact h.parentsIn i hi hl q hq
  · have hbi : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi
    have h0 := h.size
    by_cases e : i < m.blocks.size
    · have e1 := (h.old i e).symm.trans hbi
      rw [Array.getElem?_eq_getElem e] at e1
      have e1 := Option.some.inj e1
      exact (h8 i e (by rw [e1]; exact hl) (by rw [e1]; exact hk) q (by rw [e1]; exact hq)).2
    by_cases e1 : i < m.blocks.size + n
    · rw [h.locals i _ (by omega) e1 hbi] at hq
      cases hq
    by_cases e2 : i = m.blocks.size + n
    · subst e2
      obtain ⟨x, hx, -, -, -, hxp⟩ := h.tmp
      cases hx.symm.trans hbi
      rw [hxp] at hq
      cases hq
    obtain ⟨-, -, g | g | g⟩ := h.kids i _ (by omega) hbi hl
    · rw [g] at hq
      cases hq
    · rintro rfl
      exact hp q h1 (g.symm.trans hq)
    · cases g with
      | root => exact absurd rfl e2
      | child hb' _ _ hp' hj =>
        cases hb'.symm.trans hbi
        cases hp'.symm.trans hq
        have := h.above hj
        omega

/-- The caller's 16 bytes at `.obj b o`, read. -/
theorem St.load_at {W : Mem → Prop} [Quiet W m] {k : Nat} (hS : St W k fr M) {b : Nat} {o : Int} {v : Agg}
    (ha : AccessOk m b o 16 8 true) (hby : bytesAt m b o 16 = v.bytes) :
    (Mem.loadAgg (.obj b o) 16 8).run M = .ok (v, M) := by
  have hlt : b < m.blocks.size := accessOk_lt ha
  have hg : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hlt
  have hM : M.blocks[b]? = some m.blocks[b] := (hS.old b hlt).trans hg
  unfold AccessOk at ha
  rw [hg] at ha
  obtain ⟨hl, h0, hsz, -, hal⟩ := ha
  have ha' : AccessOk M b o 16 8 false := by
    unfold AccessOk
    rw [hM]
    exact ⟨hl, h0, hsz, nofun, hal⟩
  have hd : m.blocks[b].data.extract o.toNat (o.toNat + 16) = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf_eq hg]
  rw [s_loadAgg ha', blockOf_eq hM]
  exact congrArg (fun d => Except.ok (Agg.mk d, M)) hd

/-- `St.view` with the state from before the call. -/
theorem St.view_after {W : Mem → Prop} [Quiet W m] {k : Nat} (hS : St W k fr M) (hU : Unchanged M M')
    {v r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (hr : IsBstr M' r y) (hs : SameBlock [v] r)
    (hv : IsBstr m v s) : IsBstr m r y := (hS.call hU).view hr hs hv

/-- A local's 16 bytes, in the terms of `St.load_at`. -/
theorem St.agg_value {W : Mem → Prop} {k j : Nat} (hS : St W k fr M) {v : Agg} (hj : fr[j]? = some (aggS v)) :
    AccessOk M (k + j) 0 16 8 true ∧ bytesAt M (k + j) 0 16 = v.bytes := by
  obtain ⟨blk, hb, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), ?_⟩
  simp only [bytesAt, blockOf_eq hb]
  exact (extract_all _ _ hsz).trans hd

/-- A local that holds `(bstr){0}`, as the value of its bytes. -/
theorem St.as_null {W : Mem → Prop} {k j : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS (some .null) (some (UInt.ofNat 64 0)))) :
    ∃ a : Agg, (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧
      Agg.get U64 a 8 = .ok (UInt.ofNat 64 0)) ∧ St W k (fr.set j (aggS a)) M := by
  obtain ⟨blk, hb, -, -, -, hsz, hp, hn⟩ := hS.slots _ _ hj
  refine ⟨⟨blk.data⟩, ⟨hsz, hp _ rfl, hn _ rfl⟩, hS.retype hj fun blk' hb' ⟨hl, hro, hal, hsz', _⟩ => ?_⟩
  cases hb.symm.trans hb'
  exact ⟨hl, hro, hal, hsz', rfl⟩

/-! ## A copy the function makes -/

/-- A C theorem with what every run of the function does. -/
theorem Equal.runs {α β : Type} {R : α → Mem → β → Prop} {Q : α → Mem → Prop} {c : Nat → Achates.M α}
    {r : Aeneas.Std.Result β} (h : Equal R c m r)
    (hk : ∀ f a m', (c f).run m = .ok (a, m') → Q a m') :
    Equal (fun a m' y => R a m' y ∧ Q a m') c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact .inl ⟨a, m', h1, y, h2, h3, hk f a m' h1⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem Reads.live (p : Ptr) : Reads p.live := fun _ _ _ h => by
  cases p with
  | obj b o => exact (live_ok h).1
  | _ =>
    cases h
    rfl

theorem Reads.cstr (p : Ptr) : Reads (Libc.cstr p) := by
  unfold Libc.cstr
  refine Reads.bind (Reads.live p) fun x => ?_
  split
  · have hgo : ∀ k i acc, Reads (Libc.cstr.go p k i acc) := by
      intro k
      induction k with
      | zero => exact fun _ _ => Reads.never fun _ _ h => by cases h
      | succ k ih =>
        intro i acc
        unfold Libc.cstr.go
        exact Reads.bind (Reads.add _ _ _) fun q => Reads.bind (Reads.loadByte q) fun c =>
          Reads.ite (Reads.pure _) (ih _ _)
    exact hgo _ _ _
  · exact Reads.never fun _ _ h => by cases h

/-! ## Views of what the function made -/

/-- `a` views the bytes of `s`, which are in none of the `n` locals of the
function called at `m`. -/
def HeldView (m : Mem) (n : Nat) (M : Mem) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  IsBstr M a s ∧ ∃ b o, Agg.get Ptr a 0 = .ok (.obj b o) ∧ (b < m.blocks.size ∨ m.blocks.size + n ≤ b)

variable {a r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}

theorem HeldView.of_caller (h : IsBstr m a s) (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) :
    HeldView m n M a s := by
  obtain ⟨hsz, p, hp, hl, b, o, blk, rfl, hb, h1⟩ := h
  exact ⟨⟨hsz, _, hp, hl, region_frame ⟨b, o, blk, rfl, hb, h1⟩ hf⟩, b, o, hp,
    .inl (Array.getElem?_eq_some_iff.mp hb).1⟩

/-- A step that changes no block but the locals keeps the view. -/
theorem HeldView.same (h : HeldView m n M a s) (hs : ∀ i, i < M.blocks.size →
    (i < m.blocks.size ∨ m.blocks.size + n ≤ i) → M'.blocks[i]? = M.blocks[i]?) : HeldView m n M' a s := by
  obtain ⟨hv, b, o, hp, hb⟩ := h
  obtain ⟨-, p, hp', -, b', o', blk, rfl, hb', -⟩ := id hv
  cases Except.ok.inj (hp.symm.trans hp')
  exact ⟨hv.at_block hp (hs b (Array.getElem?_eq_some_iff.mp hb').1 hb), b, o, hp, hb⟩

theorem HeldView.kept (h : HeldView m n M a s) (hs : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i]) :
    HeldView m n M' a s := h.same fun _ hi _ => same_of_kept hs hi

theorem HeldView.stored (h : HeldView m n M a s) {j : Nat} (hj : j < n)
    (hs : ∀ i, i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]?) : HeldView m n M' a s :=
  h.same fun i _ hi => hs i (by omega)

/-- A view in the block of another. -/
theorem HeldView.within (h : HeldView m n M a s) (hr : IsBstr M' r y) (hs : SameBlock [a] r) : HeldView m n M' r y := by
  obtain ⟨-, b, o, hp, hb⟩ := h
  obtain ⟨x, hx, b', o1, o2, h1, h2⟩ := hs
  obtain rfl : x = a := by simpa using hx
  cases Except.ok.inj (hp.symm.trans h1)
  exact ⟨hr, b, o2, h2, hb⟩

theorem storeAgg_same {b : Nat} {o : Int} {v : Agg} {al : Nat} {u : Unit}
    (h : (Mem.storeAgg (.obj b o) v al).run M = .ok (u, M')) : ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? :=
  fun i hi => by rw [storeBytes_ok h, Array.getElem?_modify, ite_eq_right (Ne.symm hi)]

/-- A string of the caller's or of a callee's, in the memory after. -/
theorem IsCStr.kept {p : Ptr} (h : IsCStr M p s) (hs : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i]) :
    IsCStr M' p s := region_frame h fun _ hi => same_of_kept hs hi

theorem IsBstrOrNull.view {p : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstrOrNull m a p) (hp : ¬ p.length = 0) :
    IsBstr m a p := by
  rcases h with h | ⟨-, -, -, h⟩
  · exact h
  · exact absurd (congrArg List.length h) hp

/-- A pointer that `f` returned at `M` to a string it put under the caller's
context: its block is not one of the function's own. -/
theorem Scratch.kept_string (hW : Scratch par m n M) {M0 : Mem} {ctx p : Ptr} (hc : parentOf ctx = par)
    (h0 : m.blocks.size + n < M0.blocks.size) (hG : Grown M0 M ctx)
    (hp : p = .null ∨ ∃ b, p = .obj b 0 ∧ M0.blocks.size ≤ b) (h : IsCStr M p s) :
    ∃ b, p = .obj b 0 ∧ m.blocks.size + n < b ∧ ¬ InTree M (m.blocks.size + n) b := by
  obtain ⟨b, o, blk, rfl, hb, hl, -⟩ := h
  rcases hp with hp | ⟨b', hp, hle⟩
  · cases hp
  cases hp
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact ⟨b, rfl, by omega, hW.given (by omega) hb ((hG.2.2 b hlt hle hl).2.trans hc)⟩

end

/-- The struct relation at a state of the world `Scratch`: `h` is the
relation at the call, `hW` the world, and `hp` says that the caller's
context is not the ring. -/
macro "rel_scratch " h:ident hW:term:max hp:ident : tactic => `(tactic| (
  revert $h:ident
  refine And.imp ?_ ?_
  all_goals repeat' with_reducible refine And.imp ?_ ?_
  all_goals with_reducible first
    | exact fun h => Equiv.FieldIs.frame h (Equiv.Scratch.old $hW)
    | exact fun h => Equiv.CStrField.kept h (Equiv.Scratch.old $hW)
    | exact fun h => Equiv.OptCStrField.kept h (Equiv.Scratch.old $hW)
    | exact fun h => Equiv.BitsAre.kept h (Equiv.Scratch.old $hW)
    | exact fun h => Equiv.Scratch.ring $hW h $hp))

end Equiv
