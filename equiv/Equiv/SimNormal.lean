import Equiv.Freed
import Equiv.KinCopy
import Equiv.KinParents
import Equiv.KinVa
import Equiv.Regrow
import Equiv.SimTempFile
import Equiv.TaAppend

/-!
# A path taken apart and put together in a context of its own

The facts of the script `sim_normal` for `misc/path_utils.c`'s
`mp_normalize_path`, which makes a talloc context, builds its result there
from the parts of the path, moves the result under its caller's parent and
frees the context with whatever the functions it called left in it.

* `Kids`: the world of the function once it has made the context `T`: every
  live block it made since is an allocation under `T` or under the caller's
  parent, memory of the environment's, or the one block of `malloc`'s that
  `realpath` gave it.
* `St.kids_grown`, `St.kids_push`, .. : the state after each step.
* `St.kids_left`: the context freed, and the function's end.
-/

namespace Equiv
open Achates

/-! ## Before the context is made -/

/-- The world of a function that has written nothing and allocated nothing:
its locals have no parent. -/
structure Calm (m : Mem) (n : Nat) (M : Mem) : Prop where
  still : Still m n M
  locals : ∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + n → M.blocks[i]? = some blk →
    blk.parent = none

theorem Begin.calm {m M : Mem} {fr : List Slot} (h : Begin m fr M) {n : Nat} (hn : fr.length = n) :
    St (Calm m n) m.blocks.size fr M := by
  have hS := h.st hn
  refine ⟨⟨hS.world, fun i blk hi _ hb => h.bare i blk hi hb⟩, hS.slots,
    fun M' j f hj hf hW => ⟨hS.keep M' j f hj hf hW.still, fun i blk h1 h2 hb => ?_⟩⟩
  simp only [Array.getElem?_modify] at hb
  by_cases hi : m.blocks.size + j = i
  · subst hi
    rw [ite_eq_left rfl] at hb
    cases hM : M'.blocks[m.blocks.size + j]? with
    | none => rw [hM] at hb; cases hb
    | some b0 =>
      rw [hM] at hb
      cases hb
      exact (congrArg Block.parent (hf b0 hM) :).trans (hW.locals _ b0 h1 h2 hM)
  · rw [ite_eq_right hi] at hb
    exact hW.locals i blk h1 h2 hb

instance {m : Mem} {n : Nat} : Quiet (Calm m n) m :=
  ⟨fun h => Quiet.size h.still, fun h => h.still.old, fun {M _} h hU =>
    ⟨h.still.trans hU, fun i blk h1 h2 hb => h.locals i blk h1 h2
      ((sameOld_of_unchanged hU i (by have := h.still.size; omega)).symm.trans hb)⟩⟩

theorem St.calm_still {m M : Mem} {n k : Nat} {fr : List Slot} (hS : St (Calm m n) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = n) : St (Still m n) k fr M := by
  subst hk hn
  exact ⟨hS.world.still, hS.slots, fun M' j f hj _ hW => hW.modify hj f⟩

/-- `Calm`, and the parents of all blocks are blocks if those of the
caller's are. -/
def CalmIn (m : Mem) (n : Nat) (M : Mem) : Prop := Calm m n M ∧ (ParentsIn m → ParentsIn M)

theorem Begin.calm_in {m M : Mem} {fr : List Slot} (h : Begin m fr M) {n : Nat}
    (hn : fr.length = n) : St (CalmIn m n) m.blocks.size fr M := by
  have hS := h.calm hn
  refine ⟨⟨hS.world, fun hp i hi q hq => ?_⟩, hS.slots, fun M' j f hj hf hW =>
    ⟨hS.keep M' j f hj hf hW.1, fun hp i hi q hq => ?_⟩⟩
  · by_cases h1 : i < m.blocks.size
    · have h2 := h.old i h1
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem h1, Option.some.injEq] at h2
      rw [h2] at hq
      have := hp i h1 q hq
      have := h.size
      omega
    · rw [h.bare i _ (Nat.not_lt.mp h1) (Array.getElem?_eq_getElem hi)] at hq
      cases hq
  · have hi' : i < M'.blocks.size := by simpa only [Array.size_modify] using hi
    show q < (M'.blocks.modify _ f).size
    rw [Array.size_modify]
    have hq' : (M'.blocks.modify (m.blocks.size + j) f)[i].parent = some q := hq
    rw [Array.getElem_modify] at hq'
    split at hq'
    · rename_i h3
      subst h3
      exact hW.2 hp _ hi' q ((congrArg Block.parent (hf _ (Array.getElem?_eq_getElem hi')) :).symm.trans
        hq')
    · exact hW.2 hp i hi' q hq'

/-- A local of `n` bytes none of which has a value. -/
def blankS (n al : Nat) : Slot := slotS n al fun d => ∀ (i : Nat) (x : MByte), d[i]? = some x → x = .undef

/-- [`Begin.calm_in`] for four locals of 8 bytes, with no value in the last
three. -/
theorem Begin.calm_blank {m M : Mem} (h : Begin m [rawS 8 8, rawS 8 8, rawS 8 8, rawS 8 8] M) {n : Nat}
    (hn : [rawS 8 8, rawS 8 8, rawS 8 8, rawS 8 8].length = n) :
    St (CalmIn m n) m.blocks.size [rawS 8 8, blankS 8 8, blankS 8 8, blankS 8 8] M := by
  have hS := h.calm_in hn
  refine ⟨hS.world, fun j s hj => ?_, hS.keep⟩
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_cons, List.length_nil] at hlt
  have key : ∀ j, [rawS 8 8, rawS 8 8, rawS 8 8, rawS 8 8][j]? = some (rawS 8 8) →
      ∃ blk, M.blocks[m.blocks.size + j]? = some blk ∧ blankS 8 8 blk := fun j hj => by
    obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h.slots j _ hj
    exact ⟨blk, hb, h1, h2, h3, h4, fun i x hx => h.blank _ blk (by omega) hb i x hx⟩
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact h.slots 0 s hj
  all_goals (cases hj; exact key _ rfl)

theorem St.calm_of {m M : Mem} {n k : Nat} {fr : List Slot} (hS : St (CalmIn m n) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = n) : St (Calm m n) k fr M := by
  subst hk hn
  refine ⟨hS.world.1, hS.slots, fun M' j f hj hf hW => ⟨hW.still.modify hj f, fun i blk h1 h2 hb => ?_⟩⟩
  simp only [Array.getElem?_modify] at hb
  by_cases hi : m.blocks.size + j = i
  · subst hi
    rw [ite_eq_left rfl] at hb
    cases hM : M'.blocks[m.blocks.size + j]? with
    | none => rw [hM] at hb; cases hb
    | some b0 =>
      rw [hM] at hb
      cases hb
      exact (congrArg Block.parent (hf b0 hM) :).trans (hW.locals _ b0 h1 h2 hM)
  · rw [ite_eq_right hi] at hb
    exact hW.locals i blk h1 h2 hb

/-! ## The world after -/

/-- What a live block made after the context `T` may be. `X` says which one is
`realpath`'s. -/
def Mine (T : Nat) (ctx : Ptr) (X : Nat → Prop) (i : Nat) (blk : Block) : Prop :=
  blk.dtor = none ∧
    ((blk.kind = .talloc ∧ (blk.parent = some T ∨ blk.parent = parentOf ctx)) ∨
      (WorldBlock blk ∧ blk.parent = none) ∨ (X i ∧ blk.kind = .malloc ∧ blk.parent = none))

/-- The world of a function with 4 locals that made the context `T`. -/
structure Kids (m : Mem) (e ctx : Ptr) (T : Nat) (X : Nat → Prop) (mb M : Mem) : Prop where
  bsize : mb.blocks.size = m.blocks.size
  frame : UnchangedIn m mb [(e, 4)]
  after : m.blocks.size + 4 ≤ T
  size : T < M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?
  locals : ∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + 4 → M.blocks[i]? = some blk →
    blk.parent = none
  mid : ∀ i blk, m.blocks.size + 4 ≤ i → i < T → M.blocks[i]? = some blk → blk.live = false
  tmp : ∃ blk, M.blocks[T]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.parent = none ∧ blk.dtor = none
  past : ∀ i blk, T < i → M.blocks[i]? = some blk → blk.live = true → Mine T ctx X i blk

section
variable {m mb M M' : Mem} {e ctx : Ptr} {T k : Nat} {X : Nat → Prop} {fr : List Slot}

/-- A change of a local's bytes. -/
theorem Kids.modify (h : Kids m e ctx T X mb M) {j : Nat} (hj : j < 4) {f : Block → Block}
    (hf : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Kids m e ctx T X mb { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hT := h.after
  have hg : ∀ i, i ≠ m.blocks.size + j →
      ({ M with blocks := M.blocks.modify (m.blocks.size + j) f } : Mem).blocks[i]? =
        M.blocks[i]? := fun i hi => by
    simp only [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  refine ⟨h.bsize, h.frame, hT, by simpa only [Array.size_modify] using h.size,
    fun i hi => (hg i (by omega)).trans (h.old i hi), fun i blk h1 h2 hb => ?_,
    fun i blk h1 h2 hb => h.mid i blk h1 h2 ((hg i (by omega)).symm.trans hb), ?_,
    fun i blk h1 hb => h.past i blk h1 ((hg i (by omega)).symm.trans hb)⟩
  · by_cases hi : i = m.blocks.size + j
    · subst hi
      simp only [Array.getElem?_modify, ite_eq_left] at hb
      cases hM : M.blocks[m.blocks.size + j]? with
      | none => rw [hM] at hb; cases hb
      | some b0 =>
        rw [hM] at hb
        cases hb
        have hq := hf b0 hM
        have e1 : (f b0).parent = b0.parent := (congrArg Block.parent hq :)
        rw [e1]
        exact h.locals _ b0 h1 h2 hM
    · exact h.locals i blk h1 h2 ((hg i hi).symm.trans hb)
  · obtain ⟨blk, hb, hr⟩ := h.tmp
    exact ⟨blk, (hg T (by omega)).trans hb, hr⟩

theorem St.kids_of (hW : Kids m e ctx T X mb M') (hk : k = m.blocks.size) (hn : fr.length = 4)
    (hs : ∀ (j : Nat) (s : Slot), fr[j]? = some s → ∃ blk, M'.blocks[k + j]? = some blk ∧ s blk) :
    St (Kids m e ctx T X mb) k fr M' := by
  subst hk
  exact ⟨hW, hs, fun M1 j f hj hf hW1 => hW1.modify (by omega) hf⟩

instance : Quiet (Kids m e ctx T X mb) mb :=
  ⟨fun h => by have := h.bsize; have := h.after; have := h.size; omega,
    fun h i hi => h.old i (by rw [← h.bsize]; exact hi), fun {M _} h hU => by
      have hT := h.after
      have hz := h.size
      have ho := sameOld_of_unchanged hU
      refine ⟨h.bsize, h.frame, hT, Nat.lt_of_lt_of_le hz hU.1,
        fun i hi => (ho i (by omega)).trans (h.old i hi),
        fun i blk h1 h2 hb => h.locals i blk h1 h2 ((ho i (by omega)).symm.trans hb),
        fun i blk h1 h2 hb => h.mid i blk h1 h2 ((ho i (by omega)).symm.trans hb), ?_,
        fun i blk h1 hb hl => ?_⟩
      · obtain ⟨blk, hb, hr⟩ := h.tmp
        exact ⟨blk, (ho T hz).trans hb, hr⟩
      · by_cases hM : i < M.blocks.size
        · exact h.past i blk h1 ((ho i hM).symm.trans hb) hl
        · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
          have := hU.2.2 i hlt (Nat.not_lt.mp hM)
          rw [hl] at this
          cases this⟩

/-- An allocation of no bytes under no parent. -/
def newContext : Block := { data := #[], align := 16, kind := .talloc }

/-- `ta_new_context (NULL)`. -/
theorem St.kids_start (hS : St (Calm m 4) k fr M) (hk : k = m.blocks.size) (hn : fr.length = 4)
    (e ctx : Ptr) :
    (Talloc.ta_new_context .null).run M =
        .ok (.obj M.blocks.size 0, { M with blocks := M.blocks.push newContext }) ∧
      St (Kids m e ctx M.blocks.size (fun _ => False) m) k fr
        { M with blocks := M.blocks.push newContext } := by
  subst hk
  have hW := hS.world.still
  have hz := hW.size
  refine ⟨run_ta_alloc_size (ctx := .null) (.inl rfl) 0 (by decide), St.kids_of ⟨rfl,
    unchangedIn_refl _ _, hz, by simp, fun i hi => ?_, fun i blk h1 h2 hb => ?_,
    fun i blk h1 h2 hb => ?_, ⟨_, Array.getElem?_push_size, rfl, rfl, rfl, rfl⟩,
    fun i blk h1 hb => ?_⟩ rfl hn fun j s hj => ?_⟩
  · simp only [Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)]
    exact hW.old i hi
  · simp only [Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)] at hb
    exact hS.world.locals i blk h1 h2 hb
  · simp only [Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)] at hb
    exact hW.past i blk h1 hb
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · have hj' := (List.getElem?_eq_some_iff.mp hj).1
    simp only [Array.getElem?_push,
      ite_eq_right (show ¬ m.blocks.size + j = M.blocks.size by omega)]
    exact hS.slots j s hj

/-! ## The steps -/

/-- A block of `M` that is not `errno`'s, after such a callee. -/
theorem grown_other {b : Nat} {o : Int} (hG : GrownWorld M M' (.obj T 0) [(.obj b o, 4)]) {i : Nat}
    (hi : i < M.blocks.size) (hne : i ≠ b) : M'.blocks[i]? = M.blocks[i]? :=
  grownWorld_same hG hi fun r hr b' o' he => by
    obtain rfl := List.mem_singleton.mp hr
    cases he
    exact hne

/-- The state after a callee that allocated under `T`, wrote `errno` at most
and set no destructor. -/
theorem St.kids_grown (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hw : Host.Writable mb e 4 4)
    (hG : GrownWorld M M' (.obj T 0) [(e, 4)]) (hK : KinStep (some T) (T + 1) M M') :
    ∃ mb', St (Kids m e ctx T X mb') k fr M' ∧ UnchangedIn mb mb' [(e, 4)] := by
  subst hk
  obtain ⟨eb, eo, rfl, hacc⟩ := hw
  have hW := hS.world
  have hT := hW.after
  have hz := hW.size
  have hbs := hW.bsize
  have heb : eb < m.blocks.size := by have := accessOk_lt hacc; omega
  have hsz : (callerOf m.blocks.size M').blocks.size = m.blocks.size :=
    callerOf_size (by have := hG.1; omega)
  have hF : UnchangedIn mb (callerOf m.blocks.size M') [(.obj eb eo, 4)] := by
    refine ⟨by omega, fun i hi => ?_, fun i hi hk => absurd hi (by omega)⟩
    have hi' : i < m.blocks.size := by omega
    have hiM : i < M.blocks.size := by omega
    obtain ⟨blk, hb, he, hd, hj⟩ := hG.2.1 i hiM
    have hold : M.blocks[i] = mb.blocks[i] := by
      have := hW.old i hi'
      rwa [Array.getElem?_eq_getElem hiM, Array.getElem?_eq_getElem hi, Option.some.injEq] at this
    rw [hold] at he hd hj
    exact ⟨blk, (callerOf_get hi').trans hb, he, hd, hj⟩
  have ho : ∀ i, m.blocks.size ≤ i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? :=
    fun i h1 h2 => grown_other hG h2 (by omega)
  have hnd : NoDtorFrom (T + 1) M' := by
    refine hK.plain (fun i hi h => ?_) fun i blk hi hb hl => (hW.past i blk hi hb hl).1
    obtain ⟨blk, hb, hl⟩ := h
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', he, -⟩ := hG.2.1 i hlt
    exact ⟨blk', hb', (block_same he).1.trans hl⟩
  refine ⟨callerOf m.blocks.size M', St.kids_of ⟨hsz, unchangedIn_then hW.frame hF
    (hsz.trans hbs.symm) fun _ h => h, hT, Nat.lt_of_lt_of_le hz hG.1, fun i hi =>
      (callerOf_get hi).symm, fun i blk h1 h2 hb => ?_, fun i blk h1 h2 hb => ?_, ?_,
      fun i blk h1 hb hl => ?_⟩ rfl hn fun j s hj => ?_, hF⟩
  · exact hW.locals i blk h1 h2 ((ho i h1 (by omega)).symm.trans hb)
  · exact hW.mid i blk h1 h2 ((ho i (by omega) (by omega)).symm.trans hb)
  · obtain ⟨blk, hb, hr⟩ := hW.tmp
    exact ⟨blk, (ho T (by omega) hz).trans hb, hr⟩
  · by_cases hM : i < M.blocks.size
    · exact hW.past i blk h1 ((ho i (by omega) hM).symm.trans hb) hl
    · refine ⟨hnd i blk h1 hb hl, ?_⟩
      rcases hG.2.2 i blk (Nat.not_lt.mp hM) hb hl with ⟨h2, h3⟩ | h
      · exact .inl ⟨h2, .inl h3⟩
      · exact .inr (.inl h)
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨blk, (ho _ (by omega) (by omega)).trans hb, hs⟩

/-- The state after a new allocation. -/
theorem St.kids_push (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) {blk : Block} {X' : Nat → Prop} (hX : ∀ i, X i → X' i)
    (hb : Mine T ctx X' M.blocks.size blk) :
    St (Kids m e ctx T X' mb) k fr { M with blocks := M.blocks.push blk } := by
  subst hk
  have hW := hS.world
  have hT := hW.after
  have hz := hW.size
  have hg : ∀ i, i < M.blocks.size → (M.blocks.push blk)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  refine St.kids_of ⟨hW.bsize, hW.frame, hT, by simp only [Array.size_push]; omega,
    fun i hi => (hg i (by omega)).trans (hW.old i hi),
    fun i x h1 h2 hx => hW.locals i x h1 h2 ((hg i (by omega)).symm.trans hx),
    fun i x h1 h2 hx => hW.mid i x h1 h2 ((hg i (by omega)).symm.trans hx), ?_,
    fun i x h1 hx hl => ?_⟩ rfl hn fun j s hj => ?_
  · obtain ⟨x, hx, hr⟩ := hW.tmp
    exact ⟨x, (hg T hz).trans hx, hr⟩
  · by_cases hi : i < M.blocks.size
    · obtain ⟨h2, h3⟩ := hW.past i x h1 ((hg i hi).symm.trans hx) hl
      exact ⟨h2, h3.imp id fun h => h.imp id fun h => ⟨hX i h.1, h.2⟩⟩
    · have hlt := (Array.getElem?_eq_some_iff.mp hx).1
      simp only [Array.size_push] at hlt
      have hi' : i = M.blocks.size := by omega
      subst hi'
      have hx' : (M.blocks.push blk)[M.blocks.size]? = some x := hx
      rw [Array.getElem?_push_size] at hx'
      cases hx'
      exact hb
  · obtain ⟨x, hx, hs⟩ := hS.slots j s hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hg _ (by omega)).trans hx, hs⟩

/-- A change of one block made after the context. -/
theorem St.kids_change (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) {b : Nat} (hb : T < b) {X' : Nat → Prop} (hX : ∀ i, i ≠ b → X i → X' i)
    {f : Block → Block} (hf : ∀ blk, M.blocks[b]? = some blk → (f blk).live = true →
      Mine T ctx X' b (f blk)) :
    St (Kids m e ctx T X' mb) k fr { M with blocks := M.blocks.modify b f } := by
  subst hk
  have hW := hS.world
  have hT := hW.after
  have hz := hW.size
  have hg : ∀ i, i ≠ b → (M.blocks.modify b f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  refine St.kids_of ⟨hW.bsize, hW.frame, hT, by simp only [Array.size_modify]; omega,
    fun i hi => (hg i (by omega)).trans (hW.old i hi),
    fun i x h1 h2 hx => hW.locals i x h1 h2 ((hg i (by omega)).symm.trans hx),
    fun i x h1 h2 hx => hW.mid i x h1 h2 ((hg i (by omega)).symm.trans hx), ?_,
    fun i x h1 hx hl => ?_⟩ rfl hn fun j s hj => ?_
  · obtain ⟨x, hx, hr⟩ := hW.tmp
    exact ⟨x, (hg T (by omega)).trans hx, hr⟩
  · by_cases hi : i = b
    · subst hi
      have hx' : (M.blocks.modify i f)[i]? = some x := hx
      rw [Array.getElem?_modify, ite_eq_left rfl] at hx'
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hx'; cases hx'
      | some y =>
        rw [hM] at hx'
        cases hx'
        exact hf y hM hl
    · obtain ⟨h2, h3⟩ := hW.past i x h1 ((hg i hi).symm.trans hx) hl
      exact ⟨h2, h3.imp id fun h => h.imp id fun h => ⟨hX i hi h.1, h.2⟩⟩
  · obtain ⟨x, hx, hs⟩ := hS.slots j s hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hg _ (by omega)).trans hx, hs⟩

/-- The state after a block made after the context ended. -/
theorem St.kids_end (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) {b : Nat} (hb : T < b) {X' : Nat → Prop}
    (hX : ∀ i, i ≠ b → X i → X' i) :
    St (Kids m e ctx T X' mb) k fr { M with blocks := M.blocks.modify b kill } :=
  hS.kids_change hk hn hb hX fun _ _ h => by cases h

/-- The state after an allocation of the function's own was put under the
caller's parent. -/
theorem St.kids_steal (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) {b : Nat} (hb : T < b)
    (hkd : ∀ blk, M.blocks[b]? = some blk → blk.kind = .talloc) :
    St (Kids m e ctx T X mb) k fr (reparentMem M b (parentOf ctx)) := by
  unfold reparentMem
  refine hS.kids_change hk hn hb (fun _ _ h => h) fun blk hx hl => ?_
  exact ⟨(hS.world.past b blk hb hx hl).1, .inl ⟨hkd blk hx, .inr rfl⟩⟩

/-- The state after the string at the block `b` got more bytes. -/
theorem St.kids_append (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hp : ParentsIn m)
    (hc : ∀ b, parentOf ctx = some b → b < m.blocks.size) {b : Nat} (hb : T < b) {blk : Block}
    {t t' : List Aeneas.Std.U8} (hJ : Contract.JustStr M b blk t) (hpar : blk.parent = some T) :
    St (Kids m e ctx T X mb) k fr
      { M with blocks := Contract.appended M.blocks b blk t' } := by
  subst hk
  have hW := hS.world
  have hT := hW.after
  have hz := hW.size
  have hbM := (Array.getElem?_eq_some_iff.mp hJ.1).1
  -- A block with another parent than the string's keeps it.
  have hg : ∀ i x, i < M.blocks.size → i ≠ b → M.blocks[i]? = some x → x.parent ≠ some b →
      (Contract.appended M.blocks b blk t')[i]? = some x := fun i x hi hne hx hpx => by
    unfold Contract.appended
    rw [Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify,
      ite_eq_right (Ne.symm hne), Array.getElem?_map, hx, Option.map_some, reparent_ne hpx]
  -- Whatever the parent, one that has ended has.
  have hd : ∀ i x, i < M.blocks.size → i ≠ b →
      (Contract.appended M.blocks b blk t')[i]? = some x → ∃ y, M.blocks[i]? = some y ∧
        x.live = y.live ∧ (y.parent ≠ some b → x = y) := fun i x hi hne hx => by
    unfold Contract.appended at hx
    rw [Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify,
      ite_eq_right (Ne.symm hne), Array.getElem?_map, Array.getElem?_eq_getElem hi] at hx
    cases hx
    exact ⟨_, Array.getElem?_eq_getElem hi, reparent_live _ _ _, fun h => reparent_ne h⟩
  have hsz : (Contract.appended M.blocks b blk t').size = M.blocks.size + 1 := by
    simp [Contract.appended]
  have hold : ∀ i x, i < m.blocks.size → M.blocks[i]? = some x → x.parent ≠ some b :=
    fun i x hi hx h => by
      obtain ⟨y, hy, he, -⟩ := hW.frame.2.1 i hi
      rw [hW.old i hi, hy] at hx
      cases hx
      have := hp i hi b ((block_same he).2.2.2.2.1.symm.trans h)
      omega
  obtain ⟨-, hbl, hbk, -, -⟩ := id hJ
  have hbd := (hW.past b blk hb hJ.1 hbl).1
  refine St.kids_of ⟨hW.bsize, hW.frame, hT, by show T < (Contract.appended _ _ _ _).size; omega,
    fun i hi => ?_, fun i x h1 h2 hx => ?_, fun i x h1 h2 hx => ?_, ?_,
    fun i x h1 hx hl => ?_⟩ rfl hn fun j s hj => ?_
  · have hi' : i < M.blocks.size := by omega
    have hx := Array.getElem?_eq_getElem hi'
    rw [← hW.old i hi, hx]
    exact hg i _ hi' (by omega) hx (hold i _ hi hx)
  · obtain ⟨y, hy, -, he⟩ := hd i x (by omega) (by omega) hx
    have := hW.locals i y h1 h2 hy
    rw [he (by rw [this]; simp)]
    exact this
  · obtain ⟨y, hy, he, -⟩ := hd i x (by omega) (by omega) hx
    exact he.trans (hW.mid i y h1 h2 hy)
  · obtain ⟨x, hx, h1, h2, h3, h4⟩ := hW.tmp
    exact ⟨x, hg T x hz (by omega) hx (by rw [h3]; simp), h1, h2, h3, h4⟩
  · by_cases hi : i < M.blocks.size
    · by_cases hib : i = b
      · subst hib
        have hx' : (Contract.appended M.blocks i blk t')[i]? = some x := hx
        unfold Contract.appended at hx'
        rw [Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify,
          ite_eq_left rfl, Array.getElem?_map, hJ.1] at hx'
        cases hx'
        cases hl
      · obtain ⟨y, hy, he, he2⟩ := hd i x hi hib hx
        have hM := hW.past i y h1 hy (he.symm.trans hl)
        rw [he2 fun h => ?_]
        · exact hM
        · rcases hM.2 with ⟨-, h2 | h2⟩ | ⟨-, h2⟩ | ⟨-, -, h2⟩
          · rw [h] at h2
            cases h2
            omega
          · have := hc b (h2.symm.trans h)
            omega
          · rw [h] at h2
            cases h2
          · rw [h] at h2
            cases h2
    · have hi' : i = M.blocks.size := by
        have := (Array.getElem?_eq_some_iff.mp hx).1
        have h3 : i < (Contract.appended M.blocks b blk t').size := this
        omega
      subst hi'
      have hx' : (Contract.appended M.blocks b blk t')[M.blocks.size]? = some x := hx
      unfold Contract.appended at hx'
      rw [Array.getElem?_push, ite_eq_left (by simp)] at hx'
      cases hx'
      exact ⟨hbd, .inl ⟨rfl, .inl hpar⟩⟩
  · obtain ⟨x, hx, hs⟩ := hS.slots j s hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, hg _ x (by omega) (by omega) hx (by
      rw [hW.locals _ x (by omega) (by omega) hx]; simp), hs⟩

/-- The end: the context is freed with what is under it, and the locals end. -/
theorem St.kids_left (hS : St (Kids m e ctx T (fun _ => False) mb) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hp : ParentsIn m)
    (hc : ∀ b, parentOf ctx = some b → b < m.blocks.size) :
    ∃ M1, (Talloc.ta_free (.obj T 0)).run M = .ok ((), M1) ∧ St (fun _ => True) k fr M1 ∧
      ∃ M2, (Mem.popFrame (localsOf m.blocks.size 4)).run M1 = .ok ((), M2) ∧
      GrownWorld m M2 ctx [(e, 4)] ∧
      ∀ (b : Nat) (blk : Block), T < b → M.blocks[b]? = some blk → blk.parent ≠ some T →
        M2.blocks[b]? = some blk := by
  subst hk
  have hW := hS.world
  have hT := hW.after
  have hz := hW.size
  obtain ⟨tb, htb, htl, htk, htp, htd⟩ := hW.tmp
  -- The tree of the context: it, and what is under it.
  have htree : ∀ i, InTree M T i → i = T ∨ (T < i ∧ ∃ x, M.blocks[i]? = some x ∧ x.live = true ∧
      x.parent = some T) := by
    intro i hi
    induction hi with
    | root => exact .inl rfl
    | @child i j x hx hl hk hpx hj ih =>
      have hj' : T ≤ j := by rcases ih with rfl | ⟨h, -⟩ <;> omega
      by_cases h1 : i < m.blocks.size
      · obtain ⟨y, hy, he, -⟩ := hW.frame.2.1 i h1
        rw [hW.old i h1, hy] at hx
        cases hx
        have := hp i h1 j ((block_same he).2.2.2.2.1.symm.trans hpx)
        omega
      · by_cases h2 : i < m.blocks.size + 4
        · rw [hW.locals i x (by omega) h2 hx] at hpx
          cases hpx
        · by_cases h3 : i < T
          · rw [hW.mid i x (by omega) h3 hx] at hl
            cases hl
          · by_cases h4 : i = T
            · exact .inl h4
            · refine .inr ⟨by omega, x, hx, hl, ?_⟩
              rcases (hW.past i x (by omega) hx hl).2 with ⟨-, h | h⟩ | ⟨-, h⟩ | ⟨h, -⟩
              · exact h
              · have := hc j (h.symm.trans hpx)
                omega
              · rw [h] at hpx
                cases hpx
              · exact h.elim
  have hmem : ∀ i, i ∈ Talloc.descendants M T ↔ InTree M T i := fun i => mem_descendants hz
  have hrun : (Talloc.ta_free (.obj T 0)).run M =
      .ok ((), killAll M (Talloc.descendants M T)) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (tallocParent_obj hz
      (by rw [(Array.getElem?_eq_some_iff.mp htb).2]; exact htl)
      (by rw [(Array.getElem?_eq_some_iff.mp htb).2]; exact htk)), except_bind_ok, parentOf,
      StateT.run_get, except_pure]
    refine run_freeBlocks _ fun i hi x hx => ?_
    rcases htree i ((hmem i).mp hi) with rfl | ⟨h1, y, hy, hl, -⟩
    · rw [htb] at hx
      cases hx
      exact htd
    · rw [hy] at hx
      cases hx
      exact (hW.past i _ h1 hy hl).1
  have hget : ∀ i, ¬ InTree M T i →
      (killAll M (Talloc.descendants M T)).blocks[i]? = M.blocks[i]? := fun i h => by
    rw [killAll_get, ite_eq_right (fun h' => h ((hmem i).mp h'))]
  have hlow : ∀ i, i < T → ¬ InTree M T i := fun i hi h => by
    rcases htree i h with h | ⟨h, -⟩ <;> omega
  obtain ⟨M2, hpop, hsz2, hget2⟩ := run_popFrame (killAll M (Talloc.descendants M T))
    m.blocks.size 4
  rw [killAll_size] at hsz2
  refine ⟨_, hrun, ⟨trivial, fun j s hj => ?_, fun _ _ _ _ _ _ => trivial⟩, M2, hpop,
    ⟨by omega, fun i hi => ?_, fun i x h1 hx hl => ?_⟩, fun b x h1 hx hpx => ?_⟩
  · obtain ⟨x, hx, hs⟩ := hS.slots j s hj
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hget _ (hlow _ (by omega))).trans hx, hs⟩
  · obtain ⟨y, hy, he, h2, h3⟩ := hW.frame.2.1 i hi
    refine ⟨y, ?_, he, h2, h3⟩
    rw [hget2, ite_eq_right (by omega), hget i (hlow i (by omega)), hW.old i hi, hy]
  · rw [hget2] at hx
    by_cases h2 : i < m.blocks.size + 4
    · rw [ite_eq_left ⟨h1, h2⟩] at hx
      cases hM : (killAll M (Talloc.descendants M T)).blocks[i]? with
      | none => rw [hM] at hx; cases hx
      | some y =>
        rw [hM] at hx
        cases hx
        cases hl
    · rw [ite_eq_right (by omega), killAll_get] at hx
      split at hx
      · cases hM : M.blocks[i]? with
        | none => rw [hM] at hx; cases hx
        | some y =>
          rw [hM] at hx
          cases hx
          cases hl
      · rename_i hni
        have h3 : ¬ i < T := fun h => by
          rw [hW.mid i x (by omega) h hx] at hl
          cases hl
        have h4 : i ≠ T := fun h => hni ((hmem i).mpr (h ▸ .root))
        obtain ⟨-, ⟨hk, hpx⟩ | h | h⟩ := hW.past i x (by omega) hx hl
        · refine .inl ⟨hk, hpx.resolve_left fun h => hni ((hmem i).mpr ?_)⟩
          exact .child hx hl hk h .root
        · exact .inr h
        · exact h.1.elim
  · have hni : ¬ InTree M T b := fun h => by
      rcases htree b h with h | ⟨-, y, hy, -, hpy⟩
      · omega
      · rw [hy] at hx
        cases hx
        exact hpx hpy
    rw [hget2, ite_eq_right (by omega), hget b hni, hx]

end

/-- `Kids`, where the parents of all blocks are blocks. -/
def KidsIn (m : Mem) (e ctx : Ptr) (T : Nat) (mb M : Mem) : Prop :=
  Kids m e ctx T (fun _ => False) mb M ∧ ParentsIn M

section
variable {m mb M : Mem} {e ctx : Ptr} {T k : Nat} {fr : List Slot}

theorem St.kids_in (hS : St (Kids m e ctx T (fun _ => False) mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hp : ParentsIn M) : St (KidsIn m e ctx T mb) k fr M := by
  subst hk
  refine ⟨⟨hS.world, hp⟩, hS.slots, fun M' j f hj hf hW => ⟨hW.1.modify (by omega) hf, ?_⟩⟩
  intro i hi q hq
  have hi' : i < M'.blocks.size := by simpa only [Array.size_modify] using hi
  show q < (M'.blocks.modify _ f).size
  rw [Array.size_modify]
  have hq' : (M'.blocks.modify (m.blocks.size + j) f)[i].parent = some q := hq
  rw [Array.getElem_modify] at hq'
  split at hq'
  · rename_i h3
    subst h3
    exact hW.2 _ hi' q ((congrArg Block.parent (hf _ (Array.getElem?_eq_getElem hi')) :).symm.trans
      hq')
  · exact hW.2 i hi' q hq'

theorem St.kids_out (hS : St (KidsIn m e ctx T mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) : St (Kids m e ctx T (fun _ => False) mb) k fr M := by
  subst hk
  exact ⟨hS.world.1, hS.slots, fun M' j f hj hf hW => hW.modify (by omega) hf⟩

/-- The context as a parent. -/
theorem Kids.parent {X : Nat → Prop} (h : Kids m e ctx T X mb M) : TallocParent M (.obj T 0) := by
  obtain ⟨blk, hb, hl, hk, -⟩ := h.tmp
  exact .inr ⟨T, blk, rfl, hb, hl, hk⟩

theorem Kids.writable {X : Nat → Prop} (h : Kids m e ctx T X mb M) (hw : Host.Writable mb e 4 4) :
    Host.Writable M e 4 4 := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  refine ⟨b, o, rfl, ?_⟩
  have hlt := accessOk_lt hacc
  unfold AccessOk at hacc ⊢
  rw [h.old b (by rw [← h.bsize]; exact hlt)]
  exact hacc

end

/-! ## The strings the function holds -/

/-- A copy of a string under `ctx` (`talloc_strdup`), of up to 4 MiB. -/
theorem run_strdup {M : Mem} {ctx : Ptr} {b : Nat} {o : Int} {c : List Aeneas.Std.U8}
    (hc : TallocParent M ctx) (hr : Region M (.obj b o) (c ++ [⟨0⟩])) (hz : ∀ x ∈ c, x ≠ ⟨0⟩)
    (hl : c.length < 4 * allocBound) :
    (Talloc.ta_xstrdup ctx (.obj b o)).run M =
      .ok (.obj M.blocks.size 0, { M with blocks := M.blocks.push (
        { data := (List.map byte (c ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  unfold allocBound at hl
  have hn : (UInt.ofNat 64 c.length).toNat = c.length := uofNat_toNat_lt (by omega)
  have hcut : cut (c ++ [⟨0⟩]) c.length = c := by
    unfold cut
    rw [List.take_left]
    exact Regrow.cnt_self hz
  unfold Talloc.ta_xstrdup
  rw [ite_eq_right (by simp)]
  simp only [StateT.run_bind, Loop.run_cstr hr fun _ _ => rfl, Regrow.cnt_self hz, except_bind_ok,
    List.length_map]
  rw [run_ta_xstrndup hc hr (by rw [hn]; simp)
    (by unfold Mem.allocLimit; simp only [List.length_append, List.length_singleton]; omega), hn,
    hcut]

/-- A string as one allocation. -/
def strBlock (c : List Aeneas.Std.U8) (par : Option Nat) : Block :=
  { data := (List.map byte (c ++ [⟨0⟩])).toArray, align := 16, kind := .talloc, parent := par }

/-- Blocks made after the context, each with what it is. -/
abbrev Facts := List (Nat × Block)

/-- `Kids`, with what some of the blocks made after the context are. -/
def KidsF (m : Mem) (e ctx : Ptr) (T : Nat) (X : Nat → Prop) (mb : Mem) (F : Facts) (M : Mem) :
    Prop := Kids m e ctx T X mb M ∧ ∀ x ∈ F, T ≤ x.1 ∧ M.blocks[x.1]? = some x.2

/-- The bytes `bs` are at `p` in every memory that has the caller's blocks as
they are in `mb` and the blocks of `F`. -/
def Held (m mb : Mem) (F : Facts) (p : Ptr) (bs : List Aeneas.Std.U8) : Prop :=
  ∀ M : Mem, (∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?) →
    (∀ x ∈ F, M.blocks[x.1]? = some x.2) → Region M p bs

section
variable {m mb M : Mem} {e ctx : Ptr} {T k : Nat} {X : Nat → Prop} {F : Facts} {fr : List Slot}

theorem St.facts_in (hS : St (Kids m e ctx T X mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hF : ∀ x ∈ F, T ≤ x.1 ∧ M.blocks[x.1]? = some x.2) :
    St (KidsF m e ctx T X mb F) k fr M := by
  subst hk
  refine ⟨⟨hS.world, hF⟩, hS.slots, fun M' j f hj hf hW => ⟨hW.1.modify (by omega) hf,
    fun x hx => ⟨(hW.2 x hx).1, ?_⟩⟩⟩
  have h1 := hW.1.after
  have h2 := (hW.2 x hx).1
  simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = x.1 by omega)]
  exact (hW.2 x hx).2

theorem St.facts_out (hS : St (KidsF m e ctx T X mb F) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) : St (Kids m e ctx T X mb) k fr M := by
  subst hk
  exact ⟨hS.world.1, hS.slots, fun M' j f hj hf hW => hW.modify (by omega) hf⟩

theorem Held.region {p : Ptr} {bs : List Aeneas.Std.U8} (h : Held m mb F p bs) {G : Facts}
    (hW : KidsF m e ctx T X mb G M) (hG : ∀ x ∈ F, x ∈ G) : Region M p bs :=
  h M hW.1.old fun x hx => (hW.2 x (hG x hx)).2

theorem Held.of_caller {p : Ptr} {bs : List Aeneas.Std.U8} (hb : mb.blocks.size = m.blocks.size)
    (h : Region mb p bs) (F : Facts) : Held m mb F p bs :=
  fun _ h1 _ => region_frame h fun i hi => h1 i (by omega)

theorem Held.of_block {b : Nat} {o : Int} {bs : List Aeneas.Std.U8} {blk : Block}
    (h : Region M (.obj b o) bs) (hb : M.blocks[b]? = some blk) :
    Held m mb [(b, blk)] (.obj b o) bs := fun M' _ h2 => by
  obtain ⟨b1, o1, blk1, e1, h3, h4⟩ := h
  cases e1
  rw [hb] at h3
  cases h3
  exact ⟨_, _, blk, rfl, h2 _ (.head _), h4⟩

/-- The caller's parent, inside the function. -/
theorem Kids.caller (h : Kids m e ctx T X mb M) (hc : TallocParent m ctx) : TallocParent M ctx := by
  rcases hc with rfl | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact .inl rfl
  · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨y, hy, he, -⟩ := h.frame.2.1 b hlt
    rw [(Array.getElem?_eq_some_iff.mp hb).2] at he
    exact .inr ⟨b, y, rfl, (h.old b hlt).trans hy, (block_same he).1.trans hl,
      (block_same he).2.2.2.1.trans hk⟩

/-- An uninitialised declaration of a local with no value. -/
theorem St.undefine_blank {W : Mem → Prop} {j : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (blankS 8 8)) :
    ∃ M', (Mem.undefine (.obj (k + j) 0) 8).run M = .ok ((), M') ∧
      St W k (fr.set j (blankS 8 8)) M' := by
  refine hS.store hj (le_refl _) (by simp) (Or.inl (le_refl _)) fun d hd _ i x hx => ?_
  rw [Int.toNat_zero, Loop.write_all d _ (by rw [hd]; rfl), Array.getElem?_replicate] at hx
  split at hx
  · exact (Option.some.inj hx).symm
  · cases hx

/-- No byte of a stored pointer to an object is a byte of a string. -/
theorem decode_obj {d : Array MByte} {b : Nat} {o : Int} (h : Ptr.decode d = .ok (.obj b o))
    {i : Nat} (hi : i < 8) : ∃ p, d[i]? = some (.frag p i) := by
  unfold Ptr.decode at h
  split at h
  · split at h
    · rename_i ha
      have := List.all_eq_true.mp ha i (List.mem_range.mpr hi)
      exact ⟨_, eq_of_beq this⟩
    · cases h
  · cases h
  · cases hl : leNat d with
    | error e => rw [hl] at h; cases h
    | ok n =>
      rw [hl] at h
      cases n <;> cases h

/-- The bytes of a string are in none of the locals before the string's
pointer is stored. -/
theorem St.not_local {W : Mem → Prop} (hS : St W k [valS Ptr (some (.obj T 0)), blankS 8 8,
    blankS 8 8, blankS 8 8] M) {b : Nat} {o : Int} {c : Aeneas.Std.U8} {l : List Aeneas.Std.U8}
    (hr : Region M (.obj b o) (c :: l)) : b < k ∨ k + 4 ≤ b := by
  by_contra hn
  obtain ⟨j, rfl⟩ : ∃ j, b = k + j := ⟨b - k, by omega⟩
  obtain ⟨b1, o1, blk, e1, hb, -, h0, hsz, hd⟩ := hr
  cases e1
  have h1 := hd 0 (by simp)
  have hlt := (Array.getElem?_eq_some_iff.mp h1).1
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have key : ∀ blk', M.blocks[k + j]? = some blk' → blk' = blk := fun _ h => by
    rw [hb] at h; exact (Option.some.inj h).symm
  have hbl : ∀ i, [valS Ptr (some (.obj T 0)), blankS 8 8, blankS 8 8, blankS 8 8][i]? =
      some (blankS 8 8) → M.blocks[k + i]? = some blk → False := fun i hi hb => by
    obtain ⟨blk', hb', -, -, -, -, h5⟩ := hS.slots i _ hi
    rw [hb] at hb'
    cases hb'
    have := h5 _ _ h1
    cases this
  rcases hc with rfl | rfl | rfl | rfl
  · obtain ⟨blk', hb', -, -, -, h4, h5⟩ := hS.slots 0 _ rfl
    cases key _ hb'
    obtain ⟨p, hp⟩ := decode_obj (h5 _ rfl) (i := o.toNat + 0) (by rw [h4] at hlt; exact hlt)
    rw [hp] at h1
    cases h1
  · exact hbl 1 rfl hb
  · exact hbl 2 rfl hb
  · exact hbl 3 rfl hb

/-- A string a callee left in a new block under the context, or one the
caller holds, to keep. -/
theorem St.kids_held (hS : St (Kids m e ctx T (fun _ => False) mb) k [valS Ptr (some (.obj T 0)),
    blankS 8 8, blankS 8 8, blankS 8 8] M) (hk : k = m.blocks.size) (hc : TallocParent m ctx) {p : Ptr}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hr : IsCStr M p y) :
    ∃ F pb po, p = .obj pb po ∧ Held m mb F (.obj pb po) (y.val ++ [⟨0⟩]) ∧
      (∀ x ∈ F, ∀ q, x.2.parent = some q → q ≤ T) ∧ St (KidsF m e ctx T (fun _ => False) mb F) k
        [valS Ptr (some (.obj T 0)), rawS 8 8, rawS 8 8, rawS 8 8] M := by
  have hS' : St (Kids m e ctx T (fun _ => False) mb) k
      [valS Ptr (some (.obj T 0)), rawS 8 8, rawS 8 8, rawS 8 8] M :=
    ((hS.forget (j := 1) rfl).forget (j := 2) rfl).forget (j := 3) rfl
  obtain ⟨pb, po, rfl⟩ := region_obj hr
  have hW := hS.world
  have hz := hW.after
  have hr' : Region M (.obj pb po) (y.val ++ [⟨0⟩]) := hr
  have hnl : pb < k ∨ k + 4 ≤ pb := by
    cases hv : y.val with
    | nil => rw [hv] at hr'; exact hS.not_local hr'
    | cons c l => rw [hv] at hr'; exact hS.not_local hr'
  obtain ⟨b1, o1, blk, e1, hb, hl, hrest⟩ := id hr'
  cases e1
  rcases hnl with h | h
  · refine ⟨[], pb, po, rfl, fun M' h1 _ => ?_, by simp, hS'.facts_in hk rfl (by simp)⟩
    exact ⟨_, _, blk, rfl, by rw [h1 pb (by omega), ← hW.old pb (by omega)]; exact hb, hl, hrest⟩
  · have hT : T ≤ pb := by
      by_contra hlt
      have := hW.mid pb blk (by omega) (by omega) hb
      rw [hl] at this
      cases this
    refine ⟨[(pb, blk)], pb, po, rfl, .of_block hr' hb, fun x hx q hq => ?_,
      hS'.facts_in hk rfl fun x hx => ?_⟩
    · cases List.mem_singleton.mp hx
      rcases Nat.eq_or_lt_of_le hT with rfl | hT
      · obtain ⟨blk', hb', -, -, hp, -⟩ := hW.tmp
        rw [hb] at hb'
        cases hb'
        rw [hp] at hq
        cases hq
      · obtain ⟨-, h1⟩ := hW.past pb blk hT hb hl
        rcases h1 with ⟨-, h1 | h1⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
        · rw [h1] at hq; cases hq; exact Nat.le_refl _
        · rw [h1] at hq
          have := parentOf_lt hc q hq
          omega
        · rw [h1] at hq; cases hq
        · exact h1.elim
    · cases List.mem_singleton.mp hx
      exact ⟨hT, hb⟩

/-- `talloc_strdup (q, p)`, where `q` is the context or the caller's
parent. -/
theorem St.kids_copy (hS : St (KidsF m e ctx T X mb F) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) {q : Ptr} (hq : TallocParent M q)
    (hq' : parentOf q = some T ∨ parentOf q = parentOf ctx) {b : Nat} {o : Int}
    {c : List Aeneas.Std.U8} (hr : Region M (.obj b o) (c ++ [⟨0⟩])) (hz : ∀ x ∈ c, x ≠ ⟨0⟩)
    (hl : c.length < 4 * allocBound) :
    ∃ rb M', (Talloc.ta_xstrdup q (.obj b o)).run M = .ok (.obj rb 0, M') ∧ T < rb ∧
      (∀ x ∈ F, x.1 < rb) ∧
      St (KidsF m e ctx T X mb ((rb, strBlock c (parentOf q)) :: F)) k fr M' := by
  refine ⟨M.blocks.size, _, run_strdup hq hr hz hl, hS.world.1.size,
    fun x hx => (Array.getElem?_eq_some_iff.mp (hS.world.2 x hx).2).1, ?_⟩
  have h1 := (hS.facts_out hk hn).kids_push (blk := strBlock c (parentOf q)) hk hn (fun _ h => h)
    ⟨rfl, .inl ⟨rfl, hq'⟩⟩
  refine h1.facts_in hk hn fun x hx => ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨Nat.le_of_lt hS.world.1.size, Array.getElem?_push_size⟩
  · obtain ⟨h2, h3⟩ := hS.world.2 x hx
    refine ⟨h2, ?_⟩
    have := (Array.getElem?_eq_some_iff.mp h3).1
    simp only [Array.getElem?_push, ite_eq_right (show ¬ x.1 = M.blocks.size by omega)]
    exact h3

theorem strBlock_region {rb : Nat} {c : List Aeneas.Std.U8} {par : Option Nat}
    (h : M.blocks[rb]? = some (strBlock c par)) : Region M (.obj rb 0) (c ++ [⟨0⟩]) := by
  refine ⟨_, _, _, rfl, h, rfl, le_refl _, by simp [strBlock], fun i hi => ?_⟩
  rw [Int.toNat_zero, Nat.zero_add]
  simp only [strBlock, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some]

/-- The string at the block `rb` with `u` after it, in a new block. -/
theorem St.kids_more {rb : Nat} {c : List Aeneas.Std.U8}
    (hS : St (KidsF m e ctx T X mb ((rb, strBlock c (some T)) :: F)) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hp : ParentsIn m) (hc : TallocParent m ctx)
    (hrb : T < rb) (hF : ∀ x ∈ F, x.1 < rb ∧ ∀ q, x.2.parent = some q → q ≤ T) (u : List Aeneas.Std.U8) :
    Contract.JustStr M rb (strBlock c (some T)) c ∧ T < M.blocks.size ∧
      (∀ x ∈ F, x.1 < M.blocks.size ∧ ∀ q, x.2.parent = some q → q ≤ T) ∧
      St (KidsF m e ctx T X mb ((M.blocks.size, strBlock (c ++ u) (some T)) :: F)) k fr
        { M with blocks := Contract.appended M.blocks rb (strBlock c (some T)) (c ++ u) } := by
  obtain ⟨-, hb⟩ := hS.world.2 _ (.head _)
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hJ : Contract.JustStr M rb (strBlock c (some T)) c := ⟨hb, rfl, rfl, rfl, rfl⟩
  have h1 := (hS.facts_out hk hn).kids_append (t' := c ++ u) hk hn hp (parentOf_lt hc) hrb hJ rfl
  refine ⟨hJ, hS.world.1.size, fun x hx => ⟨by have := (hF x hx).1; omega, (hF x hx).2⟩,
    h1.facts_in hk hn fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨Nat.le_of_lt hS.world.1.size, ?_⟩
    show (Contract.appended M.blocks rb _ _)[M.blocks.size]? = _
    unfold Contract.appended
    rw [Array.getElem?_push, ite_eq_left (by simp)]
    rfl
  · obtain ⟨h2, h3⟩ := hS.world.2 x (.tail _ hx)
    obtain ⟨h4, h5⟩ := hF x hx
    refine ⟨h2, ?_⟩
    show (Contract.appended M.blocks rb _ _)[x.1]? = _
    unfold Contract.appended
    rw [Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify,
      ite_eq_right (by omega), Array.getElem?_map, h3, Option.map_some,
      reparent_ne (fun h => by have := h5 _ h; omega)]

end

/-- A string allocated under `ctx`, as the function's answer: the context
freed, the answer read, and the locals ended. -/
theorem St.kids_finish {m mb M : Mem} {e ctx : Ptr} {T k : Nat} {fr : List Slot}
    (hS : St (Kids m e ctx T (fun _ => False) mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hp : ParentsIn m) (hc : TallocParent m ctx) {rb : Nat}
    (hj : fr[1]? = some (valS Ptr (some (.obj rb 0)))) (hrb : T < rb)
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hr : IsCStr M (.obj rb 0) y)
    (hpar : ∀ blk, M.blocks[rb]? = some blk → blk.parent = parentOf ctx) :
    ∃ M1 M2, (Talloc.ta_free (.obj T 0)).run M = .ok ((), M1) ∧
      (Mem.load Ptr (.obj (k + 1) 0)).run M1 = .ok (.obj rb 0, M1) ∧
      (Mem.popFrame (localsOf m.blocks.size 4)).run M1 = .ok ((), M2) ∧
      GrownWorld m M2 ctx [(e, 4)] ∧ IsCStr M2 (.obj rb 0) y := by
  have hc' := parentOf_lt hc
  obtain ⟨M1, h1, hS1, M2, h2, hG, hkeep⟩ := hS.kids_left hk hn hp hc'
  refine ⟨M1, M2, h1, hS1.load_val hj, h2, hG, ?_⟩
  obtain ⟨b, o, blk, e1, hb, hrest⟩ := hr
  cases e1
  refine ⟨_, _, blk, rfl, hkeep _ blk hrb hb fun h => ?_, hrest⟩
  rw [hpar blk hb] at h
  have := hc' T h
  have := hS.world.after
  omega

/-! ## The port's loop -/

/-- The part of the path `s` that starts at `i`: up to a `/` or the end. -/
def part (s : List Aeneas.Std.U8) (i : Nat) : List Aeneas.Std.U8 :=
  (s.drop i).takeWhile fun x => x != 47#u8

/-- The result with the part `c` after it. -/
def withPart (r c : List Aeneas.Std.U8) : List Aeneas.Std.U8 := r ++ 47#u8 :: c

/-- A part that names the directory it is in, or none. -/
def Dull (c : List Aeneas.Std.U8) : Prop := c = [] ∨ c = [46#u8]

theorem part_length (s : List Aeneas.Std.U8) (i : Nat) : (part s i).length ≤ s.length - i := by
  have := (List.takeWhile_sublist (fun x => x != 47#u8) (l := s.drop i)).length_le
  rwa [List.length_drop] at this

theorem part_take (s : List Aeneas.Std.U8) (i : Nat) :
    (s.drop i).take (part s i).length = part s i :=
  List.prefix_iff_eq_take.mp (List.takeWhile_prefix _) |>.symm

/-- Where `memchr` finds the `/` that ends the part. -/
theorem midx_part (l : List Aeneas.Std.U8) :
    Loop.midx l (toU8 47#u8) =
      if (l.takeWhile fun x => x != 47#u8).length < l.length then
        some (l.takeWhile fun x => x != 47#u8).length
      else none := by
  unfold Loop.midx
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.findIdx?_cons, List.takeWhile_cons]
    by_cases h : x = 47#u8
    · subst h
      simp
    · have h1 : ¬ toU8 x = toU8 47#u8 := fun e => h (toU8_inj e)
      have h2 : (x != 47#u8) = true := by simpa using h
      simp only [h1, decide_false, Bool.false_eq_true, ite_false, h2, ite_true, List.length_cons]
      rw [ih]
      split
      · rw [ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right (by omega)]
        rfl

section
open Aeneas.Std rmpv_misc

/-- The port's loop on the path `s`, from `i` on. -/
abbrev partsFrom (s : Slice Aeneas.Std.U8) (r : alloc.vec.Vec Aeneas.Std.U8) (i : Usize) :
    Result (Option (alloc.vec.Vec Aeneas.Std.U8)) :=
  path_utils.normalize_components_loop s r (Slice.len s) i

/-- One part of the path: the port goes on past it with a result that has it
where it says something, or stops at a `..`. -/
theorem normal_step (s : Slice Aeneas.Std.U8) (r : alloc.vec.Vec Aeneas.Std.U8) (i : Usize)
    (hi : i.val < s.val.length) (hr : r.val.length + s.val.length + 1 < 2 ^ 32) :
    ∃ i2 : Usize, i2.val = i.val + (part s.val i.val).length + 1 ∧
      (Dull (part s.val i.val) → partsFrom s r i = partsFrom s r i2) ∧
      (part s.val i.val = [46#u8, 46#u8] → partsFrom s r i = .ok none) ∧
      (¬ Dull (part s.val i.val) → part s.val i.val ≠ [46#u8, 46#u8] →
        ∃ r2 : alloc.vec.Vec Aeneas.Std.U8, r2.val = withPart r.val (part s.val i.val) ∧
          partsFrom s r i = partsFrom s r2 i2) := by
  have hmax := s.property
  have h32 : (2 : Nat) ^ 32 ≤ Usize.max + 1 := by have := usize_max_ge; omega
  have h1 : (1#usize : Usize).val = 1 := rfl
  have hle := part_length s.val i.val
  have hlen : (Slice.len s).val = s.val.length := Loop.slice_len_val s
  -- The rest of the path, and the `/` in it.
  obtain ⟨n, hn, hnv⟩ := spec_exists (UScalar.sub_spec (x := Slice.len s) (y := i) (by omega))
  have hnv' : n.val = s.val.length - i.val := by rw [hnv.1, hlen]
  have hrest := index_from_ok s i hi.le
  set u := s.drop i with hu
  have huv : u.val = s.val.drop i.val := drop_val s i
  have hnu : n = Slice.len u := UScalar.eq_of_val_eq (by
    rw [Loop.slice_len_val, huv, List.length_drop, hnv'])
  have hfind := Loop.memchr_loop_zero u 47#u8
  rw [← hnu, midx_part, huv] at hfind
  obtain ⟨nx, hnx, hnxv⟩ : ∃ nx : Usize, (match (if (part s.val i.val).length <
      (s.val.drop i.val).length then some (part s.val i.val).length else none).map Loop.uszOf with
      | none => (.ok (Slice.len s) : Result Usize)
      | some o => (i + o : Result Usize)) = .ok nx ∧ nx.val = i.val + (part s.val i.val).length := by
    split_ifs with h
    · rw [List.length_drop] at h
      have huv2 : (Loop.uszOf (part s.val i.val).length).val = (part s.val i.val).length := by
        show (BitVec.ofNat _ _).toNat = _
        rw [BitVec.toNat_ofNat]
        refine Nat.mod_eq_of_lt ?_
        have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        omega
      obtain ⟨nx, h2, h3⟩ := spec_exists (UScalar.add_spec (x := i)
        (y := Loop.uszOf (part s.val i.val).length) (by
          rw [huv2, UScalar.max_def]
          have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
          omega))
      exact ⟨nx, h2, by rw [← huv2]; exact h3⟩
    · rw [List.length_drop] at h
      exact ⟨Slice.len s, rfl, by omega⟩
  obtain ⟨i2, hi2, hi2v⟩ := spec_exists (UScalar.add_spec (x := nx) (y := 1#usize) (by
    rw [h1, UScalar.max_def]
    have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega))
  have hi2' : i2.val = i.val + (part s.val i.val).length + 1 := by rw [hi2v, hnxv, h1]
  have hcut := index_range_ok s i nx (by show i.val ≤ nx.val; omega) (by show nx.val ≤ _; omega)
  set c := subslice s i nx with hc
  have hcv : c.val = part s.val i.val := by
    rw [← part_take s.val i.val, hc, subslice_val]
    show (s.val.drop i.val).take (nx.val - i.val) = _
    rw [hnxv, Nat.add_sub_cancel_left]
  have hcl : (Slice.len c).val = (part s.val i.val).length := by rw [Loop.slice_len_val, hcv]
  refine ⟨i2, hi2', ?_⟩
  have hunf := path_utils.normalize_components_loop.eq_1 s r (Slice.len s) i
  rw [ite_eq_left (show i < Slice.len s from by show i.val < (Slice.len s).val; omega)] at hunf
  simp only [hrest, Aeneas.Std.bind_ok, hn, clib.memchr, hfind] at hunf
  have hnext : ∀ {β : Type} (G : Usize → Result β),
      Aeneas.Std.bind (match (if (part s.val i.val).length < (s.val.drop i.val).length then
        some (part s.val i.val).length else none).map Loop.uszOf with
        | none => (.ok (Slice.len s) : Result Usize)
        | some o => (i + o : Result Usize)) G = G nx := fun G => by rw [hnx, Aeneas.Std.bind_ok]
  replace hunf := hunf.trans (hnext _)
  simp only [hcut, Aeneas.Std.bind_ok, hi2] at hunf
  have hz : ∀ (n : Usize) (l : Nat), n.val = l → (Slice.len c = n ↔ (part s.val i.val).length = l) :=
    fun n l h => ⟨fun e => by rw [← hcl, e, h], fun e => UScalar.eq_of_val_eq (by rw [hcl, e, h])⟩
  have h0 := hz 0#usize 0 rfl
  have h10 := hz 1#usize 1 rfl
  have h20 := hz 2#usize 2 rfl
  have hget : ∀ (n : Usize) (l : Nat), n.val = l → ∀ hl : l < (part s.val i.val).length,
      Slice.index_usize c n = .ok (part s.val i.val)[l] := fun n l h hl => by
    subst h
    unfold Slice.index_usize
    have : c[n]? = some (part s.val i.val)[n.val] := by
      show c.val[n.val]? = _
      rw [hcv]
      exact List.getElem?_eq_getElem hl
    rw [this]
  -- The result with one part more.
  have hpush : ∃ r1 r2 : alloc.vec.Vec Aeneas.Std.U8, alloc.vec.Vec.push r 47#u8 = .ok r1 ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 r1 c = .ok r2 ∧
      r2.val = withPart r.val (part s.val i.val) := by
    obtain ⟨r1, hr1, hrv⟩ := spec_exists (alloc.vec.Vec.push_spec r 47#u8 (by omega))
    refine ⟨r1, _, hr1, extend_from_slice_u8 r1 c ?_, ?_⟩
    · rw [hrv, hcv, List.length_append, List.length_singleton]
      omega
    · rw [alloc.vec.Vec.from_val, hrv, hcv, withPart, List.append_assoc]
      rfl
  obtain ⟨r1, r2, hr1, hr2, hrv⟩ := hpush
  generalize part s.val i.val = p at *
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd hdd => ⟨r2, hrv, ?_⟩⟩
  · rcases hd with rfl | rfl
    · rw [show partsFrom s r i = _ from hunf]
      simp [h0, h20]
    · rw [show partsFrom s r i = _ from hunf]
      simp [h0, h10, h20, hget 0#usize 0 rfl]
  · subst hd
    rw [show partsFrom s r i = _ from hunf]
    simp [h0, h10, h20, hget 0#usize 0 rfl, hget 1#usize 1 rfl]
  · rw [show partsFrom s r i = _ from hunf]
    match p, hd, hdd with
    | [], hd, _ => exact absurd (.inl rfl) hd
    | [x], hd, _ =>
      have hx : ¬ x = 46#u8 := fun h => hd (.inr (by rw [h]))
      simp [h0, h10, h20, hget 0#usize 0 rfl, hx, hr1, hr2]
    | [x, y], _, hdd =>
      have hx : x = 46#u8 → ¬ y = 46#u8 := fun h h' => hdd (by rw [h, h'])
      by_cases hx1 : x = 46#u8
      · simp [h0, h10, h20, hget 0#usize 0 rfl, hget 1#usize 1 rfl, hx1, hx hx1, hr1, hr2]
      · simp [h0, h10, h20, hget 0#usize 0 rfl, hx1, hr1, hr2]
    | x :: y :: z :: q, _, _ => simp [h0, h10, h20, hr1, hr2]

/-- The end of the path. -/
theorem normal_end (s : Slice Aeneas.Std.U8) (r : alloc.vec.Vec Aeneas.Std.U8) (i : Usize)
    (hi : ¬ i.val < s.val.length) : ∃ r2 : alloc.vec.Vec Aeneas.Std.U8,
      r2.val = (if r.val = [] then [47#u8] else r.val) ∧ partsFrom s r i = .ok (some r2) := by
  have hunf := path_utils.normalize_components_loop.eq_1 s r (Slice.len s) i
  rw [ite_eq_right (show ¬ i < Slice.len s from fun h => hi (by
    have : i.val < (Slice.len s).val := h
    rwa [Loop.slice_len_val] at this))] at hunf
  by_cases h : r.val = []
  · obtain ⟨r1, hr1, hrv⟩ := spec_exists (alloc.vec.Vec.push_spec r 47#u8 (by
      rw [h]
      have := usize_max_ge
      simp only [List.length_nil]
      omega))
    refine ⟨r1, by rw [ite_eq_left h, hrv, h]; rfl, ?_⟩
    rw [show partsFrom s r i = _ from hunf]
    have : alloc.vec.Vec.is_empty r = .ok true := by simp [alloc.vec.Vec.is_empty, h]
    simp [this, hr1]
  · refine ⟨r, by rw [ite_eq_right h], ?_⟩
    rw [show partsFrom s r i = _ from hunf]
    have : alloc.vec.Vec.is_empty r = .ok false := by simp [alloc.vec.Vec.is_empty, h]
    simp [this]

end

/-- `M` with one more block. -/
def withBlock (M : Mem) (blk : Block) : Mem := { M with blocks := M.blocks.push blk }

/-- The way out before the context is made: a copy of the path. -/
theorem St.early {m M : Mem} {k : Nat} {fr : List Slot} {ctx e : Ptr}
    (hS : St (Calm m 4) k fr M) (hc : TallocParent m ctx) {b : Nat} {o : Int}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hr : IsCStr m (.obj b o) y) (hz : ∀ x ∈ y.val, x ≠ ⟨0⟩)
    (hl : y.val.length < allocBound) :
    ∃ r M1 M2, (Talloc.ta_xstrdup ctx (.obj b o)).run M = .ok (r, M1) ∧
      (Mem.popFrame (localsOf m.blocks.size 4)).run M1 = .ok ((), M2) ∧
      GrownWorld m M2 ctx [(e, 4)] ∧ IsCStr M2 r y := by
  have hW := hS.world.still
  have hz1 := hW.size
  have hrun := run_strdup (tallocParent_frame hc hW.old) (region_frame hr hW.old) hz (by omega)
  obtain ⟨M2, hpop, hsz, hget⟩ := run_popFrame
    (withBlock M (strBlock y.val (parentOf ctx))) m.blocks.size 4
  simp only [withBlock, Array.size_push] at hsz
  refine ⟨_, _, M2, hrun, hpop, ⟨by omega, fun i hi => ?_, fun i x h1 hx hlx => ?_⟩, ?_⟩
  · refine ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩
    rw [hget, ite_eq_right (by omega)]
    simp only [withBlock, Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)]
    rw [hW.old i hi, Array.getElem?_eq_getElem hi]
  · rw [hget] at hx
    by_cases h2 : i < m.blocks.size + 4
    · rw [ite_eq_left ⟨h1, h2⟩] at hx
      cases hM : (withBlock M (strBlock y.val (parentOf ctx))).blocks[i]? with
      | none => rw [hM] at hx; cases hx
      | some z =>
        rw [hM] at hx
        cases hx
        cases hlx
    · rw [ite_eq_right (by omega)] at hx
      simp only [withBlock, Array.getElem?_push] at hx
      split at hx
      · cases hx
        exact .inl ⟨rfl, rfl⟩
      · rw [hW.past i x (by omega) hx] at hlx
        cases hlx
  · have h1 : M2.blocks[M.blocks.size]? = some (strBlock y.val (parentOf ctx)) := by
      rw [hget, ite_eq_right (by omega)]
      exact Array.getElem?_push_size
    refine ⟨_, _, _, rfl, h1, rfl, le_refl _, by simp [strBlock], fun i hi => ?_⟩
    rw [Int.toNat_zero, Nat.zero_add]
    simp only [strBlock, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some]

/-- `strcmp (path, "-")`, both sides. -/
theorem dash_cmp {M : Mem} {p q : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8} (hp : IsCStr M p y)
    (hq : Region M q [45#u8, ⟨0⟩]) :
    ∃ v, rmpv_misc.clib.strcmp y (Aeneas.Std.Array.to_slice
      (Aeneas.Std.Array.make 1#usize [45#u8])) = .ok v ∧
      (Libc.strcmp p q).run M = .ok (Tree.cI32 v, M) := by
  refine Tree.strcmp_eq hp ?_
  rw [Aeneas.Std.Array.val_to_slice]
  exact hq

section
open Aeneas.Std rmpv_misc
variable {H : Type}

/-- What the port answers once it has the parts of the whole path `full`. -/
def answer (inst : host.Host H) (h : H) (full : Slice Aeneas.Std.U8) :
    Option (alloc.vec.Vec Aeneas.Std.U8) → Result (alloc.vec.Vec Aeneas.Std.U8 × H)
  | some r => .ok (r, h)
  | none => Aeneas.Std.bind (inst.realpath h full) fun o =>
    match o.1 with
    | none => .ok (⟨full⟩, o.2)
    | some v => .ok (v, o.2)

/-- The port from the whole path on. -/
def wholePath (inst : host.Host H) (h : H) (full : Slice Aeneas.Std.U8) :
    Result (alloc.vec.Vec Aeneas.Std.U8 × H) :=
  Aeneas.Std.bind (partsFrom full (alloc.vec.Vec.new Aeneas.Std.U8) 0#usize) (answer inst h full)

theorem normal_port (inst : host.Host H) (h : H) {s y : Slice Aeneas.Std.U8}
    (hy : bstr.bstr0 s = .ok y) (hz : ∀ x ∈ y.val, x ≠ ⟨0⟩) :
    path_utils.mp_normalize_path inst h s =
      if y.val = [] then .ok (⟨y⟩, h) else
      Aeneas.Std.bind (path_utils.mp_is_url y) fun u => if u = true then .ok (⟨y⟩, h) else
      Aeneas.Std.bind (clib.strcmp y (Array.to_slice (Array.make 1#usize [45#u8]))) fun d =>
      if d = 0#i32 then .ok (⟨y⟩, h) else
      Aeneas.Std.bind (path_utils.mp_path_is_absolute y) fun a =>
      if a = true then wholePath inst h y else
      Aeneas.Std.bind (path_utils.mp_getcwd inst h) fun o =>
      match o.1 with
      | none => .ok (⟨y⟩, o.2)
      | some cwd =>
        Aeneas.Std.bind (path_utils.mp_path_join cwd.slice y) fun j =>
          wholePath inst o.2 j.slice := by
  have hd : ∀ v : alloc.vec.Vec Aeneas.Std.U8, alloc.vec.Vec.deref v = v.slice := fun v =>
    Slice.ext _ _ (Slice.from_val _ _)
  have hans : ∀ (h1 : H) (full : Slice Aeneas.Std.U8), (do
      let o ← path_utils.normalize_components full
      match o with
      | none => do
        let (o1, h2) ← inst.realpath h1 full
        match o1 with
        | none => Result.ok (⟨full⟩, h2)
        | some resolved => Result.ok (resolved, h2)
      | some result => Result.ok (result, h1)) = wholePath inst h1 full := by
    intro h1 full
    unfold wholePath path_utils.normalize_components
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | some r => rfl
    | none =>
      show Aeneas.Std.bind _ _ = Aeneas.Std.bind _ _
      refine congrArg _ (funext fun p => ?_)
      obtain ⟨o1, h2⟩ := p
      cases o1 <;> rfl
  unfold path_utils.mp_normalize_path
  rw [hy, Aeneas.Std.bind_ok]
  simp only [Loop.cstr_at_eq, Aeneas.Std.bind_ok, to_vec_u8, lift, hd]
  have h0 : Loop.cat y.val (0#usize : Usize).val = 0#u8 ↔ y.val = [] := by
    rw [show (0#usize : Usize).val = 0 from rfl]
    cases hv : y.val with
    | nil => simp [Loop.cat]
    | cons x l =>
      have := hz x (by rw [hv]; exact .head _)
      show x = 0#u8 ↔ _
      simp only [reduceCtorEq, iff_false]
      exact this
  by_cases he : y.val = []
  · rw [ite_eq_left he, ite_eq_left (h0.mpr he)]
  rw [ite_eq_right he, ite_eq_right fun h' => he (h0.mp h')]
  refine congrArg _ (funext fun u => ?_)
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine congrArg _ (funext fun d => ?_)
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  refine congrArg _ (funext fun a => ?_)
  refine ite_congr rfl (fun _ => hans h y) fun _ => ?_
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨o, h1⟩ := o
  cases o with
  | none => rfl
  | some cwd =>
    show Aeneas.Std.bind _ _ = Aeneas.Std.bind _ _
    exact congrArg _ (funext fun j : alloc.vec.Vec Aeneas.Std.U8 => hans h1 j.slice)

end

/-! ## Reads of a string -/

/-- `p[i]`, a `char`. -/
theorem char_at {M : Mem} {b : Nat} {o z : Int} {bs : List Aeneas.Std.U8}
    (hr : Region M (.obj b o) bs) {i : Nat} (hi : i < bs.length) (hz : z = i) :
    (Ptr.add (.obj b o) 1 z).run M = .ok (.obj b (o + i), M) ∧
      (Mem.load I8 (.obj b (o + i))).run M = .ok (⟨(bs[i]).bv⟩, M) := by
  subst hz
  obtain ⟨b1, o1, blk, e1, hb, hl, h0, hsz, hd⟩ := id hr
  cases e1
  refine ⟨?_, ?_⟩
  · have := run_add (es := 1) (i := (i : Int)) hb hl (off := o) (by omega) (by omega)
    simpa using this
  · have := s_load_i8_frame hr (fun _ _ => rfl) (o' := o + i) (by omega) (by omega)
    simpa using this

/-- The first byte of a string with its NUL. -/
theorem first_of_empty {l : List Aeneas.Std.U8} (h : ∀ x ∈ l, x ≠ ⟨0⟩)
    (hp : 0 < (l ++ [(⟨0⟩ : Aeneas.Std.U8)]).length) :
    l = [] ↔ ¬ (l ++ [(⟨0⟩ : Aeneas.Std.U8)])[0] ≠ 0#u8 := by
  cases l with
  | nil => exact ⟨fun _ h1 => h1 rfl, fun _ => rfl⟩
  | cons x l =>
    have := h x (.head _)
    simp only [List.cons_append, List.getElem_cons_zero, reduceCtorEq, false_iff, not_not]
    exact this

/-- C's test of a `char` against 0 and against `'.'`. -/
theorem char_zero (x : Aeneas.Std.U8) : ((⟨x.bv⟩ : I8) != 0) = true ↔ x ≠ 0#u8 := by
  obtain ⟨bv⟩ := x
  rw [bne_iff_ne]
  constructor
  · rintro h e
    cases e
    exact h rfl
  · rintro h e
    cases e
    exact h rfl

theorem char_dot (x : Aeneas.Std.U8) :
    (SInt.toS 32 (⟨x.bv⟩ : I8) == (46 : I32)) = true ↔ x = 46#u8 := by
  have key : ∀ bv : BitVec 8, (SInt.toS 32 (⟨bv⟩ : I8) == (46 : I32)) = true ↔ bv = 46#8 := by
    decide +kernel
  obtain ⟨bv⟩ := x
  rw [key]
  constructor
  · rintro rfl
    rfl
  · intro h
    cases h
    rfl

/-- C's test that `strcmp` gives 0. -/
theorem dash_test (d : Aeneas.Std.I32) : (!(Tree.cI32 d != 0)) = true ↔ d = 0#i32 := by
  have h := Tree.cI32_beq_zero d
  rw [show (!(Tree.cI32 d != 0)) = (Tree.cI32 d == 0) by simp [bne], h, decide_eq_true_iff]

theorem bstr0_self {y : Aeneas.Std.Slice Aeneas.Std.U8} (h : ∀ x ∈ y.val, x ≠ ⟨0⟩) :
    rmpv_misc.bstr.bstr0 y = .ok y := by
  obtain ⟨z, hz, hv⟩ := bstr0_ok y
  rw [hz]
  congr 1
  exact Aeneas.Std.Slice.ext _ _ (hv.trans (Regrow.cnt_self h))

/-- A C string the caller holds, after a write of `errno`. -/
theorem cstr_errno {mb mb' : Mem} {e p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr mb p s) (hU : UnchangedIn mb mb' [(e, 4)]) (hw : Host.Writable mb e 4 4)
    (hA : ApartAt e 4 p (s.length + 1)) : IsCStr mb' p s := by
  obtain ⟨b, o, rfl, -⟩ := hw
  refine region_past hU (fun r hr => ?_) h
  obtain rfl := List.mem_singleton.mp hr
  obtain ⟨pb, po, rfl⟩ := region_obj h
  simp only [ApartAt, List.length_append, List.length_singleton] at hA ⊢
  have : s.val.length = s.length := rfl
  omega

theorem writable_errno {mb mb' : Mem} {e : Ptr} (hU : UnchangedIn mb mb' [(e, 4)])
    (hw : Host.Writable mb e 4 4) : Host.Writable mb' e 4 4 := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  exact ⟨b, o, rfl, accessOk_in hU hacc⟩

section
open Aeneas.Std rmpv_misc

/-- The joined path has no NUL, and is no longer than its parts and a `/`. -/
theorem join_text {a b : Slice Aeneas.Std.U8} {v : alloc.vec.Vec Aeneas.Std.U8}
    (h : path_utils.mp_path_join a b = .ok v) :
    (∀ c ∈ v.val, c ≠ ⟨0⟩) ∧ v.val.length ≤ a.val.length + b.val.length + 1 := by
  have hd : ∀ v : alloc.vec.Vec Aeneas.Std.U8, (alloc.vec.Vec.deref v).val = v.val := fun v =>
    Slice.from_val _ _
  unfold path_utils.mp_path_join at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨s', hs', hsv⟩ := Regrow.bstrdup0_ok s
  obtain ⟨t', ht', htv⟩ := Regrow.bstrdup0_ok t
  obtain ⟨x, hx, hxv⟩ := bstr0_ok a
  obtain ⟨z, hz, hzv⟩ := bstr0_ok b
  cases ok_same hs hx
  cases ok_same ht hz
  have hsl : s'.val.length ≤ a.val.length := by
    rw [hsv, hxv]
    exact Nat.le_trans (Loop.cnt_length_le _) (Loop.cnt_length_le _)
  have htl : t'.val.length ≤ b.val.length := by
    rw [htv, hzv]
    exact Nat.le_trans (Loop.cnt_length_le _) (Loop.cnt_length_le _)
  have hs0 : ∀ c ∈ s'.val, c ≠ ⟨0⟩ := by rw [hsv]; exact Regrow.cnt_no_nul _
  have ht0 : ∀ c ∈ t'.val, c ≠ ⟨0⟩ := by rw [htv]; exact Regrow.cnt_no_nul _
  have two : ∀ {l : List Aeneas.Std.U8} {o : alloc.vec.Vec Aeneas.Std.U8} (v : alloc.vec.Vec _),
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o (alloc.vec.Vec.deref t') = .ok v →
      o.val = s'.val ++ l → (∀ c ∈ l, c ≠ (⟨0⟩ : Aeneas.Std.U8)) → l.length ≤ 1 →
      (∀ c ∈ v.val, c ≠ ⟨0⟩) ∧ v.val.length ≤ a.val.length + b.val.length + 1 := by
    intro l o v hv ho hl0 hl
    have hvv : v.val = o.val ++ t'.val := by
      unfold alloc.vec.Vec.extend_from_slice at hv
      split at hv
      · simp only [list_clone_u8, result_bind_ok] at hv
        cases Result.ok_injective hv
        simp [hd]
      · exact absurd hv fail_not_ok
    rw [hvv, ho]
    refine ⟨fun c hc => ?_, by simp only [List.length_append]; omega⟩
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hs0 c hc
    · exact hl0 c hc
    · exact ht0 c hc
  have one : (∀ c ∈ s'.val, c ≠ ⟨0⟩) ∧ s'.val.length ≤ a.val.length + b.val.length + 1 :=
    ⟨hs0, by omega⟩
  have one' : (∀ c ∈ t'.val, c ≠ ⟨0⟩) ∧ t'.val.length ≤ a.val.length + b.val.length + 1 :=
    ⟨ht0, by omega⟩
  unfold path_utils.mp_path_join_bstr at h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · cases ok_same ht' h
    exact one'
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · cases ok_same hs' h
    exact one
  obtain ⟨b3, -, h⟩ := bind_eq_ok h
  split at h
  · cases ok_same ht' h
    exact one'
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases ok_same hs' ho
  split at h
  · obtain ⟨w, hw, h⟩ := bind_eq_ok h
    cases ok_same ht' hw
    exact two (l := []) v h (List.append_nil _).symm (by simp) (by simp)
  · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    cases ok_same ht' hw
    have hov : o1.val = s'.val ++ [47#u8] := by
      unfold alloc.vec.Vec.push at ho1
      simp only at ho1
      split at ho1
      · cases Result.ok_injective ho1
        rw [alloc.vec.Vec.from_val, List.concat_eq_append]
      · exact absurd ho1 fail_not_ok
    exact two (l := [47#u8]) v h hov (by decide) (by simp)

end

theorem readOnly_errno {mb mb' : Mem} {e p : Ptr} {bs : List Aeneas.Std.U8}
    (h : ReadOnlyAt mb p bs) (hU : UnchangedIn mb mb' [(e, 4)]) (hw : Host.Writable mb e 4 4) :
    ReadOnlyAt mb' p bs := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  refine h.past hU fun r hr => ?_
  obtain rfl := List.mem_singleton.mp hr
  obtain ⟨blk, hb, hro⟩ := accessOk_writable hacc
  exact ⟨b, o, blk, rfl, hb, hro⟩

theorem statics_errno {init : Achates.M Unit} {m mb : Mem} {e : Ptr} (h : StaticsReady init m)
    (hU : UnchangedIn m mb [(e, 4)]) (hn : NotStatic init e) : StaticsReady init mb := by
  refine grownWorld_statics (ctx := .null) (rs := [(e, 4)]) ⟨hU.1, hU.2.1, fun i blk hi hb hl => ?_⟩
    h fun r hr => ?_
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [hU.2.2 i hlt hi] at hl
    cases hl
  · obtain rfl := List.mem_singleton.mp hr
    exact hn

/-! ## The script -/

set_option hygiene false in
/-- The way out before the context is made. -/
macro "normal_early " hcx:ident : tactic => `(tactic| (
  obtain ⟨r1, M1, M2, hr1, hpop, hG, hC⟩ := hS.early (e := p_errno) $hcx hfp hy0 hsm
  refine Equiv.Sim.assoc (Equiv.Sim.step hr1 ?_)
  sim_norm
  exact Equiv.Sim.leaf ⟨_, rfl, M2, hpop, hG, hC⟩))

set_option hygiene false in
/-- The end of the function, the answer at the block `rb`: `hr` says that it
is there and `hpar` that it is under the caller's parent. -/
macro "normal_finish " hp:ident hcx:ident hrb:term:max hr:term:max hpar:term:max : tactic => `(tactic| (
  obtain ⟨M1, M2, hfree, hlast, hpop, hG, hC⟩ := (hS.facts_out rfl rfl).kids_finish rfl rfl $hp $hcx rfl $hrb $hr $hpar
  sim_lines
  refine Equiv.Sim.step hfree ?_
  refine Equiv.Sim.tail (Equiv.Sim.step hlast (Equiv.Sim.leaf ⟨_, rfl, M2, hpop, hG, hC⟩))))

end Equiv
