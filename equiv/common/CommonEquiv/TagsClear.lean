import CommonEquiv.Tags
import Equiv.Freed

/-!
# A map made empty

`mp_tags_clear` zeroes the struct and then frees all that is under it. The
theorem needs that only the map's own parts are (`Full`), for
`talloc_free_children` frees any other allocation there too.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonTags

/-- No live allocation is under a part of the map but the map's own. -/
def Full (m : Mem) (ρ : Nat → Option Role) : Prop :=
  ∀ (i : Nat) (blk : Block) (p : Nat), m.blocks[i]? = some blk → blk.live = true → blk.parent = some p →
    ρ p ≠ none → ρ i ≠ none

/-- The map changed to `v`, and both arrays are NULL. -/
def Cleared (m : Mem) (ρ : Nat → Option Role) (t : Nat) (v : rmpv_common.tags.MpTags) (M : Mem) : Prop :=
  Changed m ρ t v M ∧ ∀ s, FieldIs M (.obj t 0) (off s) Ptr .null

/-- The bytes of a `struct mp_tags` with both pointers NULL and no entry;
its last four are padding. -/
def Zeroed (d : Array MByte) : Prop := d.size = 24 ∧ d.extract 0 20 = Array.replicate 20 (.byte 0)

theorem Zeroed.part {d : Array MByte} (h : Zeroed d) {k n : Nat} (hk : k + n ≤ 20) :
    d.extract k (k + n) = Array.replicate n (.byte 0) := by
  have e := congrArg (fun x => Array.extract x k (k + n)) h.2
  simp only [Array.extract_extract, Array.extract_replicate] at e
  rw [show min (0 + (k + n)) 20 = k + n by omega, Nat.zero_add] at e
  rw [e]
  congr 1
  omega

section
variable {W : Mem → Prop} {k j : Nat} {fr : List Slot} {M : Mem}

/-- `(struct mp_tags){0}` built in a local and read. -/
theorem zeroed_local (hS : St W k fr M) (hj : fr[j]? = some (rawS 24 8)) :
    ∃ M1 M2 M3 : Mem, ∃ v : Agg, Zeroed v.bytes ∧
      (Mem.store (.obj (k + j) 0) Ptr.null).run M = .ok ((), M1) ∧
      (Ptr.add (.obj (k + j) 0) 1 8).run M1 = .ok (.obj (k + j) 8, M1) ∧
      (Mem.zero (.obj (k + j) 8) 8).run M1 = .ok ((), M2) ∧
      (Ptr.add (.obj (k + j) 0) 1 16).run M2 = .ok (.obj (k + j) 16, M2) ∧
      (Mem.zero (.obj (k + j) 16) 4).run M2 = .ok ((), M3) ∧
      (Mem.loadAgg (.obj (k + j) 0) 24 8).run M3 = .ok (v, M3) ∧ St W k (fr.set j (rawS 24 8)) M3 := by
  have hlt : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have hw : ∀ (d : Array MByte) (o n : Nat), o ≤ 20 → d.extract 0 o = Array.replicate o (.byte 0) → d.size = 24 →
      n ≤ 20 - o → (write d o (Array.replicate n (.byte 0))).extract 0 (o + n) = Array.replicate (o + n) (.byte 0) := by
    intro d o n ho hd hs hn
    apply Array.ext_getElem?
    intro i
    have hi := congrArg (fun x : Array MByte => x[i]?) hd
    have e1 : min o d.size = o := by omega
    have e2 : min (o + n) (write d o (Array.replicate n (.byte 0))).size = o + n := by rw [Loop.size_write]; omega
    simp only [Array.getElem?_extract, Array.getElem?_replicate, Nat.sub_zero, Nat.zero_add, e1, e2] at hi ⊢
    rw [Loop.write_get]
    by_cases h1 : i < o
    · rw [ite_eq_left h1, ite_eq_left h1] at hi
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hi]
    · by_cases h2 : i < o + n
      · rw [ite_eq_left h2, ite_eq_left (by rw [Array.size_replicate]; omega), ite_eq_left h2, Array.getElem?_replicate,
          ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right h2]
  obtain ⟨M1, h1, hS1⟩ := hS.store (Q' := fun d => d.extract 0 8 = Array.replicate 8 (.byte 0)) hj (off := 0)
    (bs := CVal.encode Ptr.null) (a := 8) (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)
    (fun d hd _ => hw d 0 8 (by omega) (by simp) hd (by omega))
  obtain ⟨M2, h2, hS2⟩ := hS1.store (Q' := fun d => d.extract 0 16 = Array.replicate 16 (.byte 0))
    (j := j) (by rw [List.getElem?_set_self hlt]) (off := 8) (bs := Array.replicate 8 (.byte 0)) (a := 1) (by decide)
    (by simp) (Or.inl (le_refl _)) (fun d hd h => hw d 8 8 (by omega) h hd (by omega))
  obtain ⟨M3, h3, hS3⟩ := hS2.store (Q' := fun d => d.extract 0 20 = Array.replicate 20 (.byte 0))
    (j := j) (by rw [List.set_set, List.getElem?_set_self hlt]) (off := 16) (bs := Array.replicate 4 (.byte 0)) (a := 1) (by decide)
    (by simp) (Or.inl (le_refl _)) (fun d hd h => hw d 16 4 (by omega) h hd (by omega))
  rw [List.set_set, List.set_set] at hS3
  have hj3 : (fr.set j (slotS 24 8 fun d => d.extract 0 20 = Array.replicate 20 (.byte 0)))[j]? = some _ :=
    List.getElem?_set_self hlt
  obtain ⟨blk1, b1, l1, -, -, s1, -⟩ := hS1.slots _ _ (List.getElem?_set_self hlt)
  obtain ⟨blk2, b2, l2, -, -, s2, -⟩ := hS2.slots j _ (by rw [List.set_set, List.getElem?_set_self hlt])
  obtain ⟨blk, hb, -, -, -, hsz, hz⟩ := hS3.slots _ _ hj3
  refine ⟨M1, M2, M3, ⟨blk.data⟩, ⟨hsz, hz⟩, h1, ?_, h2, ?_, h3, ?_, ?_⟩
  · rw [run_add b1 l1 (by omega) (by omega)]
    rfl
  · rw [run_add b2 l2 (by omega) (by omega)]
    rfl
  · rw [s_loadAgg (hS3.access hj3 (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)), blockOf_eq hb]
    rw [show blk.data.extract (0 : Int).toNat ((0 : Int).toNat + 24) = blk.data from extract_all _ _ hsz]
  · have := hS3.forget hj3
    rwa [List.set_set] at this
end

section
variable {m M : Mem} {ρ : Nat → Option Role} {n t : Nat} {q : I32} {xs : Bool → List (Option Str)} {v : Agg}

/-- The struct zeroed and all under it freed. -/
theorem clear_run (hW : Pristine m n M) (hP : ParentsIn M) (hT : TagsAt ρ m t q xs) (hF : Full m ρ)
    (hv : Zeroed v.bytes) : ∃ M1 M2 : Mem, (Mem.storeAgg (.obj t 0) v 8).run M = .ok ((), M1) ∧
      (Talloc.ta_free_children (.obj t 0)).run M1 = .ok ((), M2) ∧
      Owns m ρ [] n t (count []) (lists [] []) M2 ∧ (∀ s, FieldIs M2 (.obj t 0) (off s) Ptr .null) ∧
      ∀ j, j < n → M2.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  have hlt : ∀ i r, ρ i = some r → i < m.blocks.size := fun i r h => (hT.own i r h).lt
  have hto := (hT.own t _ hT.root).same (hW.old t (hlt t _ hT.root))
  have hroom : 24 ≤ (blockOf M t).data.size := by rw [blockOf_local (hW.old t (hlt t _ hT.root))]; exact hT.room
  obtain ⟨blk, hb, hl, hk, hro, hal, hdt⟩ := id hto
  rw [blockOf_eq hb] at hroom
  have hother : ∀ j, j ≠ t → (wr M t 0 v.bytes).blocks[j]? = M.blocks[j]? := fun j hj => Tree.wr_other M _ _ hj
  have ht1 : (wr M t 0 v.bytes).blocks[t]? = some { blk with data := write blk.data 0 v.bytes } := by
    rw [wr_getElem?, ite_eq_left ⟨by omega, rfl⟩, hb]
    rfl
  have hrun1 : (Mem.storeAgg (.obj t 0) v 8).run M = .ok ((), wr M t 0 v.bytes) := by
    have a := hto.access (k := 0) (n := 24) (al := 8) (by rw [blockOf_eq hb]; omega) (.inr (by omega)) true
    unfold Mem.storeAgg wr
    rw [s_storeBytes (by rw [hv.1]; exact a), ite_eq_left (by omega)]
  have hlt1 : t < (wr M t 0 v.bytes).blocks.size := (Array.getElem?_eq_some_iff.mp ht1).1
  have hin : ∀ i, InTree (wr M t 0 v.bytes) t i → ρ i ≠ none := by
    intro i hi
    induction hi with
    | root => rw [hT.root]; simp
    | @child i p blk' hb' hl' _ hp' _ ih =>
      obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hb'
      by_cases e : i < m.blocks.size
      · exact hF i blk0 p ((hW.old i e).symm.trans g1) (g2 ▸ hl') (g3 ▸ hp') ih
      · rw [g3, hW.bare i blk0 (by omega) g1] at hp'
        cases hp'
  have hout : ∀ i b', ρ i ≠ none → (wr M t 0 v.bytes).blocks[i]? = some b' → b'.live = true →
      InTree (wr M t 0 v.bytes) t i := by
    intro i b' hi hb' hl'
    by_cases e : i = t
    · rw [e]; exact .root
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hi
      have hm := (hW.old i (hlt i r hr)).symm.trans ((hother i e).symm.trans hb')
      obtain ⟨b0, k0, -, k1, -⟩ := hT.own i r hr
      rw [hm] at k0
      cases k0
      exact .child hb' hl' k1 (hT.up i _ r hr e hm) .root
  have hmem : ∀ i, i ∈ (Talloc.descendants (wr M t 0 v.bytes) t).filter (· != t) ↔
      InTree (wr M t 0 v.bytes) t i ∧ i ≠ t := fun i => by
    rw [List.mem_filter, mem_descendants hlt1]
    simp
  let M2 := killAll (wr M t 0 v.bytes) ((Talloc.descendants (wr M t 0 v.bytes) t).filter (· != t))
  have hrun2 : (Talloc.ta_free_children (.obj t 0)).run (wr M t 0 v.bytes) = .ok ((), M2) := by
    unfold Talloc.ta_free_children
    have hpar : TallocParent (wr M t 0 v.bytes) (.obj t 0) := .inr ⟨t, _, rfl, ht1, hl, hk⟩
    simp only [StateT.run_bind, run_block hpar, except_bind_ok, parentOf, StateT.run_get, except_pure]
    refine run_freeBlocks _ fun i hi b' hb' => ?_
    obtain ⟨h1, h2⟩ := (hmem i).mp hi
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp (hin i h1)
    obtain ⟨b0, k0, -, -, -, -, k1⟩ := hT.own i r hr
    rw [hother i h2, hW.old i (hlt i r hr), k0] at hb'
    cases hb'
    exact k1
  have hkeep : ∀ i, ρ i = none ∨ i = t → M2.blocks[i]? = (wr M t 0 v.bytes).blocks[i]? := fun i hi => by
    show (killAll _ _).blocks[i]? = _
    rw [killAll_get, ite_eq_right fun h => ?_]
    obtain ⟨h1, h2⟩ := (hmem i).mp h
    exact hi.elim (hin i h1) h2
  have hlive : ∀ i b', M2.blocks[i]? = some b' → b'.live = true → (ρ i = none ∨ i = t) := fun i b' hb' hl' => by
    by_contra e
    obtain ⟨e1, e2⟩ := not_or.mp e
    have hb1 : (killAll (wr M t 0 v.bytes) _).blocks[i]? = some b' := hb'
    rw [killAll_get] at hb1
    split at hb1
    · cases h0 : (wr M t 0 v.bytes).blocks[i]? with
      | none => rw [h0] at hb1; cases hb1
      | some b0 =>
        rw [h0] at hb1
        cases hb1
        cases hl'
    · rename_i h
      exact h ((hmem i).mpr ⟨hout i b' e1 hb1 hl', e2⟩)
  have ht2 := (hkeep t (.inr rfl)).trans ht1
  have hsz : M2.blocks.size = M.blocks.size := by
    show (killAll _ _).blocks.size = _
    rw [killAll_size, wr_size]
  have hfield : ∀ {α : Type} [CVal α] (k : Nat) (x : α), k + CVal.size α ≤ 20 →
      (k % CVal.align α = 0 ∧ 16 % CVal.align α = 0) →
      CVal.decode (α := α) (Array.replicate (CVal.size α) (.byte 0)) = .ok x → FieldIs M2 (.obj t 0) (k : Int) α x := by
    intro α _ k x h1 h2 h3
    refine Tree.fieldIs_blk.mpr ⟨_, ht2, hl, by omega, ?_, .inr ?_, ?_⟩
    · show _ ≤ ((write blk.data _ _).size : Int)
      rw [Loop.size_write]
      omega
    · show _ ∧ blk.align % _ = 0
      rw [hal, show ((0 : Int) + (k : Int)).toNat = k by omega]
      exact h2
    · show CVal.decode ((write blk.data 0 v.bytes).extract _ _) = _
      rw [show ((0 : Int) + (k : Int)).toNat = k by omega,
        extract_write_in _ _ _ _ _ (by omega) (by rw [hv.1]; omega) (by omega), Nat.sub_zero, Nat.sub_zero,
        hv.part h1]
      exact h3
  have hnull : ∀ s, FieldIs M2 (.obj t 0) (off s) Ptr .null := fun s =>
    hfield (off s) Ptr.null (by cases s <;> decide) (by cases s <;> decide) rfl
  refine ⟨_, M2, hrun1, hrun2, ⟨fun j => if j = t then some .root else none, by rw [hsz, hW.size], fun j hj h0 => ?_,
    fun j hj hne e => ?_, fun j hj => ite_eq_right ?_, fun j b' hj hb' hl' => ?_,
    parentsIn_iff.mpr fun j b' p hj hl' hp => ?_, ⟨fun j r hj => ?_, fun j b' p r g1 g2 g3 g4 => ?_, ite_eq_left rfl, ?_,
      hfield 16 (count []) (by decide) (by decide) rfl, fun s => .inl ⟨by cases s <;> rfl, hnull s, fun j hj => ?_⟩,
      fun j b' r g1 g2 _ => by simp [g2] at g1⟩, fun b' b0 g1 g2 => ?_⟩, hnull, fun j hj => ?_⟩
  · have hjt : j ≠ t := fun e => by rw [e, hT.root] at h0; cases h0
    exact (hkeep j (.inl h0)).trans ((hother j hjt).trans (hW.old j hj))
  · have : j = t := by
      by_contra e'
      exact hne (ite_eq_right e')
    rw [this, hT.root] at e
    cases e
  · have := hlt t _ hT.root
    omega
  · left
    rcases hj with hj | hj
    · have := (Array.getElem?_eq_some_iff.mp hb').1
      rw [hsz, hW.size] at this
      omega
    · beta_reduce
      rw [ite_eq_left ((hlive j b' hb' hl').resolve_left hj)]
      simp
  · obtain ⟨b0, g1, g2, g3⟩ := wr_inv ((hkeep j (hlive j b' hj hl')).symm.trans hj)
    rw [hsz]
    exact parentsIn_iff.mp hP j b0 p g1 (g2 ▸ hl') (g3 ▸ hp)
  · split at hj
    · rename_i e
      rw [e]
      exact ⟨_, ht2, hl, hk, hro, hal, hdt⟩
    · cases hj
  · split at g4
    · cases g4; rfl
    · cases g4
  · rw [blockOf_eq ht2]
    show 24 ≤ (write blk.data _ _).size
    rw [Loop.size_write]
    exact hroom
  · beta_reduce at hj
    split at hj <;> cases hj
  · rw [ht2] at g1
    cases g1
    rw [hW.old t (hlt t _ hT.root), g2] at hb
    cases hb
    rfl
  · have h0 : ρ (m.blocks.size + j) = none := by
      cases e : ρ (m.blocks.size + j) with
      | none => rfl
      | some r => have := hlt _ r e; omega
    have hjt : m.blocks.size + j ≠ t := by have := hlt t _ hT.root; omega
    exact (hkeep _ (.inl h0)).trans (hother _ hjt)
end

/-- The end of `mp_tags_clear`. -/
theorem left_cleared {m M : Mem} {ρ : Nat → Option Role} {t n : Nat} {fr : List Slot} {ps : List Ptr} {u : Unit}
    {y : rmpv_common.tags.MpTags}
    (hS : St (Owns m ρ [] n t (count y.keys.val) (lists y.keys.val y.values.val)) m.blocks.size fr M)
    (hlen : y.values.val.length = y.keys.val.length) (ht : t < m.blocks.size)
    (hN : ∀ s, FieldIs M (.obj t 0) (off s) Ptr .null) (hps : ps = localsOf m.blocks.size n) :
    Left ps (fun _ m' y => Cleared m ρ t y m') u M (.ok y) := by
  obtain ⟨y', hy, M1, h1, h2⟩ := hS.left_owned (R := fun _ M' y => Changed m ρ t y M') (a := u) hps rfl
    fun M' h => ⟨hlen, h⟩
  cases Aeneas.Std.Result.ok_injective hy
  obtain ⟨M2, h3, -, hget⟩ := run_popFrame M m.blocks.size n
  subst hps
  rw [h3] at h1
  cases h1
  exact ⟨y, rfl, _, h3, h2, fun s => Tree.fieldIs_local ((hget t).trans (ite_eq_right (by omega))) (hN s)⟩

end Equiv.CommonTags
