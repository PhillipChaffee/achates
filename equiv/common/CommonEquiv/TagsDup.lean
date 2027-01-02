import CommonEquiv.TagsReplace
import Equiv.AllocStruct

/-!
# A map made by a function

`mp_tags_dup` allocates a zeroed struct (`new_map`) and fills it. `Made`
is what its caller gets.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonTags

/-- `m'` is `m` after a call that made the map `v` at `r`, under the block
`par`: no block of `m` changed, and every live block made since is a part of
the map. -/
def Made (m m' : Mem) (par : Option Nat) (r : Ptr) (v : rmpv_common.tags.MpTags) : Prop :=
  ∃ t ρ, r = .obj t 0 ∧ Holds m' ρ t v ∧ m.blocks.size ≤ m'.blocks.size ∧
    (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧
    (∀ i, ρ i ≠ none → m.blocks.size ≤ i) ∧
    (∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true → ρ i ≠ none) ∧
    ∀ blk, m'.blocks[t]? = some blk → blk.parent = par

section
variable {m M : Mem} {ρ : Nat → Option Role} {t : Nat} {v : rmpv_common.tags.MpTags}

/-- The one part of a map just made. -/
def sole (t : Nat) : Nat → Option Role := fun i => if i = t then some .root else none

/-- The parents of `m` are blocks still once one more is made. -/
theorem parents_push {blk : Block} (hp : ParentsIn m) (hb : ∀ p, blk.parent = some p → p < m.blocks.size) :
    ParentsIn { m with blocks := m.blocks.push blk } := by
  refine parentsIn_iff.mpr fun i b p h1 h2 h3 => ?_
  show p < (m.blocks.push blk).size
  rw [Array.size_push]
  have h1 : (m.blocks.push blk)[i]? = some b := h1
  rw [Array.getElem?_push] at h1
  split at h1
  · cases h1
    have := hb p h3
    omega
  · have := parentsIn_iff.mp hp i b p h1 h2 h3
    omega

/-- A zeroed struct just allocated is a map without tags. -/
theorem new_map (hp : ParentsIn m) {blk : Block} (hb : ∀ p, blk.parent = some p → p < m.blocks.size)
    (hk : blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.dtor = none)
    (hd : blk.data = Array.replicate 24 (.byte 0)) :
    Holds { m with blocks := m.blocks.push blk } (sole m.blocks.size) m.blocks.size
      { keys := Aeneas.Std.alloc.vec.Vec.new _, values := Aeneas.Std.alloc.vec.Vec.new _ } ∧
    Full { m with blocks := m.blocks.push blk } (sole m.blocks.size) := by
  have hself : ({ m with blocks := m.blocks.push blk } : Mem).blocks[m.blocks.size]? = some blk :=
    Array.getElem?_push_size
  have hroot : ∀ {i r}, sole m.blocks.size i = some r → i = m.blocks.size ∧ r = .root := fun {i r} h => by
    unfold sole at h
    split at h
    · rename_i e; cases h; exact ⟨e, rfl⟩
    · cases h
  have hnone : ∀ (i : Nat) (b : Block), ({ m with blocks := m.blocks.push blk } : Mem).blocks[i]? = some b →
      b.live = true → b.parent ≠ some m.blocks.size := fun i b h1 h2 h3 => by
    have h1 : (m.blocks.push blk)[i]? = some b := h1
    rw [Array.getElem?_push] at h1
    split at h1
    · cases h1
      exact absurd (hb _ h3) (Nat.lt_irrefl _)
    · exact absurd (parentsIn_iff.mp hp i b _ h1 h2 h3) (Nat.lt_irrefl _)
  have hfield : ∀ {α : Type} [CVal α] (k : Nat) (x : α), k + CVal.size α ≤ 24 →
      (k % CVal.align α = 0 ∧ 16 % CVal.align α = 0) →
      CVal.decode (α := α) (Array.replicate (CVal.size α) (.byte 0)) = .ok x →
      FieldIs { m with blocks := m.blocks.push blk } (.obj m.blocks.size 0) (k : Int) α x := by
    intro α _ k x h1 h2 h3
    refine Tree.fieldIs_pushed_zero m blk (k : Int) x rfl hk.1 (by omega)
      (by rw [hd, Array.size_replicate]; omega) (.inr (by rw [hk.2.2.2.1]; exact h2)) ?_
    rw [hd, Array.extract_replicate, show min ((k : Int).toNat + CVal.size α) 24 - (k : Int).toNat = CVal.size α by omega]
    exact h3
  refine ⟨⟨rfl, ⟨fun i r hi => ?_, fun i b p r h1 h2 h3 h4 => ?_, ite_eq_left rfl, ?_, hfield 16 _ (by decide) (by decide) rfl,
    fun s => .inl ⟨by cases s <;> rfl, hfield (off s) _ (by cases s <;> decide) (by cases s <;> decide) rfl, fun i hi => ?_⟩,
    fun i b r h1 h2 _ => absurd (hroot h1).1 h2⟩⟩, fun i b p h1 h2 h3 h4 => ?_⟩
  · rw [(hroot hi).1]
    exact ⟨blk, hself, hk⟩
  · exact (hroot h4).2
  · rw [blockOf_eq hself, hd, Array.size_replicate]
  · cases (hroot hi).2
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp h4
    rw [(hroot hr).1] at h3
    exact absurd h3 (hnone i b h1 h2)

/-- The map of a caller once a block is made under none of its parts but
the struct. -/
theorem Holds.pushed (h : Holds m ρ t v) {blk : Block}
    (hb : ∀ p, blk.live = true → blk.parent = some p → ρ p = none ∨ ρ p = some .root) :
    Holds { m with blocks := m.blocks.push blk } ρ t v := by
  have hold : ∀ i, i < m.blocks.size → (m.blocks.push blk)[i]? = m.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  refine ⟨h.1, h.2.keep (fun i hi => hold i (TagsAt.lt h.2 hi)) fun i b p h1 h2 h3 => ?_⟩
  have h1 : (m.blocks.push blk)[i]? = some b := h1
  rw [Array.getElem?_push] at h1
  split at h1
  · cases h1
    exact hb p h2 h3
  · exact h.2.kids' i b p h1 h2 h3

/-- The new struct once it is filled is the map the function made. -/
theorem Changed.made {blk : Block} (h : Changed { m with blocks := m.blocks.push blk } (sole m.blocks.size) m.blocks.size v M) :
    Made m M blk.parent (.obj m.blocks.size 0) v := by
  obtain ⟨hv, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [Array.size_push] at h1 h2 h3 h5
  have hs : ∀ i, i < m.blocks.size → sole m.blocks.size i = none := fun i hi => ite_eq_right (by omega)
  refine ⟨_, ρ', rfl, ⟨hv, h7⟩, by omega, fun i hi => (h2 i (by omega) (hs i hi)).trans ?_, fun i hi => ?_,
    fun i b hi hb hl => ?_, fun b hb => h8 b blk hb Array.getElem?_push_size⟩
  · show (m.blocks.push blk)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · by_contra e
    exact h3 i (by omega) hi (hs i (by omega))
  · refine (h5 i b ?_ hb hl).resolve_right (by simp)
    by_cases e : i = m.blocks.size
    · exact .inr (by unfold sole; rw [ite_eq_left e]; simp)
    · exact .inl (by omega)
end

end Equiv.CommonTags
