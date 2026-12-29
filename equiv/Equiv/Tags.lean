import Equiv.RingSteps
import Equiv.Regrow
import Equiv.TreeSetStr
import Equiv.SimKept

/-!
# A map of names to strings that owns its strings

`common/tags.c`'s `struct mp_tags` holds two talloc arrays of C strings,
the names and the values, and their count. Each string and each array is a
talloc allocation of its own. A setter frees the value it replaces, and
grows both arrays by one for a name it does not find.

* `Role`: what a block is to such a map: the struct, one of its arrays, a
  string of one of them. A map of blocks to roles (`ρ`) says at once which
  blocks the map owns and that no two of its parts share a block.
* `TagsAt ρ M t q xs`: the struct in block `t` of `M` counts `q`, and its
  arrays hold `xs`; `none` in a list is a slot that holds nothing yet.
* `Owns m ρ₀ E n t q xs M`: `M` is the memory `m` after steps that changed
  only the blocks with a role in `ρ₀`, with `n` locals after those of `m`;
  every other live block made since is a part of the map.
-/

open Achates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Tags

/-- A string of the port. -/
abbrev Str := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- What a block is to a map: its struct, the array of names (`false`) or
of values (`true`), or the string at a place of one of them. -/
inductive Role where
  | root
  | arr (s : Bool)
  | str (s : Bool) (i : Nat)
  deriving DecidableEq

/-- The byte of the struct at which an array's pointer is. -/
def off (s : Bool) : Nat := if s then 8 else 0

/-- A live talloc allocation with no destructor. -/
def Own (M : Mem) (b : Nat) : Prop :=
  ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧
    blk.align = 16 ∧ blk.dtor = none

/-- The array of names or of values of the struct in block `t`: NULL with
no place, or a block with room for each place, where the place of a string
points to the start of the string's own block. -/
def ArrAt (ρ : Nat → Option Role) (M : Mem) (t : Nat) (s : Bool) (xs : List (Option Str)) : Prop :=
  (xs = [] ∧ FieldIs M (.obj t 0) (off s) Ptr .null ∧ ∀ i, ρ i ≠ some (.arr s)) ∨
  ∃ b, (ρ b = some (.arr s) ∧ ∀ i, ρ i = some (.arr s) → i = b) ∧ FieldIs M (.obj t 0) (off s) Ptr (.obj b 0) ∧
    8 * xs.length ≤ (blockOf M b).data.size ∧
    ∀ i x, xs[i]? = some (some x) → ∃ c, ρ c = some (.str s i) ∧
      FieldIs M (.obj b 0) ((8 * i : Nat) : Int) Ptr (.obj c 0) ∧ IsCStr M (.obj c 0) x.slice

/-- The struct in block `t`, with the count `q` and the arrays `xs false`
of names and `xs true` of values. Every part is a live talloc allocation,
the others are under the struct, and none but the struct has another live
allocation under it. -/
structure TagsAt (ρ : Nat → Option Role) (M : Mem) (t : Nat) (q : I32)
    (xs : Bool → List (Option Str)) : Prop where
  own : ∀ i r, ρ i = some r → Own M i
  kids : ∀ (i : Nat) (blk : Block) (p : Nat) (r : Role), M.blocks[i]? = some blk → blk.live = true → blk.parent = some p →
    ρ p = some r → r = .root
  root : ρ t = some .root
  room : 24 ≤ (blockOf M t).data.size
  num : FieldIs M (.obj t 0) 16 I32 q
  arr : ∀ s, ArrAt ρ M t s (xs s)
  up : ∀ (i : Nat) (blk : Block) (r : Role), ρ i = some r → i ≠ t → M.blocks[i]? = some blk →
    blk.parent = some t

/-- `M` is `m` after a function with `n` locals changed no block but the
parts that a map had (`ρ₀`), the map is `xs` now, and every live block made
since, but the locals and those of `E`, is a part of it, as is every block
that was one and is still live. The struct's own parent is as it was. -/
def Owns (m : Mem) (ρ₀ : Nat → Option Role) (E : List Nat) (n t : Nat) (q : I32) (xs : Bool → List (Option Str))
    (M : Mem) : Prop :=
  ∃ ρ, m.blocks.size + n ≤ M.blocks.size ∧
    (∀ i, i < m.blocks.size → ρ₀ i = none → M.blocks[i]? = m.blocks[i]?) ∧
    (∀ i, i < m.blocks.size → ρ i ≠ none → ρ₀ i ≠ none) ∧
    (∀ j, j < n → ρ (m.blocks.size + j) = none) ∧
    (∀ (i : Nat) (blk : Block), m.blocks.size + n ≤ i ∨ ρ₀ i ≠ none → M.blocks[i]? = some blk →
      blk.live = true → ρ i ≠ none ∨ i ∈ E) ∧
    ParentsIn M ∧ TagsAt ρ M t q xs ∧
    ∀ blk blk0 : Block, M.blocks[t]? = some blk → m.blocks[t]? = some blk0 → blk.parent = blk0.parent

/-! ## Blocks -/

section
variable {ρ ρ' : Nat → Option Role} {M M' : Mem} {t : Nat} {q : I32} {s : Bool}
  {xs : Bool → List (Option Str)}

theorem Own.lt {b : Nat} (h : Own M b) : b < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem Own.same {b : Nat} (h : Own M b) (he : M'.blocks[b]? = M.blocks[b]?) : Own M' b := by
  obtain ⟨blk, hb, rest⟩ := h
  exact ⟨blk, he.trans hb, rest⟩

theorem Own.talloc {b : Nat} (h : Own M b) : TallocOk M b := by
  obtain ⟨blk, hb, hl, hk, -⟩ := h
  unfold TallocOk
  rw [hb]
  exact ⟨hl, hk⟩

theorem Own.parent {b : Nat} (h : Own M b) : TallocParent M (.obj b 0) := by
  obtain ⟨blk, hb, hl, hk, -⟩ := h
  exact .inr ⟨b, blk, rfl, hb, hl, hk⟩

theorem Own.access {b : Nat} (h : Own M b) {k n al : Nat} (hn : k + n ≤ (blockOf M b).data.size)
    (hal : al ≤ 1 ∨ (k % al = 0 ∧ 16 % al = 0)) (w : Bool) : AccessOk M b (k : Int) n al w := by
  obtain ⟨blk, hb, hl, hk, hro, ha, hd⟩ := h
  rw [blockOf_eq hb] at hn
  unfold AccessOk
  rw [hb]
  refine ⟨hl, by omega, by omega, fun _ => hro, ?_⟩
  rw [ha]
  exact hal

theorem parentsIn_iff {M : Mem} : ParentsIn M ↔ ∀ (i : Nat) (blk : Block) (p : Nat),
    M.blocks[i]? = some blk → blk.live = true → blk.parent = some p → p < M.blocks.size := by
  constructor
  · intro h i blk p hb hl hp
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact h i hi hl p hp
  · exact fun h i hi hl p hp => h i _ p (Array.getElem?_eq_getElem hi) hl hp

/-- An array through steps that keep its blocks and the struct's pointer
to it. -/
theorem ArrAt.keep {l : List (Option Str)} (h : ArrAt ρ M t s l)
    (hf : ∀ p, FieldIs M (.obj t 0) (off s) Ptr p → FieldIs M' (.obj t 0) (off s) Ptr p)
    (hb : ∀ i r, ρ i = some r → (r = .arr s ∨ ∃ j, r = .str s j) →
      M'.blocks[i]? = M.blocks[i]? ∧ ρ' i = some r)
    (hn : ∀ i, ρ' i = some (.arr s) → ρ i = some (.arr s)) : ArrAt ρ' M' t s l := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨b, ⟨h1, h5⟩, h2, h3, h4⟩
  · exact .inl ⟨h0, hf _ h1, fun i hi => h2 i (hn i hi)⟩
  · obtain ⟨e1, e2⟩ := hb b _ h1 (.inl rfl)
    refine .inr ⟨b, ⟨e2, fun i hi => h5 i (hn i hi)⟩, hf _ h2, by rw [blockOf_local e1]; exact h3, fun i x hi => ?_⟩
    obtain ⟨c, g1, g2, g3⟩ := h4 i x hi
    obtain ⟨e3, e4⟩ := hb c _ g1 (.inr ⟨i, rfl⟩)
    exact ⟨c, e4, Tree.fieldIs_local e1 g2, region_at_block e3 g3⟩

/-- A map through steps that keep every block of it. -/
theorem TagsAt.keep (h : TagsAt ρ M t q xs)
    (hb : ∀ i, ρ i ≠ none → M'.blocks[i]? = M.blocks[i]?)
    (hk : ∀ (i : Nat) (blk : Block) (p : Nat), M'.blocks[i]? = some blk → blk.live = true → blk.parent = some p →
      ρ p = none ∨ ρ p = some .root) : TagsAt ρ M' t q xs := by
  have ht := hb t (by rw [h.root]; simp)
  refine ⟨fun i r hi => (h.own i r hi).same (hb i (by rw [hi]; simp)), fun i blk p r h1 h2 h3 h4 => ?_,
    h.root, by rw [blockOf_local ht]; exact h.room, Tree.fieldIs_local ht h.num, fun s =>
    (h.arr s).keep (fun p hp => Tree.fieldIs_local ht hp) (fun i r hi _ => ⟨hb i (by rw [hi]; simp), hi⟩) fun _ hi => hi,
    fun i blk r hi hr hb' => h.up i blk r hi hr ((hb i (by rw [hi]; simp)).symm.trans hb')⟩
  rcases hk i blk p h1 h2 h3 with e | e
  · rw [e] at h4; cases h4
  · rw [e] at h4; cases h4; rfl

theorem TagsAt.kids' (h : TagsAt ρ M t q xs) (i : Nat) (blk : Block) (p : Nat)
    (h1 : M.blocks[i]? = some blk) (h2 : blk.live = true) (h3 : blk.parent = some p) :
    ρ p = none ∨ ρ p = some .root := by
  cases e : ρ p with
  | none => exact .inl rfl
  | some r => rw [h.kids i blk p r h1 h2 h3 e]; exact .inr rfl

end

/-! ## A string freed -/

section
variable {m M : Mem} {ρ₀ : Nat → Option Role} {E : List Nat} {n t : Nat} {q : I32} {s : Bool} {i : Nat}
  {xs : Bool → List (Option Str)} {x : Str}

/-- What a map's lists are with place `i` of the array `s` replaced. -/
def put (xs : Bool → List (Option Str)) (s : Bool) (l : List (Option Str)) :
    Bool → List (Option Str) := fun s' => if s' = s then l else xs s'

@[simp] theorem put_same (l : List (Option Str)) : put xs s l s = l := by simp [put]
theorem put_other {s' : Bool} (l : List (Option Str)) (h : s' ≠ s) : put xs s l s' = xs s' := by
  simp [put, h]

theorem set_none_get {l : List (Option Str)} {i j : Nat} {y : Str}
    (h : (l.set i none)[j]? = some (some y)) : j ≠ i ∧ l[j]? = some (some y) := by
  rw [List.getElem?_set] at h
  split at h
  · split at h <;> cases h
  · exact ⟨by omega, h⟩

/-- `talloc_free` of a string of the map: its block alone ends, and its
place holds nothing. -/
theorem Owns.free (h : Owns m ρ₀ E n t q xs M) (hx : (xs s)[i]? = some (some x)) :
    ∃ b c M', FieldIs M (.obj t 0) (off s) Ptr (.obj b 0) ∧
      FieldIs M (.obj b 0) ((8 * i : Nat) : Int) Ptr (.obj c 0) ∧
      (Talloc.ta_free (.obj c 0)).run M = .ok ((), M') ∧
      Owns m ρ₀ E n t q (put xs s ((xs s).set i none)) M' ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases h7.arr s with ⟨h0, -⟩ | ⟨b, ⟨hb, hb1⟩, hbf, hbs, hall⟩
  · rw [h0] at hx; cases hx
  obtain ⟨c, hc, hcf, hcs⟩ := hall i x hx
  have hown := h7.own c _ hc
  obtain ⟨blk, hcb, hl, hk, hro, hal, hdt⟩ := id hown
  have hget : ∀ j, j ≠ c → ({ M with blocks := M.blocks.modify c kill } : Mem).blocks[j]? =
      M.blocks[j]? := fun j hj => kill_get_ne M (Ne.symm hj)
  have hdead : ∀ (j : Nat) (blk' : Block), ({ M with blocks := M.blocks.modify c kill } : Mem).blocks[j]? = some blk' →
      blk'.live = true → j ≠ c ∧ M.blocks[j]? = some blk' := by
    intro j blk' hj hl'
    by_cases e : j = c
    · subst e
      simp only [Array.getElem?_modify, if_true, hcb, Option.map_some, Option.some.injEq] at hj
      rw [← hj] at hl'
      cases hl'
    · exact ⟨e, (hget j e).symm.trans hj⟩
  have hleaf : TaLeaf M c := by
    refine ⟨by rw [blockOf_eq hcb]; exact hk, by rw [blockOf_eq hcb]; exact hdt, fun j hj hlj _ p hp => ?_⟩
    refine ⟨h6 j hj hlj p hp, fun e => ?_⟩
    subst e
    have := h7.kids j _ p _ (Array.getElem?_eq_getElem hj) hlj hp hc
    cases this
  have hlt := hown.lt
  have hrun := run_ta_free_leaf hleaf hlt (by
    have := Array.getElem?_eq_getElem hlt
    rw [hcb] at this
    rw [← Option.some.inj this]; exact hl)
  have hcn : ∀ j, j < n → m.blocks.size + j ≠ c := fun j hj e => by
    have := h4 j hj
    rw [e, hc] at this; cases this
  refine ⟨b, c, _, hbf, hcf, hrun, ⟨fun j => if j = c then none else ρ j,
    by simpa only [Array.size_modify] using h1, fun j hj h0 => ?_, fun j hj hne => ?_, fun j hj => ?_,
    fun j blk' hj hb' hl' => ?_, parentsIn_iff.mpr fun j blk' p hj hl' hp => ?_, ?_,
    fun blk' blk0 g1 g2 => h8 blk' blk0 ((hget t fun e => by
      have := h7.root; rw [e, hc] at this; cases this).symm.trans g1) g2⟩, fun j hj => hget _ (hcn j hj)⟩
  · refine (hget j fun e => ?_).trans (h2 j hj h0)
    subst e
    exact h3 j hj (by rw [hc]; simp) h0
  · by_cases e : j = c
    · simp [e] at hne
    · simp only [e, if_false] at hne
      exact h3 j hj hne
  · beta_reduce
    split
    · rfl
    · exact h4 j hj
  · obtain ⟨e, hb0⟩ := hdead j blk' hb' hl'
    simp only [e, if_false]
    exact h5 j blk' hj hb0 hl'
  · obtain ⟨-, hb0⟩ := hdead j blk' hj hl'
    simp only [Array.size_modify]
    exact parentsIn_iff.mp h6 j blk' p hb0 hl' hp
  · have ht : t ≠ c := fun e => by have := h7.root; rw [e, hc] at this; cases this
    have hbc : b ≠ c := fun e => by rw [e, hc] at hb; cases hb
    refine ⟨fun j r hj => ?_, fun j blk' p r g1 g2 g3 g4 => ?_, by simp only [ht, if_false]; exact h7.root,
      by rw [blockOf_local (hget t ht)]; exact h7.room, Tree.fieldIs_local (hget t ht) h7.num,
      fun s' => ?_, fun j blk' r g1 g2 g3 => ?_⟩
    rotate_right
    · by_cases e : j = c
      · simp [e] at g1
      · simp only [e, if_false] at g1
        exact h7.up j blk' r g1 g2 ((hget j e).symm.trans g3)
    · by_cases e : j = c
      · simp [e] at hj
      · simp only [e, if_false] at hj
        exact (h7.own j r hj).same (hget j e)
    · obtain ⟨-, hb0⟩ := hdead j blk' g1 g2
      by_cases e : p = c
      · simp [e] at g4
      · simp only [e, if_false] at g4
        exact h7.kids j blk' p r hb0 g2 g3 g4
    · by_cases e : s' = s
      · subst e
        rw [put_same]
        refine .inr ⟨b, ⟨by simp only [hbc, if_false]; exact hb, fun j hj => ?_⟩, Tree.fieldIs_local (hget t ht) hbf,
          by rw [blockOf_local (hget b hbc), List.length_set]; exact hbs, fun j y hy => ?_⟩
        · beta_reduce at hj
          split at hj
          · cases hj
          · exact hb1 j hj
        obtain ⟨hji, hy'⟩ := set_none_get hy
        obtain ⟨c', g1, g2, g3⟩ := hall j y hy'
        have hcc : c' ≠ c := fun e => by
          rw [e, hc] at g1
          simp only [Option.some.injEq, Role.str.injEq, true_and] at g1
          exact hji g1.symm
        exact ⟨c', by simp only [hcc, if_false]; exact g1, Tree.fieldIs_local (hget b hbc) g2,
          region_at_block (hget c' hcc) g3⟩
      · rw [put_other _ e]
        refine (h7.arr s').keep (fun p hp => Tree.fieldIs_local (hget t ht) hp) (fun j r hj hr => ?_)
          fun j hj => by split at hj <;> [cases hj; exact hj]
        have hjc : j ≠ c := fun e' => by
          rw [e', hc] at hj
          cases hj
          rcases hr with hr | ⟨k, hr⟩ <;> cases hr
          exact e rfl
        exact ⟨hget j hjc, by simp only [hjc, if_false]; exact hj⟩
end

/-! ## A string made -/

theorem vec_mk_val {α : Type} (s : Aeneas.Std.Slice α) :
    (⟨s⟩ : Aeneas.Std.alloc.vec.Vec α).val = s.val := rfl

/-- `m'` is `m` after a call that made one allocation, `r`, a talloc block of
its own under the block `par` that holds the bytes of `x` and a NUL. -/
def NewStr (m m' : Mem) (par : Option Nat) (r : Ptr) (x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  ∃ c blk, r = .obj c 0 ∧ m.blocks.size ≤ c ∧ m'.blocks[c]? = some blk ∧
    (blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.dtor = none) ∧
    blk.parent = par ∧ blk.data = (List.map byte (x.val ++ [⟨0⟩])).toArray ∧
    (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧
    ∀ i b', m.blocks.size ≤ i → i ≠ c → m'.blocks[i]? = some b' → b'.live = false

theorem newStr_of_fr {m m' : Mem} {par : Option Nat} {c k : Nat} {L : List Nat}
    {x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hf : CStr.Fr m.blocks m'.blocks k L) (hL : L = [c - m.blocks.size])
    (hr : m.blocks.size ≤ c ∧ ∃ hb : c < m'.blocks.size, ((m'.blocks[c]'hb).live = true ∧
      (m'.blocks[c]'hb).kind = .talloc ∧ (m'.blocks[c]'hb).readonly = false ∧
      (m'.blocks[c]'hb).align = 16 ∧ (m'.blocks[c]'hb).dtor = none) ∧
      (m'.blocks[c]'hb).parent = par ∧
      (m'.blocks[c]'hb).data = (List.map byte (x.val ++ [⟨0⟩])).toArray) :
    NewStr m m' par (.obj c 0) x := by
  obtain ⟨hc, hb, h, hp, hd⟩ := hr
  obtain ⟨hs, hk, hl⟩ := hf
  subst hL
  refine ⟨c, _, rfl, hc, Array.getElem?_eq_getElem hb, h, hp, hd, hk, fun i b' hi hne hb' => ?_⟩
  cases hv : b'.live with
  | false => rfl
  | true =>
    have := hl i hi (by unfold CStr.liveAt; rw [hb']; exact hv)
    simp only [List.mem_singleton] at this
    omega
/-! ## A pointer stored -/

/-- A block through a write. -/
theorem wr_block' (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) {i : Nat} {blk : Block}
    (hb : M.blocks[i]? = some blk) : ∃ blk', (wr M b o bs).blocks[i]? = some blk' ∧
      (blk'.live = blk.live ∧ blk'.kind = blk.kind ∧ blk'.readonly = blk.readonly ∧
        blk'.align = blk.align ∧ blk'.dtor = blk.dtor) ∧ blk'.parent = blk.parent := by
  rw [wr_getElem?, hb]
  split
  · exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨blk, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem wr_inv {M : Mem} {b : Nat} {o : Int} {bs : Array MByte} {i : Nat} {blk' : Block}
    (hb : (wr M b o bs).blocks[i]? = some blk') : ∃ blk, M.blocks[i]? = some blk ∧
      blk'.live = blk.live ∧ blk'.parent = blk.parent := by
  cases hm : M.blocks[i]? with
  | none =>
    rw [wr_getElem?, hm] at hb
    split at hb <;> cases hb
  | some blk =>
    obtain ⟨blk1, h1, h2, h3⟩ := wr_block' M b o bs hm
    rw [hb] at h1
    cases h1
    exact ⟨blk, rfl, h2.1, h3⟩

theorem off_bounds (s : Bool) : off s + 8 ≤ 16 ∧ off s % 8 = 0 := by cases s <;> decide

theorem off_ne {s s' : Bool} (h : s' ≠ s) : off s' + 8 ≤ off s ∨ off s + 8 ≤ off s' := by
  cases s <;> cases s' <;> first | exact absurd rfl h | decide

theorem run_store_ptr {M : Mem} {b k : Nat} (h : Own M b) (hk : k + 8 ≤ (blockOf M b).data.size)
    (ha : k % 8 = 0) (c : Nat) :
    (Mem.store (.obj b (k : Int)) (Ptr.obj c 0)).run M =
      .ok ((), wr M b k (CVal.encode (Ptr.obj c 0))) := by
  have hacc : AccessOk M b (k : Int) (CVal.encode (Ptr.obj c 0)).size 8 true := by
    rw [CStr.size_encode_ptr]
    exact h.access hk (.inr ⟨ha, by decide⟩) true
  rw [CStr.s_store_ptr, s_storeBytes hacc]
  unfold wr
  rw [if_pos (by omega)]

theorem run_store_i32 {M : Mem} {b k : Nat} (h : Own M b) (hk : k + 4 ≤ (blockOf M b).data.size)
    (ha : k % 4 = 0) (v : I32) :
    (Mem.store (.obj b (k : Int)) v).run M = .ok ((), wr M b k (CVal.encode v)) := by
  have hacc : AccessOk M b (k : Int) (CVal.encode v).size (32 / 8) true := by
    rw [CStr.size_encode_sint]
    exact h.access hk (.inr ⟨ha, by decide⟩) true
  rw [CStr.s_store_sint, s_storeBytes hacc]
  unfold wr
  rw [if_pos (by omega)]

theorem fieldIs_wr_ptr {M : Mem} {b k : Nat} (h : Own M b) (hk : k + 8 ≤ (blockOf M b).data.size)
    (ha : k % 8 = 0) (c : Nat) :
    FieldIs (wr M b k (CVal.encode (Ptr.obj c 0))) (.obj b 0) (k : Int) Ptr (.obj c 0) :=
  Tree.fieldIs_wr_encode (h.access (k := 0) (n := (blockOf M b).data.size) (al := 8) (by omega)
      (.inr ⟨rfl, by decide⟩) true) rfl (Int.zero_add _).symm (by omega)
    (by simp only [CVal.size]; omega)
    (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; omega⟩)
    (by simp [CVal.encode, CVal.size]) (Loop.decode_encode_obj _ _)

theorem fieldIs_wr_i32 {M : Mem} {b k : Nat} (h : Own M b) (hk : k + 4 ≤ (blockOf M b).data.size)
    (ha : k % 4 = 0) (v : I32) :
    FieldIs (wr M b k (CVal.encode v)) (.obj b 0) (k : Int) I32 v :=
  Tree.fieldIs_wr_encode (h.access (k := 0) (n := (blockOf M b).data.size) (al := 4) (by omega)
      (.inr ⟨rfl, by decide⟩) true) rfl (Int.zero_add _).symm (by omega)
    (by simp only [CVal.size]; omega)
    (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; omega⟩)
    (by rw [CStr.size_encode_sint]; rfl) (decode_encode_i32 v)

theorem Own.wr {M : Mem} {b : Nat} (h : Own M b) (c : Nat) (o : Int) (bs : Array MByte) :
    Own (wr M c o bs) b := by
  obtain ⟨blk, hb, rest⟩ := h
  obtain ⟨blk', hb', e, -⟩ := wr_block' M c o bs hb
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨blk', hb', by rw [e1, e2, e3, e4, e5]; exact rest⟩

/-! ## The array of a map moved, and a string put into it -/

section
variable {m M M1 : Mem} {ρ₀ ρ : Nat → Option Role} {E : List Nat} {n t b : Nat} {q : I32} {s : Bool} {i : Nat}
  {xs : Bool → List (Option Str)} {x : Str}

/-- The struct's pointer to its array `s` stored, once the array is the
block `b`: the one it was, or one after the memory's blocks. The array has
room for one more place, and the old one, where it is another, is dead. -/
theorem Owns.rearr (h1 : m.blocks.size + n ≤ M.blocks.size)
    (h2 : ∀ i, i < m.blocks.size → ρ₀ i = none → M.blocks[i]? = m.blocks[i]?)
    (h3 : ∀ i, i < m.blocks.size → ρ i ≠ none → ρ₀ i ≠ none)
    (h4 : ∀ j, j < n → ρ (m.blocks.size + j) = none)
    (h5 : ∀ (i : Nat) (blk : Block), m.blocks.size + n ≤ i ∨ ρ₀ i ≠ none → M.blocks[i]? = some blk →
      blk.live = true → ρ i ≠ none ∨ i ∈ E)
    (h6 : ParentsIn M) (h7 : TagsAt ρ M t q xs)
    (h8 : ∀ blk blk0 : Block, M.blocks[t]? = some blk → m.blocks[t]? = some blk0 →
      blk.parent = blk0.parent) (hsz : M.blocks.size ≤ M1.blocks.size)
    (hsame : ∀ j, j ≠ b → ρ j ≠ some (.arr s) → M1.blocks[j]? = M.blocks[j]?)
    (hdead : ∀ (j : Nat) (blk : Block), j ≠ b → ρ j = some (.arr s) → M1.blocks[j]? = some blk →
      blk.live = false)
    (hb : Own M1 b) (hbn : ρ b = some (.arr s) ∨ M.blocks.size ≤ b)
    (hbp : ∀ (blk : Block) (p : Nat), M1.blocks[b]? = some blk → blk.parent = some p →
      (ρ p = none ∨ ρ p = some .root) ∧ p < M.blocks.size)
    (hbt : ∀ blk : Block, M1.blocks[b]? = some blk → blk.parent = some t)
    (hroom : 8 * ((xs s).length + 1) ≤ (blockOf M1 b).data.size)
    (h_el : ∀ i x, (xs s)[i]? = some (some x) → ∃ c, ρ c = some (.str s i) ∧
      FieldIs M1 (.obj b 0) ((8 * i : Nat) : Int) Ptr (.obj c 0) ∧ IsCStr M (.obj c 0) x.slice) :
    ∃ M', (Mem.store (.obj t (off s)) (Ptr.obj b 0)).run M1 = .ok ((), M') ∧
      Owns m ρ₀ E n t q (put xs s (xs s ++ [none])) M' ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  have hbM : ρ b = none ∨ ρ b = some (.arr s) := by
    rcases hbn with e | e
    · exact .inr e
    · left
      cases e' : ρ b with
      | none => rfl
      | some r => exact absurd (h7.own b r e').lt (by omega)
  have htb : t ≠ b := fun e => by
    have := h7.root
    rw [e] at this
    rcases hbM with e' | e' <;> rw [e'] at this <;> cases this
  have hts : M1.blocks[t]? = M.blocks[t]? := hsame t htb (by rw [h7.root]; simp)
  have hto : Own M1 t := (h7.own t _ h7.root).same hts
  have htr : 24 ≤ (blockOf M1 t).data.size := by rw [blockOf_local hts]; exact h7.room
  obtain ⟨o1, o2⟩ := off_bounds s
  have hget : ∀ j, j ≠ t → (wr M1 t (off s) (CVal.encode (Ptr.obj b 0))).blocks[j]? =
      M1.blocks[j]? := fun j hj => Tree.wr_other M1 _ _ hj
  have hbm : m.blocks.size ≤ b → m.blocks.size + n ≤ b := fun h => by
    by_contra hc
    have e := h4 (b - m.blocks.size) (by omega)
    rw [Nat.add_sub_cancel' h] at e
    rcases hbn with e' | e'
    · rw [e'] at e; cases e
    · omega
  have hρ : ∀ j, ρ j ≠ none → ρ j ≠ some (.arr s) → j ≠ b := fun j h1 h2 e => by
    rcases hbM with e' | e' <;> rw [e, e'] at h1 h2 <;> simp_all
  refine ⟨_, run_store_ptr hto (by omega) o2 b, ⟨fun j => if j = b then some (.arr s) else
      if ρ j = some (.arr s) then none else ρ j, by rw [wr_size]; omega, fun j hj h0 => ?_,
      fun j hj hne => ?_, fun j hj => ?_, fun j blk hj hb' hl => ?_,
      parentsIn_iff.mpr fun j blk p hj hl hp => ?_, ?_, fun blk blk0 g1 g2 => ?_⟩, fun j hj => ?_⟩
  rotate_right 2
  · obtain ⟨blk1, k1, -, k3⟩ := wr_inv g1
    exact k3.trans (h8 blk1 blk0 (hts.symm.trans k1) g2)
  rotate_left
  · have hj0 : ρ j = none := by
      by_contra hc
      exact h3 j hj hc h0
    have e1 : j ≠ t := fun e => by rw [e, h7.root] at hj0; cases hj0
    have e2 : j ≠ b := fun e => by
      rcases hbn with e' | e'
      · rw [e, e'] at hj0; cases hj0
      · omega
    exact (hget j e1).trans ((hsame j e2 (by rw [hj0]; simp)).trans (h2 j hj h0))
  · by_cases e : j = b
    · refine h3 j hj ?_
      rcases hbn with e' | e'
      · rw [e, e']; simp
      · omega
    · simp only [e, if_false] at hne
      split at hne
      · exact absurd rfl hne
      · exact h3 j hj hne
  · have e : m.blocks.size + j ≠ b := fun e => by
      have := hbm (by omega)
      omega
    simp [e, h4 j hj]
  · beta_reduce
    split
    · simp
    · rename_i e
      obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hb'
      split
      · rename_i e'
        have := hdead j blk0 e e' g1
        rw [g2, this] at hl
        cases hl
      · rename_i e'
        rw [hsame j e e'] at g1
        exact h5 j blk0 hj g1 (g2 ▸ hl)
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hj
    rw [wr_size]
    by_cases e : j = b
    · subst e
      have := (hbp blk0 p g1 (g3 ▸ hp)).2
      omega
    · by_cases e' : ρ j = some (.arr s)
      · have := hdead j blk0 e e' g1
        rw [g2, this] at hl
        cases hl
      · rw [hsame j e e'] at g1
        have := parentsIn_iff.mp h6 j blk0 p g1 (g2 ▸ hl) (g3 ▸ hp)
        omega
  · refine ⟨fun j r hj => ?_, fun j blk p r g1 g2 g3 g4 => ?_, ?_, ?_, ?_, fun s' => ?_,
      fun j blk r g1 g2 g3 => ?_⟩
    rotate_right
    · obtain ⟨blk0, k1, -, k3⟩ := wr_inv g3
      by_cases e : j = b
      · exact k3.trans (hbt blk0 (e ▸ k1))
      · simp only [e, if_false] at g1
        split at g1
        · cases g1
        · rename_i e'
          exact k3.trans (h7.up j blk0 r g1 g2 ((hsame j e e').symm.trans k1))
    · split at hj
      · rename_i e
        rw [e]
        exact hb.wr _ _ _
      · split at hj
        · cases hj
        · rename_i e e'
          exact ((h7.own j r hj).same (hsame j e e')).wr _ _ _
    · obtain ⟨blk0, k1, k2, k3⟩ := wr_inv g1
      have hpp : ρ p = none ∨ ρ p = some .root := by
        by_cases e : j = b
        · subst e
          exact (hbp blk0 p k1 (k3 ▸ g3)).1
        · by_cases e' : ρ j = some (.arr s)
          · have := hdead j blk0 e e' k1
            rw [k2, this] at g2
            cases g2
          · rw [hsame j e e'] at k1
            exact h7.kids' j blk0 p k1 (k2 ▸ g2) (k3 ▸ g3)
      split at g4
      · rename_i e
        subst e
        exfalso
        by_cases e : j = p
        · subst e
          have := (hbp blk0 j k1 (k3 ▸ g3)).2
          rcases hpp with e' | e'
          · rcases hbn with e2 | e2
            · rw [e2] at e'; cases e'
            · omega
          · rcases hbM with e2 | e2 <;> rw [e2] at e' <;> cases e'
        · have hlt : p < M.blocks.size := by
            by_cases e' : ρ j = some (.arr s)
            · have := hdead j blk0 e e' k1
              rw [k2, this] at g2
              cases g2
            · rw [hsame j e e'] at k1
              exact parentsIn_iff.mp h6 j blk0 p k1 (k2 ▸ g2) (k3 ▸ g3)
          rcases hbn with e2 | e2
          · rcases hpp with e' | e' <;> rw [e2] at e' <;> cases e'
          · omega
      · split at g4
        · cases g4
        · rcases hpp with e | e
          · rw [e] at g4; cases g4
          · rw [e] at g4; cases g4; rfl
    · simp [htb, h7.root]
    · have := Tree.wr_block M1 t (CVal.encode (Ptr.obj b 0)) (o := off s) (by omega)
        (Array.getElem?_eq_getElem hto.lt)
      obtain ⟨blk', k1, -, k2, -⟩ := this
      rw [blockOf_eq k1, k2]
      have e : blockOf M1 t = M1.blocks[t]'hto.lt := blockOf_eq (Array.getElem?_eq_getElem hto.lt)
      rw [e] at htr
      exact htr
    · refine Tree.fieldIs_wr_apart (Tree.fieldIs_local hts h7.num) (.inr (.inr ?_))
      rw [CStr.size_encode_ptr]
      omega
    · by_cases e : s' = s
      · subst e
        rw [put_same]
        refine .inr ⟨b, ⟨by simp, fun i hi => ?_⟩, fieldIs_wr_ptr hto (by omega) o2 b, ?_, fun i x hi => ?_⟩
        · beta_reduce at hi
          split at hi
          · assumption
          · split at hi
            · cases hi
            · exact absurd hi (by assumption)
        · rw [blockOf_local (hget b (Ne.symm htb)), List.length_append]
          exact hroom
        · have hi' : (xs s')[i]? = some (some x) := by
            rw [List.getElem?_append] at hi
            split at hi
            · exact hi
            · rw [List.getElem?_singleton] at hi
              split at hi <;> cases hi
          obtain ⟨c, k1, k2, k3⟩ := h_el i x hi'
          have hcb : c ≠ b := hρ c (by rw [k1]; simp) (by rw [k1]; simp)
          have hct : c ≠ t := fun e => by rw [e, h7.root] at k1; cases k1
          refine ⟨c, by simp [hcb, k1], Tree.fieldIs_local (hget b (Ne.symm htb)) k2, ?_⟩
          exact region_at_block ((hget c hct).trans (hsame c hcb (by rw [k1]; simp))) k3
      · rw [put_other _ e]
        refine (h7.arr s').keep (fun p hp => ?_) (fun j r hj hr => ?_) fun j hj => ?_
        rotate_right
        · split at hj
          · cases hj
            exact absurd rfl e
          · split at hj
            · cases hj
            · exact hj
        · refine Tree.fieldIs_wr_apart (Tree.fieldIs_local hts hp) (.inr ?_)
          rw [CStr.size_encode_ptr]
          have := off_ne e
          simp only [CVal.size]
          omega
        · have hja : ρ j ≠ some (.arr s) := by
            rw [hj]
            rcases hr with rfl | ⟨k, rfl⟩
            · simpa using e
            · simp
          have hjb := hρ j (by rw [hj]; simp) hja
          have hjt : j ≠ t := fun e' => by
            rw [e', h7.root] at hj
            cases hj
            rcases hr with hr | ⟨k, hr⟩ <;> cases hr
          exact ⟨(hget j hjt).trans (hsame j hjb hja), by simp only [hjb, if_false, hja]; exact hj⟩
  · have hj0 := h4 j hj
    have e1 : m.blocks.size + j ≠ t := fun e => by rw [e, h7.root] at hj0; cases hj0
    have e2 : m.blocks.size + j ≠ b := fun e => by
      have := hbm (by omega)
      omega
    exact (hget _ e1).trans (hsame _ e2 (by rw [hj0]; simp))
/-- `MP_RESIZE_ARRAY` of an array of the map to one more place: the
allocation, the location talloc notes, and the pointer stored. -/
theorem Owns.resize (h : Owns m ρ₀ E n t q xs M) (hlen : (xs s).length < allocBound) {size : U64}
    (hs : size.toNat = 8 * ((xs s).length + 1)) :
    ∃ p b M1 M', FieldIs M (.obj t 0) (off s) Ptr p ∧
      (Talloc.ta_xrealloc_size (.obj t 0) p size).run M = .ok (.obj b 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj b 0) loc).run M1 = .ok (.obj b 0, M1)) ∧
      (Ptr.add (.obj t 0) 1 (off s)).run M1 = .ok (.obj t (off s), M1) ∧
      (Mem.store (.obj t (off s)) (Ptr.obj b 0)).run M1 = .ok ((), M') ∧
      Owns m ρ₀ E n t q (put xs s (xs s ++ [none])) M' ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hto := h7.own t _ h7.root
  have hlim : size.toNat < Mem.allocLimit := by
    unfold allocBound at hlen
    unfold Mem.allocLimit
    omega
  have h0 : size.toNat ≠ 0 := by omega
  have fin : ∀ {p b M1}, FieldIs M (.obj t 0) (off s) Ptr p →
      (Talloc.ta_xrealloc_size (.obj t 0) p size).run M = .ok (.obj b 0, M1) → Own M1 b →
      M1.blocks[t]? = M.blocks[t]? →
      (∃ M', (Mem.store (.obj t (off s)) (Ptr.obj b 0)).run M1 = .ok ((), M') ∧
        Owns m ρ₀ E n t q (put xs s (xs s ++ [none])) M' ∧
        ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]?) →
      ∃ p b M1 M', FieldIs M (.obj t 0) (off s) Ptr p ∧
      (Talloc.ta_xrealloc_size (.obj t 0) p size).run M = .ok (.obj b 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj b 0) loc).run M1 = .ok (.obj b 0, M1)) ∧
      (Ptr.add (.obj t 0) 1 (off s)).run M1 = .ok (.obj t (off s), M1) ∧
      (Mem.store (.obj t (off s)) (Ptr.obj b 0)).run M1 = .ok ((), M') ∧
      Owns m ρ₀ E n t q (put xs s (xs s ++ [none])) M' ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
    rintro p b M1 g1 g2 g3 g4 ⟨M', g5, g6, g7⟩
    have := (Tree.FieldIs.runs (Tree.fieldIs_local g4 g1)).1
    rw [Int.zero_add] at this
    exact ⟨p, b, M1, M', g1, g2, fun loc => run_ta_dbg_set_loc g3.parent loc, this, g5, g6, g7⟩
  rcases h7.arr s with ⟨e0, hf, hno⟩ | ⟨b0, ⟨hb0, hb1⟩, hf, hr, hall⟩
  · have hpush : ∀ j, j ≠ M.blocks.size → ∀ blk : Block,
        ({ M with blocks := M.blocks.push blk } : Mem).blocks[j]? = M.blocks[j]? := fun j hj blk => by
      rw [Array.getElem?_push, if_neg hj]
    have hnew : ∀ blk : Block, ({ M with blocks := M.blocks.push blk } : Mem).blocks[M.blocks.size]? =
        some blk := fun blk => by simp
    refine fin hf (run_ta_realloc_null hto.parent size h0 hlim) ⟨_, hnew _, rfl, rfl, rfl, rfl, rfl⟩
      (hpush t (by have := hto.lt; omega) _) ?_
    refine Owns.rearr h1 h2 h3 h4 h5 h6 h7 h8 (by simp) (fun j hj _ => hpush j hj _)
      (fun j blk hj hj' _ => ?_) ⟨_, hnew _, rfl, rfl, rfl, rfl, rfl⟩ (.inr (Nat.le_refl _))
      (fun blk p hb hp => ?_) (fun blk hb => by rw [hnew] at hb; cases hb; rfl) ?_ fun i x hi => ?_
    · exact absurd hj' (hno j)
    · rw [hnew] at hb
      cases hb
      cases hp
      exact ⟨.inr h7.root, hto.lt⟩
    · rw [blockOf_eq (hnew _)]
      simp only [Array.size_replicate, hs]
      omega
    · rw [e0] at hi; cases hi
  · have hown := h7.own b0 _ hb0
    obtain ⟨old, hob, hl, hk, hro, hal, hdt⟩ := id hown
    rw [blockOf_eq hob] at hr
    have hopar : old.parent ≠ some b0 := fun e => by
      have := h7.kids b0 old b0 _ hob hl e hb0
      cases this
    by_cases he : old.data.size = size.toNat
    · have hrun : (Talloc.ta_xrealloc_size (.obj t 0) (.obj b0 0) size).run M =
          .ok (.obj b0 0, M) := by
        rw [ta_xrealloc_eq]
        unfold Talloc.ta_realloc_size
        rw [if_neg (by omega), if_neg h0]
        simp only [StateT.run_bind, run_block hown.parent, except_bind_ok, parentOf]
        simp only [StateT.run_get, except_pure, except_bind_ok, hob]
        rw [if_pos he]
        rfl
      refine fin hf hrun hown rfl ?_
      refine Owns.rearr h1 h2 h3 h4 h5 h6 h7 h8 (Nat.le_refl _) (fun j _ _ => rfl)
        (fun j blk hj hj' _ => ?_) hown (.inl hb0) (fun blk p hb hp => ?_)
        (fun blk hb => h7.up b0 blk _ hb0 (fun e => by rw [e, h7.root] at hb0; cases hb0) hb) ?_ hall
      · exact absurd (hb1 j hj') hj
      · rw [hob] at hb
        cases hb
        exact ⟨h7.kids' b0 _ p hob hl hp, parentsIn_iff.mp h6 b0 _ p hob hl hp⟩
      · rw [blockOf_eq hob]
        omega
    · have hrg := regrown_getElem? M.blocks b0 old size.toNat
      have hlt0 := hown.lt
      have hpar : ∀ j blk, M.blocks[j]? = some blk → reparent b0 M.blocks.size blk = blk :=
        fun j blk hj => reparent_ne fun hl' e => by
          have := h7.kids j blk b0 _ hj hl' e hb0
          cases this
      have hmv : reparent b0 M.blocks.size (moved old size.toNat) = moved old size.toNat :=
        reparent_ne fun _ e => hopar e
      have hself : (regrown M.blocks b0 old size.toNat)[M.blocks.size]? =
          some (moved old size.toNat) := by rw [hrg, if_pos rfl, hmv]
      have hkeep : ∀ j, j ≠ M.blocks.size → j ≠ b0 →
          (regrown M.blocks b0 old size.toNat)[j]? = M.blocks[j]? := fun j h h' => by
        rw [hrg, if_neg h, if_neg (Ne.symm h')]
        cases e : M.blocks[j]? with
        | none => rfl
        | some blk => simp only [Option.map_some, hpar j blk e]
      have hrun := run_ta_realloc_obj (ctx := .obj t 0) hob hl hk size h0 hlim he
      have hown1 : Own { M with blocks := regrown M.blocks b0 old size.toNat } M.blocks.size :=
        ⟨_, hself, rfl, rfl, rfl, rfl, hdt⟩
      have htb : t ≠ b0 := fun e => by
        have := h7.root
        rw [e, hb0] at this
        cases this
      refine fin hf hrun hown1 (hkeep t (by have := hto.lt; omega) htb) ?_
      refine Owns.rearr h1 h2 h3 h4 h5 h6 h7 h8 (by simp only [regrown_size]; omega)
        (fun j hj hj' => hkeep j hj fun e => hj' (e ▸ hb0)) (fun j blk hj hj' hb' => ?_) hown1
        (.inr (Nat.le_refl _)) (fun blk p hb hp => ?_)
        (fun blk hb => by
          simp only [hself, Option.some.injEq] at hb
          subst hb
          exact h7.up b0 old _ hb0 (fun e => by rw [e, h7.root] at hb0; cases hb0) hob) ?_ fun i x hi => ?_
      · have e := hb1 j hj'
        subst e
        simp only [hrg, if_neg hj, if_true, hob, Option.map_some, Option.some.injEq] at hb'
        rw [← hb']
        rfl
      · simp only [hself, Option.some.injEq] at hb
        subst hb
        exact ⟨h7.kids' b0 _ p hob hl hp, parentsIn_iff.mp h6 b0 _ p hob hl hp⟩
      · rw [blockOf_eq hself, moved_size]
        omega
      · obtain ⟨c, k1, k2, k3⟩ := hall i x hi
        refine ⟨c, k1, Tree.fieldIs_same (n := 8 * (xs s).length) (al := 8) ?_ k2 (by omega) ?_ ?_, k3⟩
        · refine ⟨b0, 0, old, M.blocks.size, 0, _, rfl, hob, by omega, by omega, rfl, hself, rfl,
            by omega, by rw [moved_size]; omega, rfl, by rw [moved_align], fun k hk' => ?_⟩
          simp only [moved]
          rw [Loop.write_get, if_pos]
          · simp only [Int.toNat_zero, Nat.zero_add, Nat.sub_zero, Array.getElem?_extract]
            rw [if_pos (by omega)]
          · simp only [Array.size_extract, Array.size_replicate]
            omega
        · have : i < (xs s).length := (List.getElem?_eq_some_iff.mp hi).1
          simp only [CVal.size]
          omega
        · exact .inr ⟨rfl, by simp only [CVal.align]; omega⟩
end

/-! ## The other steps -/

section
variable {m M M1 M' : Mem} {ρ₀ ρ : Nat → Option Role} {E : List Nat} {n n' t b : Nat} {q : I32} {s : Bool} {i : Nat}
  {xs xs' : Bool → List (Option Str)} {x : Str}

/-- A place of an array: its address, and, for a string just made, the
pointer stored into it. -/
theorem Owns.slot (h : Owns m ρ₀ E n t q xs M) (hi : i < (xs s).length) :
    ∃ b, FieldIs M (.obj t 0) (off s) Ptr (.obj b 0) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      ∀ r M1 x, NewStr M M1 (some t) r x → ∃ M',
        (Mem.store (.obj b ((8 * i : Nat) : Int)) r).run M1 = .ok ((), M') ∧
        Owns m ρ₀ E n t q (put xs s ((xs s).set i (some x))) M' ∧
        ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases h7.arr s with ⟨e0, -⟩ | ⟨b, ⟨hb, hb1⟩, hf, hr, hall⟩
  · rw [e0] at hi; simp at hi
  have hown := h7.own b _ hb
  have hto := h7.own t _ h7.root
  refine ⟨b, hf, ?_, ?_⟩
  · obtain ⟨blk, hbb, hl, -⟩ := id hown
    rw [blockOf_eq hbb] at hr
    rw [run_add hbb hl (by omega) (by omega)]
    congr 3
    push_cast
    omega
  rintro r M1 x ⟨c, blk, rfl, hc, hcb, hc1, hcp, hcd, hold, hrest⟩
  have hc0 : ρ c = none := by
    cases e : ρ c with
    | none => rfl
    | some r => exact absurd (h7.own c r e).lt (by omega)
  have hbt : b ≠ t := fun e => by rw [e, h7.root] at hb; cases hb
  have hbc : b ≠ c := fun e => by rw [e, hc0] at hb; cases hb
  have htc : t ≠ c := fun e => by have := h7.root; rw [e, hc0] at this; cases this
  have hown1 : Own M1 b := hown.same (hold b hown.lt)
  have hr1 : 8 * (xs s).length ≤ (blockOf M1 b).data.size := by
    rw [blockOf_local (hold b hown.lt)]; exact hr
  have hc2 : Own M1 c := ⟨blk, hcb, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, hc1.2.2.2.2⟩
  have hget : ∀ j, j ≠ b → (wr M1 b (8 * i : Nat) (CVal.encode (Ptr.obj c 0))).blocks[j]? =
      M1.blocks[j]? := fun j hj => Tree.wr_other M1 _ _ hj
  have hget' : ∀ j, j ≠ b → ρ j ≠ none →
      (wr M1 b (8 * i : Nat) (CVal.encode (Ptr.obj c 0))).blocks[j]? = M.blocks[j]? :=
    fun j hj hne => (hget j hj).trans (hold j (by
      cases e : ρ j with
      | none => exact absurd e hne
      | some r => exact (h7.own j r e).lt))
  have hsz : M.blocks.size ≤ M1.blocks.size := by have := hc2.lt; omega
  have hlive : ∀ j (blk' : Block), M1.blocks[j]? = some blk' → blk'.live = true →
      (j = c ∧ blk' = blk) ∨ (j ≠ c ∧ M.blocks[j]? = some blk') := by
    intro j blk' hj hl
    by_cases e : j = c
    · subst e
      rw [hcb] at hj
      cases hj
      exact .inl ⟨rfl, rfl⟩
    · by_cases e' : j < M.blocks.size
      · exact .inr ⟨e, (hold j e').symm.trans hj⟩
      · rw [hrest j blk' (by omega) e hj] at hl
        cases hl
  refine ⟨_, run_store_ptr hown1 (by omega) (by omega) c, ⟨fun j => if j = c then some (.str s i)
    else ρ j, by rw [wr_size]; omega, fun j hj h0 => ?_, fun j hj hne => ?_, fun j hj => ?_,
    fun j blk' hj hb' hl => ?_, parentsIn_iff.mpr fun j blk' p hj hl hp => ?_, ?_, fun blk' blk0 g1 g2 =>
      h8 blk' blk0 ((hget' t (Ne.symm hbt) (by rw [h7.root]; simp)).symm.trans g1) g2⟩, fun j hj => ?_⟩
  · have e : j ≠ b := fun e => h3 j hj (by rw [e, hb]; simp) h0
    exact (hget j e).trans ((hold j (by omega)).trans (h2 j hj h0))
  · have e : j ≠ c := by omega
    simp only [e, if_false] at hne
    exact h3 j hj hne
  · have e : m.blocks.size + j ≠ c := by omega
    simp only [e, if_false]
    exact h4 j hj
  · beta_reduce
    split
    · simp
    · rename_i e
      obtain ⟨blk0, g1, g2, -⟩ := wr_inv hb'
      rcases hlive j blk0 g1 (g2 ▸ hl) with ⟨e', -⟩ | ⟨-, g⟩
      · exact absurd e' e
      · exact h5 j blk0 hj g (g2 ▸ hl)
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hj
    rw [wr_size]
    rcases hlive j blk0 g1 (g2 ▸ hl) with ⟨-, rfl⟩ | ⟨-, g⟩
    · rw [g3, hcp] at hp
      cases hp
      have := hto.lt
      omega
    · have := parentsIn_iff.mp h6 j blk0 p g (g2 ▸ hl) (g3 ▸ hp)
      omega
  · refine ⟨fun j r hj => ?_, fun j blk' p r g1 g2 g3 g4 => ?_, by simp only [htc, if_false]; exact h7.root,
      by rw [blockOf_local (hget' t (Ne.symm hbt) (by rw [h7.root]; simp))]; exact h7.room,
      Tree.fieldIs_local (hget' t (Ne.symm hbt) (by rw [h7.root]; simp)) h7.num, fun s' => ?_,
      fun j blk' r g1 g2 g3 => ?_⟩
    rotate_right
    · obtain ⟨blk0, k1, -, k3⟩ := wr_inv g3
      beta_reduce at g1
      split at g1
      · rename_i e
        rw [e, hcb] at k1
        cases k1
        exact k3.trans hcp
      · exact k3.trans (h7.up j blk0 r g1 g2 ((hold j (h7.own j r g1).lt).symm.trans k1))
    · beta_reduce at hj
      split at hj
      · rename_i e
        rw [e]
        exact hc2.wr _ _ _
      · exact ((h7.own j r hj).same (hold j (h7.own j r hj).lt)).wr _ _ _
    · obtain ⟨blk0, k1, k2, k3⟩ := wr_inv g1
      rcases hlive j blk0 k1 (k2 ▸ g2) with ⟨-, rfl⟩ | ⟨-, g⟩
      · rw [k3, hcp] at g3
        cases g3
        simp only [htc, if_false, h7.root] at g4
        cases g4
        rfl
      · have hlt := parentsIn_iff.mp h6 j blk0 p g (k2 ▸ g2) (k3 ▸ g3)
        have e : p ≠ c := by omega
        simp only [e, if_false] at g4
        exact h7.kids j blk0 p r g (k2 ▸ g2) (k3 ▸ g3) g4
    · have hf' := fun s' p (hp : FieldIs M (.obj t 0) (off s') Ptr p) =>
        Tree.fieldIs_local (hget' t (Ne.symm hbt) (by rw [h7.root]; simp)) hp
      have hblk : (blockOf (wr M1 b (8 * i : Nat) (CVal.encode (Ptr.obj c 0))) b).data.size =
          (blockOf M1 b).data.size := by
        obtain ⟨blk', k1, -, k2, -⟩ := Tree.wr_block M1 b (CVal.encode (Ptr.obj c 0))
          (o := (8 * i : Nat)) (by omega) (Array.getElem?_eq_getElem hown1.lt)
        rw [blockOf_eq k1, k2, blockOf_eq (Array.getElem?_eq_getElem hown1.lt)]
      by_cases e : s' = s
      · subst e
        rw [put_same]
        refine .inr ⟨b, ⟨by simp only [hbc, if_false]; exact hb, fun j hj => ?_⟩, hf' _ _ hf,
          by rw [hblk, List.length_set]; exact hr1, fun j y hj => ?_⟩
        · beta_reduce at hj
          split at hj
          · cases hj
          · exact hb1 j hj
        · by_cases e : j = i
          · subst e
            rw [List.getElem?_set, if_pos rfl, if_pos hi] at hj
            cases hj
            refine ⟨c, by simp, fieldIs_wr_ptr hown1 (by omega) (by omega) c, ?_⟩
            have hcs : (wr M1 b (8 * j : Nat) (CVal.encode (Ptr.obj c 0))).blocks[c]? = some blk :=
              (hget c (Ne.symm hbc)).trans hcb
            have hlt := (Array.getElem?_eq_some_iff.mp hcs)
            obtain ⟨g1, g2⟩ := hlt
            exact isCStr_block g1 (by rw [g2]; exact hc1.1) (by rw [g2]; exact hcd)
          · rw [List.getElem?_set, if_neg (Ne.symm e)] at hj
            obtain ⟨c', k1, k2, k3⟩ := hall j y hj
            have hcc : c' ≠ c := fun e => by rw [e, hc0] at k1; cases k1
            have hcb' : c' ≠ b := fun e => by rw [e, hb] at k1; cases k1
            refine ⟨c', by simp only [hcc, if_false]; exact k1, ?_,
              region_at_block (hget' c' hcb' (by rw [k1]; simp)) k3⟩
            refine Tree.fieldIs_wr_apart (Tree.fieldIs_local (hold b hown.lt) k2) (.inr ?_)
            rw [CStr.size_encode_ptr]
            simp only [CVal.size]
            omega
      · rw [put_other _ e]
        refine (h7.arr s').keep (hf' s') (fun j r hj hr => ?_) fun j hj => by
          split at hj <;> [cases hj; exact hj]
        have hjb : j ≠ b := fun e' => by
          rw [e', hb] at hj
          cases hj
          rcases hr with hr | ⟨k, hr⟩ <;> cases hr
          exact e rfl
        have hjc : j ≠ c := fun e' => by rw [e', hc0] at hj; cases hj
        exact ⟨hget' j hjb (by rw [hj]; simp), by simp only [hjc, if_false]; exact hj⟩
  · have hj0 := h4 j hj
    have e1 : m.blocks.size + j ≠ b := fun e => by rw [e, hb] at hj0; cases hj0
    exact (hget _ e1).trans (hold _ (by omega))

/-- A string of the map, read. -/
theorem Owns.elem (h : Owns m ρ₀ E n t q xs M) (hi : (xs s)[i]? = some (some x)) :
    ∃ b c, FieldIs M (.obj t 0) (off s) Ptr (.obj b 0) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj b ((8 * i : Nat) : Int))).run M = .ok (.obj c 0, M) ∧
      IsCStr M (.obj c 0) x.slice := by
  obtain ⟨b, h1, h2, -⟩ := h.slot (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨ρ, -, -, -, -, -, -, h7, -⟩ := h
  rcases h7.arr s with ⟨e0, -⟩ | ⟨b', -, hf, -, hall⟩
  · rw [e0] at hi; cases hi
  cases (Except.ok.inj ((Tree.FieldIs.runs h1).2.symm.trans (Tree.FieldIs.runs hf).2) : _ = _)
  obtain ⟨c, -, k2, k3⟩ := hall i x hi
  have := (Tree.FieldIs.runs k2).2
  rw [Int.zero_add] at this
  exact ⟨b, c, h1, h2, this, k3⟩

/-- The count, stored. -/
theorem Owns.count (h : Owns m ρ₀ E n t q xs M) (q' : I32) : ∃ M',
    (Mem.store (.obj t (16 : Nat)) q').run M = .ok ((), M') ∧ Owns m ρ₀ E n t q' xs M' ∧
    ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hto := h7.own t _ h7.root
  have htr := h7.room
  have hget : ∀ j, j ≠ t → (wr M t (16 : Nat) (CVal.encode q')).blocks[j]? = M.blocks[j]? :=
    fun j hj => Tree.wr_other M _ _ hj
  refine ⟨_, run_store_i32 hto (by omega) (by decide) q', ⟨ρ, by rw [wr_size]; exact h1,
    fun j hj h0 => ?_, h3, h4, fun j blk' hj hb' hl => ?_,
    parentsIn_iff.mpr fun j blk' p hj hl hp => ?_, ?_, fun blk' blk0 g1 g2 => by
      obtain ⟨blk1, k1, -, k3⟩ := wr_inv g1
      exact k3.trans (h8 blk1 blk0 k1 g2)⟩, fun j hj => ?_⟩
  · exact (hget j fun e => h3 j hj (by rw [e, h7.root]; simp) h0).trans (h2 j hj h0)
  · obtain ⟨blk0, g1, g2, -⟩ := wr_inv hb'
    exact h5 j blk0 hj g1 (g2 ▸ hl)
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hj
    rw [wr_size]
    exact parentsIn_iff.mp h6 j blk0 p g1 (g2 ▸ hl) (g3 ▸ hp)
  · refine ⟨fun j r hj => (h7.own j r hj).wr _ _ _, fun j blk' p r g1 g2 g3 g4 => ?_, h7.root, ?_,
      fieldIs_wr_i32 hto (by omega) (by decide) q', fun s => (h7.arr s).keep (fun p hp => ?_)
      (fun j r hj hr => ⟨hget j fun e => ?_, hj⟩) fun _ h => h, fun j blk' r g1 g2 g3 => by
        obtain ⟨blk0, k1, -, k3⟩ := wr_inv g3
        exact k3.trans (h7.up j blk0 r g1 g2 k1)⟩
    · obtain ⟨blk0, k1, k2, k3⟩ := wr_inv g1
      exact h7.kids j blk0 p r k1 (k2 ▸ g2) (k3 ▸ g3) g4
    · obtain ⟨blk', k1, -, k2, -⟩ := Tree.wr_block M t (CVal.encode q')
          (o := (16 : Nat)) (by omega) (Array.getElem?_eq_getElem hto.lt)
      rw [blockOf_eq k1, k2, ← blockOf_eq (Array.getElem?_eq_getElem hto.lt)]
      exact htr
    · refine Tree.fieldIs_wr_apart hp (.inr (.inl ?_))
      have := (off_bounds s).1
      simp only [CVal.size]
      omega
    · rw [e, h7.root] at hj
      cases hj
      rcases hr with hr | ⟨k, hr⟩ <;> cases hr
  · exact hget _ fun e => by have := h4 j hj; rw [e, h7.root] at this; cases this

/-- Steps on the locals alone: they keep them live or not, and their
parents; or they end them all. -/
theorem Owns.locals (h : Owns m ρ₀ E n t q xs M) (hsz : M'.blocks.size = M.blocks.size)
    (hsame : ∀ i, (i < m.blocks.size ∨ m.blocks.size + n ≤ i) → M'.blocks[i]? = M.blocks[i]?)
    (hloc : ∀ (i : Nat) (blk' : Block), m.blocks.size ≤ i → i < m.blocks.size + n →
      M'.blocks[i]? = some blk' → blk'.live = true → n' = n ∧
        ∃ blk, M.blocks[i]? = some blk ∧ blk.live = true ∧ blk.parent = blk'.parent)
    (hn : n' ≤ n) : Owns m ρ₀ E n' t q xs M' := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hinv : ∀ (i : Nat) (blk' : Block), M'.blocks[i]? = some blk' → blk'.live = true →
      ∃ blk, M.blocks[i]? = some blk ∧ blk.live = true ∧ blk.parent = blk'.parent := by
    intro i blk' hb hl
    by_cases e : i < m.blocks.size ∨ m.blocks.size + n ≤ i
    · exact ⟨blk', (hsame i e).symm.trans hb, hl, rfl⟩
    · exact (hloc i blk' (by omega) (by omega) hb hl).2
  refine ⟨ρ, by omega, fun i hi h0 => (hsame i (.inl hi)).trans (h2 i hi h0), h3,
    fun j hj => h4 j (by omega), fun i blk' hi hb hl => ?_,
    parentsIn_iff.mpr fun i blk' p hb hl hp => ?_, h7.keep (fun i hi => hsame i ?_)
      (fun i blk' p hb hl hp => ?_), fun blk' blk0 g1 g2 => h8 blk' blk0 ((hsame t (.inl
        (Array.getElem?_eq_some_iff.mp g2).1)).symm.trans g1) g2⟩
  · by_cases e : m.blocks.size + n ≤ i ∨ i < m.blocks.size
    · exact h5 i blk' (by rcases hi with h | h <;> [omega; exact .inr h])
        ((hsame i (by omega)).symm.trans hb) hl
    · have := (hloc i blk' (by omega) (by omega) hb hl).1
      rcases hi with h | h
      · omega
      · obtain ⟨blk, g1, g2, -⟩ := hinv i blk' hb hl
        exact h5 i blk (.inr h) g1 g2
  · obtain ⟨blk, g1, g2, g3⟩ := hinv i blk' hb hl
    rw [hsz]
    exact parentsIn_iff.mp h6 i blk p g1 g2 (g3.trans hp)
  · by_contra e
    have := h4 (i - m.blocks.size) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact hi this
  · obtain ⟨blk, g1, g2, g3⟩ := hinv i blk' hb hl
    exact h7.kids' i blk p g1 g2 (g3.trans hp)

/-- What a callee did to the map, in its caller. -/
theorem Owns.trans {ρ : Nat → Option Role} (h1 : m.blocks.size + n ≤ M.blocks.size)
    (h2 : ∀ i, i < m.blocks.size → ρ₀ i = none → M.blocks[i]? = m.blocks[i]?)
    (h3 : ∀ i, i < m.blocks.size → ρ i ≠ none → ρ₀ i ≠ none)
    (h4 : ∀ j, j < n → ρ (m.blocks.size + j) = none)
    (h5 : ∀ (i : Nat) (blk : Block), m.blocks.size + n ≤ i ∨ ρ₀ i ≠ none → M.blocks[i]? = some blk →
      blk.live = true → ρ i ≠ none ∨ i ∈ E)
    (h8 : ∀ blk blk0 : Block, M.blocks[t]? = some blk → m.blocks[t]? = some blk0 →
      blk.parent = blk0.parent)
    (h : Owns M ρ [] 0 t q xs M') : Owns m ρ₀ E n t q xs M' ∧
      ∀ i, i < M.blocks.size → ρ i = none → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨ρ', g1, g2, g3, -, g5, g6, g7, g8⟩ := h
  have g2' : ∀ i, i < M.blocks.size → ρ i = none → ρ' i = none := fun i hi h0 => by
    by_contra e
    exact g3 i hi e h0
  refine ⟨⟨ρ', by omega, fun i hi h0 => ?_, fun i hi hne => h3 i hi (g3 i (by omega) hne),
    fun j hj => g2' _ (by omega) (h4 j hj), fun i blk hi hb hl => ?_, g6, g7,
    fun blk blk0 k1 k2 => ?_⟩, g2⟩
  rotate_right
  · have ht : t < M.blocks.size := by
      have := (Array.getElem?_eq_some_iff.mp k2).1
      omega
    have k3 := Array.getElem?_eq_getElem ht
    exact (g8 blk _ k1 k3).trans (h8 _ blk0 k3 k2)
  · have : ρ i = none := by
      by_contra e
      exact h3 i hi e h0
    exact (g2 i (by omega) this).trans (h2 i hi h0)
  · by_cases e : i < M.blocks.size
    · by_cases e' : ρ i = none
      · rcases h5 i blk hi ((g2 i e e').symm.trans hb) hl with h | h
        · exact absurd e' h
        · exact .inr h
      · rcases g5 i blk (.inr e') hb hl with h | h
        · exact .inl h
        · cases h
    · rcases g5 i blk (.inl (by omega)) hb hl with h | h
      · exact .inl h
      · cases h

/-- A block without a part in the map before is as it was. -/
theorem Owns.old (h : Owns m ρ₀ E n t q xs M) (hi : i < m.blocks.size) (h0 : ρ₀ i = none) :
    M.blocks[i]? = m.blocks[i]? := by
  obtain ⟨ρ, -, h2, -⟩ := h
  exact h2 i hi h0
end

end Equiv.Tags

/-- A leaf where the C side returned the one string it allocated
(`Equiv.Tags.NewStr`). -/
macro "new_str_leaf" : tactic => `(tactic| (
  simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  apply Equiv.Tags.newStr_of_fr
  · try dsimp only
    repeat' (first
      | (with_reducible apply Equiv.CStr.fr_push)
      | ((with_reducible apply Equiv.CStr.fr_kill); on_goal 2 => omega)
      | ((with_reducible apply Equiv.CStr.fr_modify)
         on_goal 2 => omega
         on_goal 2 => (intro _; rfl))
      | (with_reducible exact Equiv.CStr.fr_refl _))
  · (try simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel_left, Nat.sub_self,
      Nat.zero_add]) <;> first | rfl | decide
  · refine ⟨by omega, by simp only [Array.size_modify, Array.size_push]; omega,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> (alloc_block; try simp only [Equiv.Tags.vec_mk_val, Aeneas.Std.Slice.from_val])))

/-- `equiv_alloc` for a function that returns one new string, by
`Equiv.Tags.NewStr`. -/
syntax "equiv_new_str" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_new_str [$xs,*]) => `(tactic| (
      tier2_intro [$xs,*, Equiv.strndup_ok, Equiv.strndup_body_ok, Equiv.miscCopy]
      all_goals try simp only [Equiv.to_vec_u8]
      repeat obj_region
      repeat' (sym_running; alloc_step)
      all_goals new_str_leaf))
