import Equiv.TreeBuild

/-!
# A node of a tagged tree that depends on its bytes alone

The relation of a tree (`Rel_<tag>`, generated) says what each node reads
as, not where it lies. A call that moves an array of nodes needs more:
that a node is still related once its bytes are at another address. That
holds where what the node points to lies in blocks the call keeps.

* `SameBytes n al m p m' p'`: the `n` bytes `m'` holds at `p'` are those
  `m` holds at `p`.
* `KeptBut X m m'`: `m'` keeps every block of `m` outside `X`, but for
  its talloc parent (a move gives the children of the block moved a new
  parent).
* `Apart R n al X m p v`: `v` at `p` by `R` depends on the `n` bytes at
  `p` and on no block of `X`.
* `MadeAt R n al m m' p v`: a call from `m` left `v` at `p` in `m'`, and
  it depends on no block `m` had.
* `tree_made_at`: `MadeAt` of the node a builder made.
-/
open Achates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Tree

/-! ## Bytes moved, blocks kept -/

/-- The `n` bytes `m'` holds at `p'` are those `m` holds at `p`; they are
in a live block, at an offset and in a block aligned to `al`. -/
def SameBytes (n al : Nat) (m : Mem) (p : Ptr) (m' : Mem) (p' : Ptr) : Prop :=
  ∃ b o blk b' o' blk', p = .obj b o ∧ m.blocks[b]? = some blk ∧ 0 ≤ o ∧ o + n ≤ blk.data.size ∧
    p' = .obj b' o' ∧ m'.blocks[b']? = some blk' ∧ blk'.live = true ∧ 0 ≤ o' ∧
    o' + n ≤ blk'.data.size ∧ o'.toNat % al = 0 ∧ blk'.align % al = 0 ∧
    ∀ k, k < n → blk'.data[o'.toNat + k]? = blk.data[o.toNat + k]?

/-- `m'` keeps every block of `m` that is not in `X`, but for its talloc
parent. -/
def KeptBut (X : Nat → Prop) (m m' : Mem) : Prop :=
  ∀ i blk, ¬ X i → m.blocks[i]? = some blk →
    ∃ blk', m'.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk

/-- `v` at `p` by `R` depends on the `n` bytes at `p` and on no block of
`X`: it holds at any address of any memory that holds those bytes there
and keeps every other block. -/
def Apart {α : Type} (R : Mem → Ptr → α → Prop) (n al : Nat) (X : Nat → Prop) (m : Mem) (p : Ptr)
    (v : α) : Prop :=
  ∀ m' p', KeptBut X m m' → SameBytes n al m p m' p' → R m' p' v

/-- What two blocks that differ in their parent alone share. -/
theorem block_but_parent {blk blk' : Block} (e : { blk' with parent := blk.parent } = blk) :
    blk'.data = blk.data ∧ blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧
      blk'.align = blk.align ∧ blk'.kind = blk.kind ∧ blk'.dtor = blk.dtor := by
  rw [← e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keptBut_refl (X : Nat → Prop) (m : Mem) : KeptBut X m m :=
  fun i blk _ hb => ⟨blk, hb, rfl⟩

theorem KeptBut.trans {X Y : Nat → Prop} {m m1 m2 : Mem} (h1 : KeptBut X m m1)
    (h2 : KeptBut Y m1 m2) (hxy : ∀ i, i < m.blocks.size → Y i → X i) : KeptBut X m m2 := by
  intro i blk hx hb
  obtain ⟨b1, hb1, e1⟩ := h1 i blk hx hb
  have hi : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b2, hb2, e2⟩ := h2 i b1 (fun hy => hx (hxy i hi hy)) hb1
  refine ⟨b2, hb2, ?_⟩
  cases b1; cases b2; cases blk
  simp only [Block.mk.injEq] at e1 e2 ⊢
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e2
  simp

theorem SameBytes.trans {n al al' : Nat} {m m1 m2 : Mem} {p p1 p2 : Ptr}
    (h1 : SameBytes n al m p m1 p1) (h2 : SameBytes n al' m1 p1 m2 p2) :
    SameBytes n al' m p m2 p2 := by
  obtain ⟨b, o, blk, b1, o1, blk1, rfl, hb, h0, hn, rfl, hb1, -, -, -, -, -, he1⟩ := h1
  obtain ⟨b1', o1', blk1', b2, o2, blk2, hp, hb1', -, -, rfl, hb2, hl2, h02, hn2, ha2, hal2, he2⟩ := h2
  cases hp
  rw [hb1] at hb1'
  cases hb1'
  exact ⟨b, o, blk, b2, o2, blk2, rfl, hb, h0, hn, rfl, hb2, hl2, h02, hn2, ha2, hal2,
    fun k hk => (he2 k hk).trans (he1 k hk)⟩

/-- A range of a live, aligned block holds its own bytes. -/
theorem sameBytes_refl {n al : Nat} {m : Mem} {b : Nat} {o : Int} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ o)
    (hn : o + n ≤ blk.data.size) (ha : o.toNat % al = 0) (hal : blk.align % al = 0) :
    SameBytes n al m (.obj b o) m (.obj b o) :=
  ⟨b, o, blk, b, o, blk, rfl, hb, h0, hn, rfl, hb, hl, h0, hn, ha, hal, fun _ _ => rfl⟩

/-- What depends on no block of `X` depends on none of `Y`, where the
bytes are moved to a memory that keeps the blocks outside `X` and every
block of the first memory that is in `Y` is in `X`. -/
theorem Apart.move {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X Y : Nat → Prop}
    {m m1 : Mem} {p p1 : Ptr} {v : α} (h : Apart R n al X m p v) (hk : KeptBut X m m1)
    (hs : SameBytes n al m p m1 p1) (hxy : ∀ i, i < m.blocks.size → Y i → X i) :
    Apart R n al Y m1 p1 v :=
  fun m' p' hk' hs' => h m' p' (hk.trans hk' hxy) (hs.trans hs')

/-! ## A member's read, block by block -/

/-- A member of an object, as its block holds it. -/
theorem fieldIs_blk {α : Type} [CVal α] {m : Mem} {b : Nat} {o k : Int} {v : α} :
    FieldIs m (.obj b o) k α v ↔ ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ o + k ∧
      o + k + CVal.size α ≤ blk.data.size ∧
      (CVal.align α ≤ 1 ∨ ((o + k).toNat % CVal.align α = 0 ∧ blk.align % CVal.align α = 0)) ∧
      CVal.decode (α := α) (blk.data.extract (o + k).toNat ((o + k).toNat + CVal.size α)) =
        .ok v := by
  rw [fieldIs_obj_iff]
  constructor
  · rintro ⟨-, hl⟩
    rw [run_load_if] at hl
    split at hl
    · rename_i hok
      unfold AccessOk at hok
      split at hok
      · rename_i blk hb
        obtain ⟨h1, h2, h3, -, h5⟩ := hok
        refine ⟨blk, hb, h1, h2, h3, h5, ?_⟩
        simp only [bytesAt, blockOf_eq hb] at hl
        split at hl
        · rename_i v' hd
          simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at hl
          rw [hd, hl]
        · cases hl
      · exact hok.elim
    · cases hl
  · rintro ⟨blk, hb, hl, h0, hn, hal, hd⟩
    refine ⟨?_, run_load hb hl h0 hn hal hd⟩
    unfold AddOk
    rw [hb]
    simp only [Nat.cast_one, Int.mul_one]
    have := CVal.size α
    exact ⟨hl, h0, by omega⟩

/-- A member of a struct whose bytes are at another address reads the
same there. -/
theorem fieldIs_same {α : Type} [CVal α] {n al : Nat} {m m' : Mem} {p p' : Ptr} {k : Int} {v : α}
    (hs : SameBytes n al m p m' p') (h : FieldIs m p k α v) (hk0 : 0 ≤ k)
    (hkn : k + CVal.size α ≤ n)
    (hal : CVal.align α ≤ 1 ∨ (al % CVal.align α = 0 ∧ k.toNat % CVal.align α = 0)) :
    FieldIs m' p' k α v := by
  obtain ⟨b, o, blk, b', o', blk', rfl, hb, h0, hn, rfl, hb', hl', h0', hn', ha', hal', he⟩ := hs
  obtain ⟨blk0, hb0, -, -, -, -, hd⟩ := fieldIs_blk.mp h
  rw [hb] at hb0
  cases hb0
  refine fieldIs_blk.mpr ⟨blk', hb', hl', by omega, by omega, ?_, ?_⟩
  · rcases hal with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · right
      have d1 : CVal.align α ∣ al := Nat.dvd_of_mod_eq_zero h1
      have d2 : CVal.align α ∣ o'.toNat := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero ha')
      have d3 : CVal.align α ∣ k.toNat := Nat.dvd_of_mod_eq_zero h2
      have d4 : CVal.align α ∣ blk'.align := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero hal')
      have e : (o' + k).toNat = o'.toNat + k.toNat := by omega
      exact ⟨by rw [e]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add d2 d3),
        Nat.mod_eq_zero_of_dvd d4⟩
  · rw [← hd]
    congr 1
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_extract]
    have e1 : (o' + k).toNat = o'.toNat + k.toNat := by omega
    have e2 : (o + k).toNat = o.toNat + k.toNat := by omega
    by_cases hi : i < CVal.size α
    · have hki : k.toNat + i < n := by omega
      have := he (k.toNat + i) hki
      rw [if_pos (by omega), if_pos (by omega), e1, e2]
      rw [Nat.add_assoc, Nat.add_assoc]
      exact this
    · rw [if_neg (by omega), if_neg (by omega)]

/-- A member of an object in a block that is kept reads the same. -/
theorem fieldIs_keptBut {α : Type} [CVal α] {X : Nat → Prop} {m m' : Mem} {b : Nat} {o k : Int}
    {v : α} (hk : KeptBut X m m') (hx : ¬ X b) (h : FieldIs m (.obj b o) k α v) :
    FieldIs m' (.obj b o) k α v := by
  obtain ⟨blk, hb, hl, h0, hn, hal, hd⟩ := fieldIs_blk.mp h
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  obtain ⟨e1, e2, -, e4, -⟩ := block_but_parent e
  refine fieldIs_blk.mpr ⟨blk', hb', ?_⟩
  rw [e1, e2, e4]
  exact ⟨hl, h0, hn, hal, hd⟩

/-! ## The node a builder made -/

/-- The call from `m` to `m'` left `v` at `p` by `R`, and `v` there
depends on the `n` bytes at `p` and on no block that `m` had: what a
maker of a node gives. -/
def MadeAt {α : Type} (R : Mem → Ptr → α → Prop) (n al : Nat) (m m' : Mem) (p : Ptr) (v : α) :
    Prop :=
  R m' p v ∧ Apart R n al (fun j => j < m.blocks.size) m' p v

/-- `MadeAt` of a node whose relation holds wherever its bytes are and
the blocks made since are kept. -/
theorem madeAt_intro {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {m m' : Mem} {b : Nat}
    {o : Int} {v : α} {w : Bool} (ha : AccessOk m' b o n al w) (hal : 1 < al)
    (h : ∀ m'' p', KeptBut (fun j => j < m.blocks.size) m' m'' →
      SameBytes n al m' (.obj b o) m'' p' → R m'' p' v) :
    MadeAt R n al m m' (.obj b o) v := by
  have hs : SameBytes n al m' (.obj b o) m' (.obj b o) := by
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨hl, h0, hn, -, hal'⟩ := ha
      rcases hal' with h1 | ⟨h1, h2⟩
      · omega
      · exact sameBytes_refl hb hl h0 hn h1 h2
    · exact ha.elim
  exact ⟨h m' _ (keptBut_refl _ _) hs, h⟩

/-- An access of a block other than one that ended. -/
theorem accessOk_kill_ne (m : Mem) {k b : Nat} (h : k ≠ b) (off : Int) (n al : Nat) (w : Bool) :
    AccessOk { m with blocks := m.blocks.modify k kill } b off n al w ↔ AccessOk m b off n al w :=
  accessOk_local (kill_get_ne m h) off n al w

/-- A member of an object in a block made since `m0` reads the same in a
memory that keeps those blocks. -/
theorem fieldIs_fresh {α : Type} [CVal α] {m0 m m' : Mem} {b : Nat} {o k : Int} {v : α}
    (hk : KeptBut (fun j => j < m0.blocks.size) m m') (hx : m0.blocks.size ≤ b)
    (h : FieldIs m (.obj b o) k α v) : FieldIs m' (.obj b o) k α v :=
  fieldIs_keptBut hk (Nat.not_lt.mpr hx) h

end Equiv.Tree

/-- `MadeAt` of the node a builder made, with the relation's definitions
`xs` and the node's size and alignment: at any address that holds the
node's bytes, in any memory that keeps the blocks the call made, the
relation holds at depth 2. Each member is a `FieldIs` there, carried from
the memory the call ended in (`fieldIs_same` for the node's own bytes,
`fieldIs_fresh` for the block it points to), where `field_made` closes
it. -/
syntax "tree_made_at " "[" Lean.Parser.Tactic.simpLemma,* "]" num num : tactic
macro_rules
  | `(tactic| tree_made_at [$xs,*] $n $al) => `(tactic| (
      goal_is [Equiv.Tree.MadeAt]
      refine Equiv.Tree.madeAt_intro (by
        simp (disch := size_arith) only [Equiv.Tree.accessOk_kill_ne, Equiv.accessOk_wr,
          Equiv.accessOk_push]
        with_reducible assumption) (by decide) ?_
      intro m'' p' h_kept h_same
      refine ⟨2, ?_⟩
      simp only [$xs,*, true_and, and_true, Equiv.BstrField, Aeneas.Std.alloc.vec.Vec.new,
        List.length_nil, Nat.cast_zero, Int.reduceAdd, Int.zero_add, Nat.ofNat_pos, pow_pos]
      repeat' (first
        | (goal_is [Equiv.FieldIs]
           first
             | (refine Equiv.Tree.fieldIs_same h_same ?_ (by decide) (by decide) (by decide)
                field_made $n $al)
             | (refine Equiv.Tree.fieldIs_fresh h_kept (by size_arith) ?_
                field_made $n $al))
        | (refine And.intro ?_ ?_)
        | exact Or.inl ⟨rfl, rfl⟩
        | (goal_is [Exists]; refine ⟨?_, ?_⟩; rotate_left)
        | decide)))
