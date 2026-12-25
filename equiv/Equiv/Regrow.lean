import Equiv.Errno
import Equiv.GrownWorld
import Equiv.Fill
import Equiv.TaGrow
import Equiv.Chain
import Equiv.Passes
/-!
# A talloc buffer that grows until the world's answer fits

`mp_getcwd` asks the system for the working directory with a buffer of 20
bytes, and asks again with twice the size as long as the call fails with
`ERANGE`. The C side keeps the buffer in one talloc allocation, which
`talloc_realloc_size` moves; the port asks its world for the path of at
most so many bytes, in a loop function of its own.

* `GrownWorld`, one step at a time (`grownWorld_in`, `grownWorld_push`,
  `grownWorld_regrow`, ..): the frame of the whole call holds at every
  point of it, so each step only says what it changes.
* `Regrow.loopC`, `Regrow.stepR`: the two loops, with the callees left
  open.
* `Regrow.loop_agree`: they agree. The sizes double from any size on, and
  `CwdFits` says that no buffer of `allocBound` bytes (1 MiB) is too
  small, so the number of passes has a bound.
-/
open Achates
namespace Equiv

/-! ## The frame, one step at a time -/

/-- Every member of a block but its bytes, from the frame's equation. -/
theorem block_same {blk blk' : Block} {d : Array MByte} (he : { blk' with data := d } = blk) :
    blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
      blk'.kind = blk.kind ∧ blk'.parent = blk.parent ∧ blk'.dtor = blk.dtor := by
  subst he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem block_trans {a b c : Block} (h1 : { b with data := a.data } = a)
    (h2 : { c with data := b.data } = b) : { c with data := a.data } = a := by
  cases a; cases b; cases c
  simp only [Block.mk.injEq] at h1 h2 ⊢
  simp_all

theorem grownWorld_refl (m : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) : GrownWorld m m ctx rs :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], Array.getElem?_eq_getElem h, rfl, rfl, fun _ _ => rfl⟩,
    fun i _ hi hb _ => absurd (Array.getElem?_eq_some_iff.mp hb).1 (by omega)⟩

section
variable {m M M' : Mem} {ctx : Ptr} {rs rs' : List (Ptr × Nat)}

/-- What the frame says of one block the memory held. -/
theorem grownWorld_block (h : GrownWorld m M ctx rs) {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) :
    ∃ blk', M.blocks[b]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size ∧
      ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj b j) 1 r.1 r.2) → blk'.data[j]? = blk.data[j]? := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact h.2.1 b hlt

/-- A call that writes only the regions `rs'`: each is one of `rs`, or in a
block the run made. -/
theorem grownWorld_in (h : GrownWorld m M ctx rs) (hu : UnchangedIn M M' rs')
    (hrs : ∀ r ∈ rs', r ∈ rs ∨ ∃ b o, r.1 = .obj b o ∧ m.blocks.size ≤ b) :
    GrownWorld m M' ctx rs := by
  refine ⟨Nat.le_trans h.1 hu.1, fun i hi => ?_, fun i blk hi hb hl => ?_⟩
  · obtain ⟨b1, hb1, he1, hs1, hd1⟩ := h.2.1 i hi
    obtain ⟨b2, hb2, he2, hs2, hd2⟩ := unchangedIn_some hu hb1
    refine ⟨b2, hb2, block_trans he1 he2, hs2.trans hs1, fun j hj => ?_⟩
    refine (hd2 j fun r hr => ?_).trans (hd1 j hj)
    rcases hrs r hr with hr' | ⟨b, o, he, hb⟩
    · exact hj r hr'
    · rw [he]
      exact Or.inl (show i ≠ b by omega)
  · by_cases hi' : i < M.blocks.size
    · obtain ⟨b2, hb2, he2, -, -⟩ := hu.2.1 i hi'
      rw [hb] at hb2
      obtain rfl := Option.some.inj hb2
      obtain ⟨hl2, hro, -, hk, hp, hdt⟩ := block_same he2
      rcases h.2.2 i _ hi (Array.getElem?_eq_getElem hi') (hl2.symm.trans hl) with
        ⟨h1, h2⟩ | ⟨⟨h1, h2, h3⟩, h4⟩
      · exact Or.inl ⟨hk.trans h1, hp.trans h2⟩
      · exact Or.inr ⟨⟨hk.trans h1, hro.trans h2, hdt.trans h3⟩, hp.trans h4⟩
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hu.2.2 i hlt (by omega)] at hl
      exact absurd hl Bool.false_ne_true

/-- A call that writes nothing. -/
theorem grownWorld_unchanged (h : GrownWorld m M ctx rs) (hu : Unchanged M M') :
    GrownWorld m M' ctx rs :=
  grownWorld_in (rs' := []) h (Host.unchangedIn_of_unchanged hu []) fun _ hr => absurd hr List.not_mem_nil

/-- A call of `getenv`, which may add blocks of the world's memory. -/
theorem grownWorld_world (h : GrownWorld m M ctx rs) (hs : M.blocks.size ≤ M'.blocks.size)
    (hk : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i])
    (hn : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none) : GrownWorld m M' ctx rs := by
  refine ⟨Nat.le_trans h.1 hs, fun i hi => ?_, fun i blk hi hb hl => ?_⟩
  · obtain ⟨b1, hb1, hr⟩ := h.2.1 i hi
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
    exact ⟨_, hk i hlt, hr⟩
  · by_cases hi' : i < M.blocks.size
    · rw [hk i hi'] at hb
      obtain rfl := Option.some.inj hb
      exact h.2.2 i _ hi (Array.getElem?_eq_getElem hi') hl
    · exact Or.inr (hn i blk (by omega) hb hl)

/-- A new talloc allocation under the parent. -/
theorem grownWorld_push (h : GrownWorld m M ctx rs) (blk : Block) (hk : blk.kind = .talloc)
    (hp : blk.parent = parentOf ctx) :
    GrownWorld m { M with blocks := M.blocks.push blk } ctx rs := by
  have h1 := h.1
  refine ⟨?_, fun i hi => ?_, fun i b hi hb hl => ?_⟩
  · show _ ≤ (M.blocks.push blk).size
    rw [Array.size_push]; omega
  · obtain ⟨b1, hb1, hr⟩ := h.2.1 i hi
    refine ⟨b1, ?_, hr⟩
    show (M.blocks.push blk)[i]? = _
    rw [Array.getElem?_push, if_neg (by omega), hb1]
  · change (M.blocks.push blk)[i]? = _ at hb
    rw [Array.getElem?_push] at hb
    split at hb
    · obtain rfl := Option.some.inj hb
      exact Or.inl ⟨hk, hp⟩
    · exact h.2.2 i b hi hb hl

/-- The end of an allocation the run made. -/
theorem grownWorld_kill (h : GrownWorld m M ctx rs) {b : Nat} (hb : m.blocks.size ≤ b) :
    GrownWorld m { M with blocks := M.blocks.modify b kill } ctx rs := by
  refine ⟨?_, fun i hi => ?_, fun i blk hi hbk hl => ?_⟩
  · show _ ≤ (M.blocks.modify b kill).size
    rw [Array.size_modify]; exact h.1
  · obtain ⟨b1, hb1, hr⟩ := h.2.1 i hi
    refine ⟨b1, ?_, hr⟩
    show (M.blocks.modify b kill)[i]? = _
    rw [Array.getElem?_modify, if_neg (by omega), hb1]
  · change (M.blocks.modify b kill)[i]? = _ at hbk
    rw [Array.getElem?_modify] at hbk
    split at hbk
    · obtain ⟨b1, -, rfl⟩ := Option.map_eq_some_iff.mp hbk
      exact absurd hl Bool.false_ne_true
    · exact h.2.2 i blk hi hbk hl

theorem reparent_ne {b n : Nat} {blk : Block} (h : blk.parent ≠ some b) :
    reparent b n blk = blk := by
  unfold reparent
  rw [if_neg (by simpa using h)]

/-- `talloc_realloc_size` of an allocation the run made, which moves it: no
block the memory held is its child (`ParentsIn`), and none the run made
is. -/
theorem grownWorld_regrow (h : GrownWorld m M ctx rs) (hpar : ParentsIn m)
    (hctx : ∀ q, parentOf ctx = some q → q < m.blocks.size) {b : Nat} {old : Block}
    (hb : m.blocks.size ≤ b) (hold : old.parent = parentOf ctx) (n : Nat) :
    GrownWorld m { M with blocks := regrown M.blocks b old n } ctx rs := by
  have hbc : parentOf ctx ≠ some b := fun hc => by have := hctx b hc; omega
  have hs := h.1
  refine ⟨?_, fun i hi => ?_, fun i blk hi hbk hl => ?_⟩
  · show _ ≤ (regrown M.blocks b old n).size
    rw [regrown_size]; omega
  · obtain ⟨b1, hb1, he1, hrest⟩ := h.2.1 i hi
    refine ⟨b1, ?_, he1, hrest⟩
    show (regrown M.blocks b old n)[i]? = _
    rw [regrown_getElem?, if_neg (by omega), if_neg (by omega), hb1, Option.map_some,
      reparent_ne]
    intro hc
    rw [(block_same he1).2.2.2.2.1] at hc
    have := hpar i hi b hc
    omega
  · change (regrown M.blocks b old n)[i]? = _ at hbk
    rw [regrown_getElem?] at hbk
    split at hbk
    · obtain rfl := Option.some.inj hbk
      have hne : (moved old n).parent ≠ some b := by
        show old.parent ≠ some b
        rw [hold]; exact hbc
      rw [reparent_ne hne]
      exact Or.inl ⟨rfl, hold⟩
    · split at hbk
      · obtain ⟨b1, -, rfl⟩ := Option.map_eq_some_iff.mp hbk
        exact absurd hl Bool.false_ne_true
      · obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hbk
        rw [reparent_live] at hl
        have hc := h.2.2 i b1 hi hb1 hl
        have hne : b1.parent ≠ some b := by
          rcases hc with ⟨-, hp⟩ | ⟨-, hp⟩
          · rw [hp]; exact hbc
          · rw [hp]; exact fun h => Option.noConfusion h
        rw [reparent_ne hne]
        exact hc

/-- The end of a call with two locals: its frame, from one over the memory
with the locals in it, whose bytes the run may have written. -/
theorem grownWorld_pop {l1 l2 : Block} {n1 n2 : Nat}
    (h : GrownWorld { m with blocks := (m.blocks.push l1).push l2 } M ctx
      ((.obj m.blocks.size 0, n1) :: (.obj (m.blocks.size + 1) 0, n2) :: rs)) :
    GrownWorld m { M with blocks :=
      (M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill } ctx rs := by
  have hsz : ({ m with blocks := (m.blocks.push l1).push l2 } : Mem).blocks.size =
      m.blocks.size + 2 := by
    show ((m.blocks.push l1).push l2).size = _
    rw [Array.size_push, Array.size_push]
  have h1 := h.1
  rw [hsz] at h1
  have hget : ∀ i, ((M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill)[i]? =
      if m.blocks.size + 1 = i then
        (if m.blocks.size = i then (M.blocks[i]?).map kill else M.blocks[i]?).map kill
      else if m.blocks.size = i then (M.blocks[i]?).map kill else M.blocks[i]? := fun i => by
    rw [Array.getElem?_modify, Array.getElem?_modify]
  refine ⟨?_, fun i hi => ?_, fun i blk hi hbk hl => ?_⟩
  · show _ ≤ ((M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill).size
    rw [Array.size_modify, Array.size_modify]; omega
  · have hb0 : ({ m with blocks := (m.blocks.push l1).push l2 } : Mem).blocks[i]? =
        some m.blocks[i] := by
      show ((m.blocks.push l1).push l2)[i]? = _
      rw [Array.getElem?_push, if_neg (by rw [Array.size_push]; omega), Array.getElem?_push,
        if_neg (by omega), Array.getElem?_eq_getElem hi]
    obtain ⟨b1, hb1, he, hs, hd⟩ := grownWorld_block h hb0
    refine ⟨b1, ?_, he, hs, fun j hj => hd j fun r hr => ?_⟩
    · show ((M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill)[i]? = _
      rw [hget, if_neg (by omega), if_neg (by omega), hb1]
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact Or.inl (show i ≠ m.blocks.size by omega)
      · exact Or.inl (show i ≠ m.blocks.size + 1 by omega)
      · exact hj r hr
  · change ((M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill)[i]? = _ at hbk
    rw [hget] at hbk
    split at hbk
    · obtain ⟨b1, -, rfl⟩ := Option.map_eq_some_iff.mp hbk
      exact absurd hl Bool.false_ne_true
    · split at hbk
      · obtain ⟨b1, -, rfl⟩ := Option.map_eq_some_iff.mp hbk
        exact absurd hl Bool.false_ne_true
      · exact h.2.2 i blk (by rw [hsz]; omega) hbk hl

/-! ## What the frame carries -/

theorem grownWorld_access (h : GrownWorld m M ctx rs) {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (ha : AccessOk m b o n al w) : AccessOk M b o n al w := by
  unfold AccessOk at ha ⊢
  split at ha
  · rename_i blk hb
    obtain ⟨b1, hb1, he, hs, -⟩ := grownWorld_block h hb
    obtain ⟨hl, hro, hal, -⟩ := block_same he
    simp only [hb1, hl, hro, hal, hs]
    exact ha
  · exact ha.elim

theorem grownWorld_writable (h : GrownWorld m M ctx rs) {p : Ptr} {n al : Nat}
    (hw : Host.Writable m p n al) : Host.Writable M p n al := by
  obtain ⟨b, o, rfl, ha⟩ := hw
  exact ⟨b, o, rfl, grownWorld_access h ha⟩

theorem grownWorld_parent (h : GrownWorld m M ctx rs) {p : Ptr} (hp : TallocParent m p) :
    TallocParent M p := by
  rcases hp with rfl | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact Or.inl rfl
  · obtain ⟨b1, hb1, he, -, -⟩ := grownWorld_block h hb
    obtain ⟨h1, -, -, h2, -⟩ := block_same he
    exact Or.inr ⟨b, b1, rfl, hb1, h1.trans hl, h2.trans hk⟩

/-- A block that none of the regions is in. -/
theorem grownWorld_same (h : GrownWorld m M ctx rs) {i : Nat} (hi : i < m.blocks.size)
    (ha : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → i ≠ b) : M.blocks[i]? = m.blocks[i]? := by
  obtain ⟨b1, hb1, he, -, hd⟩ := h.2.1 i hi
  have hdata : b1.data = m.blocks[i].data := by
    apply Array.ext_getElem?
    intro j
    refine hd j fun r hr => ?_
    cases hr1 : r.1 with
    | obj b o => exact Or.inl (ha r hr b o hr1)
    | _ => trivial
  rw [hb1, Array.getElem?_eq_getElem hi]
  congr 1
  refine (show b1 = { b1 with data := b1.data } from rfl).trans ?_
  rw [hdata]
  exact he

theorem grownWorld_statics {init : M Unit} (h : GrownWorld m M ctx rs) (hst : StaticsReady init m)
    (ha : ∀ r ∈ rs, NotStatic init r.1) : StaticsReady init M := by
  obtain ⟨m0, hrun, hs, hk⟩ := hst
  refine ⟨m0, hrun, Nat.le_trans hs h.1, fun i hi => ?_⟩
  rw [grownWorld_same h (Nat.lt_of_lt_of_le hi hs) fun r hr b o he => ?_]
  · exact hk i hi
  · have := ha r hr m0 hrun b o he
    omega

/-- A region of the caller's memory that shares no block with the regions
the run writes. -/
theorem grownWorld_region (h : GrownWorld m M ctx rs) {p : Ptr} {bs : List Aeneas.Std.U8}
    (ha : ∀ r ∈ rs, ∀ b o b' o', p = .obj b o → r.1 = .obj b' o' → b ≠ b')
    (hr : Region m p bs) : Region M p bs := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := hr
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hsame := grownWorld_same h hlt fun r hr b' o' he => ha r hr b off b' o' rfl he
  exact ⟨b, off, blk, rfl, hsame.trans hb, hl, h0, hsz, hd⟩

/-- An allocation the run made has no child: `ta_free` frees it alone. -/
theorem grownWorld_leaf (h : GrownWorld m M ctx rs) (hpar : ParentsIn m)
    (hctx : ∀ q, parentOf ctx = some q → q < m.blocks.size) {b : Nat} {blk : Block}
    (hb : m.blocks.size ≤ b) (hbk : M.blocks[b]? = some blk) (hk : blk.kind = .talloc)
    (hd : blk.dtor = none) : TaLeaf M b := by
  have hs := h.1
  refine ⟨by rw [blockOf_eq hbk]; exact hk, by rw [blockOf_eq hbk]; exact hd,
    fun i hi hl hkt q hq => ?_⟩
  by_cases hi' : i < m.blocks.size
  · obtain ⟨b1, hb1, he, -, -⟩ := h.2.1 i hi'
    rw [Array.getElem?_eq_getElem hi] at hb1
    obtain rfl := Option.some.inj hb1
    rw [(block_same he).2.2.2.2.1] at hq
    have := hpar i hi' q hq
    exact ⟨by omega, by omega⟩
  · rcases h.2.2 i _ (by omega) (Array.getElem?_eq_getElem hi) hl with ⟨-, hp⟩ | ⟨⟨hst, -, -⟩, -⟩
    · rw [hp] at hq
      have := hctx q hq
      exact ⟨by omega, by omega⟩
    · rw [hst] at hkt
      cases hkt

end

/-- A new block with no parent leaves every parent in the memory. -/
theorem parentsIn_push {m : Mem} (h : ParentsIn m) (blk : Block) (hp : blk.parent = none) :
    ParentsIn { m with blocks := m.blocks.push blk } := by
  intro i hi q hq
  have hi' : i < (m.blocks.push blk).size := hi
  have hq' : ((m.blocks.push blk)[i]'hi').parent = some q := hq
  have hb : (m.blocks.push blk)[i]? = some ((m.blocks.push blk)[i]'hi') :=
    Array.getElem?_eq_getElem hi'
  show q < (m.blocks.push blk).size
  rw [Array.size_push]
  rw [Array.getElem?_push] at hb
  split at hb
  · rw [← Option.some.inj hb, hp] at hq'
    cases hq'
  · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [← he] at hq'
    have := h i hlt q hq'
    omega

end Equiv

/-! ## The two loops -/

namespace Equiv.Regrow

/-- The C side's loop: `cwd` fills the buffer `wd`, or fails; where it
fails with `ERANGE` the buffer moves to one of twice the size, and where
it fails otherwise the C side frees it and returns NULL. -/
def loopC (cwd : Ptr → U64 → M Ptr) (errnoAt : M Ptr) (loc : Ptr) (fuel : Nat)
    (talloc_ctx_v wd : Ptr) : M Ptr := do
  let mut wd_4 : Ptr := wd
  for _ in Fuel.mk fuel do
    let t22 : U64 ← Talloc.ta_get_size wd_4
    let t23 : Ptr ← cwd wd_4 t22
    let t24 : Bool ← Ptr.isNull t23
    if !t24 then break
    let t25 : Ptr ← errnoAt
    let t26 : I32 ← Mem.load I32 t25
    if (t26 != (34 : I32)) then
      Talloc.ta_free wd_4
      return Ptr.null
    let t27 : U64 ← Talloc.ta_get_size wd_4
    let t28 : U64 ← Talloc.ta_calc_array_size (1 : U64) (t27 * (SInt.toU 64 (2 : I32)))
    let t29 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v wd_4 t28
    let t30 : Ptr ← Talloc.ta_dbg_set_loc t29 loc
    wd_4 := t30
  return wd_4

/-- One pass of the C side's loop, and the loop again. -/
theorem loopC_succ (cwd : Ptr → U64 → M Ptr) (errnoAt : M Ptr) (loc : Ptr) (fuel : Nat)
    (ctx wd : Ptr) :
    loopC cwd errnoAt loc (fuel + 1) ctx wd = (do
      let t22 : U64 ← Talloc.ta_get_size wd
      let t23 : Ptr ← cwd wd t22
      let t24 : Bool ← Ptr.isNull t23
      if !t24 then pure wd else do
        let t25 : Ptr ← errnoAt
        let t26 : I32 ← Mem.load I32 t25
        if (t26 != (34 : I32)) then do
          Talloc.ta_free wd
          pure Ptr.null
        else do
          let t27 : U64 ← Talloc.ta_get_size wd
          let t28 : U64 ← Talloc.ta_calc_array_size (1 : U64) (t27 * (SInt.toU 64 (2 : I32)))
          let t29 : Ptr ← Talloc.ta_xrealloc_size ctx wd t28
          let t30 : Ptr ← Talloc.ta_dbg_set_loc t29 loc
          loopC cwd errnoAt loc fuel ctx t30) := by
  unfold loopC
  simp only [forIn_fuel_succ, bind_assoc]
  refine bind_congr fun t22 => bind_congr fun t23 => bind_congr fun t24 => ?_
  cases t24
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
    refine bind_congr fun t25 => bind_congr fun t26 => ?_
    split <;> simp only [bind_assoc, pure_bind]

variable {H : Type}

/-- One call of the port's loop function, `self` for the calls it makes of
itself. -/
def stepR (gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (gcwd : H → Aeneas.Std.Usize →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H))
    (self : H → Aeneas.Std.Usize → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Bool →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H))
    (h : H) (size : Aeneas.Std.Usize) (wd : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))
    (failed : Bool) :
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H) :=
  match wd with
  | some v => .ok (some v, h)
  | none =>
    if failed then .ok (none, h)
    else gerr h >>= fun x =>
      if x.1 = 34#i32 then
        (size * 2#usize) >>= fun size1 => gcwd x.2 size1 >>= fun y => self y.2 size1 y.1 failed
      else self x.2 size none true

/-- The port's product by 2, below the bound of the buffer. -/
theorem usize_double (x : Aeneas.Std.Usize) (h : x.val < 2 * allocBound) :
    ∃ y : Aeneas.Std.Usize, (x * 2#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok y ∧
      y.val = x.val * 2 := by
  have hm : x.val * (2#usize : Aeneas.Std.Usize).val ≤ Aeneas.Std.UScalar.max .Usize := by
    rw [Aeneas.Std.UScalar.max_USize_eq]
    refine Nat.le_trans ?_ usize_max_ge
    show x.val * 2 ≤ 4294967295
    unfold allocBound at h
    omega
  obtain ⟨y, hy, hv⟩ := spec_exists (Aeneas.Std.UScalar.mul_spec hm)
  exact ⟨y, hy, hv⟩

section
variable {e ctx loc : Ptr} {errnoAt : M Ptr}
  {gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {cwd : Ptr → U64 → M Ptr}
  {gcwd : H → Aeneas.Std.Usize →
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)}
  {loopR : H → Aeneas.Std.Usize → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Bool →
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)}

/-- What the two loops return: the buffer with the port's bytes in it, or
NULL and the same `errno`. -/
def Out (gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)) (e ctx : Ptr) (m : Mem)
    (rs : List (Ptr × Nat)) (r : Ptr) (m' : Mem)
    (y : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H) : Prop :=
  GrownWorld m m' ctx rs ∧ OptCStr m' r (y.1.map (·.val)) ∧
    (r = Ptr.null → Host.ErrnoIs gerr e m' y.2)

/-- The loop, from a buffer of `size` bytes, where `k` more doublings reach
`allocBound`: the C side goes on from a memory that holds the buffer at the
block `b`, an allocation of its own under the parent, and the port from the
question it asks its world next. -/
theorem loop_agree (hcwd : Host.WithErrno.getcwd e gerr cwd gcwd)
    (herr : Host.errnoLocation e errnoAt gerr) (hfits : Host.CwdFits gerr gcwd allocBound)
    (hloop : ∀ h size wd failed, loopR h size wd failed = stepR gerr gcwd loopR h size wd failed)
    {m : Mem} {rs : List (Ptr × Nat)} (hin : (e, 4) ∈ rs) (he : Host.Writable m e 4 4)
    (hpar : ParentsIn m) (hctx : TallocParent m ctx) (k : Nat) :
    ∀ (fuel : Nat) (M : Mem) (h : H) (b : Nat) (blk : Block) (size : Aeneas.Std.Usize),
      k < fuel → allocBound ≤ size.val * 2 ^ k → 0 < size.val → size.val < 2 * allocBound →
      GrownWorld m M ctx rs → m.blocks.size ≤ b → M.blocks[b]? = some blk → blk.live = true →
      blk.kind = .talloc → blk.readonly = false → blk.dtor = none →
      blk.parent = parentOf ctx → blk.data.size = size.val →
      Agree (Out gerr e ctx m rs) ((loopC cwd errnoAt loc fuel ctx (.obj b 0)).run M)
        (gcwd h size >>= fun y => loopR y.2 size y.1 false) := by
  have hpc := parentOf_lt hctx
  obtain ⟨be, oe, rfl, hea⟩ := he
  have hbe : be < m.blocks.size := accessOk_lt hea
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro fuel M h b blk size hkf hbig hpos hlt hG hmb hb hl hkd hro hdt hpa hsz
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hn : (UInt.ofNat 64 blk.data.size).toNat = size.val := by
    rw [hsz]
    show (BitVec.ofNat 64 size.val).toNat = size.val
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold allocBound at hlt; omega)
  have hw : Host.Writable M (.obj be oe) 4 4 := ⟨be, oe, rfl, grownWorld_access hG hea⟩
  have hbuf : Host.Writable M (.obj b 0) (UInt.ofNat 64 blk.data.size).toNat 1 := by
    refine ⟨b, 0, rfl, ?_⟩
    unfold AccessOk
    simp only [hb]
    exact ⟨hl, le_refl _, by rw [hn, hsz]; simp, fun _ => hro, Or.inl (le_refl _)⟩
  have hap : ApartAt (.obj be oe) 4 (.obj b 0) (UInt.ofNat 64 blk.data.size).toNat :=
    Or.inl (show be ≠ b by omega)
  rw [loopC_succ]
  simp only [StateT.run_bind, run_ta_get_size_obj hb hl hkd, except_bind_ok]
  refine agree_bind_eq (equal_any_fuel (fun _ _ => rfl)
    (hcwd M h (.obj b 0) _ size hn.symm (by rw [hn]; exact hpos) hw hbuf hap) 0) ?_
  rintro r M1 ⟨o, h1⟩ hg ⟨hu, ho⟩
  have hG1 : GrownWorld m M1 ctx rs := grownWorld_in hG hu fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl hin
    · exact Or.inr ⟨b, 0, rfl, hmb⟩
  obtain ⟨blk1, hb1, he1, hs1, -⟩ := unchangedIn_some hu hb
  obtain ⟨hl1, hro1, -, hk1, hp1, hd1⟩ := block_same he1
  rw [hl] at hl1
  rw [hkd] at hk1
  rw [hro] at hro1
  rw [hpa] at hp1
  rw [hdt] at hd1
  rw [hsz] at hs1
  cases o with
  | some v =>
    obtain ⟨rfl, -, hreg⟩ := ho
    have hnull : (Ptr.isNull (.obj b 0)).run M1 = .ok (false, M1) := by
      unfold Ptr.isNull
      simp only [StateT.run_bind, run_live hb1 hl1, except_bind_ok]
      rfl
    simp only [hnull, except_bind_ok, Bool.not_false, ite_true]
    rw [hloop]
    exact Or.inl ⟨_, _, rfl, _, rfl, hG1, hreg, fun hc => by cases hc⟩
  | none =>
    obtain ⟨rfl, herrno⟩ := ho
    obtain ⟨i, hi1, hi2⟩ := Host.errno_read herr herrno
    have hnull : (Ptr.isNull Ptr.null).run M1 = .ok (true, M1) := rfl
    simp only [hnull, herr.1 M1, hi2, except_bind_ok, Bool.not_true, Bool.false_eq_true,
      ite_false]
    rw [hloop]
    simp only [stepR, hi1, result_bind_ok, Bool.false_eq_true, ite_false]
    by_cases hi : i = 34#i32
    · -- `ERANGE`: the buffer moves to one of twice the size.
      have hsmall : size.val < allocBound := by
        by_contra hc
        exact hfits h size h1 i h1 (by omega) hg hi1 hi
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        refine ⟨k - 1, ?_⟩
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · simp only [pow_zero, Nat.mul_one] at hbig
          omega
        · omega
      subst hi
      have h34 : ((⟨(34#i32 : Aeneas.Std.I32).bv⟩ : I32) != (34 : I32)) = false := by decide
      obtain ⟨size2, hsz2, hv2⟩ := usize_double size hlt
      have hn2 : (UInt.ofNat 64 blk1.data.size * SInt.toU 64 (2 : I32)).toNat = size2.val := by
        rw [hs1, hv2]
        show (BitVec.ofNat 64 size.val * (SInt.toU 64 (2 : I32)).bv).toNat = _
        have h2 : (SInt.toU 64 (2 : I32)).bv = 2#64 := by decide
        rw [h2, BitVec.toNat_mul, BitVec.toNat_ofNat]
        unfold allocBound at hlt
        show size.val % 2 ^ 64 * 2 % 2 ^ 64 = _
        omega
      have hb2 : (regrown M1.blocks b blk1 size2.val)[M1.blocks.size]? =
          some (reparent b M1.blocks.size (moved blk1 size2.val)) := by
        rw [regrown_getElem?, if_pos rfl]
      have hG2 := grownWorld_regrow (old := blk1) hG1 hpar hpc hmb hp1 size2.val
      have hne : (moved blk1 size2.val).parent ≠ some b := by
        show blk1.parent ≠ some b
        rw [hp1]
        intro hc
        have := hpc b hc
        omega
      have hrun : (Talloc.ta_xrealloc_size ctx (.obj b 0)
          (UInt.ofNat 64 blk1.data.size * SInt.toU 64 (2 : I32))).run M1 =
          .ok (.obj M1.blocks.size 0,
            { M1 with blocks := regrown M1.blocks b blk1 size2.val }) := by
        rw [ta_xrealloc_eq, run_ta_realloc_obj hb1 hl1 hk1 _ (by rw [hn2]; omega)
          (by rw [hn2]; unfold Mem.allocLimit; unfold allocBound at hsmall; omega)
          (by rw [hn2, hs1]; omega), hn2]
      have hloc : (Talloc.ta_dbg_set_loc (.obj M1.blocks.size 0) loc).run
          { M1 with blocks := regrown M1.blocks b blk1 size2.val } =
          .ok (.obj M1.blocks.size 0,
            { M1 with blocks := regrown M1.blocks b blk1 size2.val }) :=
        run_ta_dbg_set_loc (Or.inr ⟨_, _, rfl, hb2, by rw [reparent_live]; rfl,
          by rw [reparent_kind]; rfl⟩) loc
      simp only [h34, Bool.false_eq_true, ite_false, run_ta_get_size_obj hb1 hl1 hk1,
        run_ta_calc_array_size_one, hrun, hloc, except_bind_ok, ite_true, hsz2, result_bind_ok]
      refine ih k' (Nat.lt_succ_self k') fuel _ h1 M1.blocks.size _ size2 (by omega) ?_
        (by omega) (by omega) hG2 hG1.1 hb2 (by rw [reparent_live]; rfl)
        (by rw [reparent_kind]; rfl) (by rw [reparent_readonly]; rfl) ?_ ?_ ?_
      · rw [hv2, Nat.mul_assoc, ← Nat.pow_succ']
        exact hbig
      · rw [reparent_dtor]
        exact hd1
      · rw [reparent_ne hne]
        exact hp1
      · rw [reparent_data, moved_size]
    · -- Any other error: the C side frees the buffer and returns NULL.
      have h34 : ((⟨i.bv⟩ : I32) != (34 : I32)) = true := by
        rw [bne_iff_ne]
        intro hc
        apply hi
        have hbv : i.bv = (34#i32 : Aeneas.Std.I32).bv := congrArg SInt.bv hc
        exact Aeneas.Std.IScalar.eq_of_val_eq (by
          unfold Aeneas.Std.IScalar.val; rw [hbv])
      have hlt1 : b < M1.blocks.size := (Array.getElem?_eq_some_iff.mp hb1).1
      have hlb : (M1.blocks[b]'hlt1).live = true := by
        rw [Array.getElem?_eq_getElem hlt1] at hb1
        rw [Option.some.inj hb1]
        exact hl1
      have hfree := run_ta_free_leaf (grownWorld_leaf hG1 hpar hpc hmb hb1 hk1 hd1) hlt1 hlb
      simp only [h34, ite_true, hfree, except_bind_ok, hi, ite_false]
      rw [hloop]
      refine Or.inl ⟨_, _, rfl, _, rfl, grownWorld_kill hG1 hmb, rfl, fun _ => ?_⟩
      refine ⟨i, h1, hi1, ?_⟩
      have hsame : ({ M1 with blocks := M1.blocks.modify b kill } : Mem).blocks[be]? =
          M1.blocks[be]? := by
        show (M1.blocks.modify b kill)[be]? = _
        rw [Array.getElem?_modify, if_neg (by omega)]
      rw [run_load_local hsame, hi2]
      rfl

/-- The buffer's first allocation, of 20 bytes, and the loop: at most 17
passes, for 20 bytes doubled 16 times are more than `allocBound`. -/
theorem start_agree (hcwd : Host.WithErrno.getcwd e gerr cwd gcwd)
    (herr : Host.errnoLocation e errnoAt gerr) (hfits : Host.CwdFits gerr gcwd allocBound)
    (hloop : ∀ h size wd failed, loopR h size wd failed = stepR gerr gcwd loopR h size wd failed)
    {oom : Nat → Ptr → M Ptr}
    (hoom : ∀ fuel M b o, (oom fuel (.obj b o)).run M = .ok (.obj b o, M)) {loc1 : Ptr}
    {m M : Mem} {rs : List (Ptr × Nat)} (hin : (e, 4) ∈ rs) (he : Host.Writable m e 4 4)
    (hpar : ParentsIn m) (hctx : TallocParent m ctx) (hG : GrownWorld m M ctx rs) (h : H)
    {fuel : Nat} (hf : 17 ≤ fuel) :
    Agree (Out gerr e ctx m rs)
      ((do
        let t18 : U64 ← Talloc.ta_calc_array_size (1 : U64) (SInt.toU 64 (20 : I32))
        let t19 : Ptr ← Talloc.ta_alloc_size ctx t18
        let t20 : Ptr ← Talloc.ta_dbg_set_loc t19 loc1
        let t21 : Ptr ← oom fuel t20
        loopC cwd errnoAt loc fuel ctx t21).run M)
      (gcwd h 20#usize >>= fun y => loopR y.2 20#usize y.1 false) := by
  have h20 : (SInt.toU 64 (20 : I32)).toNat = 20 := by decide
  have hal := run_ta_alloc_size (grownWorld_parent hG hctx) (SInt.toU 64 (20 : I32))
    (by rw [h20]; decide)
  have hnew : (M.blocks.push ({ data := Array.replicate (SInt.toU 64 (20 : I32)).toNat .undef,
      align := 16, kind := .talloc, parent := parentOf ctx } : Block))[M.blocks.size]? =
      some { data := Array.replicate (SInt.toU 64 (20 : I32)).toNat .undef, align := 16,
        kind := .talloc, parent := parentOf ctx } := Array.getElem?_push_size
  simp only [StateT.run_bind, run_ta_calc_array_size_one, hal, except_bind_ok,
    run_ta_dbg_set_loc (Or.inr ⟨_, _, rfl, hnew, rfl, rfl⟩), hoom]
  refine loop_agree hcwd herr hfits hloop hin he hpar hctx 16 fuel _ h _ _ 20#usize (by omega)
    (by decide) (by decide) (by decide) (grownWorld_push hG _ rfl rfl) hG.1 hnew rfl rfl rfl rfl
    rfl ?_
  rw [Array.size_replicate, h20]
  rfl

end

end Equiv.Regrow
