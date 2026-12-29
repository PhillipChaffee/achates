import Equiv.Errno
import Equiv.GrownWorld
import Equiv.Fill
import Equiv.TaGrow
import Equiv.Chain
import Equiv.Passes
import Equiv.CStrViews
import Equiv.SlotView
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
* `Regrow.envOrCwd`, `Regrow.portSide`: the whole of both functions, which
  first take the value of an environment variable where it names the same
  directory as `"."` (the same device and inode), again with the callees
  left open. `Regrow.equal_envOrCwd` is their theorem; a generated proof
  names the callees and shows each fact about them.

Every step of the C side is told by what it leaves of the memory with its
two `struct stat` in it (`withStats`); `grownWorld_pop` ends them.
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
    intro hlc hc
    rw [(block_same he1).1] at hlc
    rw [(block_same he1).2.2.2.2.1] at hc
    have := hpar i hi hlc b hc
    omega
  · change (regrown M.blocks b old n)[i]? = _ at hbk
    rw [regrown_getElem?] at hbk
    split at hbk
    · obtain rfl := Option.some.inj hbk
      have hne : (moved old n).parent ≠ some b := by
        show old.parent ≠ some b
        rw [hold]; exact hbc
      rw [reparent_ne fun _ => hne]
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
          · rw [hp]; exact nofun
        rw [reparent_ne fun _ => hne]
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
  rw [← hdata] at he
  exact congrArg some he

theorem grownWorld_statics {init : Achates.M Unit} (h : GrownWorld m M ctx rs) (hst : StaticsReady init m)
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
    rw [(block_same he).1] at hl
    have := hpar i hi' hl q hq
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
  intro i hi hl q hq
  have hi' : i < (m.blocks.push blk).size := hi
  have hl' : ((m.blocks.push blk)[i]'hi').live = true := hl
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
    rw [← he] at hq' hl'
    have := h i hlt hl' q hq'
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

/-- What the two sides return: a block the run made with the port's bytes
in it, or NULL and the same `errno`. -/
def Out (gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)) (e ctx : Ptr) (m : Mem)
    (rs : List (Ptr × Nat)) (r : Ptr) (m' : Mem)
    (y : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H) : Prop :=
  GrownWorld m m' ctx rs ∧ OptCStr m' r (y.1.map (·.val)) ∧
    (∀ b o, r = .obj b o → m.blocks.size ≤ b) ∧ (r = Ptr.null → Host.ErrnoIs gerr e m' y.2)

/-- `errno`'s word, in a memory where its block is as it was. -/
theorem errnoIs_same {gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {b : Nat} {o : Int}
    {m m' : Mem} {h : H} (he : Host.ErrnoIs gerr (.obj b o) m h)
    (hs : m'.blocks[b]? = m.blocks[b]?) : Host.ErrnoIs gerr (.obj b o) m' h := by
  obtain ⟨v, h', hv, hl⟩ := he
  refine ⟨v, h', hv, ?_⟩
  rw [run_load_local hs, hl]
  rfl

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
    exact Or.inl ⟨_, _, rfl, _, rfl, hG1, hreg, fun b' o' he => by cases he; exact hmb,
      fun hc => by cases hc⟩
  | none =>
    obtain ⟨rfl, herrno⟩ := ho
    obtain ⟨i, hi1, hi2⟩ := Host.errno_read herr herrno
    have hnull : (Ptr.isNull Ptr.null).run M1 = .ok (true, M1) := rfl
    simp only [hnull, herr.1 M1, hi2, except_bind_ok, Bool.not_true, Bool.false_eq_true,
      ite_false, StateT.run_bind]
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
      simp only [h34, Bool.false_eq_true, ite_false, StateT.run_bind, run_ta_get_size_obj hb1 hl1 hk1,
        run_ta_calc_array_size_one, hrun, hloc, except_bind_ok, ite_true, hsz2, result_bind_ok]
      refine ih k' (Nat.lt_succ_self k') fuel _ h1 M1.blocks.size _ size2 (by omega) ?_
        (by omega) (by omega) hG2 hG1.1 hb2 (by rw [reparent_live]; rfl)
        (by rw [reparent_kind]; rfl) (by rw [reparent_readonly]; rfl) ?_ ?_ ?_
      · rw [hv2, Nat.mul_assoc, ← Nat.pow_succ']
        exact hbig
      · rw [reparent_dtor]
        exact hd1
      · rw [reparent_ne fun _ => hne]
        exact hp1
      · rw [reparent_data, moved_size]
    · -- Any other error: the C side frees the buffer and returns NULL.
      have h34 : ((⟨i.bv⟩ : I32) != (34 : I32)) = true := by
        rw [bne_iff_ne]
        intro hc
        apply hi
        have hbv : i.bv = (34#i32 : Aeneas.Std.I32).bv := congrArg SInt.bv hc
        exact Aeneas.Std.IScalar.eq_of_val_eq (congrArg BitVec.toInt hbv)
      have hlt1 : b < M1.blocks.size := (Array.getElem?_eq_some_iff.mp hb1).1
      have hlb : (M1.blocks[b]'hlt1).live = true := by
        rw [Array.getElem?_eq_getElem hlt1] at hb1
        rw [Option.some.inj hb1]
        exact hl1
      have hfree := run_ta_free_leaf (grownWorld_leaf hG1 hpar hpc hmb hb1 hk1 hd1) hlt1 hlb
      simp only [h34, ite_true, StateT.run_bind, StateT.run_pure, hfree, except_bind_ok, except_pure,
        hi, ite_false]
      rw [hloop]
      refine Or.inl ⟨_, _, rfl, _, rfl, grownWorld_kill hG1 hmb, rfl, nofun,
        fun _ => errnoIs_same ⟨i, h1, hi1, hi2⟩ ?_⟩
      show (M1.blocks.modify b kill)[be]? = _
      rw [Array.getElem?_modify, if_neg (by omega)]

/-- What the C side does where `PWD` is no answer: a buffer of 20 bytes,
and the loop. -/
def fromCwd (cwd : Ptr → U64 → M Ptr) (errnoAt : M Ptr) (oom : Nat → Ptr → M Ptr)
    (loc1 loc2 : Ptr) (fuel : Nat) (talloc_ctx_v : Ptr) : M Ptr := do
  let t18 : U64 ← Talloc.ta_calc_array_size (1 : U64) (SInt.toU 64 (20 : I32))
  let t19 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v t18
  let t20 : Ptr ← Talloc.ta_dbg_set_loc t19 loc1
  let t21 : Ptr ← oom fuel t20
  loopC cwd errnoAt loc2 fuel talloc_ctx_v t21

/-- It agrees with the port's first question and its loop: at most 17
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
      ((fromCwd cwd errnoAt oom loc1 loc fuel ctx).run M)
      (gcwd h 20#usize >>= fun y => loopR y.2 20#usize y.1 false) := by
  have h20 : (SInt.toU 64 (20 : I32)).toNat = 20 := by decide
  have hal := run_ta_alloc_size (grownWorld_parent hG hctx) (SInt.toU 64 (20 : I32))
    (by rw [h20]; decide)
  have hnew : (M.blocks.push (
      { data := Array.replicate (SInt.toU 64 (20 : I32)).toNat .undef, align := 16,
        kind := .talloc, parent := parentOf ctx } : Block))[M.blocks.size]? =
      some { data := Array.replicate (SInt.toU 64 (20 : I32)).toNat .undef, align := 16,
             kind := .talloc, parent := parentOf ctx } := Array.getElem?_push_size
  have hloc := run_ta_dbg_set_loc (m := { M with blocks := M.blocks.push (
      { data := Array.replicate (SInt.toU 64 (20 : I32)).toNat .undef, align := 16,
        kind := .talloc, parent := parentOf ctx } : Block) }) (p := .obj M.blocks.size 0)
    (Or.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc1
  unfold fromCwd
  simp only [StateT.run_bind, run_ta_calc_array_size_one, hal, except_bind_ok, hloc, hoom]
  refine loop_agree hcwd herr hfits hloop hin he hpar hctx 16 fuel _ h _ _ 20#usize (by omega)
    (by decide) (by decide) (by decide) (grownWorld_push hG _ rfl rfl) hG.1 hnew rfl rfl rfl rfl
    rfl ?_
  rw [Array.size_replicate, h20]
  rfl

end

/-! ## Strings -/

theorem deref_val (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    (Aeneas.Std.alloc.vec.Vec.deref v).val = v.val := by
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]

/-- The bytes a run finds in a string of the environment: those before the
first NUL. -/
theorem cnt_self {c : List Aeneas.Std.U8} (hz : ∀ x ∈ c, x ≠ 0#u8) : Loop.cnt c = c := by
  unfold Loop.cnt
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.takeWhile_cons_of_pos (by simpa using hz x (.head _)),
      ih fun y hy => hz y (.tail _ hy)]

theorem cnt_no_nul (s : List Aeneas.Std.U8) : ∀ x ∈ Loop.cnt s, x ≠ 0#u8 := fun x hx h =>
  Loop.cnt_nz s x hx (by rw [h]; exact Loop.toU8_zero)

/-- The port's `bstrdup0` of a slice: a vector of its content. -/
theorem bstrdup0_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ w, rmpv_misc.bstr.bstrdup0 s = .ok w ∧ w.val = Loop.cnt s.val := by
  unfold rmpv_misc.bstr.bstrdup0
  simp only [strndup_ok]
  refine ⟨_, rfl, ?_⟩
  show (Aeneas.Std.Slice.from _ _).val = _
  rw [Aeneas.Std.Slice.from_val]
  unfold cut Loop.cnt
  rw [List.take_of_length_le]
  show s.val.length ≤ (Aeneas.Std.Slice.len s).val
  exact Nat.le_of_eq (Aeneas.Std.Slice.len_val s).symm

/-- The port's `bstr0` always answers. -/
theorem bstr0_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) : ∃ y, rmpv_misc.bstr.bstr0 s = .ok y := by
  simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, strlen_cnt,
    Aeneas.Std.bind_ok, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; exact Loop.cnt_length_le s.val)]
  exact ⟨_, rfl⟩

/-- `talloc_strdup` of a short string. -/
theorem run_ta_xstrdup {M : Mem} {ctx : Ptr} {b : Nat} {o : Int} {c : List Aeneas.Std.U8}
    (hc : TallocParent M ctx) (hr : Region M (.obj b o) (c ++ [⟨0⟩])) (hz : ∀ x ∈ c, x ≠ 0#u8)
    (hl : c.length < allocBound) :
    (Talloc.ta_xstrdup ctx (.obj b o)).run M =
      .ok (.obj M.blocks.size 0, { M with blocks := M.blocks.push (
        { data := (List.map byte (c ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  unfold allocBound at hl
  have hn : (UInt.ofNat 64 c.length).toNat = c.length := uofNat_toNat_lt (by omega)
  have hcut : cut (c ++ [⟨0⟩]) c.length = c := by
    unfold cut
    rw [List.take_left]
    exact cnt_self hz
  unfold Talloc.ta_xstrdup
  rw [if_neg (by simp)]
  simp only [StateT.run_bind, Loop.run_cstr hr fun _ _ => rfl, cnt_self hz, except_bind_ok,
    List.length_map]
  rw [run_ta_xstrndup hc hr (by rw [hn]; simp)
    (by unfold Mem.allocLimit; simp only [List.length_append, List.length_singleton]; omega), hn,
    hcut]

/-- The bytes of a block just made. -/
theorem region_new (M : Mem) (cs : List Aeneas.Std.U8) (blk : Block)
    (hd : blk.data = (List.map byte cs).toArray) (hl : blk.live = true) :
    Region { M with blocks := M.blocks.push blk } (.obj M.blocks.size 0) cs := by
  refine ⟨_, _, blk, rfl, Array.getElem?_push_size, hl, le_refl _, by rw [hd]; simp,
    fun i hi => ?_⟩
  rw [hd]
  simp [List.getElem?_eq_getElem hi]

/-! ## The two locals -/

/-- One of the C side's two `struct stat`. -/
def statBlock : Block := { data := Array.replicate 144 .undef, align := 8, kind := .stack }

/-- The memory with both of them in it. -/
def withStats (m : Mem) : Mem := { m with blocks := (m.blocks.push statBlock).push statBlock }

theorem withStats_size (m : Mem) : (withStats m).blocks.size = m.blocks.size + 2 := by
  show ((m.blocks.push statBlock).push statBlock).size = _
  rw [Array.size_push, Array.size_push]

theorem withStats_old {m : Mem} {i : Nat} (hi : i < m.blocks.size) :
    (withStats m).blocks[i]? = m.blocks[i]? := by
  show ((m.blocks.push statBlock).push statBlock)[i]? = _
  rw [Array.getElem?_push, if_neg (by rw [Array.size_push]; omega), Array.getElem?_push,
    if_neg (by omega)]

theorem withStats_first (m : Mem) : (withStats m).blocks[m.blocks.size]? = some statBlock := by
  show ((m.blocks.push statBlock).push statBlock)[m.blocks.size]? = _
  rw [Array.getElem?_push, if_neg (by rw [Array.size_push]; omega), Array.getElem?_push,
    if_pos rfl]

theorem withStats_second (m : Mem) :
    (withStats m).blocks[m.blocks.size + 1]? = some statBlock := by
  show ((m.blocks.push statBlock).push statBlock)[m.blocks.size + 1]? = _
  rw [Array.getElem?_push, if_pos (by rw [Array.size_push])]

theorem run_alloca_first (m : Mem) : (Mem.alloca 144 8).run m =
    .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push statBlock }) :=
  s_alloca_lt 144 8 m (by decide)

theorem run_alloca_second (m : Mem) :
    (Mem.alloca 144 8).run { m with blocks := m.blocks.push statBlock } =
      .ok (.obj (m.blocks.size + 1) 0, withStats m) := by
  rw [s_alloca_lt 144 8 _ (by decide)]
  show Except.ok (Ptr.obj (m.blocks.push statBlock).size 0, _) = _
  rw [Array.size_push]
  rfl

/-- A local left undefined is as it was made. -/
theorem run_undefine_stat {M : Mem} {b : Nat} (hb : M.blocks[b]? = some statBlock) :
    (Mem.undefine (.obj b 0) 144).run M = .ok ((), M) := by
  unfold Mem.undefine Mem.fill
  have ha : AccessOk M b 0 (Array.replicate 144 MByte.undef).size 1 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨rfl, le_refl _, by simp [statBlock], fun _ => rfl, .inl (le_refl _)⟩
  rw [s_storeBytes ha]
  have he : M.blocks.modify b (fun blk =>
      { blk with data := write blk.data (Int.toNat 0) (Array.replicate 144 MByte.undef) }) =
      M.blocks := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_modify]
    split
    · rename_i hbi
      subst hbi
      rw [hb, Option.map_some]
      have hw : write statBlock.data (Int.toNat 0) (Array.replicate 144 MByte.undef) =
          statBlock.data := by
        apply Array.ext'
        rw [write_toList _ _ _ (by simp [statBlock])]
        simp [statBlock]
      rw [hw]
    · rfl
  rw [he]

/-- A string that ends in a NUL is in neither local, whose bytes are
undefined. -/
theorem region_not_stat {M : Mem} {b i : Nat} {o : Int} {c : List Aeneas.Std.U8}
    (hr : Region M (.obj b o) (c ++ [⟨0⟩])) (hi : M.blocks[i]? = some statBlock) : b ≠ i := by
  rintro rfl
  obtain ⟨_, _, blk, hp, hb, -, -, -, hd⟩ := hr
  cases hp
  rw [hi] at hb
  cases hb
  have h0 := hd 0 (by simp)
  rw [show statBlock.data = Array.replicate 144 MByte.undef from rfl, Array.getElem?_replicate]
    at h0
  split at h0
  · have := Option.some.inj h0
    cases this
  · cases h0

/-! ## Whether `PWD` names the working directory -/

/-- The C side, from its first `stat`. -/
def statSame (stat : Ptr → Ptr → M I32) (dot e_wd pwd dotst : Ptr) : M Bool := do
  let t5 : I32 ← stat e_wd pwd
  if t5 == (0 : I32) then
    let t7 : I32 ← stat dot dotst
    if t7 == (0 : I32) then
      let t9 : U64 ← Mem.load U64 pwd
      let t10 : U64 ← Mem.load U64 dotst
      if t9 == t10 then
        let t12 : Ptr ← Ptr.add pwd 1 8
        let t13 : U64 ← Mem.load U64 t12
        let t14 : Ptr ← Ptr.add dotst 1 8
        let t15 : U64 ← Mem.load U64 t14
        pure (t13 == t15)
      else pure false
    else pure false
  else pure false

/-- The port's `same_file_as_dot`. -/
def samePort {k : Aeneas.Std.Usize}
    (gstat : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H))
    (dot : Aeneas.Std.Array Aeneas.Std.U8 k) (h : H) (path : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.Result (Bool × H) := do
  let ((ok1, _, dev, ino), h1) ← gstat h path
  if ok1
  then
    let s ← Aeneas.Std.lift (Aeneas.Std.Array.to_slice dot)
    let ((dot_ok, _, dot_dev, dot_ino), h2) ← gstat h1 s
    if dot_ok
    then if dev = dot_dev
         then .ok (ino = dot_ino, h2)
         else .ok (false, h2)
    else .ok (false, h2)
  else .ok (false, h1)

theorem u64_beq (a b : Aeneas.Std.U64) : ((⟨a.bv⟩ : U64) == ⟨b.bv⟩) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro hc
    apply h
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    have : a = b := congrArg UInt.bv hc
    subst this
    rfl

/-- The member at a struct's start, read at the struct's address. -/
theorem load_first {α : Type} [CVal α] {M : Mem} {p : Ptr} {v : α} (h : FieldIs M p 0 α v) :
    (Mem.load α p).run M = .ok (v, M) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  simpa using hl

section
variable {e ctx : Ptr} {gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)}
  {stat : Ptr → Ptr → M I32}
  {gstat : H → Aeneas.Std.Slice Aeneas.Std.U8 →
    Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H)}
  {init : M Unit} {dot : Ptr} {k : Aeneas.Std.Usize} {dotR : Aeneas.Std.Array Aeneas.Std.U8 k}

/-- The two sides ask the world the same two questions, and compare the
same two numbers. -/
theorem stat_agree (hstat : Host.WithErrno.stat e gerr stat gstat)
    (hdot : ∀ M, StaticsReady init M → IsCStr M dot (Aeneas.Std.Array.to_slice dotR))
    (hdot0 : ∀ b ∈ (Aeneas.Std.Array.to_slice dotR).val, b ≠ ⟨0⟩)
    {m M : Mem} {rs : List (Ptr × Nat)} {pwd dotst : Ptr} (hst : StaticsReady init m)
    (hns : ∀ r ∈ rs, NotStatic init r.1) (hin : (e, 4) ∈ rs) (hin1 : (pwd, 144) ∈ rs)
    (hin2 : (dotst, 144) ∈ rs) (he : Host.Writable m e 4 4) (hw1 : Host.Writable m pwd 144 8)
    (hw2 : Host.Writable m dotst 144 8) (ha1 : ApartAt e 4 pwd 144) (ha2 : ApartAt e 4 dotst 144)
    (ha3 : ApartAt pwd 144 e 4) (ha4 : ApartAt pwd 144 dotst 144) (hG : GrownWorld m M ctx rs)
    {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (hp : IsCStr M p s) (hs : ∀ b ∈ s.val, b ≠ ⟨0⟩)
    (hpa : ∀ r ∈ rs, ApartAt p (s.val.length + 1) r.1 r.2) (h : H) :
    Agree (fun r m' y => GrownWorld m m' ctx rs ∧ IsCStr m' p s ∧ y.1 = r)
      ((statSame stat dot p pwd dotst).run M) (samePort gstat dotR h s) := by
  have hkeep : ∀ {A B : Mem} {q : Ptr}, (q, 144) ∈ rs → UnchangedIn A B [(e, 4), (q, 144)] →
      IsCStr A p s → IsCStr B p s := fun hq hu hr => region_past hu (fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rw [List.length_append, List.length_singleton]
    rcases hr' with rfl | rfl
    · exact hpa _ hin
    · exact hpa _ hq) hr
  have hgrow : ∀ {A B : Mem} {q : Ptr}, (q, 144) ∈ rs → UnchangedIn A B [(e, 4), (q, 144)] →
      GrownWorld m A ctx rs → GrownWorld m B ctx rs := fun hq hu hA =>
    grownWorld_in hA hu fun r hr' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact Or.inl hin
      · exact Or.inl hq
  have hzero : ∀ {r : I32} {ok : Bool}, (ok = true ↔ r = 0) → (r == (0 : I32)) = ok := by
    intro r ok hr
    cases ok
    · rw [beq_eq_false_iff_ne]
      exact fun hc => absurd (hr.mpr hc) Bool.false_ne_true
    · rw [hr.mp rfl]; rfl
  unfold statSame samePort
  simp only [StateT.run_bind]
  refine agree_bind_eq (equal_any_fuel (fun _ _ => rfl)
    (hstat M h p s pwd (grownWorld_writable hG he) hp hs (grownWorld_writable hG hw1) ha1) 0) ?_
  rintro r5 M1 ⟨⟨ok1, md1, dev1, ino1⟩, h1⟩ - ⟨hu1, hok1, -, hf1⟩
  have hG1 := hgrow hin1 hu1 hG
  have hp1 := hkeep hin1 hu1 hp
  simp only [hzero hok1]
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Or.inl ⟨_, _, rfl, _, rfl, hG1, hp1, rfl⟩
  | true =>
    obtain ⟨hd1, hi1, -⟩ := hf1 rfl
    simp only [ite_true, StateT.run_bind, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    refine agree_bind_eq (equal_any_fuel (fun _ _ => rfl)
      (hstat M1 h1 dot _ dotst (grownWorld_writable hG1 he)
        (hdot M1 (grownWorld_statics hG1 hst hns)) hdot0 (grownWorld_writable hG1 hw2) ha2) 0) ?_
    rintro r7 M2 ⟨⟨ok2, md2, dev2, ino2⟩, h2⟩ - ⟨hu2, hok2, -, hf2⟩
    have hG2 := hgrow hin2 hu2 hG1
    have hp2 := hkeep hin2 hu2 hp1
    simp only [hzero hok2]
    cases ok2 with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Or.inl ⟨_, _, rfl, _, rfl, hG2, hp2, rfl⟩
    | true =>
      obtain ⟨hd2, hi2, -⟩ := hf2 rfl
      have hpast : ∀ r ∈ [(e, 4), (dotst, 144)], ApartAt pwd 144 r.1 r.2 := fun r hr' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ha3
        · exact ha4
      have hd1' := fieldIs_past hu2 hpast (by decide) (by decide) hd1
      have hi1' := fieldIs_past hu2 hpast (by decide) (by decide) hi1
      simp only [ite_true, StateT.run_bind, load_first hd1', load_first hd2, except_bind_ok,
        u64_beq]
      by_cases hdev : dev1 = dev2
      · obtain ⟨q1, hq1, hl1⟩ := hi1'
        obtain ⟨q2, hq2, hl2⟩ := hi2
        simp only [hdev, decide_true, ite_true, StateT.run_bind, hq1, hl1, hq2, hl2,
          except_bind_ok, u64_beq, Aeneas.Std.uncurry_apply_pair]
        exact Or.inl ⟨_, _, rfl, _, rfl, hG2, hp2, rfl⟩
      · simp only [hdev, decide_false, Bool.false_eq_true, ite_false, ite_true,
          Aeneas.Std.uncurry_apply_pair]
        exact Or.inl ⟨_, _, rfl, _, rfl, hG2, hp2, rfl⟩

end

/-! ## The whole function -/

/-- The C side, but for its callees and its string literals. -/
def envOrCwd (getenv : Ptr → M Ptr) (stat : Ptr → Ptr → M I32) (cwd : Ptr → U64 → M Ptr)
    (errnoAt : M Ptr) (toBstr : Nat → Ptr → M Agg) (isAbs : Nat → Agg → M Bool)
    (oom : Nat → Ptr → M Ptr) (nm dot loc1 loc2 : Ptr) (fuel : Nat) (talloc_ctx : Ptr) :
    M Ptr := do
  let pwd_st_2 ← Mem.alloca 144 8
  let dot_st_3 ← Mem.alloca 144 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let t1 : Ptr ← getenv nm
    let mut e_wd_1 : Ptr := t1
    Mem.undefine pwd_st_2 144
    Mem.undefine dot_st_3 144
    let mut t4 : Bool := false
    if (e_wd_1 != Ptr.null) then
      let t2 : Agg ← toBstr fuel e_wd_1
      let t3 : Bool ← isAbs fuel t2
      t4 := ((SInt.ofBool 32 t3) != 0)
    let mut t6 : Bool := false
    if t4 then
      let t5 : I32 ← stat e_wd_1 pwd_st_2
      t6 := (t5 == (0 : I32))
    let mut t8 : Bool := false
    if t6 then
      let t7 : I32 ← stat dot dot_st_3
      t8 := (t7 == (0 : I32))
    let mut t11 : Bool := false
    if t8 then
      let t9 : U64 ← Mem.load U64 pwd_st_2
      let t10 : U64 ← Mem.load U64 dot_st_3
      t11 := (t9 == t10)
    let mut t16 : Bool := false
    if t11 then
      let t12 : Ptr ← Ptr.add pwd_st_2 1 8
      let t13 : U64 ← Mem.load U64 t12
      let t14 : Ptr ← Ptr.add dot_st_3 1 8
      let t15 : U64 ← Mem.load U64 t14
      t16 := (t13 == t15)
    if t16 then
      let t17 : Ptr ← Talloc.ta_xstrdup talloc_ctx_v e_wd_1
      return t17
    let t18 : U64 ← Talloc.ta_calc_array_size (1 : U64) (SInt.toU 64 (20 : I32))
    let t19 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v t18
    let t20 : Ptr ← Talloc.ta_dbg_set_loc t19 loc1
    let t21 : Ptr ← oom fuel t20
    let mut wd_4 : Ptr := t21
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
      let t30 : Ptr ← Talloc.ta_dbg_set_loc t29 loc2
      wd_4 := t30
    return wd_4
    : M Ptr)
  Mem.popFrame [pwd_st_2, dot_st_3]
  pure result

/-- What is between the two locals and their end, with each question the
C side asks inside the answer to the one before. -/
def answer (getenv : Ptr → M Ptr) (stat : Ptr → Ptr → M I32) (cwd : Ptr → U64 → M Ptr)
    (errnoAt : M Ptr) (toBstr : Nat → Ptr → M Agg) (isAbs : Nat → Agg → M Bool)
    (oom : Nat → Ptr → M Ptr) (nm dot loc1 loc2 : Ptr) (fuel : Nat) (ctx pwd dotst : Ptr) :
    M Ptr := do
  let t1 : Ptr ← getenv nm
  Mem.undefine pwd 144
  Mem.undefine dotst 144
  if t1 != Ptr.null then
    let t2 : Agg ← toBstr fuel t1
    let t3 : Bool ← isAbs fuel t2
    if t3 then
      let same : Bool ← statSame stat dot t1 pwd dotst
      if same then Talloc.ta_xstrdup ctx t1
      else fromCwd cwd errnoAt oom loc1 loc2 fuel ctx
    else fromCwd cwd errnoAt oom loc1 loc2 fuel ctx
  else fromCwd cwd errnoAt oom loc1 loc2 fuel ctx

theorem bind_left {α β : Type} {x y : M α} (h : x = y) (f : α → M β) : x >>= f = y >>= f := by
  rw [h]

theorem envOrCwd_eq (getenv : Ptr → M Ptr) (stat : Ptr → Ptr → M I32) (cwd : Ptr → U64 → M Ptr)
    (errnoAt : M Ptr) (toBstr : Nat → Ptr → M Agg) (isAbs : Nat → Agg → M Bool)
    (oom : Nat → Ptr → M Ptr) (nm dot loc1 loc2 : Ptr) (fuel : Nat) (ctx : Ptr) :
    envOrCwd getenv stat cwd errnoAt toBstr isAbs oom nm dot loc1 loc2 fuel ctx = (do
      let pwd ← Mem.alloca 144 8
      let dotst ← Mem.alloca 144 8
      let result ←
        answer getenv stat cwd errnoAt toBstr isAbs oom nm dot loc1 loc2 fuel ctx pwd dotst
      Mem.popFrame [pwd, dotst]
      pure result) := by
  have hT : ((SInt.ofBool 32 true) != 0) = true := by decide
  have hF : ((SInt.ofBool 32 false) != 0) = false := by decide
  unfold envOrCwd
  refine bind_congr fun pwd => bind_congr fun dotst => bind_left ?_ _
  unfold answer
  refine bind_congr fun t1 => bind_congr fun _ => bind_congr fun _ => ?_
  cases t1 != Ptr.null
  · simp only [Bool.false_eq_true, ite_false] <;> rfl
  simp only [ite_true, bind_assoc, pure_bind]
  refine bind_congr fun t2 => bind_congr fun t3 => ?_
  cases t3
  · simp only [hF, Bool.false_eq_true, ite_false] <;> rfl
  simp only [hT, ite_true, statSame, bind_assoc, pure_bind]
  refine bind_congr fun t5 => ?_
  cases t5 == (0 : I32)
  · simp only [Bool.false_eq_true, ite_false, pure_bind] <;> rfl
  simp only [ite_true, bind_assoc, pure_bind]
  refine bind_congr fun t7 => ?_
  cases t7 == (0 : I32)
  · simp only [Bool.false_eq_true, ite_false, pure_bind] <;> rfl
  simp only [ite_true, bind_assoc, pure_bind]
  refine bind_congr fun t9 => bind_congr fun t10 => ?_
  cases t9 == t10
  · simp only [Bool.false_eq_true, ite_false, pure_bind] <;> rfl
  simp only [ite_true, bind_assoc, pure_bind]
  refine bind_congr fun t12 => bind_congr fun t13 => bind_congr fun t14 =>
    bind_congr fun t15 => ?_
  cases t13 == t15
  · simp only [Bool.false_eq_true, ite_false] <;> rfl
  · simp only [ite_true] <;> rfl

/-- The port, but for its world, one callee and its three loop functions
(one for each place its loop is reached from). -/
def portSide {k1 k2 : Aeneas.Std.Usize}
    (ggetenv : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H))
    (gstat : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H))
    (gcwd : H → Aeneas.Std.Usize →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H))
    (gabs : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result Bool)
    (loop0 loop1 loop2 : H → Aeneas.Std.Usize → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) →
      Bool → Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H))
    (nm : Aeneas.Std.Array Aeneas.Std.U8 k1) (dot : Aeneas.Std.Array Aeneas.Std.U8 k2) (h : H) :
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H) := do
  let s ← Aeneas.Std.lift (Aeneas.Std.Array.to_slice nm)
  let (o, h1) ← ggetenv h s
  match o with
  | none =>
    let (wd, h2) ← gcwd h1 20#usize
    loop0 h2 20#usize wd false
  | some e_wd =>
    let s1 := Aeneas.Std.alloc.vec.Vec.deref e_wd
    let e_wd1 ← rmpv_misc.bstr.bstrdup0 s1
    let s2 := Aeneas.Std.alloc.vec.Vec.deref e_wd1
    let b ← gabs s2
    if b
    then
      let s3 := Aeneas.Std.alloc.vec.Vec.deref e_wd1
      let (b1, h2) ← samePort gstat dot h1 s3
      if b1
      then .ok (some e_wd1, h2)
      else
        let (wd, h3) ← gcwd h2 20#usize
        loop1 h3 20#usize wd false
    else
      let (wd, h2) ← gcwd h1 20#usize
      loop2 h2 20#usize wd false

section
variable {e ctx loc1 loc2 nm dot : Ptr} {init : M Unit} {m : Mem}
  {errnoAt : M Ptr} {gerr : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)}
  {cwd : Ptr → U64 → M Ptr}
  {gcwd : H → Aeneas.Std.Usize →
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)}
  {getenv : Ptr → M Ptr}
  {ggetenv : H → Aeneas.Std.Slice Aeneas.Std.U8 →
    Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)}
  {stat : Ptr → Ptr → M I32}
  {gstat : H → Aeneas.Std.Slice Aeneas.Std.U8 →
    Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H)}
  {toBstr : Nat → Ptr → M Agg} {isAbs : Nat → Agg → M Bool} {oom : Nat → Ptr → M Ptr}
  {gabs : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result Bool}
  {loop0 loop1 loop2 : H → Aeneas.Std.Usize → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) →
    Bool → Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)}
  {k1 k2 : Aeneas.Std.Usize} {nameR : Aeneas.Std.Array Aeneas.Std.U8 k1}
  {dotR : Aeneas.Std.Array Aeneas.Std.U8 k2}

/-- The two sides between the locals and their end. -/
theorem answer_agree (hst : StaticsReady init m) (hctx : TallocParent m ctx) (hpar : ParentsIn m)
    (he : Host.Writable m e 4 4) (hes : NotStatic init e)
    (hfits : Host.CwdFits gerr gcwd allocBound) (henv : Host.EnvFits ggetenv allocBound)
    (herr : Host.errnoLocation e errnoAt gerr) (hcwd : Host.WithErrno.getcwd e gerr cwd gcwd)
    (hget : Host.WithErrno.getenv e getenv ggetenv) (hstat : Host.WithErrno.stat e gerr stat gstat)
    (hname : ∀ M, StaticsReady init M → IsCStr M nm (Aeneas.Std.Array.to_slice nameR))
    (hname0 : ∀ b ∈ (Aeneas.Std.Array.to_slice nameR).val, b ≠ ⟨0⟩)
    (hdot : ∀ M, StaticsReady init M → IsCStr M dot (Aeneas.Std.Array.to_slice dotR))
    (hdot0 : ∀ b ∈ (Aeneas.Std.Array.to_slice dotR).val, b ≠ ⟨0⟩)
    (hb0 : ∀ fuel M p s, IsCStr M p s → Agree (fun r m' y => Unchanged M m' ∧ IsBstr m' r y)
      ((toBstr fuel p).run M) (rmpv_misc.bstr.bstr0 s))
    (habs : ∀ fuel M a s, StaticsReady init M → IsBstr M a s →
      Agree (fun r m' y => Unchanged M m' ∧ y = r) ((isAbs fuel a).run M) (gabs s))
    (hoom : ∀ fuel M b o, (oom fuel (.obj b o)).run M = .ok (.obj b o, M))
    (hl0 : ∀ h size wd failed, loop0 h size wd failed = stepR gerr gcwd loop0 h size wd failed)
    (hl1 : ∀ h size wd failed, loop1 h size wd failed = stepR gerr gcwd loop1 h size wd failed)
    (hl2 : ∀ h size wd failed, loop2 h size wd failed = stepR gerr gcwd loop2 h size wd failed)
    (h : H) {fuel : Nat} (hf : 17 ≤ fuel) :
    Agree (Out gerr e ctx (withStats m)
        [(.obj m.blocks.size 0, 144), (.obj (m.blocks.size + 1) 0, 144), (e, 4)])
      ((answer getenv stat cwd errnoAt toBstr isAbs oom nm dot loc1 loc2 fuel ctx
        (.obj m.blocks.size 0) (.obj (m.blocks.size + 1) 0)).run (withStats m))
      (portSide ggetenv gstat gcwd gabs loop0 loop1 loop2 nameR dotR h) := by
  obtain ⟨be, oe, rfl, hea⟩ := he
  have hbe : be < m.blocks.size := accessOk_lt hea
  have hsz := withStats_size m
  generalize hrs : ([(.obj m.blocks.size 0, 144), (.obj (m.blocks.size + 1) 0, 144),
    (.obj be oe, 4)] : List (Ptr × Nat)) = rs
  have hin1 : ((.obj m.blocks.size 0, 144) : Ptr × Nat) ∈ rs := by rw [← hrs]; simp
  have hin2 : ((.obj (m.blocks.size + 1) 0, 144) : Ptr × Nat) ∈ rs := by rw [← hrs]; simp
  have hin : ((.obj be oe, 4) : Ptr × Nat) ∈ rs := by rw [← hrs]; simp
  -- what the hypotheses say of the memory with the locals
  have hst2 : StaticsReady init (withStats m) := hst.frame fun i hi => withStats_old hi
  have hctx2 : TallocParent (withStats m) ctx := tallocParent_frame hctx fun i hi => withStats_old hi
  have hpar2 : ParentsIn (withStats m) := parentsIn_push (parentsIn_push hpar _ rfl) _ rfl
  have he2 : Host.Writable (withStats m) (.obj be oe) 4 4 := by
    refine ⟨be, oe, rfl, ?_⟩
    unfold AccessOk at hea ⊢
    rw [withStats_old hbe]
    exact hea
  have hlocal : ∀ b, (withStats m).blocks[b]? = some statBlock →
      Host.Writable (withStats m) (.obj b 0) 144 8 := fun b hb => by
    refine ⟨b, 0, rfl, ?_⟩
    unfold AccessOk
    rw [hb]
    exact ⟨rfl, le_refl _, by simp [statBlock], fun _ => rfl, .inr ⟨rfl, rfl⟩⟩
  have hns : ∀ r ∈ rs, NotStatic init r.1 := by
    have hnew : ∀ b, m.blocks.size ≤ b → NotStatic init (.obj b 0) := by
      intro b hb m0 hm0 b' o' hbo
      cases hbo
      obtain ⟨m1, hm1, hs1, -⟩ := hst
      rw [hm0] at hm1
      cases hm1
      omega
    rw [← hrs]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hnew _ (Nat.le_refl _)
    · exact hnew _ (Nat.le_succ _)
    · exact hes
  -- `getenv`
  unfold answer portSide
  simp only [StateT.run_bind, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine agree_bind_eq (equal_any_fuel (fun _ _ => rfl)
    (hget (withStats m) h nm _ (hname _ hst2) hname0) 0) ?_
  rintro r1 M1 ⟨o, h1⟩ hgo ⟨⟨hs1, hk1, hn1⟩, ho⟩
  have hG1 : GrownWorld (withStats m) M1 ctx rs :=
    grownWorld_world (grownWorld_refl _ _ _) hs1 hk1 hn1
  have hkept : ∀ b, (withStats m).blocks[b]? = some statBlock → M1.blocks[b]? = some statBlock :=
    fun b hb => by
      obtain ⟨hlt, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hk1 b hlt, hbe]
  have hb1 := hkept _ (withStats_first m)
  have hb2 := hkept _ (withStats_second m)
  simp only [run_undefine_stat hb1, run_undefine_stat hb2, except_bind_ok]
  cases o with
  | none =>
    obtain rfl : r1 = Ptr.null := ho
    simp only [show (Ptr.null != Ptr.null) = false from rfl, Bool.false_eq_true, ite_false]
    exact start_agree hcwd herr hfits hl0 hoom hin he2 hpar2 hctx2 hG1 h1 hf
  | some v =>
    obtain ⟨hreg, hape⟩ := ho
    have hv : v.val.length < allocBound := henv _ _ _ _ hgo
    obtain ⟨bs, os, rfl⟩ : ∃ b o, r1 = Ptr.obj b o := by
      obtain ⟨b, o, -, hp, -⟩ := hreg
      exact ⟨b, o, hp⟩
    have hn1' := region_not_stat hreg hb1
    have hn2' := region_not_stat hreg hb2
    -- the string's content, and the port's copy of it
    obtain ⟨w, hw, hwv⟩ := bstrdup0_ok (Aeneas.Std.alloc.vec.Vec.deref v)
    have hwv : (Aeneas.Std.alloc.vec.Vec.deref w).val = Loop.cnt v.val := by
      rw [deref_val, hwv, deref_val]
    have hw0 : ∀ b ∈ (Aeneas.Std.alloc.vec.Vec.deref w).val, b ≠ ⟨0⟩ := by
      rw [hwv]; exact cnt_no_nul _
    have hwl : (Aeneas.Std.alloc.vec.Vec.deref w).val.length ≤ v.val.length := by
      rw [hwv]; exact Loop.cnt_length_le _
    have hregw : IsCStr M1 (.obj bs os) (Aeneas.Std.alloc.vec.Vec.deref w) := by
      show Region _ _ _
      rw [hwv, ← Loop.take_cnt]
      exact Loop.region_take hreg _
    have hpa : ∀ r ∈ rs, ApartAt (.obj bs os)
        ((Aeneas.Std.alloc.vec.Vec.deref w).val.length + 1) r.1 r.2 := by
      rw [← hrs]
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact Or.inl hn1'
      · exact Or.inl hn2'
      · rcases hape with hne | hle | hle
        · exact Or.inl (Ne.symm hne)
        · exact Or.inr (Or.inr hle)
        · exact Or.inr (Or.inl (by push_cast at hle ⊢; omega))
    simp only [show (Ptr.obj bs os != Ptr.null) = true from rfl, ite_true, StateT.run_bind,
      Aeneas.Std.uncurry_apply_pair, hw, Aeneas.Std.bind_ok]
    -- the C side's view of the content
    obtain ⟨y0, hy0⟩ := bstr0_ok (Aeneas.Std.alloc.vec.Vec.deref v)
    have hy0w : y0 = Aeneas.Std.alloc.vec.Vec.deref w :=
      (Aeneas.Std.Slice.eq_iff _ _).mpr ((bstr0_cnt hy0).trans (by rw [deref_val, hwv]))
    subst hy0w
    have hregv : IsCStr M1 (.obj bs os) (Aeneas.Std.alloc.vec.Vec.deref v) := by
      unfold IsCStr
      rw [deref_val]
      exact hreg
    refine agree_call (hb0 fuel M1 _ (Aeneas.Std.alloc.vec.Vec.deref v) hregv) hy0 ?_
    rintro t2 M2 ⟨hu2, ht2⟩
    have hG2 := grownWorld_unchanged hG1 hu2
    have hkeep : ∀ {A B : Mem}, Unchanged A B →
        IsCStr A (.obj bs os) (Aeneas.Std.alloc.vec.Vec.deref w) →
        IsCStr B (.obj bs os) (Aeneas.Std.alloc.vec.Vec.deref w) := fun hu hr =>
      region_past (Host.unchangedIn_of_unchanged hu []) (fun _ hr => absurd hr List.not_mem_nil) hr
    refine agree_bind_eq (habs fuel M2 t2 _ (grownWorld_statics hG2 hst2 hns) ht2) ?_
    rintro t3 M3 b - ⟨hu3, rfl⟩
    have hG3 := grownWorld_unchanged hG2 hu3
    have hreg3 := hkeep hu3 (hkeep hu2 hregw)
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact start_agree hcwd herr hfits hl2 hoom hin he2 hpar2 hctx2 hG3 h1 hf
    | true =>
      simp only [ite_true, StateT.run_bind]
      refine agree_bind_eq (stat_agree hstat hdot hdot0 hst2 hns hin hin1 hin2 he2
        (hlocal _ (withStats_first m)) (hlocal _ (withStats_second m))
        (Or.inl (show be ≠ m.blocks.size by omega)) (Or.inl (show be ≠ m.blocks.size + 1 by omega))
        (Or.inl (show m.blocks.size ≠ be by omega))
        (Or.inl (show m.blocks.size ≠ m.blocks.size + 1 by omega)) hG3 hreg3 hw0 hpa h1) ?_
      rintro same M4 ⟨b1, h2⟩ - ⟨hG4, hreg4, hb1'⟩
      obtain rfl : b1 = same := hb1'
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact start_agree hcwd herr hfits hl1 hoom hin he2 hpar2 hctx2 hG4 h2 hf
      | true =>
        simp only [ite_true]
        rw [run_ta_xstrdup (grownWorld_parent hG4 hctx2) hreg4 hw0 (by omega)]
        exact Or.inl ⟨_, _, rfl, _, rfl, grownWorld_push hG4 _ rfl rfl,
          region_new M4 _ _ (by simp only [deref_val]) rfl, fun b o hbo => by cases hbo; exact hG4.1,
          fun hc => by cases hc⟩

/-- The theorem of a function of the shape of `mp_getcwd`, at its own
callees and string literals. -/
theorem equal_envOrCwd (hst : StaticsReady init m) (hctx : TallocParent m ctx)
    (hpar : ParentsIn m) (he : Host.Writable m e 4 4) (hes : NotStatic init e)
    (hfits : Host.CwdFits gerr gcwd allocBound) (henv : Host.EnvFits ggetenv allocBound)
    (herr : Host.errnoLocation e errnoAt gerr) (hcwd : Host.WithErrno.getcwd e gerr cwd gcwd)
    (hget : Host.WithErrno.getenv e getenv ggetenv) (hstat : Host.WithErrno.stat e gerr stat gstat)
    (hname : ∀ M, StaticsReady init M → IsCStr M nm (Aeneas.Std.Array.to_slice nameR))
    (hname0 : ∀ b ∈ (Aeneas.Std.Array.to_slice nameR).val, b ≠ ⟨0⟩)
    (hdot : ∀ M, StaticsReady init M → IsCStr M dot (Aeneas.Std.Array.to_slice dotR))
    (hdot0 : ∀ b ∈ (Aeneas.Std.Array.to_slice dotR).val, b ≠ ⟨0⟩)
    (hb0 : ∀ fuel M p s, IsCStr M p s → Agree (fun r m' y => Unchanged M m' ∧ IsBstr m' r y)
      ((toBstr fuel p).run M) (rmpv_misc.bstr.bstr0 s))
    (habs : ∀ fuel M a s, StaticsReady init M → IsBstr M a s →
      Agree (fun r m' y => Unchanged M m' ∧ y = r) ((isAbs fuel a).run M) (gabs s))
    (hoom : ∀ fuel M b o, (oom fuel (.obj b o)).run M = .ok (.obj b o, M))
    (hl0 : ∀ h size wd failed, loop0 h size wd failed = stepR gerr gcwd loop0 h size wd failed)
    (hl1 : ∀ h size wd failed, loop1 h size wd failed = stepR gerr gcwd loop1 h size wd failed)
    (hl2 : ∀ h size wd failed, loop2 h size wd failed = stepR gerr gcwd loop2 h size wd failed)
    (h : H) :
    Equal (fun r m' y => GrownWorld m m' ctx [(e, 4)] ∧ OptCStr m' r (y.1.map (·.val)) ∧
        (r = Ptr.null → Host.ErrnoIs gerr e m' y.2))
      (fun fuel => envOrCwd getenv stat cwd errnoAt toBstr isAbs oom nm dot loc1 loc2 fuel ctx) m
      (portSide ggetenv gstat gcwd gabs loop0 loop1 loop2 nameR dotR h) := by
  refine ⟨17, fun fuel hf => ?_⟩
  simp only [envOrCwd_eq, StateT.run_bind, run_alloca_first, except_bind_ok, Array.size_push]
  refine agree_bind_left (answer_agree hst hctx hpar he hes hfits henv herr hcwd hget hstat hname
    hname0 hdot hdot0 hb0 habs hoom hl0 hl1 hl2 h hf) ?_
  rintro r M ⟨o, h'⟩ ⟨hG, hO, hN, hE⟩
  obtain ⟨be, oe, rfl, hea⟩ := he
  have hbe : be < m.blocks.size := accessOk_lt hea
  have hsz := withStats_size m
  refine Or.inl ⟨r, { M with
    blocks := (M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill }, rfl, _, rfl,
    grownWorld_pop hG, ?_, fun hr => ?_⟩
  · cases o with
    | none => exact hO
    | some v =>
      obtain ⟨b, off, -, rfl, -⟩ := id hO
      have hb := hN b off rfl
      exact region_kill (m := { M with blocks := M.blocks.modify m.blocks.size kill })
        (region_kill hO (by omega)) (by omega)
  · refine errnoIs_same (hE hr) ?_
    show ((M.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill)[be]? = _
    rw [Array.getElem?_modify, if_neg (by omega), Array.getElem?_modify, if_neg (by omega)]

end

end Equiv.Regrow

/-! ## The generated theorem's side conditions -/

/-- The bytes of a string literal, `h : Region M p ([..] ++ [0])`, as those
of the slice the port makes of its array: `hname`, `hdot`. The list holds
the array's own definition, where it has one. -/
macro "regrow_literal " h:ident " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    unfold Equiv.IsCStr
    simp only [Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.make_val, $xs,*]
    exact $h))

/-- None of them is NUL: `hname0`, `hdot0`. -/
macro "regrow_no_nul" " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.make_val, $xs,*]
    decide))

/-- The equation of one of the port's three loop functions, from its
`eq_def` and the definition of `ERANGE`: `hl0`, `hl1`, `hl2`. -/
macro "regrow_eq " e:ident ", " n:ident : tactic => `(tactic| (
  intro h size wd failed
  refine ($e _ _ _ _ _).trans ?_
  unfold Equiv.Regrow.stepR
  cases wd with
  | some v => rfl
  | none =>
    cases failed with
    | true => rfl
    | false =>
      simp only [Aeneas.Std.core.option.Option.is_none, $n:ident, Bool.false_eq_true, ite_true,
        ite_false]
      try rfl))
