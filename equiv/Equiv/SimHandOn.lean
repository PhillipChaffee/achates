import Equiv.SimGrow
import Equiv.SimPort

/-!
# A function that hands on what a callee allocated

`mp_iconv_to_utf8` copies its `struct bstr` argument into a local and
returns it as it came, or what `bstr_sanitize_utf8_latin1 (NULL, buf)`
returns for it: the argument again, or a new allocation. The function
makes nothing itself, so the caller gets what the callee's caller gets
(`Grown`), once the function's locals have ended.

Two things are needed that the worlds of the other functions
(`Equiv/SimFrame.lean`, `Equiv/SimGrow.lean`) do not have.

* The callee's theorem asks that every block's parent is a block
  (`ParentsIn`), of the memory at its call, where the function's locals
  are. `Pristine m n` is the world of a function that has made its `n`
  locals and no call yet: the memory is the caller's and the locals, and
  a local has no parent. A store into a local keeps that (`St.keep`), so
  `St.parents` gives `ParentsIn` up to the first call.
* The callee's result must not be a view of one of the function's locals,
  which end before the caller reads it. The callee's theorem is stated
  for this with where an allocated result lies: in a block that the memory
  at its call did not have (`FreshBstr`, `Equiv/SimGrow.lean`).

`Making par m n` is the world after that: the blocks past the locals are
talloc allocations under `par` where they are live, which is what a callee
leaves that says `Grown`.
-/

namespace Equiv
open Achates

/-- The world of a function called at `m` that has made its `n` locals and
called nothing yet. -/
structure Pristine (m : Mem) (n : Nat) (M : Mem) : Prop where
  size : M.blocks.size = m.blocks.size + n
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk →
    blk.parent = none

/-- The world of a function called at `m`, with `n` locals, whose callees
allocate under `par` and write none of the caller's blocks. -/
abbrev Making (par : Option Nat) (m : Mem) (n : Nat) : Mem → Prop := World (Kin par) m n

section
variable {par : Option Nat} {m M M' : Mem} {n k : Nat} {fr : List Slot}

theorem Pristine.modify {j : Nat} {f : Block → Block} (h : Pristine m n M)
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Pristine m n { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine ⟨by simpa only [Array.size_modify] using h.size, fun i hi => ?_, fun i blk hi hb => ?_⟩
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact h.old i hi
  · simp only [Array.getElem?_modify] at hb
    split at hb
    · rename_i he
      subst he
      cases hM : M.blocks[m.blocks.size + j]? with
      | none => rw [hM] at hb; cases hb
      | some blk0 =>
        rw [hM] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        exact (congrArg Block.parent (hd blk0 hM)).trans (h.bare _ blk0 hi hM)
    · exact h.bare i blk hi hb

/-- The state of a function once its locals are made, as one that has
called nothing yet. -/
theorem Begin.pristine (h : Begin m fr M) (hn : fr.length = n) :
    St (Pristine m n) m.blocks.size fr M := by
  subst hn
  exact ⟨⟨h.size, h.old, h.bare⟩, h.slots, fun _ _ _ _ hd hW => hW.modify hd⟩

/-- Every block's parent is a block, as long as the function has called
nothing. -/
theorem St.parents (hS : St (Pristine m n) k fr M) (hm : ParentsIn m) : ParentsIn M := by
  intro i hi hl q hq
  have hW := hS.world
  by_cases h : i < m.blocks.size
  · have he : M.blocks[i] = m.blocks[i] := by
      have := hW.old i h
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem h] at this
      exact Option.some.inj this
    rw [he] at hq hl
    have := hm i h hl q hq
    have := hW.size
    omega
  · rw [hW.bare i _ (by omega) (Array.getElem?_eq_getElem hi)] at hq
    cases hq

/-- From the function's first call on: what it has made so far, nothing,
is what a callee that allocates under `par` may leave. -/
theorem St.making (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (par : Option Nat) : St (Making par m n) m.blocks.size fr M := by
  have hW := hS.world
  refine ⟨⟨Nat.le_of_eq hW.size.symm, hW.old, fun i blk hi hb => ?_, fun blk h hl => ?_⟩, hS.slots,
    fun M' j f hj _ hW' => hW'.modify (by omega) f⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    have := hW.size
    omega
  · rw [h] at hl
    cases hl

theorem World.grown (h : World (Kin par) m n M) {ctx : Ptr} (hc : parentOf ctx = par)
    (hG : Grown M M' ctx) : World (Kin par) m n M' := by
  obtain ⟨h1, h2, h3⟩ := hG
  have hsz := h.size
  refine ⟨Nat.le_trans hsz h1, fun i hi => ?_, fun i blk hi hb hl => ?_, h.dead⟩
  · have hi' : i < M.blocks.size := by omega
    rw [h2 i hi', ← Array.getElem?_eq_getElem hi']
    exact h.old i hi
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    by_cases hM : i < M.blocks.size
    · have he : M'.blocks[i] = M.blocks[i] := by
        have := h2 i hM
        rw [Array.getElem?_eq_getElem hlt] at this
        exact Option.some.inj this
      rw [he] at hl ⊢
      exact h.past i _ hi (Array.getElem?_eq_getElem hM) hl
    · rw [← hc]
      exact h3 i hlt (by omega) hl

/-- The state after a callee that allocated under `ctx` and wrote
nothing. -/
theorem St.grown (hS : St (Making par m n) k fr M) {ctx : Ptr} (hc : parentOf ctx = par)
    (hG : Grown M M' ctx) : St (Making par m n) k fr M' := by
  refine ⟨hS.world.grown hc hG, fun j s hj => ?_, hS.keep⟩
  obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact ⟨_, hG.2.1 _ hlt, hs⟩

/-- The end of a function whose callees allocated under `ctx`: its locals
end, and every other block is as it was. -/
theorem St.pop_making (hS : St (Making par m n) m.blocks.size fr M) {ctx : Ptr}
    (hc : parentOf ctx = par) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Grown m M' ctx ∧
      ∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  refine ⟨M', hrun, ⟨?_, fun i hi => ?_, fun i hi hk hl => ?_⟩, fun i hi => ?_⟩
  · have := hW.size
    omega
  · rw [hget, ite_eq_right (by omega), hW.old i hi, Array.getElem?_eq_getElem hi]
  · have hg := hget i
    rw [Array.getElem?_eq_getElem hi] at hg
    by_cases h : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [ite_eq_left h] at hg
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hg; cases hg
      | some blk =>
        rw [hM] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg] at hl
        cases hl
    · rw [ite_eq_right h] at hg
      rw [hc]
      exact hW.past i _ (by omega) hg.symm hl
  · rw [hget, ite_eq_right (by omega)]

/-- The end of the function's body, for `Sim.body`. -/
theorem St.left_making {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Making par m n) m.blocks.size fr M) {ctx : Ptr}
    (hc : parentOf ctx = par) (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Grown m M' ctx →
      (∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]?) →
      R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hG, hsame⟩ := hS.pop_making hc
  exact ⟨y, hr, M', hrun, h M' hG hsame⟩

/-- A view into a block made after the function's locals, once they have
ended. -/
theorem IsBstr.past {M0 : Mem} {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8} {l : Nat}
    (h : IsBstr M r y) (hf : FreshBstr M0 r) (h0 : l ≤ M0.blocks.size)
    (hsame : ∀ i, i < k ∨ l ≤ i → M'.blocks[i]? = M.blocks[i]?) : IsBstr M' r y := by
  obtain ⟨hsz, p, hp, hl, b, o, blk, rfl, hb, rest⟩ := h
  obtain ⟨b', hp', hb'⟩ := hf
  cases Except.ok.inj (hp.symm.trans hp')
  exact ⟨hsz, _, hp, hl, b, 0, blk, rfl, (hsame b (Or.inr (by omega))).trans hb, rest⟩

end

/-- `(a & x) != y` on an `int`, in C and in the port. -/
theorem flag_ne_test (a x y : I32) :
    ((SInt.band a x) != y) = true ↔ ((i32 a &&& i32 x) != i32 y) = true := by
  rw [bne_iff_ne, bne_iff_ne]
  exact not_congr ⟨fun h => by rw [← h]; rfl, fun h => by
    have h1 : i32 (SInt.band a x) = i32 y := h
    have h2 := congrArg Aeneas.Std.IScalar.bv h1
    cases y
    exact congrArg SInt.mk h2⟩

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that returns its `struct bstr` argument as it came where a
flag is set, and otherwise what a callee returns for it: the argument, or
an allocation under the parent `c`. `h` is the argument's hypothesis, `hp`
that the parents of the caller's blocks are blocks (`ParentsIn`), `m` the
memory, `hc` the callee's theorem, stated with where an allocated result
lies (`FreshBstr`), and `xs` the port's function and the constants it
names. -/
macro "sim_hand_on " h:ident &" parents " hp:ident &" mem " m:ident &" parent " c:ident
    &" call " hc:ident &" port " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    obtain ⟨h_size, -⟩ := $h
    sim_unfold
    sim_begin_as Equiv.Begin.pristine
    sim_lines
    have hpar := Equiv.St.parents hS $hp
    replace hS := Equiv.St.making hS rfl (Equiv.parentOf $c)
    have hnull : Equiv.TallocParent $m Achates.Ptr.null := Or.inl rfl
    sim_port [$xs,*]
    sim_if (Equiv.flag_ne_test _ _ _)
    · -- The flag is set: the argument.
      sim_lines
      exact Equiv.St.left_making hS rfl rfl rfl (fun M' hG _ => ⟨hG, rfl⟩)
    · -- What the callee returns.
      sim_lines
      have hsz := hS.world.size
      sim_call $hc
      rintro a M1 y - ⟨hG, hO⟩
      replace hS := Equiv.St.grown hS rfl hG
      sim_lines
      cases y with
      | none => exact Equiv.St.left_making hS rfl rfl rfl (fun M' hG' _ => ⟨hG', hO⟩)
      | some v =>
        refine Equiv.St.left_making hS rfl rfl rfl (fun M' hG' hsame => ?_)
        first
          | exact ⟨hG', Equiv.IsBstr.past hO.1 hO.2 hsz hsame⟩
          | exact ⟨hG', Equiv.IsBstr.past hO.1 hO.2 hsz hsame,
              hO.2.mono (Nat.le_trans (Nat.le_add_right _ _) hsz)⟩))

end Equiv
