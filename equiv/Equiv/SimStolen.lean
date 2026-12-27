import Equiv.InRange
import Equiv.Loose
import Equiv.SimHandOn
import Equiv.Kin

/-!
# A function that moves what a callee allocated under its caller's context

`network.c`'s `header_to_utf8` asks one callee what a text is written in,
hands the text to a second one that returns it as it is or a new
allocation, and moves an allocation under the talloc context it was given
(`talloc_steal`). C asks for the allocation by comparing the two views'
pointers.

The second callee's theorem says that every live block it leaves is a
talloc allocation without a parent (`Grown` under NULL), not that there is
one. And two pointers into different blocks may compare equal in C, where
one is the end of its block. So the function's own theorem says that every
live block it leaves is a talloc allocation under the context, or one
without a parent (`GrownOrLoose`).

`Loosely par m n` is the world of such a function after its first call.
-/

namespace Equiv
open Achates

/-- A block that a function of this file or its callees made: dead, or a
talloc allocation under `par` or with no parent, with no destructor. -/
def KinOrLoose (par : Option Nat) (blk : Block) : Prop :=
  blk.live = true → blk.kind = .talloc ∧ (blk.parent = par ∨ blk.parent = none) ∧ blk.dtor = none

/-- The world of a function called at `m`, with `n` locals, that writes
none of the caller's blocks and moves allocations without a parent under
`par`. -/
abbrev Loosely (par : Option Nat) (m : Mem) (n : Nat) : Mem → Prop := World (KinOrLoose par) m n

section
variable {ctx : Ptr} {par : Option Nat} {m M M' : Mem} {n : Nat} {fr : List Slot}

/-- What a callee that allocates under NULL leaves, as a function that may
move it finds it. -/
theorem St.loosely (hS : St (Making none m n) m.blocks.size fr M) (hn : fr.length = n)
    (hB : AllBare (m.blocks.size + n) M) (par : Option Nat) : St (Loosely par m n) m.blocks.size fr M :=
  ⟨⟨hS.world.size, hS.world.old, fun i blk hi hb hl =>
      ⟨(hS.world.past i blk hi hb hl).1, .inr (hS.world.past i blk hi hb hl).2,
        hB i blk hi hb hl (hS.world.past i blk hi hb hl).1⟩,
      fun blk h hl => by rw [h] at hl; cases hl⟩,
    hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩

/-- A member of the caller's, read inside the function. -/
theorem St.member {W : Mem → Prop} [Quiet W m] {k : Nat} (hS : St W k fr M) {α : Type} [CVal α]
    {p : Ptr} {o : Int} {x : α} (h : FieldIs m p o α x) :
    ∃ q, (Ptr.add p 1 o).run M = .ok (q, M) ∧ (Mem.load α q).run M = .ok (x, M) :=
  fieldIs_kept (fun b o' hp => hS.old b (fieldIs_old h b o' hp)) h

/-- A function that has made its locals alone. -/
theorem St.bare (hS : St (Making par m n) m.blocks.size fr M) (hsz : M.blocks.size = m.blocks.size + n) :
    AllBare (m.blocks.size + n) M := fun i blk hi hb _ _ => by
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- What a callee that only allocated leaves, where its run gives no
allocation a destructor. -/
theorem AllBare.grown {k : Nat} (h : AllBare k M) (hG : Grown M M' ctx) (hK : KinStep par k M M') :
    AllBare k M' :=
  hK.bare (fun i _ ⟨blk, hb, hl⟩ => ⟨blk, by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hG.2.1 i hlt, hl⟩) h

/-- `p != q` for two pointers into views: C answers, and says no for a
pointer and itself. -/
theorem views_ne [Adjacency] {a c : Agg} {x y : Aeneas.Std.Slice Aeneas.Std.U8}
    (ha : IsBstr M a x) (hc : IsBstr M c y) :
    ∃ p q b, Agg.get Ptr a 0 = .ok p ∧ Agg.get Ptr c 0 = .ok q ∧
      (Ptr.ne p q).run M = .ok (b, M) ∧ (a = c → b = false) := by
  obtain ⟨-, p, hp, -, b, o, blk, rfl, hb, hl, -⟩ := ha
  obtain ⟨-, q, hq, -, b', o', blk', rfl, hb', hl', -⟩ := hc
  have hrun : ∃ r, (Ptr.eq (.obj b o) (.obj b' o')).run M = .ok (r, M) ∧
      ((Ptr.obj b o) = .obj b' o' → r = true) := by
    unfold Ptr.eq
    simp only [StateT.run_bind]
    rw [run_live hb hl]
    simp only [Equiv.except_bind_ok]
    rw [run_live hb' hl']
    simp only [Equiv.except_bind_ok]
    by_cases h : b = b'
    · subst h
      exact ⟨o == o', by rw [if_pos rfl]; rfl, fun he => by cases he; simp⟩
    · rw [if_neg h]
      split
      · exact ⟨_, rfl, fun he => absurd (by cases he; rfl) h⟩
      · exact ⟨_, rfl, fun he => absurd (by cases he; rfl) h⟩
  obtain ⟨r, hr, he⟩ := hrun
  refine ⟨_, _, !r, hp, hq, ?_, fun h => ?_⟩
  · unfold Ptr.ne
    rw [StateT.run_bind, hr]
    rfl
  · subst h
    rw [he (Except.ok.inj (hp.symm.trans hq))]
    rfl

/-- `talloc_steal (ctx, r.start)` of an allocation that a callee returned:
its parent is `ctx`'s block now, and its bytes are as they were. -/
theorem St.steal (hS : St (Loosely par m n) m.blocks.size fr M) (hn : fr.length = n)
    {ctx : Ptr} (hp : TallocParent m ctx) (hc : parentOf ctx = par) {r : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hy : IsBstr M r y)
    (hf : ∃ b : Nat, Agg.get Ptr r 0 = .ok (.obj b 0) ∧ m.blocks.size + n ≤ b) {p : Ptr} (hr : Agg.get Ptr r 0 = .ok p) :
    ∃ M', (Talloc.ta_steal_ ctx p).run M = .ok (p, M') ∧
      St (Loosely par m n) m.blocks.size fr M' ∧ IsBstr M' r y := by
  obtain ⟨b, hb0, hn'⟩ := hf
  obtain rfl := Except.ok.inj (hb0.symm.trans hr)
  obtain ⟨hsz, q, hq, hlen, b', o, blk, rfl, hb, hl, rest⟩ := hy
  cases Except.ok.inj (hb0.symm.trans hq)
  obtain ⟨hk, -, hd⟩ := hS.world.past b blk (by omega) hb hl
  have hpM : TallocParent M ctx := by
    rcases hp with rfl | ⟨d, x, rfl, hx, hl', hk'⟩
    · exact .inl rfl
    · exact .inr ⟨d, x, rfl, by
        rw [hS.world.old d (Array.getElem?_eq_some_iff.mp hx).1]; exact hx, hl', hk'⟩
  have hrun : (Talloc.ta_steal_ ctx (.obj b 0)).run M =
      .ok (.obj b 0, { M with blocks := M.blocks.modify b fun x => { x with parent := parentOf ctx } }) := by
    unfold Talloc.ta_steal_ Talloc.ta_set_parent
    simp only [StateT.run_bind, run_block (.inr ⟨b, blk, rfl, hb, hl, hk⟩ : TallocParent M (.obj b 0)),
      except_bind_ok, run_block hpM, parentOf]
    rfl
  have hget : ∀ i, i ≠ b → (M.blocks.modify b fun x => { x with parent := parentOf ctx })[i]? =
      M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  have hself : (M.blocks.modify b fun x => { x with parent := parentOf ctx })[b]? =
      some { blk with parent := parentOf ctx } := by
    rw [Array.getElem?_modify, ite_eq_left rfl, hb]
    rfl
  refine ⟨_, hrun, ⟨⟨by simpa only [Array.size_modify] using hS.world.size, fun i hi => ?_,
    fun i x hi hx hlx => ?_, hS.world.dead⟩, fun j s hj => ?_, hS.keep⟩,
    hsz, _, hq, hlen, b, 0, _, rfl, hself, hl, rest⟩
  · exact (hget i (by omega)).trans (hS.world.old i hi)
  · by_cases h : i = b
    · subst h
      cases hself.symm.trans hx
      exact ⟨hk, .inl hc, hd⟩
    · exact hS.world.past i x hi ((hget i h).symm.trans hx) hlx
  · obtain ⟨x, hx, hs⟩ := hS.slots j s hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hget _ (by omega)).trans hx, hs⟩

/-- A view of a block's bytes from its start, where the block is as it was. -/
theorem IsBstr.of_block {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M r y) {b : Nat}
    (hb : Agg.get Ptr r 0 = .ok (.obj b 0)) (hsame : M'.blocks[b]? = M.blocks[b]?) :
    IsBstr M' r y := by
  obtain ⟨hsz, p, hp, hl, b', o, blk, rfl, hb', rest⟩ := h
  cases Except.ok.inj (hb.symm.trans hp)
  exact ⟨hsz, _, hp, hl, b, 0, blk, rfl, hsame.trans hb', rest⟩

/-- The world of such a function once a callee has returned the allocation
`r`, which holds the bytes `y`, at the start of a block of its own. -/
structure Handed (par : Option Nat) (m : Mem) (n : Nat) (r : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) (M : Mem) : Prop where
  world : Loosely par m n M
  view : IsBstr M r y
  past : ∃ b : Nat, Agg.get Ptr r 0 = .ok (.obj b 0) ∧ m.blocks.size + n ≤ b

instance {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8} : Quiet (Handed par m n r y) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.world.size, fun h => h.world.old,
    fun h hU => ⟨h.world.trans hU, by
      obtain ⟨b, hb, -⟩ := h.past
      obtain ⟨-, p, hp, -, b', o, blk, rfl, hb', -⟩ := id h.view
      cases Except.ok.inj (hb.symm.trans hp)
      exact h.view.of_block hb ((Loop.unchanged_get hU hb').trans hb'.symm), h.past⟩⟩

/-- The world of the callee's allocation. -/
theorem St.handed (hS : St (Loosely par m n) m.blocks.size fr M) (hn : fr.length = n) {M0 : Mem}
    {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8} (hy : IsBstr M r y) (hf : FreshBstr M0 r)
    (h0 : m.blocks.size + n ≤ M0.blocks.size) : St (Handed par m n r y) m.blocks.size fr M := by
  obtain ⟨b, hb, hnl⟩ := hf
  refine ⟨⟨hS.world, hy, b, hb, Nat.le_trans h0 hnl⟩, hS.slots, fun M' j f hj hd hW => ?_⟩
  obtain ⟨c, hc, hle⟩ := hW.past
  refine ⟨hS.keep M' j f hj hd hW.world, ?_, hW.past⟩
  exact hW.view.of_block hc (by
    show (M'.blocks.modify _ _)[c]? = _
    rw [Array.getElem?_modify, ite_eq_right (by omega)])

/-- Its allocation moved under the context. -/
theorem St.handed_steal {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Handed par m n r y) m.blocks.size fr M) (hn : fr.length = n)
    (hp : TallocParent m ctx) (hc : parentOf ctx = par) {p : Ptr} (hr : Agg.get Ptr r 0 = .ok p) :
    ∃ M', (Talloc.ta_steal_ ctx p).run M = .ok (p, M') ∧
      St (Handed par m n r y) m.blocks.size fr M' := by
  have hL : St (Loosely par m n) m.blocks.size fr M :=
    ⟨hS.world.world, hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩
  obtain ⟨M', hrun, hS', hy⟩ := hL.steal hn hp hc hS.world.view hS.world.past hr
  exact ⟨M', hrun, ⟨hS'.world, hy, hS.world.past⟩, hS'.slots, hS.keep⟩

/-- The end of the function's body, for `Sim.body`. -/
theorem St.left_loosely {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Loosely par m n) m.blocks.size fr M)
    (hc : parentOf ctx = par) (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', GrownOrLoose m M' ctx →
      (∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]?) →
      R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  refine ⟨y, hr, M', hrun, h M' ⟨?_, fun i hi => ?_, fun i hi hk hl => ?_⟩ fun i hi => ?_⟩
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

/-- The end of the body, where the allocation is returned. -/
theorem St.left_handed {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α} {v : Agg}
    {z : Aeneas.Std.Slice Aeneas.Std.U8} {r : Aeneas.Std.Result γ} {y : γ}
    (hS : St (Handed (parentOf ctx) m n v z) m.blocks.size fr M) (hn : fr.length = n)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', GrownOrLoose m M' ctx → IsBstr M' v z ∧ FreshBstr m v → R a M' y) : Left ps R a M r := by
  have hL : St (Loosely (parentOf ctx) m n) m.blocks.size fr M :=
    ⟨hS.world.world, hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩
  obtain ⟨b, hb, hle⟩ := hS.world.past
  exact hL.left_loosely rfl hps hr fun M' hG hsame =>
    h M' hG ⟨hS.world.view.of_block hb (hsame b (Or.inr hle)), b, hb, by omega⟩

end

open Lean in
set_option hygiene false in
/-- A function that moves what the callee of `hc` allocated under its own
talloc parent `c`, after the callee of `hg` gave it a string. `h` is the
`struct bstr` argument's hypothesis, `hct` the parent's, `hp` that the
parents of the caller's blocks are blocks (`ParentsIn`), `hl` that the
struct argument's logger can be read, and `r` the port's function. The
second callee's theorem is stated with where an allocation lies
(`FreshBstr`). -/
macro "sim_stolen " h:ident x:ident &" parent " c:ident hct:ident &" parents " hp:ident &" log " hl:ident
    &" names " hg:ident &" converts " hc:ident &" port " r:ident : tactic => `(tactic| (
  refine Equiv.Sim.equal ?_
  have hview := $h
  obtain ⟨h_size, -⟩ := $h
  obtain ⟨c_log, h_log⟩ := $hl
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_lines
  have hpar := Equiv.St.parents hS $hp
  have hbare := hS.world.size
  replace hS := Equiv.St.making hS rfl none
  replace hbare := hS.bare hbare
  sim_port [$r:ident]
  obtain ⟨q1, h_add, h_load⟩ := hS.member h_log
  refine Equiv.Sim.step h_add ?_
  sim_norm
  refine Equiv.Sim.step h_load ?_
  sim_lines
  sim_call $hg
  rintro cp' M1 ⟨charset, h1⟩ - ⟨hU, h_name⟩
  replace hbare := (Equiv.KinStep.unchanged (par := none) hU).bare (fun i _ ⟨blk, hb, hl⟩ =>
    ⟨blk, (Equiv.Loop.unchanged_get hU hb), hl⟩) hbare
  replace hS := hS.call hU
  replace hpar := hpar.unchanged hU
  clear h_add h_load
  sim_port []
  obtain ⟨q2, h_add, h_load⟩ := hS.member h_log
  sim_norm
  refine Equiv.Sim.step h_add ?_
  sim_norm
  refine Equiv.Sim.step h_load ?_
  sim_lines
  have hsz := hS.world.size
  have hlog := fun k => Equiv.KeepsKin.avLog2 (par := none) (k := k) ‹Equiv.Contract.avLog2 _ _›
  refine' Equiv.Sim.call_kin none _ ($hc ..) ?hc ?he ?hkin (fun b hb => by cases hb) hsz ?hk
  case he => sim_same
  case hc => sim_fuel_mono
  case hkin => exact fun f => by kin_run
  any_goals first
    | assumption
    | exact Equiv.St.bstr hS (by assumption)
    | exact Equiv.St.cstr hS (by assumption)
    | exact Equiv.St.statics hS (by assumption)
  rintro r M2 y - ⟨⟨hG, hO⟩, hK⟩
  replace hS := (Equiv.St.grown hS rfl hG).loosely rfl (hbare.grown hG hK) (Equiv.parentOf $c)
  cases y with
  | none =>
    -- The argument as it came: C moves nothing.
    subst hO
    have hsize := h_size
    obtain ⟨p, -, -, hp, -⟩ := Equiv.views_ne (hS.bstr hview) (hS.bstr hview)
    sim_lines
    obtain ⟨p', q', b, hp', hq', hne, hsame⟩ := Equiv.views_ne (hS.bstr hview) (hS.bstr hview)
    cases Except.ok.inj (hp.symm.trans hp')
    cases Except.ok.inj (hp.symm.trans hq')
    obtain rfl := hsame rfl
    refine Equiv.Sim.step hne ?_
    sim_lines
    exact Equiv.St.left_loosely hS rfl rfl rfl (fun M' hG _ => ⟨hG, rfl⟩)
  | some v =>
    replace hS := hS.handed rfl hO.1 hO.2 hsz
    have hsize := hO.1.1
    obtain ⟨p, q, -, hp, hq, -⟩ := Equiv.views_ne hO.1 (hS.bstr hview)
    sim_lines
    obtain ⟨p', q', b, hp', hq', hne, -⟩ := Equiv.views_ne hS.world.view (hS.bstr hview)
    cases Except.ok.inj (hp.symm.trans hp')
    cases Except.ok.inj (hq.symm.trans hq')
    refine Equiv.Sim.step hne ?_
    cases b
    · -- C takes the allocation for the argument, and moves nothing.
      sim_lines
      exact hS.left_handed rfl rfl rfl (fun M' hG h => ⟨hG, h⟩)
    · sim_lines
      refine Equiv.Sim.step_ex (hS.handed_steal rfl $hct rfl hp) (fun M hS => ?_)
      sim_lines
      exact hS.left_handed rfl rfl rfl (fun M' hG h => ⟨hG, h⟩)))

end Equiv
