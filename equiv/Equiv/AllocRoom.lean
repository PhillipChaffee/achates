import Equiv.Sim

/-!
# A function that asks for memory it is not known to get

The C model refuses an allocation of 2^26 bytes or more
(`Mem.allocLimit`): it stops as unsupported, and then a theorem would have
nothing true to say. Where the size is not bounded by what the function is
given but by what it reads, a theorem takes instead that this did not
happen (`AsksRoom`): the hypothesis is of the C's own run, and it holds of
every run that asks for no such allocation.

A proof of a function goes from step to step and has the whole run nowhere.
So `alloc_room` puts another function in its place, which is undefined
where the model refuses (`xrealloc`), and proves that the two run the same
where the hypothesis holds. The hypothesis may be asked for only where some
`B` holds, where the sizes are bounded without it; the other function is the
same one where `B` does not hold.
-/

namespace Equiv
open Achates

/-- The run of the C function `c` from `m` does not stop because the model
refuses an allocation. -/
def AsksRoom {α : Type} (c : Nat → M α) (m : Mem) : Prop :=
  ∀ fuel n : Nat, (c fuel).run m ≠ .error (.unsupported s!"allocation of {n} bytes")

/-- `x` runs as `y` does, or, where `B` holds, stops because the model refuses
an allocation. -/
def RoomLe {α : Type} (B : Prop) (x y : M α) : Prop :=
  ∀ m, (B ∧ ∃ n : Nat, x.run m = .error (.unsupported s!"allocation of {n} bytes")) ∨ x.run m = y.run m

open Classical in
/-- `ta_xrealloc_size`, undefined where `B` holds and the model refuses. -/
noncomputable def xrealloc (B : Prop) (parent p : Ptr) (size : U64) : M Ptr :=
  if B ∧ ¬ size.toNat < Mem.allocLimit then ub "an allocation the model refuses"
  else Talloc.ta_xrealloc_size parent p size

section
variable {B : Prop}

theorem RoomLe.realloc (parent p : Ptr) (size : U64) :
    RoomLe B (Talloc.ta_xrealloc_size parent p size) (xrealloc B parent p size) := by
  intro m
  unfold xrealloc
  split
  · rename_i h
    refine .inl ⟨h.1, size.toNat, ?_⟩
    change (Talloc.ta_realloc_size parent p size).run m = _
    unfold Talloc.ta_realloc_size
    rw [if_pos (by have := h.2; omega)]
    rfl
  · exact .inr rfl

theorem RoomLe.refl {α : Type} (x : M α) : RoomLe B x x := fun _ => .inr rfl

theorem RoomLe.bind {α β : Type} {x x' : M α} {f f' : α → M β} (hx : RoomLe B x x')
    (hf : ∀ a, RoomLe B (f a) (f' a)) : RoomLe B (x >>= f) (x' >>= f') := by
  intro m
  simp only [StateT.run_bind]
  rcases hx m with ⟨hB, n, h⟩ | h
  · exact .inl ⟨hB, n, by rw [h]; rfl⟩
  · rw [← h]
    cases hr : x.run m with
    | error e => exact .inr rfl
    | ok p => exact hf p.1 p.2

theorem RoomLe.ite {α : Type} {p : Prop} [Decidable p] {x x' y y' : M α} (hx : RoomLe B x x')
    (hy : RoomLe B y y') : RoomLe B (if p then x else y) (if p then x' else y') := by
  by_cases h : p
  · rw [if_pos h, if_pos h]; exact hx
  · rw [if_neg h, if_neg h]; exact hy

theorem RoomLe.loop {β : Type} {body body' : β → M (ForInStep β)}
    (hb : ∀ b, RoomLe B (body b) (body' b)) :
    ∀ n b, RoomLe B (Fuel.loop body n b) (Fuel.loop body' n b) := by
  intro n
  induction n with
  | zero => exact fun b => RoomLe.refl _
  | succ n ih =>
    intro b
    simp only [Fuel.loop]
    refine RoomLe.bind (hb b) (fun s => ?_)
    cases s with
    | done b => exact RoomLe.refl _
    | yield b => exact ih b

theorem RoomLe.forIn_fuel {β : Type} {n : Nat} {init : β} {f f' : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, RoomLe B (f u b) (f' u b)) :
    RoomLe B (forIn (Fuel.mk n) init f) (forIn (Fuel.mk n) init f') :=
  RoomLe.loop (hf ()) n init

/-- A join point: what the rest of a function comes to, and what the
branches that go on with it come to. -/
theorem RoomLe.join {α τ : Type} (S : τ → τ → Prop) {v v' : τ} {l r : τ → M α} (hv : S v v')
    (hb : ∀ J J', S J J' → RoomLe B (l J) (r J')) : RoomLe B (l v) (r v') := hb _ _ hv

/-- A function stands for one it runs as, but for what the model refuses. -/
theorem Sim.asks_room {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {c c' : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result γ} (hq : B → AsksRoom c m) (hc : ∀ f, RoomLe B (c f) (c' f)) (h : Sim P c' m r) :
    Sim P c m r := by
  have he : ∀ f, (c f).run m = (c' f).run m := fun f => by
    rcases hc f m with ⟨hB, n, h1⟩ | h1
    · exact absurd h1 (hq hB f n)
    · exact h1
  unfold Sim at h ⊢
  simpa only [he] using h

/-- `xrealloc` where the port says nothing of an allocation refused. -/
theorem Sim.xrealloc {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {parent p : Ptr} {size : U64} {k : Nat → Ptr → M α}
    (h : (B → size.toNat < Mem.allocLimit) → Sim P (fun f => Talloc.ta_xrealloc_size parent p size >>= k f) m r) :
    Sim P (fun f => Equiv.xrealloc B parent p size >>= k f) m r := by
  unfold Equiv.xrealloc
  split
  · exact .inr (.inl ⟨0, fun f _ => ⟨_, rfl, trivial⟩⟩)
  · rename_i hs; exact h fun hB => Decidable.byContradiction fun hc => hs ⟨hB, hc⟩

end

namespace RoomTactic
open Lean Elab Tactic Meta

/-- `RoomLe x y`, where `y` is `x` with other calls of `ta_xrealloc_size`,
by the steps of `x`. -/
partial def roomLe : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.RoomLe 4 do throwError "room_le: not a RoomLe goal: {t}"
  let l := (t.getArg! 2).consumeMData
  let r := (t.getArg! 3).consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals roomLe
  if l == r then return ← evalTactic (← `(tactic| exact Equiv.RoomLe.refl _))
  if let (some (ty, v, b), some (_, v', b')) := (Equiv.fuelLet? l, Equiv.fuelLet? r) then
    let g ← getMainGoal
    if v == v' then
      let all := .forallE `x ty (mkAppN t.getAppFn #[t.getArg! 0, t.getArg! 1, b, b']) .default
      let g' ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
      g.assign (.app g' v)
      let (_, g') ← g'.mvarId!.intro1
      replaceMainGoal [g']
      return ← roomLe
    let S ← withLocalDeclD `J ty fun J => withLocalDeclD `J' ty fun J' => do
      let p ← forallTelescope ty fun xs _ => do
        mkForallFVars xs (← mkAppM ``Equiv.RoomLe #[t.getArg! 1, mkAppN J xs, mkAppN J' xs])
      mkLambdaFVars #[J, J'] p
    let e ← mkAppOptM ``Equiv.RoomLe.join #[t.getArg! 1, t.getArg! 0, ty, S, v, v', Expr.lam `J ty b .default,
      Expr.lam `J ty b' .default]
    let [g1, g2] ← g.apply e | throwError "room_le: the rule of a join has two parts"
    let (_, g1) ← (← g1.replaceTargetDefEq (← instantiateMVars (← g1.getType)).headBeta).intros
    let (_, g2) ← g2.introN 3
    for g in [g1, g2] do
      setGoals [g]
      withMainContext do
        let t := (← instantiateMVars (← getMainTarget)).consumeMData
        replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.map (·.headBeta)))]
      roomLe
    return
  let (l', r') := (Equiv.fuelZeta l, Equiv.fuelZeta r)
  if l' != l || r' != r then
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN t.getAppFn #[t.getArg! 0, t.getArg! 1, l', r'])]
    return ← roomLe
  if l.isAppOfArity ``Bind.bind 6 then
    return ← again (← `(tactic| refine Equiv.RoomLe.bind ?_ (fun _ => ?_)))
  if l.isAppOf ``ForIn.forIn then
    return ← again (← `(tactic| refine Equiv.RoomLe.forIn_fuel (fun _ _ => ?_)))
  if l.isAppOf ``ite || l.isAppOf ``dite || (← isMatcherApp l) then
    return ← again (← `(tactic| first | refine Equiv.RoomLe.ite ?_ ?_ | split))
  if l.isAppOf ``Achates.Talloc.ta_xrealloc_size then
    return ← evalTactic (← `(tactic| exact Equiv.RoomLe.realloc _ _ _))
  if l.getAppFn.consumeMData.isFVar then
    let g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← forallTelescope d.type fun _ u => pure (u.isAppOfArity ``Equiv.RoomLe 4 && (u.getArg! 2).getAppFn == l.getAppFn) then
        setGoals (← g.apply d.toExpr)
        return
  throwError "room_le: no step for {l}"

elab "room_le" : tactic => roomLe

/-- The premise `B` of `h : B → AsksRoom c m`. -/
def premise (h : Term) : TacticM Expr := do
  let ty ← instantiateMVars (← inferType (← elabTerm h none))
  let .forallE _ B _ _ := ty.consumeMData | throwError "alloc_room: {ty} has no premise"
  return B

/-- On `Sim P c m r`, given `h : B → AsksRoom c m`: goes on with `xrealloc B`
for each call of `ta_xrealloc_size` in `c`. -/
elab "alloc_room " h:term : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOf ``Equiv.Sim do throwError "alloc_room: not a Sim goal"
  let args := t.getAppArgs
  let c := args[args.size - 3]!
  let B ← premise ⟨h⟩
  let c' := c.replace fun e => if e.isConstOf ``Achates.Talloc.ta_xrealloc_size then some (mkApp (mkConst ``Equiv.xrealloc) B) else none
  let c' ← Term.exprToSyntax c'
  evalTactic (← `(tactic| refine Equiv.Sim.asks_room (c' := $c') $h (fun _ => ?_) ?_))
  let gs ← getGoals
  match gs with
  | g :: gs =>
    setGoals [g]
    evalTactic (← `(tactic| dsimp only))
    roomLe
    setGoals ((← getGoals) ++ gs)
  | [] => throwError "alloc_room: no goal"

end RoomTactic
end Equiv
