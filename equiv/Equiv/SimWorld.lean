import Equiv.InwardMisc
import Equiv.KeepsSeen
import Equiv.QuietSeen
import Equiv.SimSeen

/-!
# How the world is seen, in a proof that goes a rule at a time

In a world that goes on between calls a contract asks how the world is seen
before the call (`sees M.world h`), and the theorem says it at the end. The
tactics of `Equiv/SimSeen.lean` carry that fact over the steps they take. A
proof that names each rule of `Equiv/Sim.lean` itself has the facts it needs
in its context: the equation of each run, `x.run M = .ok (a, M')`, and what
the contracts said before. `world` finds the chain of them.

The rules here are those of `Equiv/Sim.lean` with one more fact, before the
others, where the equation would be lost: `SeenOn sees m m'`, that what is known
of the world holds still, for a step that asks nothing of it (`_in`), and what
the theorem of a callee that asks says (`_w`). `Sim.equal_w` and `Sim.leaf_w`
are the start and the end of a proof.
-/

namespace Equiv
open Achates

variable {α β γ δ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}
  {sees : Nat → H → Prop}

/-- What the world is seen as at `m`, it is seen as at `m'`. -/
def SeenOn (sees : Nat → H → Prop) (m m' : Mem) : Prop := ∀ h, sees m.world h → sees m'.world h

/-- `x` leaves the world seen as it was. -/
def LeavesSeen (sees : Nat → H → Prop) (x : M α) : Prop := ∀ h, KeepsSeen (sees · h) x

theorem Inward.keeps {x : M α} (h : Inward x) : LeavesSeen sees x := fun _ => h.keeps_seen

theorem LeavesSeen.goes {x : M α} {a : α} {m' : Mem} (h : LeavesSeen sees x) (hr : x.run m = .ok (a, m')) : SeenOn sees m m' :=
  fun k hs => h k m a m' hs hr

theorem Equal.goes {R : β → Mem → δ → Prop} {c : Nat → M β} {rc : Aeneas.Std.Result δ} (he : Equal R c m rc)
    (hc : ∀ f, LeavesSeen sees (c f)) : Equal (fun a m' y => R a m' y ∧ SeenOn sees m m') c m rc := by
  obtain ⟨n, hn⟩ := he
  refine ⟨n, fun fuel hf => ?_⟩
  rcases hn fuel hf with ⟨x, m', e, y, hy, hr⟩ | h1 | h1
  · exact .inl ⟨x, m', e, y, hy, hr, (hc fuel).goes e⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

/-- A contract about a run and how the world is seen after it, where that is
always so. -/
theorem keeps_still {α : Type} {x : M α} : LeavesSeen (fun _ (_ : H) => True) x := fun _ _ _ _ _ _ => trivial

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- The relation `sees` of the context: of its first fact `sees M.world h`. -/
private def relation : TacticM Expr := withMainContext do
  for d in (← getLCtx).decls.toArray.filterMap id do
    if d.isImplementationDetail then continue
    let .app (.app s w) _ := (← instantiateMVars d.type).consumeMData | continue
    if s.consumeMData.isFVar && w.isAppOf ``Achates.Mem.world then return s.consumeMData
  throwError "no fact here says how the world is seen"

/-- Whether an instance that `x` takes is a function outside. -/
private def asksOutside (x : Expr) : MetaM Bool :=
  x.getAppArgs.anyM fun a => do
    unless a.isFVar do return false
    let t ← instantiateMVars (← inferType a)
    let some c := t.getForallBody.getAppFn.constName? | return false
    return c.components.contains `Ext

/-- Proves `KeepsSeen S x` by the steps of `x`: those that take no function
outside are `Inward`, and of the functions outside a hypothesis says it. -/
partial def keepsSeen : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return ← keepsSeen
  unless t.isAppOfArity ``Equiv.KeepsSeen 3 do throwError "keeps: not such a goal{indentExpr t}"
  let x := t.appArg!.consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals keepsSeen
  let change (x' : Expr) : TacticM Unit := do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (.app t.appFn! x')]
    keepsSeen
  let inwardOnly : TacticM Unit := do evalTactic (← `(tactic| exact Equiv.Inward.keeps_seen (by inward)))
  let outside := x.find? fun e => match e with
    | .const c _ => c.components.contains `Ext
    | _ => false
  let asks ← (← getLCtx).decls.toArray.filterMap id |>.anyM fun d => do
    return x.containsFVar d.fvarId && (← asksOutside (.app x d.toExpr))
  let joined ← (← getLCtx).decls.toArray.filterMap id |>.anyM fun d => do
    unless x.containsFVar d.fvarId do return false
    return (← instantiateMVars d.type).getForallBody.getAppFn.isConstOf ``Achates.M ||
      (← instantiateMVars d.type).getForallBody.isAppOf ``StateT
  unless outside.isSome || asks || joined do return ← inwardOnly
  -- A binding: a join point, proved once for every argument, or a value.
  if let some (ty, v, b) := Equiv.fuelLet? x then
    if ty.consumeMData.isForall then
      let g ← getMainGoal
      let keeps (y : Expr) : Expr := mkAppN (mkConst ``Equiv.KeepsSeen) #[t.getArg! 0, t.getArg! 1, y]
      let S ← withLocalDeclD `J ty fun J => do
        mkLambdaFVars #[J] (← forallTelescope ty fun xs _ => mkForallFVars xs (keeps (mkAppN J xs)))
      let isM ← forallTelescope ty fun _ u => return (← whnfR u).isAppOfArity ``StateT 4 || u.isAppOf ``Achates.M
      if isM then
        let all ← withLocalDeclD `J ty fun J => do
          withLocalDeclD `hJ (S.beta #[J]) fun hJ => mkForallFVars #[J, hJ] (keeps (b.instantiate1 J))
        let g1 ← mkFreshExprSyntheticOpaqueMVar (S.beta #[v]) (← g.getTag)
        let g2 ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
        g.assign (mkApp2 g2 v g1)
        let (_, g1) ← g1.mvarId!.intros
        let (_, g2) ← g2.mvarId!.introN 2
        let g1 ← g1.withContext do
          let u := (← g1.getType).consumeMData
          g1.replaceTargetDefEq (.app u.appFn! u.appArg!.headBeta)
        setGoals [g1]
        keepsSeen
        setGoals [g2]
        keepsSeen
        return
  let x' := Equiv.fuelZeta x
  if x' != x then return ← change x'
  if x.isAppOfArity ``Bind.bind 6 then
    return ← again (← `(tactic| refine Equiv.KeepsSeen.bind ?_ (fun _ => ?_)))
  if x.isAppOf ``ForIn.forIn then
    return ← again (← `(tactic| first
      | refine Equiv.KeepsSeen.forIn_fuel (fun _ _ => ?_)
      | refine Equiv.KeepsSeen.forIn_once (fun _ _ => ?_)))
  if x.isAppOf ``ite then return ← again (← `(tactic| refine Equiv.KeepsSeen.ite ?_ ?_))
  if x.isAppOf ``dite || (← isMatcherApp x) then return ← again (← `(tactic| split))
  -- What a hypothesis says: of a join point, or of a function outside.
  let head := x.getAppFn.consumeMData
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let u := (← instantiateMVars d.type).consumeMData
    let fits ← forallTelescope u fun _ u => do
      let u := u.consumeMData
      return (u.isAppOf ``Equiv.KeepsSeen || u.isAppOf ``Equiv.LeavesSeen) && u.appArg!.headBeta.getAppFn == head
    if fits then
      let s ← saveState
      try
        for g in ← g.apply d.toExpr do
          unless ← g.isAssigned do throwError "keeps: an argument is not known"
        replaceMainGoal []
        return
      catch _ => s.restore
  let some f := head.constName? | throwError "keeps: no step for{indentExpr x}"
  if let some i := (← getEnv).getProjectionFnInfo? f then
    if i.fromClass then
      let unknown := m!"keeps: nothing says that this leaves the world seen as it was{indentExpr x}"
      if (x.getAppArgs[i.numParams]?.map (·.consumeMData.isFVar)).getD true then throwError unknown
      let some x' ← unfoldDefinition? x | throwError unknown
      let x' ← whnfCore x'
      if x' == x || x'.getAppFn.isConstOf f then throwError "keeps: nothing is known of{indentExpr x}"
      return ← change x'
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "keeps: {f} has no body"
  again (← `(tactic| unfold $(mkIdent f):ident))

/-- `LeavesSeen sees x`, for the relation of the context, by the steps of `x`. -/
elab "keeps" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.getArg! 2 |>.isMVar then
    let s ← relation
    let .forallE _ _ (.forallE _ H _ _) _ ← whnfR (← inferType s) | throwError "keeps: no relation{indentExpr s}"
    unless (← isDefEq (t.getArg! 1) H) && (← isDefEq (t.getArg! 2) s) do throwError "keeps: another relation than{indentExpr s}"
  let g ← (← getMainGoal).replaceTargetDefEq (← instantiateMVars t)
  let some u ← unfoldDefinition? (← instantiateMVars t) | throwError "keeps: not such a goal{indentExpr t}"
  let (_, g) ← (← g.replaceTargetDefEq u.headBeta).intro1
  replaceMainGoal [g]
  keepsSeen

end Equiv.SimTactic

namespace Equiv
open Achates

variable {α β γ δ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}
  {sees : Nat → H → Prop}

/-- `Sim.call` of a callee that leaves the world seen as it was. -/
theorem Sim.call_in {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : Equal R c m rc) (hc : FuelMono c)
    (hk : ∀ a m' y, SeenOn sees m m' → rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (rk y))
    (hi : ∀ f, LeavesSeen sees (c f) := by intro _; keeps) : Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc rk) :=
  Sim.call (h.goes hi) hc fun a m' y he hr => hk a m' y hr.2 he hr.1

/-- `Sim.call_ok` of such a callee. -/
theorem Sim.call_ok_in {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {y : δ} (h : Equal R c m rc) (hc : FuelMono c) (hy : rc = .ok y)
    (hk : ∀ a m', SeenOn sees m m' → R a m' y → Sim P (fun f => k f a) m' r)
    (hi : ∀ f, LeavesSeen sees (c f) := by intro _; keeps) : Sim P (fun f => c f >>= k f) m r :=
  Sim.call_ok (h.goes hi) hc hy fun a m' hr => hk a m' hr.2 hr.1

/-- `Sim.call` of a callee whose theorem says how the world is seen after it. -/
theorem Sim.call_w {R S : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : Equal (fun a m' y => R a m' y ∧ S a m' y) c m rc)
    (hc : FuelMono c)
    (hk : ∀ a m' y, S a m' y → rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc rk) :=
  Sim.call h hc fun a m' y he hr => hk a m' y hr.2 he hr.1

/-- `Sim.call_ok` of such a callee. -/
theorem Sim.call_ok_w {R S : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {y : δ} (h : Equal (fun a m' y => R a m' y ∧ S a m' y) c m rc) (hc : FuelMono c)
    (hy : rc = .ok y) (hk : ∀ a m', S a m' y → R a m' y → Sim P (fun f => k f a) m' r) :
    Sim P (fun f => c f >>= k f) m r :=
  Sim.call_ok h hc hy fun a m' hr => hk a m' hr.2 hr.1

theorem Sim.step_ex_in {x : M β} {k : Nat → β → M α} {a : β} {Q : Mem → Prop}
    (hx : ∃ m', x.run m = .ok (a, m') ∧ Q m')
    (hk : ∀ m', SeenOn sees m m' → Q m' → Sim P (fun f => k f a) m' r) (hi : LeavesSeen sees x := by keeps) :
    Sim P (fun f => x >>= k f) m r := by
  obtain ⟨m', h1, h2⟩ := hx
  exact Sim.step h1 (hk m' (hi.goes h1) h2)

theorem Sim.step_ex2_in {x : M β} {k : Nat → β → M α} {Q : β → Mem → Prop}
    (hx : ∃ a m', x.run m = .ok (a, m') ∧ Q a m')
    (hk : ∀ a m', SeenOn sees m m' → Q a m' → Sim P (fun f => k f a) m' r) (hi : LeavesSeen sees x := by keeps) :
    Sim P (fun f => x >>= k f) m r := by
  obtain ⟨a, m', h1, h2⟩ := hx
  exact Sim.step h1 (hk a m' (hi.goes h1) h2)

/-! ## The start and the end -/

/-- How the world is seen at the end: as the state `st` takes from what the
port returned. -/
def EndsSeen (sees : Nat → H → Prop) (st : γ → H) (m : Mem) (r : Aeneas.Std.Result γ) : Prop :=
  ∀ y, r = .ok y → sees m.world (st y)

theorem Sim.equal_w {R : α → Mem → γ → Prop} {st : γ → H} {c : Nat → M α}
    (h : Sim (fun a m' r => Ret R a m' r ∧ EndsSeen sees st m' r) c m r) :
    Equal (fun a m' y => R a m' y ∧ sees m'.world (st y)) c m r := by
  refine Sim.equal (h.mono fun a m' hp => ?_)
  obtain ⟨⟨y, hy, hr⟩, hs⟩ := hp
  exact ⟨y, hy, hr, hs y hy⟩

theorem EndsSeen.ok {st : γ → H} {y : γ} (h : sees m.world (st y)) : EndsSeen sees st m (.ok y) := by
  intro z hz
  cases Aeneas.Std.Result.ok_injective hz
  exact h

/-- `Sim.body`: the end of a function's locals asks the world nothing. -/
theorem Sim.body_w {R : α → Mem → γ → Prop} {st : γ → H} {ps : List Ptr} {c : Nat → M α}
    (h : Sim (fun a m' r => Left ps R a m' r ∧ EndsSeen sees st m' r) c m r) :
    Sim (fun a m' r => Ret R a m' r ∧ EndsSeen sees st m' r)
      (fun f => c f >>= fun a => Mem.popFrame ps >>= fun _ => (pure a : Achates.M α)) m r := by
  refine Sim.cut h ?_
  rintro a M' ⟨⟨y, hy, M'', hrun, hR⟩, hs⟩
  exact Sim.step hrun (Sim.leaf ⟨⟨y, hy, hR⟩, fun z hz => seen_carry (hs z hz) ((by inward : Inward _) _ _ _ hrun)⟩)

/-- What is left of a function that asks the world nothing more, by what its
theorem for one memory says. -/
theorem Sim.rest_w {st : γ → H} {c : Nat → M α} (h : Sim P c m r) (hs : EndsSeen sees st m r)
    (hc : ∀ f, LeavesSeen sees (c f)) : Sim (fun a m' r => P a m' r ∧ EndsSeen sees st m' r) c m r := by
  rcases h with ⟨n, a, m', hr, hP⟩ | h | h
  · exact Or.inl ⟨n, a, m', hr, hP, fun y hy => (hc n).goes (hr n (Nat.le_refl n)) _ (hs y hy)⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- The number `w` of a memory, looked at through the fields that a step of
the model leaves alone. -/
private def numberOf (w : Expr) : MetaM Expr := do
  let w := (← instantiateMVars w).consumeMData.headBeta
  if w.isAppOfArity ``Achates.Mem.world 1 && w.appArg!.consumeMData.isFVar then return w
  whnf w

/-- A step between two numbers, and what takes a fact about the first to the
second. -/
private structure Kept where
  before : Expr
  after : Expr
  carry : Expr → TacticM Expr

/-- The steps that the context knows: a run `x.run M = .ok (a, M')`, an
equation of two numbers, and `SeenOn`. -/
private def keptSteps (sees : Expr) : TacticM (Array Kept) := withMainContext do
  let mut out : Array Kept := #[]
  let number (m : Expr) : TacticM Expr := do numberOf (← mkAppM ``Achates.Mem.world #[m])
  for d in (← getLCtx).decls.toArray.filterMap id do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``Equiv.SeenOn 4 then
      out := out.push ⟨← number (t.getArg! 2), ← number (t.getArg! 3), fun f => do mkAppM' d.toExpr #[(← inferType f).appArg!, f]⟩
      continue
    let some (_, a, b) := t.eq? | continue
    let a := a.consumeMData
    let b := b.consumeMData
    if a.isAppOf ``Achates.Mem.world && b.isAppOf ``Achates.Mem.world then
      out := out.push ⟨← numberOf b, ← numberOf a, fun f => mkAppM ``Equiv.seen_carry #[f, d.toExpr]⟩
    else if b.isAppOfArity ``Except.ok 3 && a.isAppOf ``StateT.run then
      let y := b.appArg!.consumeMData
      unless y.isAppOfArity ``Prod.mk 4 do continue
      let .app (.app _ x) m0 := a | continue
      unless (← whnfR (← inferType m0)).isConstOf ``Achates.Mem do continue
      let m1 := y.appArg!
      out := out.push ⟨← number m0, ← number m1, fun f => do
        let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Equiv.LeavesSeen #[sees, x])
        let gs ← Tactic.run g.mvarId! (evalTactic (← `(tactic| keeps)))
        unless gs.isEmpty do throwError "world: a step that may call outside"
        mkAppM ``Equiv.LeavesSeen.goes #[← instantiateMVars g, d.toExpr, (← inferType f).appArg!, f]⟩
  return out

/-- The facts `sees w' h` of the context, each taken on to the number `w` by the
steps between, the newest first. -/
private def factsFor (sees w : Expr) : TacticM (Array Expr) := withMainContext do
  let steps ← keptSteps sees
  let mut facts : Array (Expr × Expr) := #[]
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let .app (.app s w') _ := (← instantiateMVars d.type).consumeMData.headBeta | continue
    if s.consumeMData == sees then facts := facts.push (← numberOf w', d.toExpr)
  let w0 ← numberOf w
  let mut todo : Array (Expr × List Kept) := #[(w0, [])]
  let mut done : Array Expr := #[w0]
  let mut out := #[]
  let mut i := 0
  while i < todo.size do
    let (here, on) := todo[i]!
    i := i + 1
    for (w', f) in facts do
      if w' == here then
        let saved ← saveState
        try out := out.push (← on.foldlM (fun f s => s.carry f) f)
        catch _ => saved.restore
    for s in steps do
      if s.after == here && !done.contains s.before then
        todo := todo.push (s.before, s :: on)
        done := done.push s.before
  return out

/-- Proves the goal `sees M.world h` from a fact about a memory before `M`,
with the steps between. Where the port came to `h` by a call that leaves what
the world is seen as (a hypothesis that says so), by that too. -/
partial def world (depth : Nat := 4) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let .app (.app sees w) _ := t | throwError "world: not how the world is seen{indentExpr t}"
  let sees := sees.consumeMData
  let facts ← factsFor sees w
  for reducible in [true, false] do
    for f in facts do
      let u := (← instantiateMVars (← inferType f)).appArg!
      if ← (if reducible then withReducibleAndInstances (isDefEq t.appArg! u) else isDefEq t.appArg! u) then
        g.assign (← mkExpectedTypeHint f t)
        replaceMainGoal []
        return
  if depth = 0 then throwError "world: nothing says{indentExpr t}"
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let u := (← instantiateMVars d.type).consumeMData
    unless u.isForall do continue
    let gives ← forallTelescope u fun _ b => return b.getAppFn.consumeMData == sees && b.getAppNumArgs == 2
    unless gives do continue
    let s ← saveState
    try
      let gs ← g.apply d.toExpr
      let (known, rest) ← gs.partitionM fun g => return !(← instantiateMVars (← g.getType)).getAppFn.consumeMData == sees
      for g in known do
        unless ← g.isAssigned do
          setGoals [g]
          evalTactic (← `(tactic| first | assumption | rfl))
      for g in rest do
        setGoals [g]
        world (depth - 1)
      setGoals []
      return
    catch _ => s.restore
  throwError "world: nothing says{indentExpr t}"

@[inherit_doc world] elab "world" : tactic => world

/-- The end of a path: how the world is seen as what the port returned. -/
macro "world_end" : tactic => `(tactic| first
  | (refine Equiv.EndsSeen.ok ?_; try dsimp only
     world)
  | (intro _ hy; cases Aeneas.Std.Result.ok_injective hy; try dsimp only
     world)
  | (intro _ hy; repeat (obtain ⟨_, _, hy⟩ := Equiv.bind_eq_ok hy)
     cases Aeneas.Std.Result.ok_injective hy; try dsimp only
     world))

end Equiv.SimTactic

namespace Equiv
open Achates

variable {α γ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {sees : Nat → H → Prop} {st : γ → H} {m : Mem}
  {r : Aeneas.Std.Result γ}

/-- The C side has returned, and how the world is seen is known. -/
theorem Sim.leaf_w {a : α} (h : P a m r) (hs : EndsSeen sees st m r := by world_end) :
    Sim (fun a m r => P a m r ∧ EndsSeen sees st m r) (fun _ => (Pure.pure a : M α)) m r := Sim.leaf ⟨h, hs⟩

/-- `Sim.rest_w` where the port's result is known, or `world_end` finds how
the world is seen as it. -/
theorem Sim.rest_in {c : Nat → M α} (h : Sim P c m r) (hs : EndsSeen sees st m r := by world_end)
    (hc : ∀ f, LeavesSeen sees (c f) := by intro _; keeps) :
    Sim (fun a m' r => P a m' r ∧ EndsSeen sees st m' r) c m r := Sim.rest_w h hs hc

/-- Holds `p`, which `world` proves: how the contracts below ask it. -/
theorem seen_by (p : Prop) (h : p := by world) : p := h

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- `sim_begin_as`, which keeps what is known of the world. -/
elab "sim_begin_as_w " st:ident : tactic => do
  let hB := mkIdent `hS
  withMainContext do
    let m ← Term.exprToSyntax (← goalArgs)[4]!
    evalTactic (← `(tactic| have $hB := Equiv.Begin.nil $m))
  let mut j := 0
  repeat
    simNorm
    let some x ← withMainContext nextOp | break
    unless x.isAppOf ``Achates.Mem.alloca do break
    let n := Syntax.mkNumLit (toString j)
    withNewState ``Equiv.Begin do evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex_in (Equiv.Begin.alloca $hB (j := $n) rfl (by decide))
        (fun $newM h_w $hB => ?_)))
    j := j + 1
  let n := Syntax.mkNumLit (toString j)
  evalTactic (← `(tactic| (
    replace $hB := $st $hB (n := $n) rfl
    try refine Equiv.Sim.body_w ?_)))

macro "sim_begin_w" : tactic => `(tactic| sim_begin_as_w $(mkIdent ``Equiv.Begin.st))

/-- The hypothesis `v : ty` in the place of `d`. -/
private def instead (d : LocalDecl) (new : List (Name × Expr × Expr)) : TacticM Unit := do
  let mut g ← getMainGoal
  for (n, ty, v) in new do
    let (_, g') ← (← g.assert n ty v).intro1P
    g := g'
  replaceMainGoal [← g.tryClear d.fvarId]

/-- Each contract for a world that goes on, as a hypothesis that asks how
the world is seen last and has `world` prove it, so that it is applied as its
like for every state of the world is. One that is its like and that the
function leaves the world seen as it was becomes the two. -/
elab "contracts_ask" : tactic => do
  let auto ← forallTelescope (← inferType (mkConst ``Equiv.seen_by)) fun xs _ => do
    return (← inferType xs[1]!).appArg!
  for d in ← withMainContext (return (← getLCtx).decls.toArray.filterMap id) do
    if d.isImplementationDetail then continue
    withMainContext do
      let t := (← instantiateMVars d.type).consumeMData
      let some c := t.getAppFn.constName? | return
      unless (`Equiv.Host.Seen).isPrefixOf c || (`Equiv.Contract.Seen).isPrefixOf c do return
      let some t ← unfoldDefinition? t | return
      let t := t.headBeta
      if t.isAppOfArity ``And 2 then
        return ← instead d [(d.userName, t.getArg! 0, mkProj ``And 0 d.toExpr),
          (d.userName.appendAfter "_keeps", t.getArg! 1, mkProj ``And 1 d.toExpr)]
      let some (ty, v) ← forallTelescope t fun xs body => do
        let some i ← xs.findIdxM? fun x => do
          let .app (.app s w) _ := (← inferType x).consumeMData | return false
          return s.isFVar && w.isAppOf ``Achates.Mem.world | return none
        let others := xs.eraseIdx! i
        let ask := mkApp2 (mkConst ``autoParam [.zero]) (← inferType xs[i]!) auto
        withLocalDeclD `hw ask fun hw => do
          let ys := xs.set! i hw
          return some (← mkForallFVars (others.push hw) body, ← mkLambdaFVars (others.push hw) (mkAppN d.toExpr ys)) | return
      instead d [(d.userName, ty, v)]

end Equiv.SimTactic
