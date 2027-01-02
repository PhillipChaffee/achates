import Equiv.InwardMisc
import Equiv.KeepsSeen
import Equiv.QuietSeen
import Equiv.SeenSteps
import Equiv.SimFill
import Equiv.SimLog
import Equiv.SimMade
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

theorem EndsSeen.bind {st : γ → H} {x : Aeneas.Std.Result δ} {f : δ → Aeneas.Std.Result γ}
    (h : ∀ a, EndsSeen sees st m (f a)) : EndsSeen sees st m (Aeneas.Std.bind x f) := fun y hy => by
  cases x using Aeneas.Std.Result.cases with
  | ret a => exact h a y (by simpa using hy)
  | vis e k => simp at hy
  | div => simp at hy

/-- What is left of a function, where what its theorem for one memory says
leaves the number that the C memory keeps as it is. -/
theorem Sim.rest_same {st : γ → H} {c : Nat → M α} (hs : EndsSeen sees st m r)
    (hp : ∀ a m', P a m' r → m'.world = m.world) (h : Sim P c m r) :
    Sim (fun a m' r => P a m' r ∧ EndsSeen sees st m' r) c m r := by
  rcases h with ⟨n, a, m', hr, hP⟩ | h | h
  · exact Or.inl ⟨n, a, m', hr, hP, fun y hy => by rw [hp a m' hP]; exact hs y hy⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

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
def factsFor (sees w : Expr) : TacticM (Array Expr) := withMainContext do
  let steps ← keptSteps sees
  let mut facts : Array (Expr × Expr) := #[]
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    -- A premise that its callers prove themselves is an `autoParam`.
    let t := (← instantiateMVars d.type).cleanupAnnotations.headBeta
    let .app (.app s w') _ := t | continue
    if s.consumeMData == sees then facts := facts.push (← numberOf w', ← mkExpectedTypeHint d.toExpr t)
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

/-- Holds `p`, which the context has: what a callee asks of a contract beside. -/
theorem seen_assumed (p : Prop) (h : p := by assumption) : p := h

/-- `Sim.carry` of a step that leaves the world seen as it was. -/
theorem Sim.carry_in {β : Type} {h : H} {x : Nat → M β} {k : Nat → β → M α} (hw : sees m.world h)
    (hx : ∀ f, LeavesSeen sees (x f))
    (hs : Sim P (fun f => x f >>= fun a => test (fun M => sees M.world h) >>= fun _ => k f a) m r) :
    Sim P (fun f => x f >>= k f) m r := by
  refine Sim.run_eq (fun f => ?_) hs
  rw [StateT.run_bind, StateT.run_bind]
  cases hr : (x f).run m with
  | error e => rfl
  | ok p =>
    have hp : sees p.2.world h := (hx f).goes hr h hw
    change (k f p.1).run p.2 = (test (fun M => sees M.world h) >>= fun _ => k f p.1).run p.2
    rw [StateT.run_bind, run_test hp]
    rfl

/-- `Sim.meet` in a world that goes on: each way says that it sees the world
as `h`. -/
theorem Sim.meet_w {β : Type} {h : H} {J : Nat → Unit → β → M α} {B : Nat → (Unit → β → M α) → M α}
    (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    (hJ : ∀ b M r, sees M.world h → Q b M r → Sim P (fun f => J f () b) M r)
    (hB : ∀ J' : Nat → Unit → β → M α,
      (∀ b M r, Q b M r → (_ : sees M.world h := by world) → Sim P (fun f => J' f () b) M r) →
      Sim P (fun f => B f (J' f)) m r) :
    Sim P (fun f => have jp := J f; B f jp) m r := hB J fun b M r hQ hs => hJ b M r hs hQ

/-- `Sim.meet_w` for ways that leave no value. -/
theorem Sim.meet_unit_w {h : H} {J : Nat → Unit → M α} {B : Nat → (Unit → M α) → M α}
    (Q : Mem → Aeneas.Std.Result γ → Prop)
    (hJ : ∀ M r, sees M.world h → Q M r → Sim P (fun f => J f ()) M r)
    (hB : ∀ J' : Nat → Unit → M α,
      (∀ M r, Q M r → (_ : sees M.world h := by world) → Sim P (fun f => J' f ()) M r) →
      Sim P (fun f => B f (J' f)) m r) :
    Sim P (fun f => have jp := J f; B f jp) m r := hB J fun M r hQ hs => hJ M r hs hQ

/-- `Sim.call_eq` of a callee whose theorem says how the world is seen after it. -/
theorem Sim.call_eq_w {β δ : Type} {R S : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc rc' : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ}
    (h : Equal (fun a m' y => R a m' y ∧ S a m' y) c m rc) (hc : FuelMono c) (he : rc' = rc)
    (hk : ∀ a m' y, rc = .ok y → R a m' y → S a m' y → Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc' rk) :=
  Sim.call_eq h hc he fun a m' y hy hr => hk a m' y hy hr.1 hr.2

/-- `Sim.call_kin` of a callee that leaves the world seen as it was. -/
theorem Sim.call_kin_in {β δ : Type} {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc rc' : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (par : Option Nat) (kk : Nat)
    (h : Equal R c m rc) (hc : FuelMono c) (he : rc' = rc) (hkin : ∀ f, KeepsKin par kk (c f))
    (hpar : ∀ b, par = some b → b < kk) (hm : kk ≤ m.blocks.size)
    (hk : ∀ a m' y, SeenOn sees m m' → rc = .ok y → R a m' y ∧ KinStep par kk m m' → Sim P (fun f => k f a) m' (rk y))
    (hi : ∀ f, LeavesSeen sees (c f) := by intro _; keeps) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc' rk) :=
  Sim.call_eq ((Equal.kin h hkin hpar hm).goes hi) hc he fun a m' y he hr => hk a m' y hr.2 he hr.1

/-- `Sim.known` of a callee that leaves the world seen as it was. -/
theorem Sim.known_in {β δ : Type} {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} (h : Equal R c m rc) (hc : FuelMono c) (hf : ∀ e, rc = .fail e → ∃ e', r = .fail e')
    (hk : ∀ a m' y, rc = .ok y → R a m' y → SeenOn sees m m' → Sim P (fun f => k f a) m' r)
    (hi : ∀ f, LeavesSeen sees (c f) := by intro _; keeps) : Sim P (fun f => c f >>= k f) m r :=
  Sim.known (h.goes hi) hc hf fun a m' y hy hr => hk a m' y hy hr.1 hr.2

/-- The port's call `f`, whose place in the C side asks the world nothing,
leaves the world seen as it was. -/
def Host.Seen.answers {H β : Type} (sees : Nat → H → Prop) (f : H → Aeneas.Std.Result (β × H)) : Prop :=
  ∀ n h b h', sees n h → f h = .ok (b, h') → sees n h'

theorem Host.Seen.answers_still {H β : Type} (f : H → Aeneas.Std.Result (β × H)) : answers Still f :=
  fun _ _ _ _ _ _ => trivial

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

/-- `sim_meet`, where each way sees the world as `h`. -/
elab "sim_meet_w " h:ident ppSpace q:term : tactic => withMainContext do
  let args ← goalArgs
  let some (jF, bF) ← lambdaBoundedTelescope args[3]! 1 fun xs c => Equiv.Tags.joinParts xs c.headBeta
    | throwError "sim_meet_w: no place where two ways meet"
  let bJ ← Term.exprToSyntax jF
  let bB ← Term.exprToSyntax bF
  let sees ← Term.exprToSyntax (← relation)
  let rule := mkIdent (match jF with
    | .lam _ _ (.lam _ _ (.lam ..) _) _ => ``Equiv.Sim.meet_w
    | _ => ``Equiv.Sim.meet_unit_w)
  evalTactic (← `(tactic| refine $rule (sees := $sees) (h := $h) (J := $bJ) (B := $bB) $q ?_ ?_))
  evalTactic (← `(tactic| rotate_left))

macro "sim_begin_w" : tactic => `(tactic| sim_begin_as_w $(mkIdent ``Equiv.Begin.st))

/-- The hypotheses `v : ty` beside `d`, one of them by its name; `d` is `.._seen`
now, for a callee that takes it. -/
private def instead (d : LocalDecl) (new : List (Name × Expr × Expr)) : TacticM Unit := do
  let mut g ← (← getMainGoal).rename d.fvarId (d.userName.appendAfter "_seen")
  for (n, ty, v) in new do
    let (_, g') ← (← g.assert n ty v).intro1P
    g := g'
  replaceMainGoal [g]

/-- The type `p` of a last premise that the premise of `rule` names the proof
of. -/
private def proved (rule : Name) (p : Expr) : MetaM Expr := do
  let auto ← forallTelescope (← inferType (mkConst rule)) fun xs _ => do
    return (← inferType xs[1]!).appArg!
  return mkApp2 (mkConst ``autoParam [.zero]) p auto

/-- The facts about the port's answers alone, which `world` uses as they
unfold. -/
private def answers : List Name := [``Equiv.Host.Seen.answers, `Equiv.Host.Seen.tallocFree]

/-- How a proof takes a contract for a world that goes on. -/
private inductive Asked where
  /-- It asks how the world is seen last, and `world` proves it: the type, this
  from the contract, and the contract from this. -/
  | last (type ask own : Expr)
  /-- The contract for every world, and that the function leaves the world seen
  as it was. -/
  | both (type keeps : Expr)
  /-- A fact about the port's answers alone. -/
  | fact (type : Expr)

private def asked (t : Expr) : MetaM (Option Asked) := do
  let t := (← instantiateMVars t).consumeMData
  if t.getForallBody.getAppFn.constName?.any answers.contains then
    return some (.fact (← forallTelescope t fun xs b => do
      mkForallFVars xs ((← unfoldDefinition? b).getD b).headBeta))
  let some c := t.getAppFn.constName? | return none
  unless (`Equiv.Host.Seen).isPrefixOf c || (`Equiv.Contract.Seen).isPrefixOf c do return none
  let some u ← unfoldDefinition? t | return none
  let u := u.headBeta
  if u.isAppOfArity ``And 2 then return some (.both (u.getArg! 0) (u.getArg! 1))
  forallTelescope u fun xs body => do
    let some i ← xs.findIdxM? fun x => do
      let .app (.app s w) _ := (← inferType x).consumeMData | return false
      return s.isFVar && w.isAppOf ``Achates.Mem.world | return none
    let others := xs.eraseIdx! i
    withLocalDeclD `hw (← proved ``Equiv.seen_by (← inferType xs[i]!)) fun hw => do
      let last := others.push hw
      let type ← mkForallFVars last body
      let ask ← withLocalDeclD `v t fun v => do mkLambdaFVars (#[v] ++ last) (mkAppN v (xs.set! i hw))
      let own ← withLocalDeclD `v type fun v => do mkLambdaFVars (#[v] ++ xs) (mkAppN v (others.push xs[i]!))
      return some (.last type ask own)

/-- The theorem `v`, of type `t`, of a callee with a theorem for a world that
goes on, as its caller's like takes it: for how the caller sees the world
(`sees`), with each contract as the caller has it now, and last, for `world`
and the context to prove, how the world is seen and what the contracts say
beside. -/
private def calleeAsks (sees v t : Expr) : MetaM (Option Expr) := forallTelescope t fun xs body => do
  unless body.isAppOfArity ``Equiv.Equal 6 do return none
  let st ← inferType sees
  let some s ← xs.findIdxM? fun x => do withReducible (isDefEq (← inferType x) st) | return none
  let sawn (ty : Expr) : Bool := match ty.consumeMData with
    | .app (.app s' w) _ => s' == sees && w.isAppOf ``Achates.Mem.world
    | _ => false
  let rec go (i : Nat) (vals news lates : Array Expr) : MetaM Expr := do
    if h : i < xs.size then
      let d ← xs[i].fvarId!.getDecl
      let ty := (← instantiateMVars d.type).replaceFVars (xs.extract 0 i) vals
      let next (v : Expr) (new late : Array Expr) : MetaM Expr := go (i + 1) (vals.push v) (news ++ new) (lates ++ late)
      if i == s then
        next sees #[] #[]
      else if sawn ty then
        withLocalDeclD d.userName (← proved ``Equiv.seen_by ty) fun y => next y #[] #[y]
      else match ← asked ty with
        | some (.last type _ own) =>
          withLocalDecl d.userName d.binderInfo type fun y => next (mkApp own y).headBeta #[y] #[]
        | some (.both type keeps) =>
          withLocalDecl d.userName d.binderInfo type fun y => do
            withLocalDeclD `hk (← proved ``Equiv.seen_assumed keeps) fun hk => do
              next (← mkExpectedTypeHint (← mkAppM ``And.intro #[y, hk]) ty) #[y] #[hk]
        | some (.fact _) =>
          withLocalDeclD `hf (← proved ``Equiv.seen_assumed ty) fun hf => next hf #[] #[hf]
        | none =>
          withLocalDecl d.userName d.binderInfo ty fun y => next y #[y] #[]
    else mkLambdaFVars (news ++ lates) (mkAppN v vals)
  return some (← go 0 #[] #[] #[])

/-- Each contract for a world that goes on, as a hypothesis that asks how
the world is seen last and has `world` prove it, so that it is applied as its
like for every state of the world is. One that is its like and that the
function leaves the world seen as it was becomes the two. The theorems of
callees in the context that are for such a world ask the same way. -/
elab "contracts_ask" : tactic => do
  for d in ← withMainContext (return (← getLCtx).decls.toArray.filterMap id) do
    if d.isImplementationDetail then continue
    withMainContext do
      match ← asked d.type with
      | some (.last type ask _) => instead d [(d.userName, type, (mkApp ask d.toExpr).headBeta)]
      | some (.both type keeps) => instead d [(d.userName, type, mkProj ``And 0 d.toExpr),
          (d.userName.appendAfter "_keeps", keeps, mkProj ``And 1 d.toExpr)]
      | some (.fact type) => instead d [(d.userName, type, d.toExpr)]
      | none =>
        let t := (← instantiateMVars d.type).consumeMData
        unless t.isForall && t.getForallBody.isAppOf ``Equiv.Equal do return
        let some v ← calleeAsks (← relation) d.toExpr t | return
        instead d [(d.userName, ← inferType v, v)]

end Equiv.SimTactic

/-! ## Tactics that go by whether the world goes on

In a tactic for a whole function: where the context says how the world is
seen (`h_sees`) each is the rule that keeps it, and else the plain one. -/

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- The start: `Sim.equal`. -/
macro "seen_equal" : tactic => `(tactic|
  if_seen (contracts_ask; refine Equiv.Sim.equal_w ?_) else (refine Equiv.Sim.equal ?_))

/-- The function's locals: `sim_begin`. -/
macro "seen_begin" : tactic => `(tactic| if_seen (sim_begin_w) else (sim_begin))

/-- What a rule says of the world after a call, which comes last. -/
elab "seen_after" : tactic => do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if (← seenHyp).isSome && t.isArrow then evalTactic (← `(tactic| intro h_w))

/-- How the world is seen at the goal's memory, as `h_sees`. -/
elab "seen_now" : tactic => withMainContext do
  let m := (← goalArgs)[4]!
  let some f := (← factsFor (← relation) (← mkAppM ``Achates.Mem.world #[m]))[0]?
    | throwError "seen_now: nothing says how the world is seen at{indentExpr m}"
  let t := (← instantiateMVars (← Meta.inferType f)).consumeMData.headBeta
  let t := Expr.app (.app t.appFn!.appFn! (← mkAppM ``Achates.Mem.world #[m])) t.appArg!
  let (_, g) ← (← (← getMainGoal).assert `h_sees t (← mkExpectedTypeHint f t)).intro1P
  replaceMainGoal [g]

/-- Runs `tac`, a step or steps of the C side. Where the memory is another one
after it, `h_sees` says how the world is seen there: the step is taken again
with a test after it (`Sim.carry_in`), which the step cannot fail. -/
def stepW (tac : TacticM Unit) : TacticM Unit := focus do
  let memory (g : MVarId) : TacticM (Option Expr) := g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    return if t.isAppOfArity ``Equiv.Sim 6 then some (t.getArg! 4) else none
  let m ← memory (← getMainGoal)
  let s ← saveState
  tac
  if ← (← getGoals).allM fun g => return [none, m].contains (← memory g) then return
  s.restore
  evalTactic (← `(tactic| (seen_now; refine Equiv.Sim.carry_in $(mkIdent `h_sees) (fun _ => by keeps) ?_)))
  tac
  let mut out := []
  for g in ← getGoals do
    setGoals [g]
    tested
    out := out ++ (← getGoals)
  setGoals out

@[inherit_doc stepW] elab "step_w " tac:tactic : tactic => stepW (evalTactic tac)

/-- `sim_step`, `sim_line` and their like, which keep what is known of the world. -/
macro "sim_step_w" : tactic => `(tactic| step_w sim_step)
@[inherit_doc tacticSim_step_w] macro "sim_line_w" : tactic => `(tactic| step_w sim_line)
@[inherit_doc tacticSim_step_w] macro "sim_by_w " h:term : tactic =>
  `(tactic| ((step_w refine Equiv.Sim.step $h ?_); sim_head))
@[inherit_doc tacticSim_step_w] macro "sim_steps_w" : tactic => `(tactic| repeat' sim_step_w)
@[inherit_doc tacticSim_step_w] macro "sim_lines_w" : tactic => `(tactic| repeat' sim_line_w)
@[inherit_doc tacticSim_step_w] macro "seen_step" : tactic => `(tactic| if_seen (sim_step_w) else (sim_step))
@[inherit_doc tacticSim_step_w] macro "seen_by_rule " "(" t:tacticSeq ")" : tactic => `(tactic| if_seen (step_w ($t)) else ($t))
@[inherit_doc tacticSim_step_w] macro "seen_lines" : tactic => `(tactic| if_seen (sim_lines_w) else (sim_lines))

set_option hygiene false in
/-- `Sim.known` of a callee that asks the world nothing, by its theorem `h`. -/
macro "seen_known " h:term:max : tactic => `(tactic|
  if_seen (refine Equiv.Sim.known_in $h (by sim_fuel_mono) ?_ ?_) else (refine Equiv.Sim.known $h (by sim_fuel_mono) ?_ ?_))

/-- The end of a path, whose relation `h` proves. -/
macro "seen_ends " h:term:max : tactic => `(tactic|
  if_seen (exact Equiv.Sim.leaf_w $h) else (exact Equiv.Sim.leaf $h))

set_option hygiene false in
/-- `sim_msg` of `Equiv/SimLog.lean`, which keeps what is known of the world. -/
macro "seen_msg " con:ident &" text " txt:ident &" args " t:tacticSeq : tactic => `(tactic| (
  sim_norm
  if_seen (
    refine Equiv.Sim.call_eq_w ($con _ _ _ _ _ _ _ _ _ ?_ ?_) (by sim_fuel_mono)
      (by with_unfolding_all rfl) ?_)
  else (
    refine Equiv.Sim.call_eq ($con _ _ _ _ _ _ _ _ _ ?_ ?_) (by sim_fuel_mono)
      (by with_unfolding_all rfl) ?_)
  · exact hS.cstr $txt
  · ($t)
  rintro _ M h' - hU
  seen_after
  replace hS := hS.call hU
  sim_port []))

end Equiv.SimTactic
