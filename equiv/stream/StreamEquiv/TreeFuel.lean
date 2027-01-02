import StreamEquiv.TreeFill

/-! # More fuel changes no run, through what a function is handed

A function that calls into another file takes the callee as an instance,
which a theorem gives as that file's own function at the same fuel, or as a
function it knows only by what it does. `fuel_le` (`Equiv/FuelMono.lean`)
unfolds a callee with a body; `tree_mono` also goes through an instance to
the function in it, and takes for a function without a body what `h_fill`
says of it.
-/

/-- A join point: what the rest `v` of a function comes to with more fuel,
and what the branches that go on with it come to, once each. -/
theorem Equiv.FuelLe.join {α τ : Type} (S : τ → τ → Prop) {v v' : τ} {l r : τ → Achates.M α} (hv : S v v')
    (hb : ∀ J J', S J J' → Equiv.FuelLe (l J) (r J')) : Equiv.FuelLe (l v) (r v') := hb _ _ hv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta

partial def treeFuel : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.FuelLe 3 do throwError "tree_mono: not a FuelLe goal: {t}"
  let l := (t.getArg! 1).consumeMData
  let r := (t.getArg! 2).consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals treeFuel
  let change (l' r' : Expr) : TacticM Unit := do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN t.getAppFn #[t.getArg! 0, l', r'])]
    treeFuel
  if l == r || (← withReducible (isDefEq l r)) then
    return ← evalTactic (← `(tactic| exact Equiv.FuelLe.refl _))
  if let (some (ty, v, b), some (_, v', b')) := (Equiv.fuelLet? l, Equiv.fuelLet? r) then
    if v == v' then
      let g ← getMainGoal
      let all := .forallE `x ty (mkAppN t.getAppFn #[t.getArg! 0, b, b']) .default
      let g' ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
      g.assign (.app g' v)
      let (_, g') ← g'.mvarId!.intro1
      replaceMainGoal [g']
      return ← treeFuel
    if ty.consumeMData.isForall then
      -- The rest of the function that several branches go on with.
      let g ← getMainGoal
      let S ← withLocalDeclD `J ty fun J => withLocalDeclD `J' ty fun J' => do
        let p ← forallTelescope ty fun xs _ => do
          let l := mkAppN J xs
          mkForallFVars xs (← mkAppM ``Equiv.FuelLe #[l, mkAppN J' xs])
        mkLambdaFVars #[J, J'] p
      let α := t.getArg! 0
      let e ← mkAppOptM ``Equiv.FuelLe.join #[α, ty, S, v, v', Expr.lam `J ty b .default,
        Expr.lam `J ty b' .default]
      let [g1, g2] ← g.apply e | throwError "tree_mono: the rule of a join has two parts"
      let g1 ← g1.replaceTargetDefEq (← instantiateMVars (← g1.getType)).headBeta
      let (_, g1) ← g1.intros
      let (_, g2) ← g2.introN 3
      for g in [g1, g2] do
        setGoals [g]
        withMainContext do
          let t := (← instantiateMVars (← getMainTarget)).consumeMData
          let t := mkAppN t.getAppFn (t.getAppArgs.map (·.headBeta))
          replaceMainGoal [← (← getMainGoal).replaceTargetDefEq t]
        treeFuel
      return
  let (l', r') := (Equiv.fuelZeta l, Equiv.fuelZeta r)
  if l' != l || r' != r then return ← change l' r'
  if l.isAppOfArity ``Bind.bind 6 then
    return ← again (← `(tactic| refine Equiv.FuelLe.bind ?_ (fun _ => ?_)))
  if l.isAppOf ``ForIn.forIn then
    return ← again (← `(tactic| first
      | refine Equiv.FuelLe.forIn_fuel (fun _ _ => ?_)
      | refine Equiv.FuelLe.forIn_once (fun _ _ => ?_)))
  if l.isAppOf ``ite || l.isAppOf ``dite || (← isMatcherApp l) then
    return ← again (← `(tactic| first | refine Equiv.FuelLe.ite ?_ ?_ | split))
  -- The rest of the function, of which the join point gave what it comes to.
  if l.getAppFn.consumeMData.isFVar then
    let g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let u ← forallTelescope d.type fun _ u => pure (u.isAppOfArity ``Equiv.FuelLe 3 && (u.getArg! 1).getAppFn == l.getAppFn)
      if u then
        setGoals (← g.apply d.toExpr)
        return
    -- A function of a backend, by what the theorem was given of all of them.
    return ← evalTactic (← `(tactic| first
      | exact ($(mkIdent `h_seek)).mono _ _ _ _
      | exact ($(mkIdent `h_size)).mono _ _ _
      | exact ($(mkIdent `h_write)).mono _ _ _ _ _))
  let some f := l.getAppFn.constName? | throwError "tree_mono: no step for {l}"
  -- The function in an instance.
  if let some i := (← getEnv).getProjectionFnInfo? f then
    if i.fromClass then
      let (some l', some r') := (← unfoldDefinition? l, ← unfoldDefinition? r)
        | throwError "tree_mono: no instance for {l}"
      let (l', r') := (← whnfCore l', ← whnfCore r')
      return ← change l' r'
    -- A function the context has the fact of, one of a bundle of them.
    let g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let u ← forallTelescope d.type fun _ u => pure (u.isAppOfArity ``Equiv.FuelLe 3 && (u.getArg! 1).getAppFn.isConstOf f)
      if u then
        setGoals (← g.apply d.toExpr)
        return
    -- A function known by what it does.
    let hf := mkIdent `h_fill
    return ← evalTactic (← `(tactic| first
      | exact Equiv.StreamGen.AllFill.mono_le $hf _ (by simp [Equiv.StreamGen.FillFns.all]) _ _ _ _
      | exact Equiv.StreamGen.AllFillSeen.mono_le $hf _ (by simp [Equiv.StreamGen.FillFns.all]) _ _ _ _))
  if let .str `Equiv.StreamGen.PtrCall g := f then
    let mono := mkIdent (.str `Equiv.StreamGen.PtrCall (g ++ "_mono"))
    let seen := mkIdent (.str `Equiv.StreamGen.PtrCall (g ++ "_mono_seen"))
    return ← evalTactic (← `(tactic| first
      | exact $mono (by assumption) _ _ _
      | exact $mono (by assumption) _ _ _ _
      | exact $mono (by assumption) _ _ _ _ _
      | exact $seen (by assumption) _ _ _
      | exact $seen (by assumption) _ _ _ _
      | exact $seen (by assumption) _ _ _ _ _))
  -- A callee the context has the fact of.
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let u ← forallTelescope d.type fun _ u => pure (u.isAppOfArity ``Equiv.FuelLe 3 && (u.getArg! 1).headBeta.getAppFn.isConstOf f)
    if u then
      setGoals (← g.apply d.toExpr)
      return
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "tree_mono: {f} has no body"
  again (← `(tactic| unfold $(mkIdent f):ident))

elab "tree_fuel" : tactic => treeFuel

/-- `FuelMono` of a C function given its arguments. -/
macro "tree_mono" : tactic => `(tactic| (intro n; simp only []; tree_fuel))

end Equiv.TreeTactic
