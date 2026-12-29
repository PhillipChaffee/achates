import Equiv.FuelMono

/-!
# More fuel runs the same, once for each function

`fuel_le` (`Equiv/FuelMono.lean`) unfolds each call it meets, and goes
through what follows a branch once for each way there. A function that opens
a stream has hundreds of calls below it, many of them the same: the proof
grows past the memory a run may take (3 GB for `load_cookies_from`).

`fuel_shared` proves the fact of each function once, as a lemma of its own
beside the theorem at hand, and takes that lemma at every call; and what
follows a branch once, for all the ways there (`FuelLe.meet`).
-/

/-- What follows a branch, the join point `v`: what it comes to with more
fuel, and what the branches that go on with it come to, once each. -/
theorem Equiv.FuelLe.meet {α τ : Type} (S : τ → τ → Prop) {v v' : τ} {l r : τ → Achates.M α} (hv : S v v')
    (hb : ∀ J J', S J J' → Equiv.FuelLe (l J) (r J')) : Equiv.FuelLe (l v) (r v') := hb _ _ hv

namespace Equiv.FuelShared
open Lean Elab Tactic Meta

/-- The place of the parameter `fuel` in a function's type. -/
def fuelAt (f : Name) : MetaM (Option Nat) := do
  forallTelescope (← getConstInfo f).type fun xs _ => do
    for i in [0:xs.size] do
      let d ← xs[i]!.fvarId!.getDecl
      if d.type.isConstOf ``Nat && d.userName.eraseMacroScopes == `fuel then return some i
    return none

mutual

/-- The lemma that `f` runs the same with one more fuel, whatever its other
arguments, made at its first use; `i` is the place of its fuel. -/
partial def lemmaOf (f : Name) (i : Nat) : TacticM Name := do
  let own := (← Term.getDeclName?).getD `fuel_shared
  let aux := own ++ `_fuel ++ f
  if (← getEnv).contains aux then return aux
  let info ← getConstInfo f
  let us := info.levelParams.map Level.param
  let (type, value) ← forallTelescope info.type fun xs _ => do
    let more ← mkAppM ``HAdd.hAdd #[xs[i]!, mkNatLit 1]
    let l := mkAppN (mkConst f us) xs
    let r := mkAppN (mkConst f us) (xs.set! i more)
    let (some l', some r') := (← delta? l, ← delta? r) | throwError "fuel_shared: {f} has no body"
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Equiv.FuelLe #[l', r'])
    let left ← Tactic.run g.mvarId! shared
    unless left.isEmpty do throwError "fuel_shared: {f} is not done"
    let value ← mkLambdaFVars xs (← instantiateMVars g)
    let type ← mkForallFVars xs (← mkAppM ``Equiv.FuelLe #[l, r])
    return (type, value)
  addDecl (.thmDecl { «name» := aux, levelParams := info.levelParams, type, value })
  return aux

/-- `fuel_le` with a lemma for each call. -/
partial def shared : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.FuelLe 3 do throwError "fuel_shared: not a FuelLe goal: {t}"
  let l := (t.getArg! 1).consumeMData
  let r := (t.getArg! 2).consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals shared
  let change (l' r' : Expr) : TacticM Unit := do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN t.getAppFn #[t.getArg! 0, l', r'])]
    shared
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
      return ← shared
    if ty.consumeMData.isForall then
      let g ← getMainGoal
      let S ← withLocalDeclD `J ty fun J => withLocalDeclD `J' ty fun J' => do
        let p ← forallTelescope ty fun xs _ => do
          mkForallFVars xs (← mkAppM ``Equiv.FuelLe #[mkAppN J xs, mkAppN J' xs])
        mkLambdaFVars #[J, J'] p
      let α := t.getArg! 0
      let e ← mkAppOptM ``Equiv.FuelLe.meet #[α, ty, S, v, v', Expr.lam `J ty b .default,
        Expr.lam `J ty b' .default]
      let [g1, g2] ← g.apply e | throwError "fuel_shared: the rule of a join has two parts"
      let g1 ← g1.replaceTargetDefEq (← instantiateMVars (← g1.getType)).headBeta
      let (_, g1) ← g1.intros
      let (_, g2) ← g2.introN 3
      for g in [g1, g2] do
        setGoals [g]
        withMainContext do
          let t := (← instantiateMVars (← getMainTarget)).consumeMData
          let t := mkAppN t.getAppFn (t.getAppArgs.map (·.headBeta))
          replaceMainGoal [← (← getMainGoal).replaceTargetDefEq t]
        shared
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
  if l.getAppFn.consumeMData.isFVar then
    let g ← getMainGoal
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let u ← forallTelescope (← instantiateMVars d.type) fun _ u =>
        pure (u.isAppOfArity ``Equiv.FuelLe 3 && (u.getArg! 1).getAppFn == l.getAppFn)
      if u then
        setGoals (← g.apply d.toExpr)
        return
    throwError "fuel_shared: nothing known of {l}"
  let some f := l.getAppFn.constName? | throwError "fuel_shared: no step for {l}"
  -- The function an instance holds.
  if let some i := (← getEnv).getProjectionFnInfo? f then
    if i.fromClass then
      let (some l', some r') := (← unfoldDefinition? l, ← unfoldDefinition? r)
        | throwError "fuel_shared: no instance for {l}"
      return ← change (← whnfCore l') (← whnfCore r')
  -- A callee the context has the fact of.
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let u ← forallTelescope (← instantiateMVars d.type) fun _ u =>
      pure (u.isAppOfArity ``Equiv.FuelMono 2 && (u.getArg! 1).getLambdaBody.getAppFn.isConstOf f)
    if u then
      setGoals (← g.apply d.toExpr)
      return
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "fuel_shared: {f} has no body"
  -- A call that differs in its fuel alone, by the function's lemma.
  if let some i ← fuelAt f then
    let (a, b) := (l.getAppArgs, r.getAppArgs)
    if i < a.size && r.getAppFn == l.getAppFn && a.size == b.size && a.set! i b[i]! == b then
      let aux ← lemmaOf f i
      let g ← getMainGoal
      let e := mkAppN (mkConst aux l.getAppFn.constLevels!) a
      unless ← isDefEq (← inferType e) (← g.getType) do throwError "fuel_shared: another fuel in {r}"
      g.assign e
      replaceMainGoal []
      return
  again (← `(tactic| unfold $(mkIdent f):ident))

end

elab "fuel_shared_le" : tactic => shared

end Equiv.FuelShared

/-- `FuelMono` of a C function given its arguments, each function below it
proved once. -/
macro "fuel_shared" : tactic => `(tactic| (intro n; try simp only []; fuel_shared_le))
