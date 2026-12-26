import StreamEquiv.TreeFill

/-! # More fuel changes no run, through what a function is handed

A function that calls into another file takes the callee as an instance,
which a theorem gives as that file's own function at the same fuel, or as a
function it knows only by what it does. `fuel_le` (`Equiv/FuelMono.lean`)
unfolds a callee with a body; `tree_mono` also goes through an instance to
the function in it, and takes for a function without a body what `h_fill`
says of it.
-/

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
    if v == v' && !ty.consumeMData.isForall then
      let g ← getMainGoal
      let all := .forallE `x ty (mkAppN t.getAppFn #[t.getArg! 0, b, b']) .default
      let g' ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
      g.assign (.app g' v)
      let (_, g') ← g'.mvarId!.intro1
      replaceMainGoal [g']
      return ← treeFuel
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
  let some f := l.getAppFn.constName? | throwError "tree_mono: no step for {l}"
  -- The function in an instance.
  if let some i := (← getEnv).getProjectionFnInfo? f then
    if i.fromClass then
      let (some l', some r') := (← unfoldDefinition? l, ← unfoldDefinition? r)
        | throwError "tree_mono: no instance for {l}"
      let (l', r') := (← whnfCore l', ← whnfCore r')
      return ← change l' r'
    -- A function known by what it does.
    let hf := mkIdent `h_fill
    return ← evalTactic (← `(tactic| exact Equiv.StreamGen.AllFill.mono_le $hf _ (by simp [Equiv.StreamGen.FillFns.all]) _ _ _ _))
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "tree_mono: {f} has no body"
  again (← `(tactic| unfold $(mkIdent f):ident))

elab "tree_fuel" : tactic => treeFuel

/-- `FuelMono` of a C function given its arguments. -/
macro "tree_mono" : tactic => `(tactic| (intro n; simp only []; tree_fuel))

end Equiv.TreeTactic
