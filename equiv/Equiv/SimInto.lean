import Equiv.SimWorld

/-!
# Steps whose rule gives its facts as premises, in a world that goes on

`step_w` (`Equiv/SimWorld.lean`) keeps what is known of the world past a step
after which the goal is the rest of the run. A rule that ends in
`∀ M, .. → Sim ..` names the memory after the step in its goal. `step_into` is
`step_w` for such a rule: how the world is seen comes as the last premise, for
the `intro` after the step to name.
-/

namespace Equiv
open Achates

variable {α β γ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {sees : Nat → H → Prop} {m : Mem}
  {r : Aeneas.Std.Result γ}

/-- `Sim.carry_in` of steps that are no single one in the program `e`: it is
`x` and then `k`, and `e'` is the same with the test after `x`. -/
theorem Sim.carry_to {h : H} {x : Nat → M β} {k : Nat → β → M α} {e e' : Nat → M α}
    (he : ∀ f, e f = x f >>= k f) (he' : ∀ f, e' f = x f >>= fun a => test (fun M => sees M.world h) >>= fun _ => k f a)
    (hw : sees m.world h) (hx : ∀ f, LeavesSeen sees (x f)) (hs : Sim P e' m r) : Sim P e m r := by
  rw [show e = fun f => x f >>= k f from funext he]
  rw [show e' = _ from funext he'] at hs
  exact Sim.carry_in hw hx hs

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- Runs `tac`, a rule for one step, with a test of how the world is seen
after the step. Each goal `∀ .., Sim ..` that it leaves has what the test says
as its last premise. -/
elab "step_into " tac:tactic : tactic => focus do
  evalTactic (← `(tactic| (seen_now; refine Equiv.Sim.carry_in $(mkIdent `h_sees) (fun _ => by keeps) ?_)))
  evalTactic tac
  let mut out := []
  for g in ← getGoals do
    let fvars (g : MVarId) : TacticM (Array FVarId) := g.withContext (return (← getLCtx).getFVarIds)
    let outer ← fvars g
    setGoals [(← g.intros).2]
    tested
    for g in ← getGoals do
      let new := (← fvars g).filter fun f => !outer.contains f
      out := out ++ [(← g.revert new).2]
  setGoals out

/-- How the world is seen at the goal's memory, as `h_sees`, where the two
numbers are the same by what the terms mean and not by how they are written. -/
elab "seen_here" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `h_sees | throwError "seen_here: no h_sees"
  let t := (← instantiateMVars d.type).cleanupAnnotations.headBeta
  let t := Expr.app (.app t.appFn!.appFn! (← mkAppM ``Achates.Mem.world #[(← goalArgs)[4]!])) t.appArg!
  unless ← isDefEq t d.type do throwError "seen_here: another number than{indentExpr d.type}"
  let (_, g) ← (← (← getMainGoal).assert `h_sees t d.toExpr).intro1P
  replaceMainGoal [g]

end Equiv.SimTactic
