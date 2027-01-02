import Equiv.InwardMisc
import Equiv.HostSeenMore

/-!
# What a proof for a world that goes on adds to its function's own

`goes_on_callee h_f h_sees` gives the theorem `h_f` of a callee as its caller
takes it in a world that goes on between calls: from a memory whose number is
seen as the port's state, as `h_sees` says of the caller's, the number after
the call is seen so too, for the callee leaves it (`Inward`).

`Equal.and_last` puts how the world is seen after what a theorem for one
memory says.
-/

namespace Equiv
open Achates Lean Elab Tactic Meta

/-- What is said last of a run may come in the middle. -/
theorem Equal.and_last {α γ : Type} {A B S : α → Mem → γ → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result γ} (h : Equal (fun a m' y => (A a m' y ∧ S a m' y) ∧ B a m' y) c m r) :
    Equal (fun a m' y => (A a m' y ∧ B a m' y) ∧ S a m' y) c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, ⟨hA, hS⟩, hB⟩ | h | h
  · exact .inl ⟨a, m', h1, y, h2, ⟨hA, hB⟩, hS⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

elab "goes_on_callee " f:ident w:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName f.getId
  let wt ← instantiateMVars (← getLocalDeclFromUserName w.getId).type
  let .app (.app sees _) h := wt.consumeMData | throwError "goes_on_callee: {w} does not say how the world is seen"
  let pf ← forallTelescope (← instantiateMVars d.type) fun xs body => do
    unless body.isAppOfArity ``Equiv.Equal 6 do throwError "goes_on_callee: {f} is no theorem of a run"
    let c := body.getArg! 3
    let m := body.getArg! 4
    let inward ← withLocalDeclD `fuel (mkConst ``Nat) fun fuel => do
      mkForallFVars #[fuel] (← mkAppM ``Inward #[(mkApp c fuel).headBeta])
    let hi ← mkFreshExprSyntheticOpaqueMVar inward
    let gs ← Tactic.run hi.mvarId! (evalTactic (← `(tactic| (intro fuel; inward))))
    unless gs.isEmpty do throwError "goes_on_callee: {f} may call outside"
    let here := mkApp2 sees (← mkAppM ``Mem.world #[m]) h
    withLocalDeclD `hw here fun hw => do
      let p ← mkAppOptM ``Equal.goes_on #[none, none, none, none, none, none, none, sees, h, mkAppN d.toExpr xs, ← instantiateMVars hi, hw]
      mkLambdaFVars (xs.push hw) p
  let g ← getMainGoal
  let g ← g.assert f.getId (← inferType pf) pf
  let (_, g) ← g.intro1P
  let g ← g.clear d.fvarId
  replaceMainGoal [g]

end Equiv
