import Equiv.InwardMisc
import Equiv.SimFrame
import Equiv.SimSeen

/-!
# The ends of a function in a world that goes on

A template whose theorem may also say how the world is seen (`h_sees`, see
`Equiv/SimSeen.lean`) ends each path with `seen_end`, which takes that fact
off the goal, and `if_seen a else b` runs `a` where the fact is known and `b`
in a proof without it.
-/

namespace Equiv
open Achates

variable {α γ H : Type} {R : α → Mem → γ → Prop} {sees : Nat → H → Prop} {a : α} {M : Mem}
  {r : Aeneas.Std.Result γ} {y : γ} {h : γ → H}

/-- The locals' end leaves the world. -/
theorem Left.seen {ps : List Ptr} (hw : sees M.world (h y)) (hr : r = .ok y) (hL : Left ps R a M r) :
    Left ps (fun a m y => R a m y ∧ sees m.world (h y)) a M r := by
  obtain ⟨z, hz, M', hrun, hR⟩ := hL
  cases Aeneas.Std.Result.ok_injective (hr.symm.trans hz)
  exact ⟨y, hr, M', hrun, hR, seen_carry hw ((by inward : Inward (Mem.popFrame ps)) _ _ _ hrun)⟩

theorem Ret.seen (hw : sees M.world (h y)) (hr : r = .ok y) (hL : Ret R a M r) :
    Ret (fun a m y => R a m y ∧ sees m.world (h y)) a M r := by
  obtain ⟨z, hz, hR⟩ := hL
  cases Aeneas.Std.Result.ok_injective (hr.symm.trans hz)
  exact ⟨y, hr, hR, hw⟩

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic

/-- Runs the first steps where something is known of the world (`h_sees`),
and the second ones where nothing is. -/
elab "if_seen " "(" a:tacticSeq ")" " else " "(" b:tacticSeq ")" : tactic => do
  evalTactic (if (← seenHyp).isSome then a else b)

/-- `sim_begin` that keeps what is known of the world: each local made
leaves it. -/
elab "sim_begin_seen" : tactic => do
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
    withNewState ``Equiv.Begin do carry (evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.Begin.alloca $hB (j := $n) rfl (by decide))
        (fun $newM $hB => ?_))))
    j := j + 1
  let n := Syntax.mkNumLit (toString j)
  evalTactic (← `(tactic| (
    replace $hB := Equiv.Begin.st $hB (n := $n) rfl
    try refine Equiv.Sim.body ?_)))

open Lean in
set_option hygiene false in
/-- At the end of a path, where the function's value is known: how the world
is seen, where the theorem says it. -/
macro "seen_end" : tactic => `(tactic|
  if_seen (first | refine Equiv.Left.seen h_sees rfl ?_ | refine Equiv.Ret.seen h_sees rfl ?_) else (skip))

end Equiv.SimTactic
