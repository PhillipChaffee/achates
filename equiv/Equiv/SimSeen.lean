import Equiv.SimTactic
import Equiv.Inward

/-!
# What is known of the world, from step to step

A theorem about a world that goes on between calls knows one thing more in
each memory of the C side: `sees M.world h`, that the number there is seen as
the port's state `h` (`Equiv/HostSeen.lean`). A step of the C side's own keeps
it, for it leaves the number alone (`Equiv.Inward`). Yet the rules for those
steps say what the memory holds after them and not that.

`Sim.carry` lets every rule stay as it is. It puts a test after the step that
ends the run where the number is no longer seen as `h`. The step is `Inward`,
so the test never fails and the run is the same; and past the test, the goal
has the fact (`Sim.tested`). `carry` does both around any step: in a proof
without the fact it is the step alone.
-/

namespace Equiv
open Achates

/-- Ends the run where the memory is not as `φ` says. No C program has it:
it is a mark that a proof puts into the C side. -/
noncomputable def test (φ : Mem → Prop) : M Unit := open Classical in do
  let m ← get
  if φ m then pure () else ub "a test of the proof's"

theorem run_test {φ : Mem → Prop} {m : Mem} (h : φ m) : (test φ).run m = .ok ((), m) := by
  unfold test
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_pos h]
  rfl

theorem run_test_not {φ : Mem → Prop} {m : Mem} (h : ¬ φ m) :
    (test φ).run m = .error (.ub "a test of the proof's") := by
  unfold test
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rw [if_neg h]
  rfl

variable {α β γ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}

/-- Two programs that run the same from `m`. -/
theorem Sim.run_eq {c c' : Nat → M α} (he : ∀ f, (c f).run m = (c' f).run m) (h : Sim P c' m r) :
    Sim P c m r := by
  unfold Sim at h ⊢
  simpa only [he] using h

/-- A step that leaves the world alone, with a test after it that it did. -/
theorem Sim.carry {sees : Nat → H → Prop} {h : H} {x : Nat → M β} {k : Nat → β → M α} (hw : sees m.world h)
    (hx : ∀ f, Inward (x f))
    (hs : Sim P (fun f => x f >>= fun a => test (fun M => sees M.world h) >>= fun _ => k f a) m r) :
    Sim P (fun f => x f >>= k f) m r := by
  refine Sim.run_eq (fun f => ?_) hs
  rw [StateT.run_bind, StateT.run_bind]
  cases hr : (x f).run m with
  | error e => rfl
  | ok p =>
    have hp : sees p.2.world h := seen_carry hw (hx f m p.1 p.2 hr)
    change (k f p.1).run p.2 = (test (fun M => sees M.world h) >>= fun _ => k f p.1).run p.2
    rw [StateT.run_bind, run_test hp]
    rfl

/-- Past a test, what it tested. -/
theorem Sim.tested {φ : Mem → Prop} {k : Nat → Unit → M α} (h : φ m → Sim P (fun f => k f ()) m r) :
    Sim P (fun f => test φ >>= k f) m r := by
  by_cases hp : φ m
  · exact Sim.step (run_test hp) (h hp)
  · exact Sim.undef (run_test_not hp) trivial

/-- A C side that only returns has what is asked at the end. -/
theorem Sim.of_leaf {a : α} (h : Sim P (fun _ => (Pure.pure a : M α)) m r) : P a m r := by
  rcases h with ⟨n, a', m', hr, hP⟩ | ⟨n, hr⟩ | ⟨n, hr, -⟩
  · cases hr n (Nat.le_refl n)
    exact hP
  · obtain ⟨e, h, -⟩ := hr n (Nat.le_refl n)
    cases h
  · obtain ⟨e, h, -⟩ := hr n (Nat.le_refl n)
    cases h

/-- The end of a function whose theorem also says how the world is seen. -/
theorem Sim.leaf_seen {A B S : α → Mem → γ → Prop} {a : α} {y : γ} (hs : S a m y)
    (h : Sim (Ret fun r m y => A r m y ∧ B r m y) (fun _ => (Pure.pure a : M α)) m (.ok y)) :
    Sim (Ret fun r m y => (A r m y ∧ S r m y) ∧ B r m y) (fun _ => (Pure.pure a : M α)) m (.ok y) := by
  obtain ⟨y', hy, hA, hB⟩ := Sim.of_leaf h
  cases Aeneas.Std.Result.ok_injective hy
  exact Sim.leaf ⟨y, rfl, ⟨hA, hs⟩, hB⟩

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- What the proof knows of the world now: `h_sees : sees M.world h`. -/
def seenHyp : TacticM (Option LocalDecl) := withMainContext do
  return (← getLCtx).findFromUserName? `h_sees

/-- Where a test of `Sim.carry` is what the C side does next, goes past it
with what it tested, as `h_sees`. -/
def tested : TacticM Unit := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.Sim 6 do return
  simNorm
  let some x ← withMainContext nextOp | return
  unless x.isAppOf ``Equiv.test do return
  let h := mkIdent `h_sees
  evalTactic (← `(tactic| (refine Equiv.Sim.tested (fun $h => ?_); replace $h := id $h)))
  withMainContext do
    let some d := (← getLCtx).findFromUserName? `h_sees | return
    replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId (← instantiateMVars d.type).headBeta]

/-- Runs `tac`, a step of the C side's own, so that what is known of the
world is known after it too. The step has to be `Inward`. Where nothing is
known of the world it is `tac` alone. -/
def carry (tac : TacticM Unit) : TacticM Unit := do
  let some d ← seenHyp | tac
  let g :: others ← getGoals | throwError "carry: no goal"
  setGoals [g]
  let h := mkIdent d.userName
  evalTactic (← `(tactic| refine Equiv.Sim.carry $h (fun _ => ?_) ?_))
  let [g1, g2] ← getGoals | throwError "carry: a step and what comes after it"
  setGoals [g1]
  evalTactic (← `(tactic| inward))
  setGoals [← g2.tryClear d.fvarId]
  tac
  let mut out := []
  for g in ← getGoals do
    setGoals [g]
    tested
    out := out ++ (← getGoals)
  setGoals (out ++ others)

/-- Runs `tac`, which gives a new `h_sees`, and drops the old one. -/
def withNewSeen (tac : TacticM Unit) : TacticM Unit := do
  let old ← seenHyp
  tac
  if let some d := old then
    setGoals (← (← getGoals).mapM (·.tryClear d.fvarId))

/-- Calls the newest fact of how `sees` sees a world `h_sees`. -/
def nameSeen (sees : Expr) : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).consumeMData.getAppFn == sees then
      replaceMainGoal [← (← getMainGoal).rename d.fvarId `h_sees]
      return

elab "tested" : tactic => tested
elab "carry " tac:tactic : tactic => carry (evalTactic tac)

/-- Takes what is known of the world past steps of the C side's own, each by
the equation of its run (`e : x.run M = .ok (a, M')`), in their order. -/
elab "see" es:(ppSpace colGt ident)+ : tactic => do
  let h := mkIdent `h_sees
  for e in es do
    evalTactic (← `(tactic| replace $h := Equiv.seen_carry $h ((by inward : Equiv.Inward _) _ _ _ $e)))

end Equiv.SimTactic
