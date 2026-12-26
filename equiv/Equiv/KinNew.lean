import Equiv.Asprintf
import Equiv.KinCopy
import Equiv.KinVa
/-!
# A callee's result in a new block

A callee that returns a string says where it is and what it holds. Its caller
may also need that the string is in none of the blocks there were before the
call: what the caller or the world writes to one of those later does not
change it. `new_run` proves it of the C callee from its steps: the pointer it
returns is one that an allocation gave (`Gives`).
-/
namespace Equiv
open Achates

/-- The pointer `f` returns is to no block below `k`, in a memory that has as
many. -/
def Gives (k : Nat) (f : Achates.M Ptr) : Prop :=
  ∀ (M : Mem) (b : Nat) (o : Int) (M' : Mem), k ≤ M.blocks.size →
    f.run M = .ok (.obj b o, M') → k ≤ b

/-- Where `f` returns, it returns `a`. -/
def Hands (a : Ptr) (f : Achates.M Ptr) : Prop :=
  ∀ (M : Mem) (r : Ptr) (M' : Mem), f.run M = .ok (r, M') → r = a

section
variable {α : Type} {par : Option Nat} {k : Nat}

theorem Hands.pure (a : Ptr) : Hands a (Pure.pure a) := fun _ _ _ h => by cases h; rfl

theorem Hands.bind {a : Ptr} {f : Achates.M α} {g : α → Achates.M Ptr} (h : ∀ x, Hands a (g x)) :
    Hands a (f >>= g) := by
  intro M r M' hr
  simp only [StateT.run_bind] at hr
  cases hf : f.run M with
  | error e => rw [hf] at hr; cases hr
  | ok p => rw [hf] at hr; exact h _ _ _ _ hr

theorem Hands.ite {a : Ptr} {c : Prop} [Decidable c] {f g : Achates.M Ptr} (hf : Hands a f)
    (hg : Hands a g) : Hands a (if c then f else g) := by
  split
  · exact hf
  · exact hg

/-- The steps after the one that gave the pointer. -/
theorem Gives.handed {f : Achates.M Ptr} {c : Ptr → Achates.M Ptr} (h : Gives k f)
    (hc : ∀ a, Hands a (c a)) : Gives k (f >>= c) := by
  intro M b o M' hM hr
  simp only [StateT.run_bind] at hr
  cases hf : f.run M with
  | error e => rw [hf] at hr; cases hr
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hf] at hr
    cases hc a M1 _ M' hr
    exact h M b o M1 hM hf

theorem Gives.bind {f : Achates.M α} {g : α → Achates.M Ptr} (hf : KeepsKin none 0 f)
    (hg : ∀ a, Gives k (g a)) : Gives k (f >>= g) := by
  intro M b o M' hM hr
  simp only [StateT.run_bind] at hr
  cases hfm : f.run M with
  | error e => rw [hfm] at hr; cases hr
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at hr
    have := (hf.out (by simp) M a M1 (Nat.zero_le _) hfm).size
    exact hg a M1 b o M' (by omega) hr

theorem Gives.ite {c : Prop} [Decidable c] {f g : Achates.M Ptr} (hf : Gives k f)
    (hg : Gives k g) : Gives k (if c then f else g) := by
  split
  · exact hf
  · exact hg

theorem Gives.ub (s : String) : Gives k (Achates.ub s) := fun _ _ _ _ _ h => by cases h

theorem Gives.null : Gives k (pure .null) := fun _ _ _ _ _ h => by cases h

theorem Gives.alloc_size {ctx : Ptr} {n : U64} : Gives k (Talloc.ta_alloc_size ctx n) := by
  intro M b o M' hM hr
  by_cases hp : TallocParent M ctx
  · by_cases hs : n.toNat < Mem.allocLimit
    · rw [run_ta_alloc_size hp n hs] at hr
      cases hr
      exact hM
    · obtain ⟨s, h⟩ := run_ta_alloc_size_big hp n (Nat.le_of_not_lt hs)
      rw [h] at hr
      cases hr
  · obtain ⟨s, h⟩ := run_ta_alloc_size_ub hp n
    rw [h] at hr
    cases hr

theorem Gives.strndup {ctx s : Ptr} {n : U64} : Gives k (Talloc.ta_xstrndup ctx s n) := by
  unfold Talloc.ta_xstrndup
  refine .ite .null (.bind (Reads.strnBytes _ _ _ _).keeps fun bs => ?_)
  exact .handed .alloc_size fun a => .bind fun _ => .bind fun _ => .pure a

theorem Gives.asprintf {f : Ptr → Ptr → List VArg → Achates.M Ptr}
    (h : Contract.taAsprintfBlocks f) (ctx fmt : Ptr) (args : List VArg) :
    Gives k (f ctx fmt args) :=
  fun M b o M' hM hr => Nat.le_trans hM ((h ctx fmt args).2 M b o M' hr)

/-- What a callee's theorem says of its run, with `Gives` of its result. -/
theorem Equal.gives {β : Type} {R : Ptr → Mem → β → Prop} {c : Nat → Achates.M Ptr} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hk : ∀ f, Gives m.blocks.size (c f)) :
    Equal (fun a m' y => R a m' y ∧ ∀ b o, a = .obj b o → m.blocks.size ≤ b) c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · refine Or.inl ⟨a, m', h1, y, h2, h3, fun b o e => ?_⟩
    subst e
    exact hk f m b o m' (Nat.le_refl _) h1
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end

open Lean Elab Tactic Meta

/-- `Hands a` of the steps after the one that gave `a`. -/
partial def handsRun : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return ← handsRun
  let f := t.getArg! 1
  let f' ← Core.betaReduce (Equiv.fuelZeta f)
  if f' != f then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp2 t.getAppFn (t.getArg! 0) f')]
    return ← handsRun
  let some op := f.getAppFn.constName? | throwError "new_run: no step for{indentExpr f}"
  if op == ``Pure.pure then
    evalTactic (← `(tactic| exact Equiv.Hands.pure _))
  else if op == ``Bind.bind || op == ``ite then
    evalTactic (← `(tactic| first
      | refine Equiv.Hands.ite ?_ ?_
      | refine Equiv.Hands.bind (fun _ => ?_)))
    allGoals handsRun
  else
    let some f' ← delta? f | throwError "new_run: {op} has no body"
    replaceMainGoal [← g.replaceTargetDefEq (mkApp2 t.getAppFn (t.getArg! 0) f'.headBeta)]
    handsRun

elab "hands_run" : tactic => focus handsRun

/-- `Gives` of a C function given its arguments: a rule for the end of the
function that gives the pointer, and `kin_run` for the steps before it. -/
partial def newRun : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return ← newRun
  let f := t.getArg! 1
  let f' ← Core.betaReduce (Equiv.fuelZeta f)
  if f' != f then
    replaceMainGoal [← g.replaceTargetDefEq (mkApp2 t.getAppFn (t.getArg! 0) f')]
    return ← newRun
  let some op := f.getAppFn.constName? | throwError "new_run: no step for{indentExpr f}"
  if op == ``Bind.bind then
    let s ← saveState
    try
      let [g1, g2] ← g.apply (← mkConstWithFreshMVarLevels ``Equiv.Gives.handed) | failure
      setGoals [g2]
      Term.withoutErrToSorry <| Tactic.withoutRecover handsRun
      unless (← getGoals).isEmpty do throwError "new_run: not handed on"
      setGoals [g1]
      newRun
    catch _ =>
      s.restore
      evalTactic (← `(tactic| refine Equiv.Gives.bind ?_ (fun _ => ?_)))
      let [g1, g2] ← getGoals | failure
      setGoals [g1]
      kinRun
      setGoals [g2]
      newRun
  else if op == ``ite then
    evalTactic (← `(tactic| refine Equiv.Gives.ite ?_ ?_))
    allGoals newRun
  else if op == ``Pure.pure then
    evalTactic (← `(tactic| exact Equiv.Gives.null))
  else if op == ``Achates.Talloc.ta_xstrndup then
    evalTactic (← `(tactic| exact Equiv.Gives.strndup))
  else if (← getEnv).isProjectionFn op then
    evalTactic (← `(tactic| exact Equiv.Gives.asprintf (by assumption) _ _ _))
  else
    let some f' ← delta? f | throwError "new_run: {op} has no body"
    replaceMainGoal [← g.replaceTargetDefEq (mkApp2 t.getAppFn (t.getArg! 0) f'.headBeta)]
    newRun

/-- `Gives` of a C function given its arguments. -/
elab "new_run" : tactic => focus newRun

end Equiv
