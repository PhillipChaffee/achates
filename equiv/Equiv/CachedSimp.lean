import Lean
/-!
# `simp` and `split` that keep `simp`'s cache

`simp` caches what it rewrote each subterm to, and drops that cache each
time it enters a binder when its discharger is a tactic (`disch := ..`):
Lean cannot tell whether the tactic uses a hypothesis `simp` added inside
the binder, and a result proved with one is wrong outside it. The C side
of a struct theorem is a chain of binds, one binder per step, so the
struct tier's `simp` rewrote the whole of what follows each step again at
each binder: `stream_drop_buffers` passed `simp`'s 100,000 steps at the
overflow check of `stream_tell`, its first step, with its discharger
`wr_disch`, and took 10,477 steps with the cache kept. `split` simplifies
the goal after it splits an `if` the same way, with a discharger of its
own, and passed the same limit there.

`cached_simp` is `simp` on the goal whose tactic discharger only sees the
hypotheses from before `simp` started: it refuses a side condition that
names a variable `simp` introduced, and runs the tactic in the context
without them. Lean's condition for keeping the cache then holds
(`Simp.Methods.wellBehavedDischarge`). `cached_split` is `split` on the
goal, whose discharger only uses the hypotheses from before the split
already (`SplitIf.mkDischarge?`), run with the cache kept.

`rec_guard t` is `t`, failing as a tactic fails where `t` passes Lean's
maximum recursion depth, which `first` and `try` do not catch: `simp_all`
loops on an equation whose right side holds its left side
(`1 = mask + 1`, where a ring of one byte is asked for).
-/

namespace Equiv
open Lean Elab Tactic Meta

/-- `simp` on the goal (`simp only [..]`, with `disch := ..` and a
configuration as `simp` takes them), keeping `simp`'s cache across
binders: the discharger sees only the hypotheses from before `simp`
started. -/
syntax (name := cachedSimp) "cached_simp" Lean.Parser.Tactic.optConfig
  (Lean.Parser.Tactic.discharger)? (&" only")?
  (" [" withoutPosition((Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),*,?) "]")? : tactic

/-- The tactic discharger `d` restricted to the hypotheses from before
`simp` started (`Simp.Context.lctxInitIndices`): a side condition that
names a later variable it leaves alone. -/
def earlyDischarge (d : Simp.Discharge) : Simp.Discharge := fun e => do
  let n := (← readThe Simp.Context).lctxInitIndices
  let lctx ← getLCtx
  let late (f : FVarId) : Bool := match lctx.find? f with
    | some decl => decl.index ≥ n
    | none => true
  if e.hasAnyFVar late then return none
  let lctx' := lctx.foldl (init := lctx) fun acc decl =>
    if decl.index ≥ n then acc.erase decl.fvarId else acc
  let insts := (← getLocalInstances).filter fun li => !late li.fvar.fvarId!
  withLCtx lctx' insts (d e)

@[tactic cachedSimp] def evalCachedSimp : Tactic := fun stx => withMainContext do
  let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext stx (eraseLocal := false)
  let run (d? : Option Simp.Discharge) : TacticM Unit := do
    let mvarId ← getMainGoal
    mvarId.checkNotAssigned `simp
    let target ← instantiateMVars (← mvarId.getType)
    let methods := match d? with
      | none => Simp.mkDefaultMethodsCore simprocs
      | some d => Simp.mkMethods simprocs (earlyDischarge d) (wellBehavedDischarge := true)
    let (r, _) ← Simp.mainCore target ctx {} methods
    if r.expr.isTrue then
      match r.proof? with
      | some proof => mvarId.assign (← mkOfEqTrue proof)
      | none => mvarId.assign (mkConst ``True.intro)
      replaceMainGoal []
    else
      let mvarId' ← applySimpResultToTarget mvarId target r
      if ctx.config.failIfUnchanged && mvarId' == mvarId then
        throwError "`cached_simp` made no progress"
      replaceMainGoal [mvarId']
  match dischargeWrapper with
  | .default => run none
  | .custom ref d =>
    ref.set (← getThe Term.State)
    try run (some d) finally set (← ref.get)

/-- `split`'s simplification of the goal after it split an `if`
(`simpIfTarget`, `backward.split`'s rewriting), with the cache kept: its
discharger only uses the hypotheses from before the split. -/
def cachedSimpIf (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let ctx ← SplitIf.getSimpContext
  let d ← SplitIf.mkDischarge?
  let target ← instantiateMVars (← mvarId.getType)
  let (r, _) ← Simp.mainCore target ctx {} (Simp.mkMethods #[] d (wellBehavedDischarge := true))
  applySimpResultToTarget mvarId target r

/-- `splitIfTarget?` with `cachedSimpIf`. -/
def cachedSplitIf? (mvarId : MVarId) : MetaM (Option (List MVarId)) := commitWhenSome? do
  let some (s₁, s₂) ← SplitIf.splitIfAt? mvarId (← mvarId.getType) none | return none
  let m₁ ← cachedSimpIf s₁.mvarId
  let m₂ ← cachedSimpIf s₂.mvarId
  if s₁.mvarId == m₁ && s₂.mvarId == m₂ then return none
  return some [m₁, m₂]

/-- `splitTarget?` with `cachedSplitIf?` for an `if`. -/
partial def cachedSplitTarget? (mvarId : MVarId) : MetaM (Option (List MVarId)) :=
  commitWhenSome? do mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let rec go (badCases : ExprSet) : MetaM (Option (List MVarId)) := do
      if let some e ← findSplit? target .both badCases then
        if e.isIte || e.isDIte then
          cachedSplitIf? mvarId
        else
          try
            Split.splitMatch mvarId e
          catch _ =>
            go (badCases.insert e)
      else
        return none
    go {}

/-- `split` on the goal, keeping `simp`'s cache where it splits an `if`. -/
elab "cached_split" : tactic => liftMetaTactic fun mvarId => do
  let some mvarIds ← cachedSplitTarget? mvarId
    | throwTacticEx `cached_split mvarId "no `if` or `match` to split"
  return mvarIds

/-- `t`, failing as a tactic fails where it passes Lean's maximum
recursion depth. -/
elab "rec_guard " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun ex => do
    if ex.isMaxRecDepth then
      s.restore
      throwError "rec_guard: maximum recursion depth reached"
    else throw ex

/-- `t` under a heartbeat budget of its own, `n` heartbeats as
`maxHeartbeats` counts them (each a thousand of Lean's internal count),
from where it starts, failing as a tactic fails where `t` runs out of
them. Without it, running out ends the whole proof, which `first` and
`try` do not catch. Where the declaration has less than that left of its
own budget, `t` runs under what is left, as it would without the guard. -/
elab "hb_guard " n:num t:tactic : tactic => do
  let own := n.getNat * 1000
  if own == 0 then throwError "hb_guard: a budget of 0"
  let ctx ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
  if ctx.maxHeartbeats != 0 && ctx.maxHeartbeats ≤ used + own then
    evalTactic t
  else
    let s ← saveState
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := own })
        (withCurrHeartbeats (evalTactic t)))
      fun ex => do
        if ex.isMaxHeartbeat then
          s.restore
          throwError "hb_guard: out of its {n.getNat} heartbeats"
        else throw ex

/-! `hb_guard` on small goals. -/

/-- A loop that never ends runs out of the guard's budget, and `first`
goes on to its next case. -/
example : True := by
  first
    | hb_guard 50 (repeat (have : 1 + 1 = 2 := rfl; clear this; fail_if_success done; skip))
    | trivial

/-- Within its budget the guarded tactic runs as it would alone. -/
example (x y : Nat) (h : x < y) : x + 1 ≤ y := by
  hb_guard 100 omega

/- A guard with less left than its own budget does not extend what is
left: the inner loop stops at the outer guard's 50 heartbeats, not at
its own 1000. -/
/-- error: hb_guard: out of its 50 heartbeats -/
#guard_msgs in
example : True := by
  hb_guard 50 (hb_guard 1000
    (repeat (have : 1 + 1 = 2 := rfl; clear this; fail_if_success done; skip)))

end Equiv
