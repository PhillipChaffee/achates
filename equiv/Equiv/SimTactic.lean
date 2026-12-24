import Equiv.SimView

/-!
# The steps of a C function under `Sim`, chosen by the program

`sim_step` looks at the operation the C side does next, by its name, and
applies the one rule for it (`Equiv/Sim.lean`, `Equiv/SimFrame.lean`,
`Equiv/SimView.lean`). It never searches: an operation with no rule is an
error that names it. The rest of the function stays one term.

* `sim_begin`: the locals made at the function's start, then its body.
* `sim_step`: one operation; `sim_steps`: as many as have a rule.
* `sim_pop`: the end of the function's locals.

A step that the script has to choose, a loop or a call, stops
`sim_steps`. The state is always `hS : St .. M`, and a step that changes
the memory gives a new `M` and `hS` in place of the old.
-/

namespace Equiv
open Achates

/-! ## Arithmetic that can only fail undefined -/

theorem checked_undef {w : Nat} {i : Int} {s : String} {e : Err}
    (h : SInt.checked w i s = .error e) : Undefined e := by
  unfold SInt.checked at h
  split at h
  · cases h
  · cases h
    trivial

theorem sadd_undef {w : Nat} {a b : SInt w} (e : Err) (h : SInt.add a b = .error e) :
    Undefined e := checked_undef h

theorem ssub_undef {w : Nat} {a b : SInt w} (e : Err) (h : SInt.sub a b = .error e) :
    Undefined e := checked_undef h

/-- An `int` operation that did not overflow has the value of the operation
on integers. -/
theorem checked_int {i : Int} {s : String} {c : I32} (h : SInt.checked 32 i s = .ok c) :
    c.toInt = i ∧ -(2 ^ 31 : Int) ≤ i ∧ i < 2 ^ 31 := by
  unfold SInt.checked at h
  split at h
  · rename_i hr
    cases h
    refine ⟨?_, hr.1, hr.2⟩
    have h1 := hr.1
    have h2 := hr.2
    simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
    omega
  · cases h

theorem sadd_int {a b c : I32} (h : SInt.add a b = .ok c) :
    c.toInt = a.toInt + b.toInt ∧ -(2 ^ 31 : Int) ≤ a.toInt + b.toInt ∧
      a.toInt + b.toInt < 2 ^ 31 := checked_int h

theorem ssub_int {a b c : I32} (h : SInt.sub a b = .ok c) :
    c.toInt = a.toInt - b.toInt ∧ -(2 ^ 31 : Int) ≤ a.toInt - b.toInt ∧
      a.toInt - b.toInt < 2 ^ 31 := checked_int h

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- The arguments of the goal `Sim P c M r`: `P`, `c`, `M` and `r` are the
last four of six. -/
def goalArgs : TacticM (Array Expr) := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.Sim 6 do throwError "sim: the goal is not a `Sim`{indentExpr t}"
  return t.getAppArgs

/-- `e` with its outer `let` and `have` bindings substituted and the
function at its head applied. -/
partial def zeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => zeta (b.instantiate1 v)
  | e' =>
    if e'.isAppOfArity ``letFun 4 then zeta ((e'.getArg! 3).beta #[e'.getArg! 2])
    else if e'.getAppFn.consumeMData.isLambda then zeta e'.headBeta
    else e'

/-- `e` evaluated at its head, as far as it takes no operation of the C
side: bindings, a function applied, a `match` on a constructor (the state
an early return or a round of a loop leaves), and a test of two known
truth values. -/
partial def headNorm (e : Expr) : MetaM Expr := do
  let e := zeta e
  if e.isAppOfArity ``ite 5 then
    let c := e.getArg! 1
    if c.hasFVar || c.hasMVar || c.hasLooseBVars then return e
    let d ← whnfD (e.getArg! 2)
    if d.isAppOf ``Decidable.isTrue then headNorm (e.getArg! 3)
    else if d.isAppOf ``Decidable.isFalse then headNorm (e.getArg! 4)
    else return e
  else if (← isMatcherApp e) then
    match ← reduceMatcher? e with
    | .reduced e' => headNorm e'
    | _ => return e
  else return e

/-- The body of the C side, `b`, with its next operation at the head of its
first bind. -/
partial def bodyNorm (b : Expr) : MetaM Expr := do
  let b ← headNorm b
  if b.isAppOfArity ``Bind.bind 6 then
    let x ← headNorm (b.getArg! 4)
    return mkApp2 (b.getBoundedAppFn 2) x (b.getArg! 5)
  else return b

/-- The C side with its next operation at its head (`bodyNorm`). -/
def simNorm : TacticM Unit := withMainContext do
  let args ← goalArgs
  let c := args[3]!
  let c' ← lambdaBoundedTelescope (← etaExpand c) 1 fun xs b => do
    mkLambdaFVars xs (← bodyNorm b)
  unless c' == c do
    let g ← getMainGoal
    let t := mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c')
    replaceMainGoal [← g.replaceTargetDefEq t]

/-- The list `e` written out, each element as it is. -/
partial def normList (e : Expr) : MetaM Expr := do
  let e ← whnfD e
  if e.isAppOfArity ``List.cons 3 then
    return mkApp3 e.getAppFn (e.getArg! 0) (e.getArg! 1) (← normList (e.getArg! 2))
  else return e

/-- The hypothesis that `head`, a structure over a memory that is its last
argument, holds of the goal's memory; its slots are its last argument but
one. -/
def stateHyp (head : Name) : TacticM LocalDecl := withMainContext do
  let M := (← goalArgs)[4]!
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOf head && t.getAppArgs.back! == M then return d
  throwError "sim: no state of the goal's memory{indentExpr M}"

/-- Writes out the slots of the newest state. -/
def normState (head : Name) : TacticM Unit := withMainContext do
  let d ← stateHyp head
  let t := (← instantiateMVars d.type).consumeMData
  let args := t.getAppArgs
  let k := args.size - 2
  let fr ← normList args[k]!
  let t' := mkAppN t.getAppFn (args.set! k fr)
  unless t' == t do
    let g ← getMainGoal
    replaceMainGoal [← g.replaceLocalDeclDefEq d.fvarId t']

/-- Runs `tac`, which gives a new memory `M` and a new state `hS`, and drops
the old ones where nothing else mentions them. -/
def withNewState (head : Name) (tac : TacticM Unit) : TacticM Unit := do
  let old ← stateHyp head
  let M := (← goalArgs)[4]!
  tac
  normState head
  let g ← getMainGoal
  let g ← g.tryClear old.fvarId
  let g ← if M.isFVar then g.tryClear M.fvarId! else pure g
  replaceMainGoal [g]

/-- The names a step gives the memory and the state it leaves. -/
def newM : Ident := mkIdent `M
def newS : Ident := mkIdent `hS

/-- The operation the C side does next, with its arguments, after
`simNorm`; none where the C side is not a bind. -/
def nextOp : TacticM (Option Expr) := do
  let c := (← goalArgs)[3]!
  let .lam _ _ b _ := c | return none
  let b := b.consumeMData
  if b.isAppOfArity ``Bind.bind 6 then return some (b.getArg! 4).consumeMData
  return none

/-- The fact that a stored pointer reads back as itself. -/
macro "sim_ptr_back" : tactic => `(tactic| first
  | exact Equiv.CStr.decode_encode_obj _ _
  | exact Equiv.decode_encode_null
  | assumption)

/-- One step on a local, or on the caller's bytes through a view: `op`'s
rules, by the slot of the local. -/
def memStep (op : Name) (hS : Term) : TacticM Bool := do
  let keep (t : TacticM Unit) : TacticM Bool := do t; return true
  let store (t : TacticM Unit) : TacticM Bool := do withNewState ``Equiv.St t; return true
  match op with
  | ``Achates.Ptr.add => keep do
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.St.add8 $hS rfl) ?_
      | refine Equiv.Sim.step (Equiv.St.add_view $hS (by assumption) ?_ ?_) ?_))
  | ``Achates.Mem.load => keep do
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.St.load_ptr $hS rfl) ?_
      | refine Equiv.Sim.step (Equiv.St.load_len $hS rfl) ?_
      | refine Equiv.Sim.step (Equiv.St.load_ptr_agg $hS rfl (by assumption)) ?_
      | refine Equiv.Sim.step (Equiv.St.load_len_agg $hS rfl (by assumption)) ?_
      | refine Equiv.Sim.step (Equiv.St.load_val $hS rfl) ?_
      | refine Equiv.Sim.step (Equiv.St.load_byte $hS (by assumption) ?_) ?_
      | refine Equiv.Sim.step (Equiv.St.load_byte0 $hS (by assumption) ?_) ?_))
  | ``Achates.Mem.loadAgg =>
    let s ← saveState
    try
      evalTactic (← `(tactic| refine Equiv.Sim.step (Equiv.St.loadAgg $hS rfl) ?_))
      return true
    catch _ => s.restore
    let v := mkIdent `v
    let (h1, h2, h3) := (mkIdent `hv_size, mkIdent `hv_ptr, mkIdent `hv_len)
    store do evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex2 (Equiv.St.loadAgg_bstr $hS rfl)
        (fun $v $newM ⟨$newS, $h1, $h2, $h3⟩ => ?_)))
  | ``Achates.Mem.storeAgg => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.storeAgg $hS rfl (by assumption)) (fun $newM $newS => ?_)))
  | ``Achates.Mem.store => store do
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step_ex (Equiv.St.store_len $hS rfl) (fun $newM $newS => ?_)
      | refine Equiv.Sim.step_ex (Equiv.St.store_ptr $hS rfl (by sim_ptr_back)) (fun $newM $newS => ?_)
      | refine Equiv.Sim.step_ex (Equiv.St.store_len (Equiv.St.open_agg $hS rfl (by assumption)
          (by assumption)) rfl) (fun $newM $newS => ?_)
      | refine Equiv.Sim.step_ex (Equiv.St.store_ptr (Equiv.St.open_agg $hS rfl (by assumption)
          (by assumption)) rfl (by sim_ptr_back)) (fun $newM $newS => ?_)
      | refine Equiv.Sim.step_ex (Equiv.St.store_len (Equiv.St.raw_bstr $hS rfl) rfl)
          (fun $newM $newS => ?_)
      | refine Equiv.Sim.step_ex (Equiv.St.store_ptr (Equiv.St.raw_bstr $hS rfl) rfl
          (by sim_ptr_back)) (fun $newM $newS => ?_)))
  | ``Achates.Mem.zero => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.zero_len $hS rfl) (fun $newM $newS => ?_)))
  | ``Achates.Mem.undefine => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.undefine $hS rfl) (fun $newM $newS => ?_)))
  | _ => return false

/-- An `int` operation: undefined, or `x` with the value `hx` says. -/
def arithStep (e : Expr) : TacticM Unit := do
  let some op := e.getAppFn.constName? | throwError "sim_step: no rule for{indentExpr e}"
  let (x, hx) := (mkIdent `x, mkIdent `hx)
  match op with
  | ``Achates.SInt.add => evalTactic (← `(tactic|
      refine Equiv.Sim.lift Equiv.sadd_undef (fun $x $hx => ?_)))
  | ``Achates.SInt.sub => evalTactic (← `(tactic|
      refine Equiv.Sim.lift Equiv.ssub_undef (fun $x $hx => ?_)))
  | _ => throwError "sim_step: no rule for the arithmetic step{indentExpr e}"

/-- One operation of the C side. -/
def simStep : TacticM Unit := do
  simNorm
  let hc := mkIdent `hc
  withMainContext do
    let c := (← goalArgs)[3]!
    let .lam _ _ b _ := c | throwError "sim_step: the C side is not a function of the fuel"
    let b := b.consumeMData
    let some x ← nextOp
      | if b.isAppOf ``Pure.pure then
          evalTactic (← `(tactic| refine Equiv.Sim.leaf ?_))
        else if b.isAppOf ``ite then
          evalTactic (← `(tactic| refine Equiv.Sim.ite (fun $hc => ?_) (fun $hc => ?_)))
        else evalTactic (← `(tactic| refine Equiv.Sim.tail ?_))
    let some op := x.getAppFn.constName? | throwError "sim_step: no rule for{indentExpr x}"
    match op with
    | ``Bind.bind => evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
    | ``Pure.pure => evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
    | ``ite => evalTactic (← `(tactic| refine Equiv.Sim.ite_bind (fun $hc => ?_) (fun $hc => ?_)))
    | ``ForIn.forIn =>
      if x.getAppArgs.any (·.consumeMData.isConstOf ``Achates.Once.mk) then
        evalTactic (← `(tactic| refine Equiv.Sim.once ?_))
      else throwError "sim_step: a loop, which the script gives a rule"
    | ``liftM | ``monadLift | ``MonadLift.monadLift | ``MonadLiftT.monadLift =>
      arithStep x.appArg!.consumeMData
    | _ =>
      let d ← stateHyp ``Equiv.St
      let hS ← Term.exprToSyntax d.toExpr
      unless ← memStep op hS do throwError "sim_step: no rule for a call of {op}"

/-- One operation of the C side, by the rule for it. -/
elab "sim_step" : tactic => simStep

/-- The C side with its next operation at its head. -/
elab "sim_norm" : tactic => simNorm

/-- As many operations of the C side as have a rule, down each branch. -/
syntax "sim_steps" : tactic
macro_rules
  | `(tactic| sim_steps) => `(tactic| repeat sim_step)

/-- The locals made at the start of a function called at the goal's memory:
the state after them is `hS`, and the goal is the function's body. -/
elab "sim_begin" : tactic => do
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
      refine Equiv.Sim.step_ex (Equiv.Begin.alloca $hB (j := $n) rfl (by decide))
        (fun $newM $hB => ?_)))
    j := j + 1
  let n := Syntax.mkNumLit (toString j)
  evalTactic (← `(tactic| (
    replace $hB := Equiv.Begin.st $hB (n := $n) rfl
    try refine Equiv.Sim.body ?_)))

end Equiv.SimTactic
