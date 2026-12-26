import Equiv.SimView

/-!
# The steps of a C function under `Sim`, chosen by the program

`sim_step` looks at the operation the C side does next, by its name, and
applies the one rule for it (`Equiv/Sim.lean`, `Equiv/SimFrame.lean`,
`Equiv/SimView.lean`). It never searches: an operation with no rule is an
error that names it. The rest of the function stays one term.

* `sim_begin`: the locals made at the function's start, then its body;
  `sim_begin_as st` for a world other than `Still`.
* `sim_step`: one operation; `sim_steps`: as many as have a rule.
* `sim_lines`: as many as have a rule, up to the next `if`; `sim_if h`: an
  `if` of both sides, on conditions that `h` relates.
* `sim_port [..]`: the port's side simplified; `sim_call h`: a callee of
  both sides, by its theorem `h`.
* `sim_facts`: a function's end, from facts in the context.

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

/-- The same `int` addition in the port. -/
theorem i32_add {a b c : I32} (h : SInt.add a b = .ok c) :
    (i32 a + i32 b : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) := by
  rw [c_sadd] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_iadd]
    exact ite_eq_right hn

/-- An `int` test against 0, in C and in the port. -/
theorem i32_neg_iff (a : I32) : i32 a < 0#i32 ↔ a < (0 : I32) := by
  rw [r_ilt, c_slt]
  exact Iff.rfl

theorem List.getElem?_set_some {α : Type _} {l : List α} {j : Nat} {a b : α} (h : l[j]? = some a) :
    (l.set j b)[j]? = some b := by
  rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.mp h).1]

end Equiv

namespace Equiv.SimTactic
open Lean Elab Tactic Meta

/-- The arguments of the goal `Sim P c M r`: `P`, `c`, `M` and `r` are the
last four of six. -/
def goalArgs : TacticM (Array Expr) := do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.Sim 6 do throwError "sim: the goal is not a `Sim`{indentExpr t}"
  return t.getAppArgs

/-- `e` with a member of a written-out pair in its place. A loop's state is
a tuple, taken apart by its members, and `Equiv.roundVal` is the state a
round left. -/
partial def proj (e : Expr) : Expr :=
  let member (i : Nat) (s : Expr) : Expr :=
    let s := (proj s).consumeMData
    if s.isAppOfArity ``Prod.mk 4 then proj (s.getArg! (2 + i)) else e
  match e.consumeMData with
  | .proj ``Prod i s => member i s
  | e' =>
    if e'.isAppOfArity ``Prod.fst 3 then member 0 (e'.getArg! 2)
    else if e'.isAppOfArity ``Prod.snd 3 then member 1 (e'.getArg! 2)
    else if e'.isAppOfArity ``Equiv.roundVal 2 then
      let x := (e'.getArg! 1).consumeMData
      if x.isAppOfArity ``ForInStep.done 2 || x.isAppOfArity ``ForInStep.yield 2 then
        proj (x.getArg! 1)
      else e
    else e

/-- `e` with its outer `let` and `have` bindings substituted and the
function at its head applied. -/
partial def zeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => zeta (b.instantiate1 (proj v))
  | e' =>
    if e'.isAppOfArity ``letFun 4 then zeta ((e'.getArg! 3).beta #[proj (e'.getArg! 2)])
    else if e'.getAppFn.consumeMData.isLambda then zeta e'.headBeta
    else e'

/-- Whether `e` tests a pointer into an object against null, with any number
of negations: the answer needs no part of the pointer. -/
partial def nullTest (e : Expr) : Bool :=
  let e := e.consumeMData
  let object (a : Expr) := a.consumeMData.isAppOfArity ``Achates.Ptr.obj 2
  let null (a : Expr) := a.consumeMData.isConstOf ``Achates.Ptr.null
  if e.isAppOfArity ``Eq 3 then nullTest (e.getArg! 1)
  else if e.isAppOfArity ``not 1 then nullTest (e.getArg! 0)
  else if e.isAppOfArity ``bne 4 || e.isAppOfArity ``BEq.beq 4 then
    let (a, b) := (e.getArg! 2, e.getArg! 3)
    (object a && null b) || (null a && object b)
  else false

/-- `f s ..` for the projection `f` of a structure written out as `s`: the
function a class instance holds for an external function. -/
def instProj (e : Expr) : MetaM (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? f | return none
  let args := e.getAppArgs
  let some s := args[info.numParams]? | return none
  let s := s.consumeMData
  let some c := s.getAppFn.constName? | return none
  unless (← getEnv).isConstructor c do return none
  let some v := s.getAppArgs[info.numParams + info.i]? | return none
  return some (mkAppN v (args.extract (info.numParams + 1) args.size))

/-- `e` evaluated at its head, as far as it takes no operation of the C
side: bindings, a function applied, a `match` on a constructor (the state
an early return or a round of a loop leaves), the function an instance
holds, and a test of two known values. -/
partial def headNorm (e : Expr) : MetaM Expr := do
  let e := zeta e
  if e.isAppOfArity ``ite 5 then
    let c := e.getArg! 1
    if (c.hasFVar && !nullTest c) || c.hasMVar || c.hasLooseBVars then return e
    let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) c (e.getArg! 2))
    if d.isConstOf ``Bool.true then headNorm (e.getArg! 3)
    else if d.isConstOf ``Bool.false then headNorm (e.getArg! 4)
    else return e
  else if (← isMatcherApp e) then
    match ← reduceMatcher? e with
    | .reduced e' => headNorm e'
    | _ => return e
  else if let some e' ← instProj e then headNorm e'
  else return e

/-- The body of the C side, `b`, with its next operation at the head of its
first bind. -/
partial def bodyNorm (b : Expr) : MetaM Expr := do
  let b ← headNorm b
  if b.isAppOfArity ``Bind.bind 6 then
    let x ← headNorm (b.getArg! 4)
    return mkApp2 (b.getBoundedAppFn 2) x (b.getArg! 5)
  else return b

/-- The C side as a `fun` of the fuel. (`etaExpand` would go on into the
computation, which is a function of the memory.) -/
def fuelFun (c : Expr) : Expr :=
  let c := c.consumeMData
  if c.isLambda then c
  else .lam `fuel (mkConst ``Nat) (.app (c.liftLooseBVars 0 1) (.bvar 0)) .default

/-- The C side with its next operation at its head (`bodyNorm`). -/
def simNorm : TacticM Unit := withMainContext do
  let args ← goalArgs
  let c := args[3]!
  let c' ← lambdaBoundedTelescope (fuelFun c) 1 fun xs b => do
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

/-- The proofs that the value `v` of the type `α` has the bytes of its type,
and that it reads back as itself. The fact is chosen by the type, and for a
pointer by how it is written: the unifier would unfold the encodings to
tell that a fact about another type does not fit. -/
def valueFacts (α v : Expr) : MetaM (TacticM Term × TacticM Term) := do
  let α ← whnfR α
  let v := v.consumeMData
  if α.isAppOf ``Achates.SInt then
    return (`(Equiv.CStr.size_encode_sint _), `(Equiv.Loop.decode_encode_sint (by decide) _))
  else if α.isAppOf ``Achates.UInt then
    return (`(Equiv.CStr.size_encode_uint _), `(Equiv.Loop.decode_encode_uint (by decide) _))
  else if v.isAppOf ``Achates.Ptr.obj then
    return (`(Equiv.CStr.size_encode_ptr _), `(Equiv.CStr.decode_encode_obj _ _))
  else if v.isConstOf ``Achates.Ptr.null then
    return (`(Equiv.CStr.size_encode_ptr _), `(Equiv.decode_encode_null))
  else return (`(Equiv.CStr.size_encode_ptr _), `(by assumption))

/-- The local that `p` points into, with its slot and the offset, where `p`
is written as one: `.obj (k + j) off` for the state `St W k fr M`, whose
type is `st`. -/
def localAt (st p : Expr) : Option (Expr × Nat) := do
  let p := p.consumeMData
  guard (p.isAppOfArity ``Achates.Ptr.obj 2)
  let b := (p.getArg! 0).consumeMData
  guard (b.isAppOfArity ``HAdd.hAdd 6 && b.getArg! 4 == st.getArg! 1)
  let j ← (b.getArg! 5).nat?
  let off ← (p.getArg! 1).nat? <|> ((p.getArg! 1).int?.map Int.toNat)
  let rec nth (fr : Expr) : Nat → Option Expr
    | 0 => do guard (fr.isAppOfArity ``List.cons 3); return fr.getArg! 1
    | j + 1 => do guard (fr.isAppOfArity ``List.cons 3); nth (fr.getArg! 2) j
  return ((← nth (st.getArg! 2).consumeMData j).consumeMData, off)

/-- Whether the slot `s` is one of `head`. -/
def isSlot (s : Expr) (head : Name) : Bool := s.getAppFn.isConstOf head

/-- Whether the slot `s` is a local nothing was stored in yet, of the size
of a `struct bstr`. -/
def isRawBstr (s : Expr) : Bool :=
  isSlot s ``Equiv.rawS && (s.getArg! 0).nat? == some 16 && (s.getArg! 1).nat? == some 8

/-- The rule for a store of the value `v` of the type `α` at `off` into a
local with the slot `s`. -/
def storeRule (s : Expr) (off : Nat) (α v : Expr) (hS : Term) : TacticM Term := do
  let (size, back) ← valueFacts α v
  -- A member of a `struct bstr`, by the state that has its slot by members.
  let member (hS hj : Term) : TacticM Term :=
    if off == 8 then `(Equiv.St.store_len $hS $hj)
    else do `(Equiv.St.store_ptr $hS $hj $(← back))
  -- The slot of a local whose state was just given another slot.
  let changed ← `(Equiv.List.getElem?_set_some rfl)
  if isSlot s ``Equiv.bstrS then member hS (← `(rfl))
  else if isSlot s ``Equiv.aggS then
    member (← `(Equiv.St.open_agg $hS rfl (by assumption) (by assumption))) changed
  else if isRawBstr s then member (← `(Equiv.St.raw_bstr $hS rfl)) changed
  else if isSlot s ``Equiv.valS then
    `(Equiv.St.store_val $hS rfl rfl $(← size) $(← back))
  else
    `(Equiv.St.store_val (Equiv.St.raw_val $(← Term.exprToSyntax α) $hS rfl) $changed rfl
      $(← size) $(← back))

/-- The rule for a load at `off` from a local with the slot `s`. -/
def loadRule (s : Expr) (off : Nat) (hS : Term) : TacticM Term := do
  if isSlot s ``Equiv.bstrS then
    if off == 8 then `(Equiv.St.load_len $hS rfl) else `(Equiv.St.load_ptr $hS rfl)
  else if isSlot s ``Equiv.aggS then
    if off == 8 then `(Equiv.St.load_len_agg $hS rfl (by assumption))
    else `(Equiv.St.load_ptr_agg $hS rfl (by assumption))
  else `(Equiv.St.load_val $hS rfl)

/-- One step on a local, or on the caller's bytes through a view: the rule
for `x`, by the slot of the local it names. `st` is the type of the state
`hS`. -/
def memStep (x st : Expr) (hS : Term) : TacticM Bool := do
  let args := x.getAppArgs
  let keep (t : TacticM Unit) : TacticM Bool := do t; return true
  let store (t : TacticM Unit) : TacticM Bool := do withNewState ``Equiv.St t; return true
  match x.getAppFn.constName! with
  | ``Achates.Ptr.add => keep do
    if (localAt st args[0]!).isSome then
      evalTactic (← `(tactic| refine Equiv.Sim.step (Equiv.St.add8 $hS rfl) ?_))
    else evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.St.add_view0 $hS (by assumption)) ?_
      | refine Equiv.Sim.step (Equiv.St.add_view $hS (by assumption) (by omega) (by omega)) ?_
      | refine Equiv.Sim.step (Equiv.St.add_view $hS (by assumption) ?_ ?_) ?_))
  | ``Achates.Ptr.diff => keep do
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.St.diff_view $hS (by assumption) (by omega)) ?_
      | refine Equiv.Sim.step (Equiv.St.diff_view $hS (by assumption) ?_) ?_))
  | ``Achates.Mem.load => keep do
    if let some (s, off) := localAt st args[2]! then
      let rule ← loadRule s off hS
      evalTactic (← `(tactic| refine Equiv.Sim.step $rule ?_))
    else evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.St.load_byte0 $hS (by assumption) (by omega)) ?_
      | refine Equiv.Sim.step (Equiv.St.load_byte $hS (by assumption) (by omega) (by omega)) ?_
      | refine Equiv.Sim.step (Equiv.St.load_byte $hS (by assumption) ?_ ?_) ?_
      | refine Equiv.Sim.step (Equiv.St.load_byte0 $hS (by assumption) ?_) ?_))
  | ``Achates.Mem.loadAgg => do
    let some (s, _) := localAt st args[0]! | return false
    if isSlot s ``Equiv.aggS then
      return ← keep do evalTactic (← `(tactic| refine Equiv.Sim.step (Equiv.St.loadAgg $hS rfl) ?_))
    let v := mkIdent `v
    let (h1, h2, h3) := (mkIdent `hv_size, mkIdent `hv_ptr, mkIdent `hv_len)
    store do evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex2 (Equiv.St.loadAgg_bstr $hS rfl)
        (fun $v $newM ⟨$newS, $h1, $h2, $h3⟩ => ?_)))
  | ``Achates.Mem.storeAgg => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.storeAgg $hS rfl (by assumption)) (fun $newM $newS => ?_)))
  | ``Achates.Mem.store => do
    let some (s, off) := localAt st args[2]! | return false
    let rule ← storeRule s off args[0]! args[3]! hS
    store do evalTactic (← `(tactic| refine Equiv.Sim.step_ex $rule (fun $newM $newS => ?_)))
  | ``Achates.Mem.zero => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.zero_len $hS rfl) (fun $newM $newS => ?_)))
  | ``Achates.Mem.undefine => store do
    evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (Equiv.St.undefine $hS rfl) (fun $newM $newS => ?_)))
  | _ => return false

/-- A step that touches no memory: an `int` operation, undefined or `x`
with the value `hx` says, or a member of a struct value or a quotient that
a fact in the context gives. -/
def pureStep (e : Expr) : TacticM Unit := do
  let some op := e.getAppFn.constName? | throwError "sim_step: no rule for{indentExpr e}"
  let (x, hx) := (mkIdent `x, mkIdent `hx)
  match op with
  | ``Achates.SInt.add => evalTactic (← `(tactic|
      refine Equiv.Sim.lift Equiv.sadd_undef (fun $x $hx => ?_)))
  | ``Achates.SInt.sub => evalTactic (← `(tactic|
      refine Equiv.Sim.lift Equiv.ssub_undef (fun $x $hx => ?_)))
  | ``Achates.Agg.get | ``Achates.UInt.div => evalTactic (← `(tactic|
      refine Equiv.Sim.lift_ok (by assumption) ?_))
  | _ => throwError "sim_step: no rule for the step{indentExpr e}"

/-- One operation of the C side. An `if` is one only where `ifs` says so. -/
def simStep (ifs : Bool) : TacticM Unit := do
  simNorm
  let hc := mkIdent `hc
  let atIf (t : TacticM Unit) : TacticM Unit :=
    if ifs then t else throwError "sim_line: an `if`, which the script takes with the port's"
  withMainContext do
    let c := (← goalArgs)[3]!
    let .lam _ _ b _ := c | throwError "sim_step: the C side is not a function of the fuel"
    let b := b.consumeMData
    let some x ← nextOp
      | if b.isAppOf ``Pure.pure then
          evalTactic (← `(tactic| refine Equiv.Sim.leaf ?_))
        else if b.isAppOf ``ite then
          atIf do evalTactic (← `(tactic| refine Equiv.Sim.ite (fun $hc => ?_) (fun $hc => ?_)))
        else evalTactic (← `(tactic| refine Equiv.Sim.tail ?_))
    let some op := x.getAppFn.constName? | throwError "sim_step: no rule for{indentExpr x}"
    match op with
    | ``Bind.bind => evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
    | ``Pure.pure => evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
    | ``ite =>
      atIf do evalTactic (← `(tactic| refine Equiv.Sim.ite_bind (fun $hc => ?_) (fun $hc => ?_)))
    | ``ForIn.forIn =>
      if x.getAppArgs.any (·.consumeMData.isConstOf ``Achates.Once.mk) then
        evalTactic (← `(tactic| refine Equiv.Sim.once ?_))
      else throwError "sim_step: a loop, which the script gives a rule"
    | ``liftM | ``monadLift | ``MonadLift.monadLift =>
      pureStep x.appArg!.consumeMData
    | _ =>
      let d ← stateHyp ``Equiv.St
      let hS ← Term.exprToSyntax d.toExpr
      let st := (← instantiateMVars d.type).consumeMData
      unless ← memStep x st hS do throwError "sim_step: no rule for a call of {op}"

/-- One operation of the C side, by the rule for it. -/
elab "sim_step" : tactic => simStep true

/-- `sim_step` for anything but an `if`. -/
elab "sim_line" : tactic => simStep false

/-- The C side with its next operation at its head. -/
elab "sim_norm" : tactic => simNorm

/-- As many operations of the C side as have a rule, down each branch. -/
syntax "sim_steps" : tactic
macro_rules
  | `(tactic| sim_steps) => `(tactic| repeat' sim_step)

/-- As many operations of the C side as have a rule, up to its next `if`. -/
macro "sim_lines" : tactic => `(tactic| repeat' sim_line)

/-- The C function of the goal, `fun fuel => f fuel ..`, by its body. -/
elab "sim_unfold" : tactic => withMainContext do
  let args ← goalArgs
  let c' ← lambdaBoundedTelescope (fuelFun args[3]!) 1 fun xs b => do
    let some b' ← delta? b | throwError "sim_unfold: no definition at the head of{indentExpr b}"
    mkLambdaFVars xs (← bodyNorm b'.headBeta)
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c'))]

/-- The locals made at the start of a function called at the goal's memory:
the state after them is `hS`, which `st` gives from what `Begin` says, and
the goal is the function's body. -/
def simBegin (st : Ident) : TacticM Unit := do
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
    replace $hB := $st $hB (n := $n) rfl
    try refine Equiv.Sim.body ?_)))

/-- The locals made at the start of a function that leaves its caller's
memory as it is (`Still`). -/
elab "sim_begin" : tactic => simBegin (mkIdent ``Equiv.Begin.st)

/-- `sim_begin` for another world: `st` gives the state from what `Begin`
says of the memory once the locals are made. -/
elab "sim_begin_as " st:ident : tactic => simBegin st

/-- The port's side of the goal, simplified with the rules given and with
its own steps that give a value (`let x ← lift v`, a pair taken apart, a
test for emptiness), and its first step at the head of its first bind. -/
macro "sim_port" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| conv =>
      arg 4
      simp -failIfUnchanged only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
        Aeneas.Std.uncurry_apply_pair, Aeneas.Std.core.slice.Slice.is_empty, decide_eq_true_eq,
        Aeneas.Std.bind_assoc, Equiv.port_ite_bind, $xs,*])

/-- The end of a function whose relation's parts are all in the context. -/
macro "sim_facts" : tactic => `(tactic| (
  repeat' with_reducible refine And.intro ?_ ?_
  all_goals assumption))

open Lean in
set_option hygiene false in
/-- The `if` that both sides do next: `h` says that the C side's condition
is the port's (`p ↔ q`) or its negation (`p ↔ ¬q`). Each branch has C's
condition as `hc` and the port's as `hq`. -/
macro "sim_if " h:term : tactic => `(tactic| (
  sim_norm
  first
    | refine Equiv.Sim.ite_same $h (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_same $h (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_flip $h (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_flip $h (fun hc hq => ?_) (fun hc hq => ?_)))

/-- What a callee's theorem asks of the arguments, from the context and the
state `hS`. A module that adds a kind of argument adds an alternative. -/
syntax "sim_arg " term : tactic
macro_rules
  | `(tactic| sim_arg $hS) => `(tactic| first
      | assumption
      | exact Equiv.St.bstr $hS (by assumption)
      | exact Equiv.St.cstr $hS (by assumption))

/-- That the port's call is the one the callee's theorem is about: the same
function, on arguments that are the same by definition. What is not plain
is left. -/
macro "sim_same" : tactic => `(tactic| first
  | with_reducible rfl
  | (congr 1; all_goals (try rfl)))

/-- `e` with each member read from a structure that is written out in its
place: the function a class instance holds for a callee. -/
def readMembers (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if let some e' ← instProj e then return .visit e'
    let .proj _ i s := e | return .continue
    let s := s.consumeMData
    let some (.ctorInfo c) := s.getAppFn.constName?.bind (← getEnv).find? | return .continue
    let some v := s.getAppArgs[c.numParams + i]? | return .continue
    return .visit v)

/-- `e` with each call unfolded that is given a structure written out for a
class instance, the calls its body makes with that instance too, and the
members read. -/
partial def unfoldGiven (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let given (a : Expr) : Bool := a.consumeMData.getAppFn.constName?.any env.isConstructor
  Meta.transform e (pre := fun e => do
    let f := e.getAppFn
    unless f.isConst do return .continue
    let info ← getFunInfoNArgs f e.getAppNumArgs
    unless (info.paramInfo.zip e.getAppArgs).any fun (p, a) => p.isInstImplicit && given a do
      return .continue
    let some e' ← delta? e | return .continue
    return .visit (← readMembers e'.headBeta))

/-- `FuelMono` of a callee, as `fuel_mono` proves it. A callee that calls
through a pointer, or calls a function of another selection, takes the
function called as a class instance; where the caller gives one that holds
a function of its own fuel (`⟨lang_compare fuel⟩`), the callee's body is
unfolded first, and the bodies of the functions it hands the instance on
to, and the instance's member read, so that `fuel_le` meets the call of
that function and not a member of a structure, for which it has no
step. -/
elab "sim_fuel_mono" : tactic => do
  evalTactic (← `(tactic| (intro n; try simp only [])))
  withMainContext do
    let g ← getMainGoal
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOfArity ``Equiv.FuelLe 3 do throwError "sim_fuel_mono: not a `FuelLe`{indentExpr t}"
    let t' := mkAppN t.getAppFn
      #[t.getArg! 0, ← unfoldGiven (t.getArg! 1), ← unfoldGiven (t.getArg! 2)]
    replaceMainGoal [← g.replaceTargetDefEq t']
  evalTactic (← `(tactic| fuel_le))

/-- The callee the C side calls next, by its theorem `h`. The port's side
is a call of the function `h` is about, alone or with the rest of the port
after it. What `h` asks of the arguments is taken from the context: a
`struct bstr` value the caller holds is a view of the caller's memory `m`,
so it is one of the memory now (`St.bstr`). The goals are what the context
does not hold, then that the port's arguments are the theorem's, where it
is not plain, then the rest of the function, for any value `a` and memory
`M'` that the theorem's relation holds of. -/
elab "sim_call " h:term : tactic => do
  simNorm
  let d ← stateHyp ``Equiv.St
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let gs ← withMainContext do
    let hS ← Term.exprToSyntax d.toExpr
    let r := (← goalArgs)[5]!.consumeMData
    setGoals [g]
    -- The port goes on after the call, or ends with it.
    if r.isAppOfArity ``Aeneas.Std.bind 4 then
      evalTactic (← `(tactic| refine' Equiv.Sim.call_eq ($h ..) ?hc ?he ?hk))
    else evalTactic (← `(tactic| refine' Equiv.Sim.call_end ($h ..) ?hc ?he ?hk))
    let mut open_ : List MVarId := []
    let mut last : List MVarId := []
    for g in ← getGoals do
      if ← g.isAssigned then continue
      -- An argument that is a value: what is asked of it gives it.
      unless ← isProp (← g.getType) do
        last := last ++ [g]
        continue
      let tag := (← g.getTag).eraseMacroScopes
      setGoals [g]
      if tag == `hk then
        last := last ++ [g]
        continue
      if tag == `hc then
        evalTactic (← `(tactic| sim_fuel_mono))
        continue
      let s ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <|
          evalTactic (← if tag == `he then `(tactic| sim_same) else `(tactic| sim_arg $hS))
        open_ := open_ ++ (← getGoals)
      catch e =>
        if e.isRuntime then throw e
        s.restore
        open_ := open_ ++ [g]
    pure (open_ ++ last)
  setGoals ((← gs.filterM fun g => return !(← g.isAssigned)) ++ rest)

end Equiv.SimTactic
