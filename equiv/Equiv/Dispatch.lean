import Equiv.Struct
import Equiv.Host
import Equiv.Ring

/-! # Calls through function pointers, and callees' theorems as steps

The struct tier's steps for a C function that calls through a pointer a
struct member holds (`s->get_size(s)`), whose port matches on the enum the
member's map of function pointers takes (`fn_<Enum>`, in the relations):

* `fn_cases` splits the Rust field into its variants before the tier
  splits anything else, so that both sides' dispatch reduces at once; a
  variant the theorem's `Backends_<tag>` rules out (`v.f = V → False`) is
  closed.
* `callee_call` takes a callee's theorem, or a stated contract, as the step
  at its call (`host_step` and the forms below), instead of unfolding the
  callee: its premises come from the relations `keep_rels` kept whole, and
  what it says of the memory after the call is taken apart as the tier
  takes the theorem's own relations (`open_rels`).

Aeneas rebuilds the struct it matched a field of (`Stream.mk s.info ..
BsGetSize ..`); `etaGoal` turns it back into the variable, which the
callee's theorem is about. -/

namespace Equiv
open Achates

/-- A callee's theorem at the fuel its caller gives it, where its C side takes the fuel
but does not use it. -/
theorem equal_at_fuel {α β : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (hc : ∀ f g, c f = c g) (h : Equal R c m r) (fuel : Nat) :
    Equal R (fun _ => c fuel) m r :=
  ⟨0, fun _ _ => equal_any_fuel hc h fuel⟩

/-- `host_step` where the Rust side ends with the call: the port returns the callee's
answer as it is. -/
theorem call_step_rlast {α β γ : Type} {R : α → Mem → β → Prop}
    {Q : γ → Mem → β → Prop} {act : M α} {m0 : Mem} {rc : Aeneas.Std.Result β}
    {K : α × Mem → Except Err (γ × Mem)}
    (h : Equal R (fun _ => act) m0 rc)
    (hok : ∀ a m1 b, R a m1 b → Agree Q (K (a, m1)) (.ok b)) :
    Agree Q (act.run m0 >>= K) rc := by
  rcases Equiv.Host.equal_cases h with
    ⟨a, m1, hc, b, hr, hR⟩ | ⟨s, hc⟩ | ⟨e, hc, hs, f, hr⟩
  · rw [hc, hr, Equiv.except_bind_ok]
    exact hok a m1 b hR
  · rw [hc, Equiv.except_bind_error]
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [hc, hr, Equiv.except_bind_error]
    exact .inr (.inr ⟨e, rfl, hs, f, rfl⟩)

/-- `host_step` where both sides end with the call. -/
theorem call_step_last {α β : Type} {R Q : α → Mem → β → Prop}
    {act : M α} {m0 : Mem} {rc : Aeneas.Std.Result β}
    (h : Equal R (fun _ => act) m0 rc)
    (hok : ∀ a m1 b, R a m1 b → Agree Q (.ok (a, m1)) (.ok b)) :
    Agree Q (act.run m0) rc := by
  rcases Equiv.Host.equal_cases h with
    ⟨a, m1, hc, b, hr, hR⟩ | ⟨s, hc⟩ | ⟨e, hc, hs, f, hr⟩
  · rw [hc, hr]
    exact hok a m1 b hR
  · rw [hc]
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [hc, hr]
    exact .inr (.inr ⟨e, rfl, hs, f, rfl⟩)

end Equiv

namespace Equiv.Dispatch
open Lean Elab Tactic Meta

/-- Whether `c` names a relation the generator writes (`Rel_<tag>`, `Own_<tag>`, ...). -/
def relName (c : Name) : Bool :=
  match c with
  | .str _ s => ["Rel_", "Own_", "Backend_", "Backends_"].any fun (p : String) => s.startsWith p
  | _ => false

/-- Whether `ty` is a callee's theorem or a stated contract: `∀ .., Equal ..`. -/
def isTheorem (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ b => return b.isAppOfArity ``Equiv.Equal 6

/-- PLift copies of the relation hypotheses, which the struct tier's `simp at *` and
`casesm` leave whole, and the callees' theorems in PLift instead of as they were: a
callee's theorem takes the relations folded. -/
elab "keep_rels" : tactic => withMainContext do
  let mut hs : Array Hypothesis := #[]
  let mut gone : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    let rel := ty.getAppFn.constName?.any relName
    let thm ← if rel || ty.getAppFn.constName?.any (`Equiv.Host).isPrefixOf then pure false
      else isTheorem ty
    unless rel || thm do continue
    let v ← mkAppM ``PLift.up #[d.toExpr]
    let ty ← inferType v
    hs := hs.push { userName := d.userName.appendAfter "_keep", type := ty, value := v }
    if thm then gone := gone.push d.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses hs
  replaceMainGoal [← g.tryClearMany gone]

/-- A proof of `ty`: a hypothesis, a kept relation, or an implication whose premise a
hypothesis gives. -/
def premiseOf? (ty : Expr) : MetaM (Option Expr) := do
  if let some h ← Equiv.Host.hypOf? ty then return some h
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dty ← instantiateMVars d.type
    if dty.isAppOfArity ``PLift 1 then
      if ← withReducible (isDefEq dty.appArg! ty) then
        return some (← mkAppM ``PLift.down #[d.toExpr])
    if let .forallE _ a b _ := dty then
      if !b.hasLooseBVars && (← isProp a) then
        if ← withReducible (isDefEq b ty) then
          if let some ha ← Equiv.Host.hypOf? a then return some (mkApp d.toExpr ha)
  return none

/-- `∀ f g, c f = c g` where `c`'s body does not use its argument once unfolded. -/
def fuelFree (c : Expr) : MetaM Expr := do
  withLocalDeclD `f (mkConst ``Nat) fun f => withLocalDeclD `g (mkConst ``Nat) fun g => do
    let cf := c.beta #[f]
    let cg := c.beta #[g]
    unless ← isDefEq cf cg do throwError "the callee's C side uses the fuel"
    mkLambdaFVars #[f, g] (← mkEqRefl cf)

/-- The callee's theorem `thm` as the step at the goal's call. -/
def applyCallee (g : MVarId) (thm : Expr) : MetaM MVarId := do
  -- Each side's shape as it is written: unfolding a callee would find a bind in it.
  let gs ← withTransparency .instances do
    try g.apply (mkConst ``Equiv.Host.host_step) catch _ =>
    try g.apply (mkConst ``Equiv.Host.host_step_last) catch _ =>
    try g.apply (mkConst ``Equiv.call_step_rlast) catch _ =>
    g.apply (mkConst ``Equiv.call_step_last)
  let (xs, _, body) ← forallMetaTelescopeReducing (← inferType thm)
  unless body.isAppOfArity ``Equiv.Equal 6 do throwError "not a theorem"
  let some hg ← gs.findM? fun x => return (← x.getType).isAppOf ``Equiv.Equal
    | throwError "no step"
  let hgTy ← instantiateMVars (← hg.getType)
  let c := body.getArg! 3
  let .lam _ _ b _ := c | throwError "not a C side"
  let pf ← if b.hasLooseBVars then
      let fuel ← mkFreshExprMVar (mkConst ``Nat)
      let args := body.getAppArgs.set! 3 (.lam `_ (mkConst ``Nat) (b.instantiate1 fuel) .default)
      unless ← isDefEq hgTy (mkAppN body.getAppFn args) do
        throwError "another call"
      let hc ← fuelFree (← instantiateMVars c)
      mkAppM ``Equiv.equal_at_fuel #[hc, mkAppN thm xs, ← instantiateMVars fuel]
    else
      unless ← isDefEq hgTy body do
        throwError "another call"
      pure (mkAppN thm xs)
  hg.assign pf
  -- The premises from hypotheses, which may fix a value only they mention (`names`).
  for x in xs do
    let x ← instantiateMVars x
    unless x.isMVar do continue
    let ty ← instantiateMVars (← inferType x)
    unless ← isProp ty do continue
    let some h ← premiseOf? ty | throwError "no hypothesis gives {ty}"
    x.mvarId!.assign h
  for x in xs do
    let x ← instantiateMVars x
    if x.hasExprMVar then throwError "a value neither the call nor a premise gives: {x}"
  let rest ← gs.filterM fun x => return !(← x.isAssigned)
  let [ok] := rest | throwError "the step left {rest.length} goals"
  return ok

/-- `h : acc x = a` in the context, for a field `acc` of `x`: `(acc x, h)`. -/
def fieldEq? (x a : Expr) : MetaM (Option (Expr × Expr)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    if r == a && l.isApp && l.getAppNumArgs == 1 && l.appArg! == x && l.getAppFn.isConst then
      return some (l, d.toExpr)
  return none

/-- `T.mk a₁ … aₙ = x`, for a one-constructor `T` whose `aᵢ` are the fields of `x`, each
read (`acc x`) or given by a hypothesis `acc x = aᵢ`: Aeneas rebuilds a struct it matched
on a field of, and a callee's theorem is about the struct the caller has. -/
def etaEq? (e : Expr) : MetaM (Option Expr) := do
  let .const ctor _ := e.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? ctor | return none
  let some (.inductInfo ii) := (← getEnv).find? ci.induct | return none
  unless ii.ctors.length == 1 && ii.numIndices == 0 &&
      e.getAppNumArgs == ci.numParams + ci.numFields && ci.numFields > 1 do return none
  let params := e.getAppArgs.extract 0 ci.numParams
  let args := e.getAppArgs.extract ci.numParams e.getAppNumArgs
  let some x := args.findSome? fun a =>
      if a.isApp && a.getAppNumArgs == 1 && a.appArg!.isFVar && a.getAppFn.isConst then
        some a.appArg! else none
    | return none
  unless (← whnfR (← inferType x)).getAppFn.constName? == some ci.induct do return none
  let mut pf ← mkEqRefl (mkAppN e.getAppFn params)
  let mut bs : Array Expr := #[]
  for a in args do
    if a.isApp && a.getAppNumArgs == 1 && a.appArg! == x && a.getAppFn.isConst then
      bs := bs.push a
      pf ← mkCongr pf (← mkEqRefl a)
    else
      let some (b, h) ← fieldEq? x a | return none
      bs := bs.push b
      pf ← mkCongr pf (← mkEqSymm h)
  let xTy ← inferType x
  let motive ← withLocalDeclD `y xTy fun y => do
    mkLambdaFVars #[y] (← mkEq (mkAppN e.getAppFn (params ++ bs.map (·.replaceFVar x y))) y)
  let ctorTy ← instantiateForall (← inferType (mkAppN e.getAppFn params)) #[]
  let minor ← forallTelescope ctorTy fun ys _ => do
    mkLambdaFVars ys (← mkEqRefl (mkAppN e.getAppFn (params ++ ys)))
  let some pfB ← observing? (mkAppOptM (ci.induct ++ `casesOn) #[some motive, some x, some minor])
    | return none
  return some (← mkEqTrans pf pfB)

/-- Each struct the Rust side rebuilds from the fields of a variable, as that variable. -/
def etaGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let t ← instantiateMVars (← g.getType)
  let r ← IO.mkRef (#[] : Array Expr)
  t.forEach fun e => do
    if e.isApp && !e.hasLooseBVars && e.getAppFn.isConst then r.modify (·.push e)
  for e in ← r.get do
    let some pf ← etaEq? e | continue
    let t ← instantiateMVars (← g.getType)
    unless (t.find? (· == e)).isSome do continue
    let res ← g.rewrite t pf
    g ← g.replaceTargetEq res.eNew res.eqProof
  return g

/-- A field of a variable, of an enum (constructors without fields), that a `match` of
the C side of the goal (`Agree R c r`) takes apart. -/
def enumDiscr? (goal : Expr) : MetaM (Option Expr) := do
  unless goal.isAppOfArity ``Equiv.Agree 5 do return none
  let r ← IO.mkRef (#[] : Array Expr)
  (goal.getArg! 3).forEach fun e => do
    if e.isApp && !e.hasLooseBVars && e.getAppFn.isConst then r.modify (·.push e)
  for e in ← r.get do
    let some app ← matchMatcherApp? e | continue
    -- The C side's map of function pointers: the port's own `match`es
    -- stay with `split`.
    unless (← whnfR (← inferType e)).isConstOf ``Achates.Ptr do continue
    for d in app.discrs do
      unless d.isApp && d.getAppNumArgs == 1 && d.appArg!.isFVar && d.getAppFn.isConst do continue
      let .const tn _ := (← whnfR (← inferType d)).getAppFn | continue
      let some (.inductInfo ii) := (← getEnv).find? tn | continue
      let enum ← ii.ctors.allM fun c => do
        let some (.ctorInfo ci) := (← getEnv).find? c | return false
        return ci.numFields == 0
      if enum && ii.ctors.length > 1 then return some d
  return none

/-- The Rust field `f v`, an enum, that the C side's map of function pointers takes apart,
split into its variants, so that the C side's call through the pointer and the port's
`match` both reduce; a variant a hypothesis rules out (`f v = C → False`) is closed. -/
elab "fn_cases" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some d ← enumDiscr? goal | throwError "fn_cases: no match on an enum field"
  let xs ← Term.exprToSyntax d
  let hn := mkIdent `h_fn
  evalTactic (← `(tactic| cases $hn:ident : $xs))
  let gs ← getGoals
  let mut out := []
  for g in gs do
    let closed ← g.withContext do
      let some hf := (← getLCtx).findFromUserName? `h_fn | return false
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let .forallE _ a b _ := (← instantiateMVars d.type) | continue
        unless b.isConstOf ``False do continue
        if ← withReducible (isDefEq a hf.type) then
          g.assign (← mkFalseElim (← g.getType) (mkApp d.toExpr hf.toExpr))
          return true
      return false
    unless closed do out := out ++ [g]
  setGoals out
  -- The C side's test of the pointer against NULL.
  evalTactic (← `(tactic| all_goals try simp only [reduceCtorEq, not_false_eq_true,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte]))

/-- The relations a callee's theorem gives of the memory after the call, as the struct
tier takes the theorem's own apart at the start: a copy kept whole (for the next call),
then each member's reads as `Known` facts, the pointers as blocks and offsets. -/
elab "open_rels" : tactic => withMainContext do
  let mut found : Array (FVarId × Name) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some c := ty.getAppFn.constName? | continue
    if relName c then found := found.push (d.fvarId, c)
  if found.isEmpty then throwError "open_rels: no relation to open"
  let mut hs : Array Hypothesis := #[]
  for (fv, _) in found do
    let v ← mkAppM ``PLift.up #[mkFVar fv]
    hs := hs.push { userName := `rel_keep, type := ← inferType v, value := v }
  let (_, g) ← (← getMainGoal).assertHypotheses hs
  let mut g := g
  let mut ids : Array Ident := #[]
  let mut consts : Array Ident := #[]
  for (fv, c) in found do
    let n := Name.mkSimple s!"hrel_{ids.size}"
    g ← g.rename fv n
    ids := ids.push (mkIdent n)
    unless consts.contains (mkIdent c) do consts := consts.push (mkIdent c)
  replaceMainGoal [g]
  let lemmas ← consts.mapM fun c => `(Lean.Parser.Tactic.simpLemma| $c:ident)
  let ts : Array Term := ids.map (⟨·.raw⟩)
  evalTactic (← `(tactic| (
    simp only [$lemmas,*] at $ts*
    try simp only [Equiv.CStrField, Equiv.optCStrField_iff, Equiv.BytesField,
      Equiv.WholeRegion, Equiv.BstrField, Equiv.RingField, Int.reduceAdd] at $ts*
    try simp only [Equiv.fieldIs_zero, Equiv.bitsAre_zero] at $ts*
    try simp only [Equiv.FieldIs, Equiv.BitsAre] at $ts*
    casesm* _ ∧ _, ∃ _, _
    struct_objs
    try simp only [Nat.cast_ofNat, Nat.cast_one, Int.mul_one] at *
    hide_reads)))

/-- The step at a call: the first callee's theorem (kept in PLift by `keep_rels`) that
states it, then the tier's reading of the memory after it. -/
elab "callee_call" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``PLift 1 do continue
    unless ← isTheorem ty.appArg! do continue
    let s ← saveState
    try
      let ok ← applyCallee (← etaGoal g) (← mkAppM ``PLift.down #[d.toExpr])
      replaceMainGoal [← Equiv.Host.hostAfter ok]
      evalTactic (← `(tactic| try open_rels))
      return
    catch _ =>
      s.restore
  throwError "callee_call: no callee theorem applies"

end Equiv.Dispatch

macro_rules | `(tactic| struct_case) => `(tactic| fn_cases)
macro_rules | `(tactic| struct_step) => `(tactic| callee_call)
