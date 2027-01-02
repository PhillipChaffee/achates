import StreamEquiv.TreeReads
import StreamEquiv.TreeSeek
import StreamEquiv.TreeLocals

/-! # A stream's function by the steps it takes

`tree_run` proves the body of a function that has no loop. Each side goes on
by the step its next operation has: a load, a store, a checked operation, an
assert, a test, a call of a function with a theorem in this file
(`tree_call`). A test splits the proof where the numbers known so far do not
decide it, and the other side's test of the same follows from them.
-/

namespace Equiv
open Achates

/-- The end of the port's side as a first part of nothing more. -/
theorem bind_ok_self {γ : Type} (x : Aeneas.Std.Result γ) : Aeneas.Std.bind x Aeneas.Std.Result.ok = x := by
  exact _root_.bind_pure x

/-- The port's test, both ways. -/
theorem port_split {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {c : Nat → M α}
    {q : Prop} [Decidable q] {x y : Aeneas.Std.Result γ} (h1 : q → Sim P c m x) (h2 : ¬ q → Sim P c m y) :
    Sim P c m (if q then x else y) := by
  by_cases h : q
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

/-- An operation of the port's that has a value. -/
theorem port_known {α γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {c : Nat → M α}
    {x : Aeneas.Std.Result δ} {k : δ → Aeneas.Std.Result γ} {q : δ → Prop} (h : ∃ z, x = .ok z ∧ q z)
    (hk : ∀ z, x = .ok z → q z → Sim P c m (k z)) : Sim P c m (Aeneas.Std.bind x k) := by
  obtain ⟨z, h1, h2⟩ := h
  exact Sim.port (bind_ok_of h1 _) (hk z h1 h2)

/-- A part of a buffer the port takes, and gives back. -/
theorem port_part {α γ δ ε : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {c : Nat → M α}
    {x : Aeneas.Std.Result (δ × ε)} {k : δ × ε → Aeneas.Std.Result γ} {q : δ → Prop} {q' : ε → Prop}
    (h : ∃ z z', x = .ok (z, z') ∧ q z ∧ q' z')
    (hk : ∀ z z', q z → q' z' → Sim P c m (k (z, z'))) : Sim P c m (Aeneas.Std.bind x k) := by
  obtain ⟨z, z', h1, h2, h3⟩ := h
  exact Sim.port (bind_ok_of h1 _) (hk z z' h2 h3)

theorem known {p q : Prop} (h : q) (k : q → p) : p := k h

/-- Half of an `unsigned`. -/
def udiv2 (x : Aeneas.Std.U32) : Aeneas.Std.U32 := ⟨BitVec.ofNat 32 (x.val / 2)⟩

theorem udiv2_val (x : Aeneas.Std.U32) : (udiv2 x).val = x.val / 2 := by
  have := ImageOmega.u32_lt x
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem udiv_two (x : Aeneas.Std.U32) : (x / 2#u32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok (udiv2 x) := by
  obtain ⟨z, h1, h2⟩ := Aeneas.Std.UScalar.div_spec x (y := 2#u32) (by decide)
  rw [h1]
  congr 1
  exact Aeneas.Std.UScalar.eq_of_val_eq (by rw [udiv2_val, h2]; rfl)

theorem img_udiv2 (x : Aeneas.Std.U32) : Achates.UInt.div (imU32 x) (imU32 2#u32) = .ok (imU32 (udiv2 x)) := by
  unfold Achates.UInt.div
  rw [if_neg (by decide)]
  rfl

/-- C's `x / 2` of an `unsigned`. -/
theorem Sim.uhalf {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}
    {x : Aeneas.Std.U32} {k : Nat → Achates.U32 → Achates.M α}
    (hk : (udiv2 x).val = x.val / 2 → Sim P (fun f => k f (imU32 (udiv2 x))) m r) :
    Sim P (fun f => (liftM (Achates.UInt.div (imU32 x) (imU32 2#u32)) : Achates.M Achates.U32) >>= k f) m r :=
  Sim.lift_ok (img_udiv2 x) (hk (udiv2_val x))

theorem StreamGen.Wrote.after {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 M m : Mem}
    {N0 N : List Nat} {b r : Nat} {pp : Ptr} {P : List Nat} {v : rmpv_stream.stream_h.Stream} {n : Nums}
    {buf : List Aeneas.Std.U8} {e k : Nat} {p : Ptr} {len x : Int} {t t' : List Aeneas.Std.U8}
    (hw : Wrote K m0 N0 p len t M N x t') (h : Held init wd K d M N Nowhere b r pp P v n buf e k m)
    {y : Aeneas.Std.I32} (hy : y.val = x) {v' : rmpv_stream.stream_h.Stream}
    (ha : After wd K d M (.obj b 0) N Nowhere m v') :
    Got p len t (imI32 y) m y t' ∧
      After wd K d m0 (.obj b 0) N0 (Span p (SInt.toInt (imI32 y)).toNat) m v' := by
  subst hy
  obtain ⟨N', h1, h2⟩ := ha
  exact ⟨⟨rfl, hw.nonneg, hw.filled.outside h.moved hw.out⟩, N', h1, hw.moved.own_after h2⟩

end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs fuelFun nextOp stateHyp seenHyp withNewSeen nameSeen carry)

/-- The proof of `After` from the state. -/
macro "held_after" : tactic => `(tactic| first
  | exact ($(mkIdent `hS)).after_self
  | exact ($(mkIdent `hS)).after rfl rfl rfl rfl
  | exact (($(mkIdent `hS)).stop (.inl (Nat.zero_le _))).after rfl rfl rfl rfl)

/-- The name both sides give the function the C side calls `n`. -/
def callee (n : Name) : Name := match n with
  | .str _ s => .str `Equiv.StreamGen s
  | _ => .anonymous

/-- The theorem of the function the C side calls `n`: its own, or one of the
library's (`stream_get_size_owned`) where its own relates the stream in
another way. -/
def calleeThm (n : Name) : MetaM Name := do
  let owned := (callee n).appendAfter "_owned"
  return if (← getEnv).contains owned then owned else callee n

/-- The theorem of the function the C side calls `n` in a world that goes on
between calls, where it has one: a function that calls nothing outside needs
none. -/
def seenThm (n : Name) : MetaM (Option Name) := do
  let seen := (← calleeThm n).appendAfter "_seen"
  return if (← getEnv).contains seen then some seen else none

/-- Whether the environment has a theorem of the C function `n` that says
which stream is there after it. -/
def hasCallee (n : Name) : MetaM Bool := do
  let some i := (← getEnv).find? (← calleeThm n) | return false
  return (i.type.find? fun e => e.isConstOf ``Equiv.StreamGen.After || e.isConstOf ``Equiv.StreamGen.AfterBare).isSome

/-- The calls through a stream's pointers: the member's image, the C side's
call of it, the hypothesis about the functions it can be, and how many
arguments it takes. -/
def dispatches : List (Name × Name × Name × Nat) :=
  [(``Equiv.StreamGen.fn_backend_SeekFn, ``Equiv.StreamGen.PtrCall.call_seek, `h_seek, 2),
   (``Equiv.StreamGen.fn_backend_GetSizeFn, ``Equiv.StreamGen.PtrCall.call_get_size, `h_size, 1),
   (``Equiv.StreamGen.fn_backend_WriteBufferFn, ``Equiv.StreamGen.PtrCall.call_write_buffer, `h_write, 3)]

/-- The call through a pointer that `x` is: its row of `dispatches`, the
port's value of the member, and the arguments. -/
def dispatchOf (x : Expr) : MetaM (Option ((Name × Name × Name × Nat) × Expr × Array Expr)) := do
  let some mi ← matchMatcherApp? x | return none
  let some d := mi.discrs[0]? | return none
  let d := d.consumeMData
  let some row := dispatches.find? fun (n, _) => d.isAppOf n | return none
  let some alt := mi.alts[0]? | return none
  let args ← lambdaTelescope alt fun _ b => return b.getAppArgs
  return some (row, d.appArg!, args.extract (args.size - row.2.2.2) args.size)

/-- A call through a pointer as the call of one function. -/
def dispatchStep : TacticM Unit := withMainContext do
  let some x ← nextOp | throwError "tree_run: no operation"
  let some ((_, f, h, _), v, args) ← dispatchOf x | throwError "tree_run: no call through a pointer"
  let some hd := (← getLCtx).findFromUserName? h | throwError "tree_run: nothing about {h}"
  let c := (← instantiateMVars hd.type).consumeMData.appArg!
  let x' ← withLocalDeclD `fu (mkConst ``Nat) fun fu => do
    mkLambdaFVars #[fu] (mkAppN (mkConst f) (#[c, v, fu] ++ args))
  evalTactic (← `(tactic| refine Equiv.Sim.head_at (x' := $(← Term.exprToSyntax x')) (fun f => ?_) ?_))
  let g :: rest ← getGoals | return
  setGoals [g]
  evalTactic (← `(tactic| (generalize $(← Term.exprToSyntax v) = w; cases w <;> rfl)))
  setGoals rest

/-- What a theorem of a callee asks: the stream as the state has it, the
caller's buffer, and what the caller was given. -/
macro "tree_side" : tactic => `(tactic| first
  | held_tree
  | exact ($(mkIdent `hS)).kept
  | exact ($(mkIdent `hS)).bare rfl
  | exact ($(mkIdent `hS)).bare (Equiv.StreamGen.withNums_self _).symm
  | assumption
  | exact ($(mkIdent `h_buf)).moved ($(mkIdent `hS)).moved (fun b o h => ($(mkIdent `h_buf_off) b o h).1)
  | exact ($(mkIdent `h_buf_off)).moved ($(mkIdent `hS)).moved $(mkIdent `h_buf)
  | (rintro _ _ he; exact (($(mkIdent `h_buf_off)).moved ($(mkIdent `hS)).moved $(mkIdent `h_buf) _ _ he).imp
      (fun h hc => h (by simp only [List.mem_cons] at hc ⊢; tauto)) id)
  | exact Equiv.StreamGen.region_part (by assumption) (by assumption)
  | decide
  | (left; decide)
  | (simp only [img]; img_omega))

/-- The pattern for a value of the product type `t`. -/
partial def pairPat (t : Expr) : MetaM (TSyntax `rcasesPat) := do
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then
    let p ← pairPat (t.getArg! 1)
    `(rcasesPat| ⟨_, $p⟩)
  else `(rcasesPat| _)

/-- What a callee's theorem says of its results, part by part, with the port's
value for the C side's. -/
syntax "tree_results " ident : tactic
macro_rules
  | `(tactic| tree_results $h) => `(tactic| first
    | (obtain ⟨h1, h2⟩ := $h; tree_results h1; tree_results h2)
    | subst $h
    | skip)

/-- The rule `n` for the state `hS`, its first explicit argument. -/
def ruleAt (n : Name) (hS : FVarId) : MetaM Expr := do
  let mut e ← mkConstWithFreshMVarLevels n
  let mut t ← inferType e
  repeat
    let .forallE _ d b bi := t | throwError "tree_call: {n} is about no state"
    if bi.isExplicit then
      let u ← inferType (mkFVar hS)
      unless ← isDefEq d u do throwError "tree_call: {n} is about{indentExpr d}\nand the state is{indentExpr u}"
      return .app e (mkFVar hS)
    let x ← mkFreshExprMVar d
    e := .app e x
    t := b.instantiate1 x
  return e

/-- The call `x` of the function that `thm` is about. `sees` is what `thm`
says of the world, where it is about one that goes on between calls. -/
def callBy (x : Expr) (thm : Name) (sees : Option Expr) : TacticM Unit := do
  let δ ← withMainContext do
    let r := (← goalArgs)[5]!.consumeMData
    unless r.isAppOfArity ``Aeneas.Std.bind 4 do throwError "tree_call: no bind in the port{indentExpr r}"
    return r.getArg! 0
  let hS := (← theState).fvarId
  let g ← getMainGoal
  let pat ← g.withContext <| pairPat δ
  -- The theorem with a hole for each of its hypotheses.
  let (h, holes, t) ← g.withContext do
    let c ← mkConstWithFreshMVarLevels thm
    let (xs, _, t) ← forallMetaTelescope (← inferType c)
    if let some s := sees then
      for x in xs do
        if (← x.mvarId!.getTag) == `sees then x.mvarId!.assign s
    return (mkAppN c xs, xs, t.consumeMData)
  unless t.isAppOfArity ``Equiv.Equal 6 do throwError "tree_call: {thm} is not of two sides"
  -- The rule whose form the theorem has.
  let mut found := none
  let mut err := m!""
  let rules := if sees.isSome then [``Equiv.StreamGen.Held.fn_bytes_seen, ``Equiv.StreamGen.Held.fn_bare_seen]
    else [``Equiv.StreamGen.Held.fn_bytes, ``Equiv.StreamGen.Held.fn_bare]
  for (rule, bytes) in rules.map (·, true) ++ [(``Equiv.StreamGen.Held.fn, false)] do
    if found.isSome then break
    let s ← saveState
    try
      let gs ← g.withContext do
        g.apply (← instantiateMVars (← ruleAt rule hS))
      -- `gs`: the theorem, its fuel, then what the rule asks.
      let some gh ← gs.findM? fun g' => do
          return (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Equiv.Equal 6
        | throwError "tree_call: {rule}"
      gh.withContext do
        let u := (← instantiateMVars (← gh.getType)).consumeMData
        -- The port's arguments that have the theorem's form as they are: the
        -- stream first of all, whose members the C side's may be.
        let (a, b) := ((u.getArg! 5).consumeMData, (t.getArg! 5).consumeMData)
        discard <| isDefEq (u.getArg! 4) (t.getArg! 4)
        if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
          for (x, y) in a.getAppArgs.zip b.getAppArgs do discard <| isDefEq x y
        for i in [3, 4, 5, 2] do
          unless ← isDefEq (u.getArg! i) (t.getArg! i) do
            throwError "tree_call: {thm} has{indentExpr (t.getArg! i)}\nand the call{indentExpr (u.getArg! i)}"
        gh.assign h
      found := some (bytes, gs.filter (· != gh))
    catch e => s.restore; err := err ++ e.toMessageData ++ "\n"
  let some (bytes, gs) := found | throwError "tree_call: {thm} does not fit the call{indentExpr x}\n{err}"
  -- The theorem's hypotheses.
  for hole in holes do
    let hole ← instantiateMVars hole
    if let .mvar id := hole then
      unless ← id.isAssigned do
        if ← isProp (← id.getType) then
          setGoals [id]
          try evalTactic (← `(tactic| tree_side))
          catch _ => throwError "tree_call: {thm} asks{indentExpr (← instantiateMVars (← id.getType))}"
  let mut rest := []
  for g' in gs do
    if ← g'.isAssigned then continue
    setGoals [g']
    let u := (← instantiateMVars (← g'.getType)).consumeMData
    if u.isAppOf ``Equiv.FuelMono then
      evalTactic (← `(tactic| tree_mono))
    else if u.isForall && !(u.isAppOf ``Equiv.StreamGen.Outside) then
      let hs := mkIdent `hS
      evalTactic (← `(tactic| (clear $hs; rintro $(mkIdent `M):ident $pat:rcasesPat r' pp' P')))
      if bytes then
        evalTactic (← `(tactic| (intro hw $hs; dsimp only at hw $hs:ident)))
        if sees.isSome then evalTactic (← `(tactic| (intro h_seen; dsimp only at h_seen)))
      else
        evalTactic (← `(tactic| (intro x hq $hs; dsimp only at hq $hs:ident)))
        -- The result as the image of the port's value.
        evalTactic (← `(tactic| first
          | (obtain ⟨x', hx'⟩ := Equiv.ex_i32 x; subst hx'; simp only [Equiv.i32_imI32] at hq)
          | (obtain ⟨x', hx'⟩ := Equiv.ex_i64 x; subst hx'; simp only [Equiv.i64_imI64] at hq)
          | skip))
        evalTactic (← `(tactic| tree_results hq))
      if let some s := sees then nameSeen s
      rest := rest ++ (← getGoals)
    else if ← isProp u then evalTactic (← `(tactic| tree_side))
  setGoals rest

/-- A call of a function that has a theorem in this file. Where the proof
knows how the world is seen, it is the callee's theorem that says so after
the call, or the call is a step like the C side's own. -/
elab "tree_call" : tactic => do
  simNorm
  imgHead
  portNorm
  let some x ← withMainContext nextOp | throwError "tree_call: no operation"
  let some op := x.getAppFn.constName? | throwError "tree_call: no function{indentExpr x}"
  unless ← hasCallee op do throwError "tree_call: no theorem of {op}"
  match ← seenHyp, ← seenThm op with
  | some d, some thm => withNewSeen <| callBy x thm (← instantiateMVars d.type).consumeMData.getAppFn
  | _, _ => carry <| callBy x (← calleeThm op) none

/-- `e` is a test, or a bind whose first part is one. -/
def testOf (e : Expr) (bind : Name) (at_ : Nat) : Option Expr :=
  let e := e.consumeMData
  let e := if e.isAppOfArity bind (at_ + 2) then (e.getArg! at_).consumeMData else e
  if e.isAppOfArity ``ite 5 then some e else none

/-- Functions that both sides have by their bodies. -/
def inlined : List Name := [`Equiv.StreamGen.stream_tell]

/-- A case that the tests before it leave out. -/
macro "tree_absurd" : tactic => `(tactic| (
  exfalso
  simp only [Bool.not_eq_true, gt_iff_lt, ge_iff_le] at *
  tauto))

/-- The port's next step: a test, a checked operation the C side has done,
an assert. -/
def portStep : TacticM Unit := do
  portNorm
  let some x ← withMainContext do
      let r := (← goalArgs)[5]!.consumeMData
      if (testOf r ``Aeneas.Std.bind 2).isSome then return none
      unless r.isAppOfArity ``Aeneas.Std.bind 4 do throwError "tree_run: no bind in the port{indentExpr r}"
      return some (r.getArg! 2).consumeMData
    | evalTactic (← `(tactic| (
        try refine Equiv.Sim.port (Equiv.port_ite_bind _ _ _) ?_
        first
          | (refine Equiv.Sim.port (ite_eq_left ?h_num) ?_; case h_num => tree_num)
          | (refine Equiv.Sim.port (ite_eq_right ?h_num) ?_; case h_num => tree_num)
          | (refine Equiv.port_split (fun _ => ?_) (fun _ => ?_) <;> try tree_absurd))))
  if let some f := x.getAppFn.constName? then
    if inlined.contains (callee f) then
      return ← evalTactic (← `(tactic| (unfold $(mkIdent f); tree_proj)))
  if x.isAppOf ``Aeneas.Std.massert then
    return ← evalTactic (← `(tactic| refine Equiv.Sim.port (Equiv.bind_ok_of (Equiv.massert_ok ?h_num) _) ?_; case h_num => tree_num))
  withMainContext do
    -- The C side has done the same checked operation.
    for h in ← getLCtx do
      if h.isImplementationDetail then continue
      let some (_, l, _) := (← instantiateMVars h.type).eq? | continue
      if l.consumeMData == x || (l.getAppFn == x.getAppFn && (← withReducible <| isDefEq l x)) then
        let h ← Term.exprToSyntax h.toExpr
        return ← evalTactic (← `(tactic| refine Equiv.Sim.port (Equiv.bind_ok_of $h _) ?_))
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.port (Equiv.bind_ok_of (Equiv.udiv_two _) _) ?_
      | refine Equiv.Sim.port (Equiv.bind_ok_of Equiv.TreeTactic.write_port _) ?_
      | refine Equiv.Sim.port (Equiv.bind_ok_of (Equiv.StreamGen.port_has_write _) _) ?_
      | (refine Equiv.port_known (Equiv.StreamGen.port_slice_at ?h_num) (fun part _ h_part => ?_)
         case h_num => tree_num)
      | (refine Equiv.port_known (Equiv.StreamGen.port_place ?h_num) (fun z hz hzv => ?_)
         case h_num => tree_num)
      | (refine Equiv.port_part (Equiv.StreamGen.port_slice_from ?h_num) (fun part back h_part h_back => ?_)
         case h_num => tree_num)
      | (refine Equiv.Sim.port (Equiv.bind_ok_of (Equiv.StreamGen.port_array_back ?h_n (by assumption)) _) ?_
         case h_n => exact (Equiv.StreamGen.Wrote.filled (by assumption)).length)))

/-- The C side's next test: decided by what is known, or both cases. -/
def cTest : TacticM Unit := do
  let before ← goalArgs
  simNorm true
  let some t ← withMainContext do
      let .lam _ _ b _ := (← goalArgs)[3]! | return none
      return testOf b ``Bind.bind 4
    | -- The bindings before it decide it.
      if (← goalArgs)[3]! == before[3]! then throwError "tree_run: no test"
      return
  if (t.getArg! 4).find? (·.isConstOf ``Achates.Libc.«__assert_fail») |>.isSome then
    let s ← saveState
    try
      -- The port's side may have steps before its assert.
      repeat
        portNorm
        if (← goalArgs)[5]!.getAppArgs[2]?.any (·.consumeMData.isAppOf ``Aeneas.Std.massert) then break
        portStep
        unless (← getGoals).length == 1 do throwError "tree_run: no assert in the port"
      return ← evalTactic (← `(tactic| tree_assert))
    catch _ => s.restore
  evalTactic (← `(tactic| (
    tree_cond
    first
      | (refine Equiv.Sim.if_true ?h_num ?_; case h_num => tree_num)
      | (refine Equiv.Sim.if_false ?h_num ?_; case h_num => tree_num)
      | refine Equiv.Sim.ite_bind (fun _ => ?_) (fun _ => ?_)
      | refine Equiv.Sim.ite (fun _ => ?_) (fun _ => ?_))))

/-- A constant of the port's that both sides return. -/
macro "tree_const" : tactic => `(tactic| (simp only [global_simps, img, Equiv.i32_imI32]; done))

/-- What a theorem says of the results, part by part. -/
syntax "tree_said" : tactic
macro_rules
  | `(tactic| tree_said) => `(tactic| first
    | exact trivial
    | rfl
    | assumption
    | exact Equiv.TreeTactic.is_none _
    | exact Equiv.StreamGen.OnlyPriv.refl _
    | exact Equiv.StreamGen.SameBlock.refl _ _
    | (refine And.intro ?_ ?_ <;> tree_said)
    | tree_const
    | tree_num)

/-- What a loop keeps: how the world is seen, the state, and what else its
rounds share. -/
syntax "tree_runs" : tactic
macro_rules
  | `(tactic| tree_runs) => `(tactic| first
  | (refine ⟨$(mkIdent `h_sees), ?h_i⟩; case h_i => tree_runs)
  | exact ⟨_, _, _, $(mkIdent `hS)⟩
  | exact ($(mkIdent `hS)).runs rfl rfl rfl rfl
  | exact ($(mkIdent `hS)).runs rfl rfl (by assumption) rfl
  | exact (($(mkIdent `hS)).stop (.inl (Nat.zero_le _))).runs rfl rfl rfl rfl
  | (refine ⟨?h_q, ?h_i⟩
     case h_q => first | rfl | tree_num
     case h_i => first
      | exact ⟨_, _, _, $(mkIdent `hS)⟩
      | exact ($(mkIdent `hS)).runs rfl rfl rfl rfl))

/-- What a round of a loop leaves less of. -/
macro "tree_less" : tactic => `(tactic| (
  try clear $(mkIdent `hS)
  dsimp only
  first
    | img_omega
    | (simp only [Bool.not_eq_false, Bool.not_eq_true, Equiv.StreamGen.avail] at *
       simp only [*, forall_const, reduceCtorEq, false_implies] at *
       img_omega)))

/-- The end of the C side, against the port's: of a round of a loop, or of
the function. -/
def leafStep : TacticM Unit := do
  evalTactic (← `(tactic| (
    subst $(mkIdent `hP)
    try dsimp only [Equiv.Round]
    try refine Equiv.Sim.leaf_seen $(mkIdent `h_sees) ?_
    first
      | (first
          | refine Equiv.Sim.leaf ⟨(_, _, _, _, _), rfl, ?h_i, ?h_l⟩
          | refine Equiv.Sim.leaf ⟨(_, _, _, _), rfl, ?h_i, ?h_l⟩
          | refine Equiv.Sim.leaf ⟨(_, _, _), rfl, ?h_i, ?h_l⟩
          | refine Equiv.Sim.leaf ⟨(_, _), rfl, ?h_i, ?h_l⟩
          | refine Equiv.Sim.leaf ⟨_, rfl, ?h_i, ?h_l⟩
         case h_i => tree_runs
         case h_l => tree_less)
      | (refine Equiv.Sim.leaf ⟨_, rfl, ?h_i⟩
         case h_i => tree_runs)
      | (refine Equiv.Sim.leaf ⟨_, rfl, Equiv.StreamGen.Wrote.after ?h_w $(mkIdent `hS) rfl ?h_a⟩
         case h_w => assumption
         case h_a => held_after)
      | (refine Equiv.Sim.leaf ⟨_, rfl, Equiv.StreamGen.Wrote.after ?h_w $(mkIdent `hS) ?h_y ?h_a⟩
         case h_w => assumption
         case h_y => assumption
         case h_a => held_after)
      | (refine Equiv.Sim.leaf ⟨_, rfl, ?h_q, Equiv.StreamGen.Wrote.locals (by assumption) ?h_c ?h_a⟩
         case h_c => simp
         case h_q => tree_said
         case h_a => held_after)
      | (refine Equiv.Sim.leaf ⟨_, rfl, ?h_q, ?h_a⟩
         case h_q => tree_said
         case h_a => held_after))))

/-- The value of a `?:` inside `e`. -/
def pickOf (e : Expr) : Option Expr :=
  e.find? fun x => x.isAppOfArity ``ite 5 && !x.hasLooseBVars

/-- A `?:` among the operands of the C side's next operation: decided by what
is known, or both cases. -/
def pickStep : TacticM Unit := do
  imgHead
  withMainContext do
    let some x ← nextOp | throwError "tree_run: no operation"
    let some e := pickOf x | return
    let c ← Term.exprToSyntax (e.getArg! 1)
    evalTactic (← `(tactic| first
      | (refine Equiv.known (q := $c) ?h_num (fun h_num => ?_)
         case h_num => tree_num
         rw [ite_eq_left h_num]; clear h_num)
      | (refine Equiv.known (q := ¬ $c) ?h_num (fun h_num => ?_)
         case h_num => tree_num
         rw [ite_eq_right h_num]; clear h_num)
      | (refine (Classical.em $c).elim ?_ ?_
         on_goal 1 =>
           intro h_num
           rw [ite_eq_left h_num]
         on_goal 2 =>
           intro h_num
           rw [ite_eq_right h_num])))

/-- What the C side does next. -/
inductive Next where
  | pick | step | test | math | half | call | tail | leaf | dispatch | msg | cancel | inline

def cNext : TacticM Next := do
  simNorm
  withMainContext do
    let .lam _ _ b _ := (← goalArgs)[3]! | throwError "tree_run: no function of the fuel"
    let b := b.consumeMData
    if b.isLet then return .test
    if b.isAppOfArity ``Bind.bind 6 then
      let x := (b.getArg! 4).consumeMData
      if x.isAppOf ``ite then return .test
      if (pickOf x).isSome && !x.isAppOf ``Bind.bind then return .pick
      if (x.find? fun e => mathRules.any fun (n, _) => e.isAppOf n).isSome && x.isAppOf ``liftM then return .math
      if (x.find? (·.isAppOf ``Achates.UInt.div)).isSome && x.isAppOf ``liftM then return .half
      if let some n := x.getAppFn.constName? then
        if ← hasCallee n then return .call
        if n == `Stream.Ext.mp_msg.call then return .msg
        if n == `Stream.Ext.mp_cancel_test.call then return .cancel
        if inlined.contains (callee n) then return .inline
      if (← dispatchOf x).isSome then return .dispatch
      return .step
    if b.isAppOf ``ite then return .test
    if b.isAppOf ``Pure.pure then return .leaf
    return .tail

/-- Whether the port's next call is of a function named `n`. -/
def portAt (n : Name) : TacticM Bool := do
  portNorm
  let r := (← goalArgs)[5]!.consumeMData
  unless r.isAppOfArity ``Aeneas.Std.bind 4 do return false
  return match (r.getArg! 2).consumeMData.getAppFn.constName? with
    | some (.str _ g) => .mkSimple g == n
    | _ => false

/-- A checked operation that the C side has done before: its value is the one
it had then. -/
def sameAgain : TacticM Unit := do
  let same ← withMainContext do
    let eqs ← (← getLCtx).decls.toList.reduceOption.filterMapM fun h => do
      if h.isImplementationDetail then return none
      return (← instantiateMVars h.type).eq?.map fun (_, l, r) => (h, l, r)
    let math := eqs.filter fun (_, _, r) => r.isAppOfArity ``Aeneas.Std.Result.ok 2 && r.appArg!.isFVar
    let some (h, l, _) := math.getLast? | return none
    let some (h', _) := math.find? fun (h', l', _) => h'.fvarId != h.fvarId && l' == l | return none
    return some (← Term.exprToSyntax (← mkAppM ``ok_again #[h'.toExpr, h.toExpr]))
  if let some e := same then
    evalTactic (← `(tactic| (have he' := $e; subst he')))

/-- One step of either side: the C side's until it is at a call or its end,
then the port's. -/
def runStep : TacticM Unit := Tactic.withoutRecover do
  match ← cNext with
  | .step =>
    evalTactic (← `(tactic| first
      | tree_step
      | refine Equiv.Sim.step (Equiv.TreeTactic.run_shl_none _) ?_
      | (refine Equiv.Sim.step_or (Equiv.add_or _ _ _ _ _) ?_; rintro _ _ ⟨ha, hm, -, -⟩; subst ha hm)
      | (refine Equiv.Sim.step_read (Equiv.StreamGen.Wrote.first (by assumption) ?h_x ?h_l) ?_
         case h_x => tree_num
         case h_l => first | decide | (simp only [img]; img_omega)
         rintro _ ⟨z, ha, hz⟩; subst ha)))
  | .pick => pickStep
  | .test => cTest
  | .math =>
    evalTactic (← `(tactic| tree_math z hz hzv))
    sameAgain
  | .half =>
    imgHead
    evalTactic (← `(tactic| refine Equiv.Sim.uhalf (fun _ => ?_)))
  | .tail => evalTactic (← `(tactic| refine Equiv.Sim.tail ?_))
  | .dispatch => dispatchStep
  | .inline =>
    withMainContext do
      let args ← goalArgs
      let c' ← lambdaBoundedTelescope args[3]! 1 fun xs b => do
        let some x' ← delta? (b.getArg! 4) | throwError "tree_run: no body{indentExpr b}"
        mkLambdaFVars xs (mkAppN b.getAppFn (b.getAppArgs.set! 4 x'.headBeta))
      replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c'))]
  | .msg => if ← portAt `mp_msg then evalTactic (← `(tactic| tree_msg)) else portStep
  | .cancel => if ← portAt `mp_cancel_test then evalTactic (← `(tactic| tree_cancel)) else portStep
  | .call =>
    portNorm
    let r := (← goalArgs)[5]!.consumeMData
    if r.isAppOfArity ``Aeneas.Std.bind 4 then
      let f ← withMainContext do return (← nextOp).bind (·.getAppFn.constName?)
      let same ← match f with
        | some (.str _ f) => portAt (.mkSimple f)
        | _ => pure false
      if !same then portStep
      else evalTactic (← `(tactic| tree_call))
    else if r.isAppOf ``ite then portStep
    else evalTactic (← `(tactic| (refine Equiv.Sim.port (Equiv.bind_ok_self _).symm ?_; tree_call)))
  | .leaf =>
    portNorm
    let r := (← goalArgs)[5]!.consumeMData
    if r.isAppOf ``Aeneas.Std.bind || r.isAppOf ``ite then portStep
    else
      -- A loop of the port's that ends a round after the C side's.
      let .lam _ _ b _ := (← goalArgs)[3]! | throwError "tree_run: no end"
      if (b.find? (·.isConstOf ``ForInStep.done)).isSome && !r.isAppOf ``Aeneas.Std.Result.ok then
        let some f := r.getAppFn.constName? | throwError "tree_run: no loop{indentExpr r}"
        evalTactic (← `(tactic| unfold $(mkIdent f)))
      else leafStep

/-- The proof of a body without loops; what it has no step for stays. -/
partial def treeRun (dbg : Bool := false) : TacticM Unit := do
  let s ← saveState
  let t0 ← IO.monoMsNow
  try
    Tactic.withoutRecover runStep
    if dbg then IO.eprintln s!"step {(← IO.monoMsNow) - t0} ms"
  catch e =>
    if dbg then IO.eprintln s!"stop {(← IO.monoMsNow) - t0} ms {((← e.toMessageData.toString).take 1500)}"
    s.restore
    if e.isRuntime then throw e
    return
  let gs ← getGoals
  let mut rest := []
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    treeRun dbg
    rest := rest ++ (← getGoals)
  setGoals rest

elab "tree_run" : tactic => treeRun
elab "tree_run?" : tactic => treeRun true
elab "tree_run1" : tactic => runStep

end Equiv.TreeTactic
