import StreamEquiv.TreeConcat

/-! # Running a function of a backend that wraps streams

`inner_run` is `tree_run` for such a function: the state is a `Loose` named
`hS`, and a call on the stream it wraps is taken by `Loose.inner`.
-/

/-- The port's next step (`portStep`). -/
elab "port_step" : tactic => Equiv.TreeTactic.portStep

namespace Equiv.StreamGen
open Achates Equiv.TreeTactic

/-- `stream_tell` of a stream, which has no callees and writes nothing. -/
theorem Tree.tell {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m : Mem} {p : Ptr}
    {v : rmpv_stream.stream_h.Stream} {N : List Nat} (h : Tree wd K d m p v N) (h_statics : KeptIn init K m) :
    Equal (fun r m' y => m' = m ∧ y = i64 r) (fun fuel => Stream.Stream.Stream_h.stream_tell fuel p) m
      (rmpv_stream.stream.stream_tell v) := by
  obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  tree_unfold
  unfold rmpv_stream.stream.stream_tell
  tree_run
  tree_port
  subst hP
  exact Sim.leaf ⟨_, by assumption, rfl, rfl⟩

end Equiv.StreamGen

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs nextOp seenHyp)

/-- `t`, where a term that does not elaborate is a failure of `t`, for `first`
to go on to the next. -/
elab "strict " t:tacticSeq : tactic => Term.withoutErrToSorry (Tactic.withoutRecover (evalTactic t))

/-- The members of a `priv` that was just written out. -/
macro "priv_dsimp" : tactic => `(tactic| dsimp only [rmpv_stream.stream_slice.Priv.slice_start,
  rmpv_stream.stream_slice.Priv.slice_max_end, rmpv_stream.stream_slice.Priv.inner,
  rmpv_stream.stream_concat.Priv.streams,
  rmpv_stream.stream_concat.Priv.size, rmpv_stream.stream_concat.Priv.cur])

/-- What a theorem about a wrapped stream asks. -/
macro "inner_side" : tactic => `(tactic| first
  | exact ($(mkIdent `hI)).tree
  | exact ($(mkIdent `hS)).kept
  | assumption
  | exact ($(mkIdent `h_buf)).less (by simp only [img] at *; img_omega)
  | exact fun b o h => ⟨fun hc => (($(mkIdent `h_buf_off)) b o h).1 (by
      rw [($(mkIdent `hI)).split]; simp [hc]), (($(mkIdent `h_buf_off)) b o h).2⟩
  | (simp only [img] at *; img_omega))

/-- The arguments of the C side's next call as images of the port's values. -/
def imgArgs : TacticM Unit := do
  repeat
    let some (h : Term) ← withMainContext do
        let some x ← nextOp | return none
        for a in x.getAppArgs do
          if a.hasLooseBVars then continue
          unless (← whnfR (← inferType a)).isAppOf ``Achates.SInt do continue
          let r ← imgSimp a
          if r.expr != a then
            return some (← Term.exprToSyntax (← mkExpectedTypeHint (← r.getProof) (← mkEq a r.expr)))
        return none
      | return
    evalTactic (← `(tactic| rw [$h:term]))

/-- The port up to its next call of a function of its own, with an index into
its vector of streams taken by the bounds in the context. -/
partial def portToCall : TacticM Unit := do
  portNorm
  let r := (← goalArgs)[5]!.consumeMData
  let isBind := r.isAppOfArity ``Aeneas.Std.bind 4
  unless isBind || r.isAppOf ``ite do return
  let x := if isBind then (r.getArg! 2).consumeMData else r
  if x.isAppOf ``Aeneas.Std.alloc.vec.Vec.index_mut then
    evalTactic (← `(tactic| port_ok (Equiv.StreamGen.port_stream_at
      (Equiv.StreamGen.at_usize (by assumption) (by assumption)))))
  else if x.isAppOf ``Aeneas.Std.alloc.vec.Vec.index then
    evalTactic (← `(tactic| port_ok (Equiv.StreamGen.port_stream_in
      (Equiv.StreamGen.at_usize (by assumption) (by assumption)))))
  else if let some (.str p _) := x.getAppFn.constName? then
    if (`rmpv_stream).isPrefixOf p then return
    portStep
  else return
  portToCall

/-- A call of a function on the wrapped stream `hI`. -/
elab "inner_call" : tactic => do
  simNorm
  imgHead
  imgArgs
  portNorm
  let some x ← withMainContext nextOp | throwError "inner_call: no operation"
  let some op := x.getAppFn.constName? | throwError "inner_call: no function{indentExpr x}"
  unless ← hasCallee op do throwError "inner_call: no theorem of {op}"
  let seen ← seenHyp
  let (thm, sees) ← match seen, ← seenThm op with
    | some d, some thm => pure (thm, some (← instantiateMVars d.type).consumeMData.getAppFn)
    | some _, none => throwError "inner_call: nothing says how the world is seen after {op}"
    | none, _ => pure (← calleeThm op, none)
  let r := (← goalArgs)[5]!.consumeMData
  unless r.isAppOfArity ``Aeneas.Std.bind 4 do
    evalTactic (← `(tactic| refine Equiv.Sim.port (Equiv.bind_ok_self _).symm ?_))
  let δ ← withMainContext do return (← goalArgs)[5]!.consumeMData.getArg! 0
  let hS := (← theState).fvarId
  let some hI ← withMainContext do
      return (← getLCtx).decls.toList.reduceOption.find? fun h => h.type.isAppOf ``Equiv.StreamGen.Inner
    | throwError "inner_call: no wrapped stream"
  let hI := hI.fvarId
  let g ← getMainGoal
  let pat ← g.withContext <| pairPat δ
  let (h, holes, t) ← g.withContext do
    let (xs, _, t) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm))
    if let some s := sees then
      for x in xs do
        if (← x.mvarId!.getTag) == `sees then x.mvarId!.assign s
    return (mkAppN (← mkConstWithFreshMVarLevels thm) xs, xs, t.consumeMData)
  let gs ← g.withContext do
    let e ← ruleAt ``Equiv.StreamGen.Loose.inner hS
    let .forallE _ dom _ _ ← whnf (← inferType e) | throwError "inner_call"
    unless ← isDefEq dom (← inferType (mkFVar hI)) do throwError "inner_call: {dom}"
    g.apply (← instantiateMVars (.app e (mkFVar hI)))
  let some gh ← gs.findM? fun g' => do
      return (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Equiv.Equal 6
    | throwError "inner_call: no theorem"
  gh.withContext do
    let u := (← instantiateMVars (← gh.getType)).consumeMData
    let (a, b) := ((u.getArg! 5).consumeMData, (t.getArg! 5).consumeMData)
    discard <| isDefEq (u.getArg! 4) (t.getArg! 4)
    if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      for (x, y) in a.getAppArgs.zip b.getAppArgs do
        -- A number is the C side's, by the next step.
        unless y.isAppOf ``Equiv.i32 || y.isAppOf ``Equiv.i64 do discard <| isDefEq x y
    for i in [3, 4, 5, 2] do
      unless ← isDefEq (u.getArg! i) (t.getArg! i) do
        throwError "inner_call: {thm} has{indentExpr (t.getArg! i)}\nand the call{indentExpr (u.getArg! i)}"
    gh.assign h
  for hole in holes do
    if let .mvar id := ← instantiateMVars hole then
      if (← isProp (← id.getType)) && !(← id.isAssigned) then
        setGoals [id]
        try evalTactic (← `(tactic| inner_side))
        catch _ => id.withContext do
          throwError "inner_call: {thm} asks{indentExpr (← instantiateMVars (← id.getType))}"
  let mut rest := []
  for g' in gs do
    if ← g'.isAssigned then continue
    setGoals [g']
    let u := (← instantiateMVars (← g'.getType)).consumeMData
    if u.isAppOf ``Equiv.FuelMono then evalTactic (← `(tactic| tree_mono))
    else if (u.find? (·.isConstOf ``Equiv.Sim)).isSome then
      let hs := mkIdent `hS
      let hq := mkIdent `hq
      evalTactic (← `(tactic| (
        clear $hs $(mkIdent `hI)
        rintro $(mkIdent `M):ident $pat:rcasesPat x N' $hq $hs
        dsimp only at $hq:ident $hs:ident)))
      if sees.isSome then
        let h := mkIdent `h_sees
        evalTactic (← `(tactic| (clear $h; obtain ⟨$hq, $h⟩ := $hq)))
      evalTactic (← `(tactic| (
        first
          | (have hb : Bool := x; clear hb
             cases x <;> first
              | subst $hq:ident
              | (simp at $hq:ident; done)
              | (simp at $hq:ident; subst $hq))
          | (obtain ⟨x', hx'⟩ := Equiv.ex_i32 x; subst hx'; try simp only [Equiv.i32_imI32] at $hq:ident)
          | (obtain ⟨x', hx'⟩ := Equiv.ex_i64 x
             subst hx'
             try simp only [Equiv.i64_imI64] at $hq:ident
             first
               | subst $hq:ident
               | (obtain ⟨hx'', $hq:ident⟩ := $hq:ident; subst hx'')
               | skip)
          | skip)))
      rest := rest ++ (← getGoals)
    else if ← isProp u then
      evalTactic (← `(tactic| first
        | exact fun _ _ _ h => h.elim
        | exact fun _ => ($(mkIdent `h_buf_off)).span _))
  setGoals rest

/-- The port's stream after a call, as the state has it. -/
macro "inner_same" : tactic => `(tactic| first
  | rfl
  | (simp only [Equiv.StreamGen.withNums, Equiv.StreamGen.withPriv, $(mkIdent `hpv):ident]; done)
  | (simp only [Equiv.StreamGen.withNums, Equiv.StreamGen.withPriv, $(mkIdent `hpv):ident]; rfl))

/-- The end of a function of a wrapper's backend. -/
macro "inner_leaf" : tactic => `(tactic| (
  subst $(mkIdent `hP)
  try refine Equiv.Sim.leaf_seen $(mkIdent `h_sees) ?_
  first
    | exact Equiv.Sim.leaf ⟨_, rfl, by tree_said, $(mkIdent `h_end) $(mkIdent `hS) (by inner_same) rfl rfl⟩
    | (refine Equiv.Sim.leaf ⟨_, rfl, ?h_l⟩
       case h_l =>
         dsimp only
         try refine ⟨?_, $(mkIdent `h_sees)⟩
         first
           | exact ($(mkIdent `hS)).read_end rfl (Equiv.BufFilled.none' $(mkIdent `h_buf)
               (by simp only [img] at *; img_omega) (by simp only [img]; decide) _)
               (Int.le_refl (Achates.SInt.toInt _)) (fun _ _ h => h.elim) (by inner_same) (by inner_same)
           | (obtain ⟨hx, h0, hF⟩ := $(mkIdent `hq)
              exact ($(mkIdent `hS)).read_end hx hF (by simp only [img] at *; img_omega)
                (fun _ _ h => h) (by inner_same) (by inner_same)))))

/-- One step of a function of a wrapper's backend. -/
elab "inner_run1" : tactic => Tactic.withoutRecover do
  let s ← saveState
  let next ← cNext
  s.restore
  match next with
  | .leaf =>
    portNorm
    let r := (← goalArgs)[5]!.consumeMData
    if r.isAppOf ``Aeneas.Std.bind || r.isAppOf ``ite then portStep
    else evalTactic (← `(tactic| inner_leaf))
  | .inline =>
    portToCall
    evalTactic (← `(tactic| (
      refine Equiv.Sim.call (Equiv.StreamGen.Tree.tell ($(mkIdent `hI)).tree ($(mkIdent `hS)).kept) (by tree_mono) ?_
      intro x M y _ h
      obtain ⟨h1, h2⟩ := h
      have h3 : x = Equiv.imI64 y := by rw [h2, Equiv.imI64_i64]
      clear h2
      subst h1 h3)))
  | .call | .tail =>
    portToCall
    evalTactic (← `(tactic| first | inner_call | tree_run1))
  | .step =>
    simNorm
    let x ← withMainContext do
      let .lam _ _ b _ := (← goalArgs)[3]! | throwError "inner_run: no function of the fuel"
      return (b.consumeMData.getArg! 4).consumeMData
    if x.isAppOf ``Achates.Ptr.add && (x.find? (·.isAppOf ``Achates.SInt.toInt)).isSome then
      evalTactic (← `(tactic| first
        | refine Equiv.Sim.step (Equiv.FieldIs.at_num (by assumption) (by assumption)) ?_
        | tree_run1))
    else if x.isAppOf ``Achates.Ptr.add then
      evalTactic (← `(tactic| first
        | refine Equiv.Sim.step (Equiv.StreamGen.StructAt.add (by assumption) _ (by decide)) ?_
        | tree_run1))
    else if x.isAppOf ``Achates.Mem.load then
      evalTactic (← `(tactic| first
        | refine Equiv.Sim.step (Equiv.FieldIs.load (by assumption)) ?_
        | tree_run1))
    else if x.getAppArgs.any (·.consumeMData.isConstOf ``Achates.Once.mk) then
      evalTactic (← `(tactic| refine Equiv.Sim.once ?_))
    else evalTactic (← `(tactic| tree_run1))
  | _ => evalTactic (← `(tactic| tree_run1))

/-- The proof of a function of a wrapper's backend. -/
macro "inner_run" : tactic => `(tactic| repeat' inner_run1)

end Equiv.TreeTactic
