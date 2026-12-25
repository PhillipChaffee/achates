import Equiv.SlotFacts
/-!
The steps and closers of a loop over a `struct bstr` the C side reads and
writes through a pointer (`bstr_decode_partial_utf8`'s `s->start++;
s->len--` in each pass), against the port's loop over the slice and a
position in it. Its facts are in `Equiv/SlotFacts.lean`. Only the
theorems of that shape import this module (`src/equiv/sides/modules.rs`),
so the steps, closers and leaves it adds change no other theorem.
-/

/-! ## Steps and closers

They extend the loop tier's (`Equiv/LoopTactic.lean`), in the files that
import this module alone. -/

/-- A pass that moved the `bstr` (a yield of a Rust state of four parts):
the invariant again, the measure smaller. -/
macro_rules
  | `(tactic| pass_leaf) => `(tactic| (
      (with_reducible refine Equiv.pass_yield4 _ _ _ _ ?_ ?_)
      · inv_close
      · loop_arith))

/-- The invariant at the start or after a pass: the memory is the start's
with the `bstr` written (`setBstr`), the same or written again. -/
macro_rules
  | `(tactic| inv_close) => `(tactic| (
      dsimp only
      repeat (apply Exists.intro)
      refine ⟨by first
        | assumption
        | exact Equiv.unchanged_setBstr_store (by assumption) (by assumption), ?_⟩
      repeat' (apply And.intro)
      all_goals inv_fact))

open Lean Elab Tactic Meta in
/-- In a pass of a loop over a `bstr` in a caller's block: from the
invariant's `Unchanged (setBstr m b o p n) m'`, the block `b` of `m'` and
each region of `m` in another block, as facts of `m'`. Fails when it adds
nothing. -/
elab "slot_facts" : tactic => withMainContext do
  let mut added := false
  let add (stx : TSyntax `term) : TacticM Bool := do
    let saved ← saveState
    try
      let e ← Term.withSynthesize (elabTerm stx none)
      let t ← instantiateMVars (← inferType e)
      if t.hasExprMVar then throwError "slot_facts: not determined"
      for d in ← getLCtx do
        if (← instantiateMVars d.type) == t then throwError "slot_facts: known"
      let g ← getMainGoal
      let g' ← (← g.assert `hslot t e).intro1P
      replaceMainGoal [g'.2]
      return true
    catch e =>
      if e.isRuntime then throw e
      saved.restore
      return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    let src := ty.getArg! 0
    unless src.isAppOfArity ``Equiv.setBstr 5 do continue
    let m := src.getArg! 0
    let h ← Term.exprToSyntax d.toExpr
    if ← add (← `(Equiv.setBstr_block $h (by assumption))) then added := true
    for r in ← getLCtx do
      if r.isImplementationDetail then continue
      let rty := (← instantiateMVars r.type).consumeMData
      unless rty.isAppOfArity ``Equiv.Region 3 do continue
      unless rty.getArg! 0 == m do continue
      let hr ← Term.exprToSyntax r.toExpr
      if ← add (← `(Equiv.region_setBstr $h $hr (by assumption))) then added := true
  unless added do throwError "slot_facts: nothing new"

macro_rules
  | `(tactic| sym_step_loop) => `(tactic| slot_facts)

/-- The length after a pass: one less, as a number. -/
macro_rules
  | `(tactic| inv_fact) => `(tactic| (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith))

/-- The C side's locals after a pass, the port's values: the bits are the
same once the signed conversions are read as bits. -/
macro_rules
  | `(tactic| inv_fact) => `(tactic| (
      goal_has Achates.SInt.toU
      simp only [Prod.mk.injEq, eq_self_iff_true, true_and, and_true, Achates.SInt.toU,
        Achates.UInt.ofInt, Achates.SInt.toInt, BitVec.ofInt_toInt]
      (try rw [BitVec.sshiftRight_eq_of_msb_false (by decide)])
      first | rfl | (refine ⟨?_, ?_⟩ <;> rfl)))

/-- The result of a leaf: the two sides' values, equal as bits. -/
macro "slot_at_result" : tactic => `(tactic| first
    | rfl
    | (simp only [equiv_unfold, Equiv.Loop.cU8]; with_reducible rfl)
    | (simp_all only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat]; done))

/-- The `bstr` at a leaf: the caller's, or the 16 bytes as the pass left
them. -/
macro "slot_at_bstr" : tactic => `(tactic| first
    | assumption
    | (refine Equiv.bstrIn_setBstr' (by first | assumption | exact Equiv.unchanged_refl _)
         (Equiv.BstrIn.access (by assumption)) (by assumption) (by assumption) ?_ ?_ ?_
       · first | rfl | (simp only [Achates.Ptr.obj.injEq, true_and]; loop_arith)
       · first | rfl | (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith)
       · loop_arith))

/-- Where the `bstr`'s view points at a leaf: into the block it pointed
into, with the 16 bytes as they were or as the pass left them. -/
macro "slot_at_stays" : tactic => `(tactic| exact Equiv.viewStays_refl _ _)

/-- The `bstr` at a leaf with where its view points, where the pass wrote
the 16 bytes: both from the start and the length it left. -/
macro "slot_at_both" : tactic => `(tactic| (
    refine Equiv.bstrIn_stays_setBstr (by first | assumption | exact Equiv.unchanged_refl _)
      (Equiv.BstrIn.access (by assumption)) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) ?_ ?_ ?_
    · first | rfl | (simp only [Achates.Ptr.obj.injEq, true_and]; loop_arith)
    · first | rfl | (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith)
    · loop_arith))

/-- A leaf: the memory is the caller's, or the caller's with the 16 bytes
written (`setBstr`); the result is the port's; the `bstr` holds the port's
slice from the position, and where a caller needs it, its view points into
the block it pointed into. -/
macro "slot_at_leaf" : tactic => `(tactic| (
    (try simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok])
    refine ⟨?_, ?_, ?_⟩
    · first
      | exact Equiv.unchangedIn_refl _ _
      | exact Equiv.unchangedIn_setBstr (by first | assumption | exact Equiv.unchanged_refl _)
          (by assumption)
    · slot_at_result
    · first
      | slot_at_bstr
      | slot_at_both
      | (refine ⟨?_, ?_⟩
         · slot_at_bstr
         · slot_at_stays)))

/-- `loop_intro`, with the shifts of both sides unfolded: the C side's
`>>` of an `int`, the port's `>>>` of a `u32` by an `i32`. -/
syntax "slot_intro" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| slot_intro [$xs,*] $n) => `(tactic|
      loop_intro [$xs,*, Achates.SInt.shr, Equiv.r_shr_ui, Aeneas.Std.UScalar.shiftRight_IScalar,
        Aeneas.Std.UScalar.shiftRight] $n)

open Lean Elab Tactic Meta in
/-- The loop rule where the Rust side starts with a call of its loop
function `f`: the function of the state and the start are read off that
call, whose first `fixed` arguments stay fixed. The pass unfolds `xs` and
the shifts of both sides; after the rule the Rust loop's result is `y`,
taken apart. -/
elab "slot_loop" "(" &"f" ":=" f:ident ")" "(" &"fixed" ":=" k:num ")"
    "(" &"inv" ":=" inv:term ")" "(" &"post" ":=" post:term ")"
    "(" &"measure" ":=" mu:term ")"
    "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  evalTactic (← `(tactic| try simp only [bind_assoc, Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_ok,
    Aeneas.Std.bind_tc_ok]))
  withMainContext do
  let fn ← realizeGlobalConstNoOverload f
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "slot_loop: not an Agree goal"
  let r := Equiv.Slot.head (goal.getArg! 4)
  unless r.isAppOf fn do throwError "slot_loop: the Rust side does not start with {fn}"
  let args := r.getAppArgs
  let nfix := k.getNat
  let fixed := args.extract 0 nfix
  let st := args.extract nfix args.size
  if st.size == 0 then throwError "slot_loop: no state"
  let tys ← st.mapM fun e => inferType e
  let mut stTy := tys.back!
  for t in (tys.pop).reverse do
    stTy ← mkAppM ``Prod #[t, stTy]
  let rf ← withLocalDeclD `st stTy fun s => do
    let mut projs : Array Expr := #[]
    let mut cur := s
    for _ in [0:st.size - 1] do
      projs := projs.push (← mkAppM ``Prod.fst #[cur])
      cur ← mkAppM ``Prod.snd #[cur]
    projs := projs.push cur
    mkLambdaFVars #[s] (mkAppN r.getAppFn (fixed ++ projs))
  let mut s0 := st.back!
  for a in (st.pop).reverse do
    s0 ← mkAppM ``Prod.mk #[a, s0]
  let rfS ← Term.exprToSyntax rf
  let s0S ← Term.exprToSyntax s0
  let eqS := mkIdent (fn ++ `eq_1)
  let y := mkIdent `y
  evalTactic (← `(tactic| loop_rule (rf := $rfS) (inv := $inv) (post := $post) (measure := $mu)
    (start := $s0S) (eq := $eqS) (out := $y) [$xs,*, Achates.UInt.shl, Equiv.r_shl_ui,
      Aeneas.Std.UScalar.shiftLeft_IScalar, Aeneas.Std.UScalar.shiftLeft, Bool.false_eq_true]))
  evalTactic (← `(tactic| destruct_prod $y))
  evalTactic (← `(tactic| simp only [] at *))

/-- The C side is undefined here: the goal holds. -/
macro "ub_close" : tactic => `(tactic| first
    | with_reducible exact Equiv.slot_agree_ub _ _ _
    | (simp only [Equiv.except_bind_error]; with_reducible exact Equiv.slot_agree_ub _ _ _))

open Lean Elab Tactic Meta in
/-- Rewrites the goal's `toInt` of a sum, difference or product that a
test taken before says does not overflow into the sum, difference or
product of the `toInt`s, so that `omega` reads the tests that follow.
Fails when it rewrites nothing. -/
elab "ovf_lin" : tactic => withMainContext do
  let mut done := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some p := ty.not? | continue
    let some (_, lhs, rhs) := p.eq? | continue
    unless rhs.isConstOf ``Bool.true do continue
    let lem? : Option Name :=
      if lhs.isAppOfArity ``BitVec.smulOverflow 3 then some ``BitVec.toInt_mul_of_not_smulOverflow
      else if lhs.isAppOfArity ``BitVec.ssubOverflow 3 then some ``BitVec.toInt_sub_of_not_ssubOverflow
      else if lhs.isAppOfArity ``BitVec.saddOverflow 3 then some ``BitVec.toInt_add_of_not_saddOverflow
      else none
    let some lem := lem? | continue
    let pf ← mkAppM lem #[.fvar d.fvarId]
    let g ← getMainGoal
    try
      let r ← g.rewrite (← g.getType) pf
      let g' ← g.replaceTargetEq r.eNew r.eqProof
      replaceMainGoal (g' :: r.mvarIds)
      done := true
    catch _ => pure ()
  unless done do throwError "ovf_lin: nothing to rewrite"
  evalTactic (← `(tactic| try simp only [BitVec.reduceToInt]))

/-- A step after the loop: `sym_step_loop`'s, where an undefined C side
closes at once and a test is refuted by the tests before it alone
(`split_contra`, `omega`), never by bit-blasting the context. -/
macro "slot_step" : tactic => `(tactic| first
    | ub_close
    | ovf_lin
    | ((casesm _ ∨ _) <;> (try casesm* _ ∧ _) <;> subst_vars)
    | sym_step_rg
    | sym_step_mem
    | (goal_has Aeneas.Std.uncurry
       simp only [Aeneas.Std.uncurry_apply_pair])
    | (split <;> (rename_i hsplit; (try simp only [equiv_nat, equiv_loop_nat, BitVec.ofNat_eq_ofNat,
          Aeneas.Std.U8.bv, Aeneas.Std.U16.bv, Aeneas.Std.U32.bv, Aeneas.Std.U64.bv,
          Aeneas.Std.Usize.bv, Aeneas.Std.I8.bv, Aeneas.Std.I16.bv, Aeneas.Std.I32.bv,
          Aeneas.Std.I64.bv] at hsplit); try subst_var_eq hsplit) <;>
        try (exfalso; first | split_contra | omega)))

/-- After the loop: the Rust values in the hypotheses as the tests read
them (`r_uval`), `xs` and the joint normal forms unfolded (`1 << n` by
`c_sshl_one`), the steps run, and each leaf closed. -/
syntax "slot_rest" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| slot_rest [$xs,*]) => `(tactic| (
      try simp only [Equiv.r_uval, Equiv.r_ival, Aeneas.Std.UScalarTy.numBits,
        Aeneas.Std.IScalarTy.numBits] at *
      try simp only [$xs,*]
      try simp only [Equiv.c_sshl_one]
      simp only [equiv_unfold, BitVec.shiftLeft_eq, BitVec.signExtend_eq, BitVec.ofNat_eq_ofNat,
        Aeneas.Std.U8.bv, Aeneas.Std.U16.bv, Aeneas.Std.U32.bv, Aeneas.Std.U64.bv,
        Aeneas.Std.Usize.bv, Aeneas.Std.I8.bv, Aeneas.Std.I16.bv, Aeneas.Std.I32.bv,
        Aeneas.Std.I64.bv]
      repeat' slot_step
      all_goals slot_at_leaf))

open Lean Elab Tactic Meta in
/-- The rest of a caller that passed its local copy of a `bstr` argument
to a callee whose theorem says where the view points (`ViewStays`), from
the callee's result on: where the result is not negative, the C side
copies the copy back through its out pointer and the port returns the
callee's slice; else both return the argument as it was. -/
elab "slot_copy_back" : tactic => withMainContext do
  -- The callee's facts whole: its result is taken apart first.
  let mut found : Option (Expr × Expr × Expr) := none
  -- The facts where a module the proof imports took them apart
  -- (`written_slot_facts`, `Equiv/LocalSlot.lean`): each by itself.
  let mut stays : Option Expr := none
  let mut inAt : Option (Expr × Expr) := none
  let mut res : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Equiv.ViewStays 3 then stays := some d.toExpr
    if ty.isAppOfArity ``Equiv.BstrIn 3 then inAt := some (d.toExpr, ty.getArg! 1)
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isFVar && rhs.isAppOfArity ``Equiv.i32 1 then res := some (rhs.getArg! 0)
    unless ty.isAppOfArity ``And 2 do continue
    let rest := ty.getArg! 1
    unless rest.isAppOfArity ``And 2 && (rest.getArg! 1).isAppOfArity ``Equiv.ViewStays 3 do
      continue
    let some (_, lhs, rhs) := (ty.getArg! 0).eq? | continue
    unless lhs.isAppOfArity ``Prod.fst 3 && rhs.isAppOfArity ``Equiv.i32 1 do continue
    found := some (d.toExpr, lhs.getArg! 2, rhs.getArg! 0)
  let (hyb, hys) := (mkIdent `hyb, mkIdent `hys)
  let r ← match found, stays, inAt, res with
    | some (h, y, r), _, _, _ =>
      unless y.isFVar do throwError "slot_copy_back: the callee's result is not a local"
      let hs ← Term.exprToSyntax h
      let ys ← Term.exprToSyntax y
      evalTactic (← `(tactic| (
        obtain ⟨hy1, $hyb, $hys⟩ := $hs
        rcases hy : $ys with ⟨y1, y2⟩
        subst hy
        try dsimp only at hy1
        try dsimp only at $hyb:ident
        subst hy1)))
      pure r
    | none, some s, some (b, _), some r =>
      let ss ← Term.exprToSyntax s
      let bs ← Term.exprToSyntax b
      evalTactic (← `(tactic| (
        have $hys := $ss
        have $hyb := $bs)))
      pure r
    | _, _, _, _ => throwError "slot_copy_back: no callee result that says `ViewStays`"
  let rs ← Term.exprToSyntax r
  evalTactic (← `(tactic| (
    by_cases hr : 0 ≤ Achates.SInt.toInt $rs
    · have hc : $rs ≥ 0 := hr
      have hrust : Equiv.i32 $rs ≥ 0#i32 := hr
      obtain ⟨v, hrun, hv, hov, hby⟩ := Equiv.BstrIn.loadAgg $hyb
      simp only [hc, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte, StateT.run_bind, hrun,
        Equiv.except_bind_ok]
      rw [Equiv.run_store_back (by assumption) (by assumption) hv.1]
      simp only [Aeneas.Std.uncurry_apply_pair, hrust, ↓reduceIte, Equiv.except_bind_ok,
        StateT.run_pure, Equiv.except_pure, Equiv.agree_ok_ok]
      exact ⟨Equiv.unchangedIn_copy_back (by assumption) (Equiv.BstrSlot.access (by assumption))
        hv.1, trivial, fun _ => by copy_back_fact $hys hv hov hby, fun _ => absurd hr (by omega)⟩
    · have hc : ¬ ($rs ≥ 0) := hr
      have hrust : ¬ (Equiv.i32 $rs ≥ 0#i32) := hr
      simp only [hc, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Aeneas.Std.uncurry_apply_pair, hrust, StateT.run_pure, Equiv.except_pure,
        Equiv.except_bind_ok, Equiv.agree_ok_ok]
      exact ⟨Equiv.unchanged_unchangedIn (Equiv.unchanged_drop_local (by assumption))
        (Equiv.unchangedIn_refl _ _), trivial, fun h => absurd h hr,
        fun _ => ⟨Equiv.unchanged_drop_local (by assumption), trivial⟩⟩)))

/-- A caller's leaf after a callee that moved the caller's local copy of a
`bstr` argument. -/
macro_rules
  | `(tactic| slot_leaf) => `(tactic| slot_copy_back)

/-- A callee's `bstr` through a pointer: the caller's local copy of its
`bstr` argument. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      target_is Equiv.BstrIn
      exact Equiv.BstrIn.push (by assumption) (by assumption) (by assumption) (by assumption)))
