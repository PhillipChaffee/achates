import Equiv.Lemmas
import Equiv.Tables
import Equiv.Offsets
/-!
Tier 2 at offsets: the steps and leaf closers that use `Equiv.Offsets`, and
the tier-2 script with them added.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lean Elab Tactic Meta in
/-- Adds `s.val.length < 2 ^ System.Platform.numBits` for every byte slice
`s` in the context: the bound a `usize` computation on lengths needs at
either width. -/
elab "add_usize_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Aeneas.Std.Slice 1 then
      let pf ← mkAppM ``Equiv.length_lt_usize #[d.toExpr]
      liftMetaTactic fun g => do
        let g ← g.assert `h_ulen (← inferType pf) pf
        let (_, g) ← g.intro1P
        return [g]

macro "off_simp" : tactic => `(tactic| 
  (try simp only [equiv_unfold, Achates.UInt.toInt, Achates.SInt.toInt, Achates.UInt.mk.injEq,
    Equiv.bv_eq_toNat, Aeneas.Std.core.num.Usize.wrapping_add, Aeneas.Std.UScalar.wrapping_add,
    List.length_drop, List.length_take, Aeneas.Std.Slice.length, Equiv.drop_val, Equiv.len_bv,
    Nat.cast_one, Int.mul_one, Aeneas.Std.Usize.bv,
    Equiv.trunc32_add_64, Equiv.trunc32_sext_64, Equiv.trunc32_ofNat_64, Equiv.trunc32_add_usize,
    Equiv.trunc32_sext_usize, Equiv.trunc32_ofNat_usize, Equiv.toNat_signExtend_32_64, Equiv.toNat_signExtend_32_usize, BitVec.sle_iff_toInt_le,
    BitVec.slt_iff_toInt_lt, Equiv.toInt_div8, Equiv.toInt_div16, Equiv.toInt_div32, Equiv.toInt_div64,
    bitvec_to_nat, decide_eq_true_eq, Nat.reducePow, Int.reducePow, Nat.reduceAdd, Nat.reduceSub,
    Nat.cast_ofNat, Nat.cast_zero, Int.reduceBmod, Nat.zero_div, Int.zero_mul, Int.sub_zero, Int.add_zero] at *))

open Lean Elab Tactic Meta in
/-- `usize_cases t`: runs `t`, at each width of `usize` when the goal or a
hypothesis mentions that width. -/
elab "usize_cases " t:tacticSeq : tactic => withMainContext do
  let has (e : Expr) : Bool := (e.find? fun x => x.isConstOf ``System.Platform.numBits).isSome
  let mut found := has (← instantiateMVars (← getMainTarget))
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if has (← instantiateMVars d.type) then found := true
  if found then
    evalTactic (← `(tactic| (rcases System.Platform.numBits_eq with hnb | hnb <;>
      simp only [hnb, Nat.reducePow, Int.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat] at * <;> ($t))))
  else
    evalTactic t

/-- Arithmetic side conditions about offsets and lengths: every bit-vector
term becomes a number with no case split (the sign bit of a signed value
or of a sign extension as a quotient), and `lia` decides; where a `usize`
is involved, at each of its two widths. -/
macro "off_arith" : tactic => `(tactic| (
  add_usize_bounds
  off_simp <;> usize_cases lia))

open Lean Elab Tactic Meta in
/-- Runs `t h` for each region hypothesis `h` until one succeeds. -/
elab "each_region " h:ident " => " t:tacticSeq : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Region 3 then
      let s ← saveState
      try
        let hv ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| (have $h := $hv; ($t); all_goals try clear $h)))
        return
      catch _ => s.restore
  throwError "each_region: no region hypothesis fits"

open Lean Elab Tactic Meta in
/-- Names every offset `k` of a `List.drop k _` in the goal that is not a
variable, and identifies those that `off_arith` proves equal: the two sides
compute the same offset by different arithmetic. -/
elab "off_canon" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let found ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr tgt fun e => do
    if e.isAppOfArity ``List.drop 3 then
      let k := e.getArg! 1
      if !k.isFVar && !k.hasLooseBVars && !k.isRawNatLit && !(← found.get).contains k then
        found.modify (·.push k)
  let ks ← found.get
  if ks.isEmpty then throwError "off_canon: no offset to name"
  let mut names : Array Name := #[]
  let mut idx := 0
  for k in ks do
    let kn := Name.mkSimple s!"k_off{idx}"
    let hn := Name.mkSimple s!"hk_off{idx}"
    idx := idx + 1
    let kstx ← Term.exprToSyntax k
    try
      evalTactic (← `(tactic| generalize $(mkIdent hn):ident : $kstx = $(mkIdent kn):ident at *))
      names := names.push kn
    catch _ => pure ()
  let mut dead : Array Name := #[]
  for i in [0:names.size] do
    if dead.contains names[i]! then continue
    for j in [i+1:names.size] do
      if dead.contains names[j]! then continue
      let a := mkIdent names[i]!
      let b := mkIdent names[j]!
      let s ← saveState
      try
        evalTactic (← `(tactic| (have h_off_eq : $a = $b := by off_arith)))
        evalTactic (← `(tactic| subst h_off_eq))
        dead := dead.push names[j]!
      catch _ => s.restore

open Lean Elab Tactic Meta in
/-- Succeeds when the operation the C side runs next is one of those named.
The test is on the syntax: the first `_.run _` of the C side, the way
`sym_stuck_abort` names what is stuck. A step with this guard costs one
pass over the goal where it does not apply. -/
elab "c_at " ns:(ppSpace colGt ident)+ : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Equiv.Agree 5 do throwError "c_at: not an Agree goal"
  let some e := (tgt.getArg! 3).find? (·.isAppOfArity ``StateT.run 5)
    | throwError "c_at: the C side has nothing to run"
  let x := e.getArg! 3
  let op := if (x.isAppOf ``liftM || x.isAppOf ``monadLift || x.isAppOf ``MonadLift.monadLift) &&
      x.getAppNumArgs > 0 then x.appArg!.getAppFn else x.getAppFn
  let some n := op.constName? | throwError "c_at: the C side is not at a named operation"
  for i in ns do
    if (← realizeGlobalConstNoOverloadWithInfo i) == n then return
  throwError "c_at: the C side is at another operation"

/-- One step of the C side at an offset into a region, or in a block the
call wrote to in parts: pointer arithmetic inside a region, `memcmp` on part
of a region, a store of one member, and the accesses after it. Each rule is
tried only where the C side is at its operation. -/
macro "sym_step_off" : tactic => `(tactic| first
    | (c_at Achates.Ptr.add Achates.Ptr.sub
       first
       | ((repeat obj_region)
          each_region h =>
            first
            | (rw [Equiv.s_add_in h ?f ?h0 ?hn]
               case f => frame
               case h0 => off_arith
               case hn => off_arith)
            | (rw [Equiv.s_sub_in h ?f ?h0 ?hn]
               case f => frame
               case h0 => off_arith
               case hn => off_arith))
       | ((repeat obj_region)
          each_region h => (rw [Equiv.s_add_any h ?f]; case f => frame))
       | (rw [Equiv.s_add]
          on_goal 2 => first
            | (simp only [equiv_mem, *] <;> omega)
            | (simp only [equiv_mem, Equiv.size_write, *] <;> omega)))
    | (c_at Achates.Libc.memcmp
       rw [Equiv.run_memcmp (Equiv.region_frame ?ra ?fa) (Equiv.region_frame ?rb ?fb)]
       case ra => first | assumption | (each_region h => (refine Equiv.region_at h ?_ ?_ <;> off_arith))
       case rb => first | assumption | (each_region h => (refine Equiv.region_at h ?_ ?_ <;> off_arith))
       case fa => frame
       case fb => frame
       case hna => off_arith
       case hnb => off_arith
       case hn => off_arith)
    | (c_at Achates.Mem.storeBytes
       rw [Equiv.s_storeBytes]
       on_goal 2 => first
         | (simp only [equiv_mem, *] <;> omega)
         | (simp only [equiv_mem, Equiv.size_write, *] <;> omega))
    | (c_at Achates.Mem.load
       rw [Equiv.s_load]
       on_goal 2 => first
         | (simp only [equiv_mem, *] <;> omega)
         | (simp only [equiv_mem, Equiv.size_write, *] <;> omega))
    | (c_at Achates.Mem.loadAgg
       rw [Equiv.s_loadAgg]
       on_goal 2 => first
         | (simp only [equiv_mem, *] <;> omega)
         | (simp only [equiv_mem, Equiv.size_write, *] <;> omega))
    | (rw [Equiv.extract_all]
       on_goal 2 => (simp only [Equiv.size_write, Array.size_replicate, *]; done))
    | (c_at Achates.SInt.sub; rw [Equiv.s_ssub])
    | (c_at Achates.SInt.add; rw [Equiv.s_sadd])
    | (c_at Achates.Mem.store Achates.Mem.undefine Achates.Mem.fill
       fail_if_no_progress simp only [Equiv.store_ptr, Equiv.store_uint, Equiv.store_sint,
        Achates.Mem.undefine, Achates.Mem.fill]))

/-- One step of the Rust side at an offset into a slice: a `usize`
subtraction that does not wrap, `&s[i..]` in range, the port's `memcmp` on
the result. -/
macro "sym_step_slice" : tactic => `(tactic| first
    | (rw [Equiv.memcmp_ok]
       case hna => off_arith
       case hnb => off_arith)
    | (rw [Equiv.usub_ok]; on_goal 2 => off_arith)
    | (rw [Equiv.index_from_ok]; on_goal 2 => off_arith)
    | (rw [Equiv.index_range_ok]
       case h1 => off_arith
       case h2 => off_arith)
    | fail_if_no_progress simp only [Equiv.index_from, Equiv.r_usub, Equiv.r_uadd, Equiv.result_ite_bind])

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is an `Agree` whose C side has returned: it is
written as `Except.ok _` or `pure _`, with nothing left to run. -/
elab "c_returned" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Equiv.Agree 5 do throwError "c_returned: not an Agree goal"
  let c := (tgt.getArg! 3).consumeMData
  unless c.isAppOf ``Except.ok || c.isAppOf ``Pure.pure do
    throwError "c_returned: the C side has steps left"

open Lean Elab Tactic Meta in
/-- Closes a goal whose C side has stopped at undefined behaviour: it is
written as `Except.error (Err.ub _)`. The test is on the syntax, so that a
C side with steps left is not evaluated to find out. -/
elab "sym_step_ub" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Equiv.Agree 5 do throwError "sym_step_ub: not an Agree goal"
  let c := (tgt.getArg! 3).consumeMData
  if (c.find? (fun e => e.isAppOfArity ``Bind.bind 6 && (e.getArg! 4).isAppOfArity ``Except.error 3)).isSome then
    evalTactic (← `(tactic| simp only [Equiv.except_bind_error]))
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let c := (tgt.getArg! 3).consumeMData
  unless c.isAppOfArity ``Except.error 3 && (c.getArg! 2).consumeMData.isAppOfArity ``Achates.Err.ub 1 do
    throwError "sym_step_ub: the C side has not stopped at undefined behaviour"
  evalTactic (← `(tactic| exact Equiv.agree_ub _ _ _))

/-- A case split of the Rust side once the C side has returned, dropping
each branch whose path condition contradicts the C side's. -/
macro "sym_step_prune" : tactic => `(tactic| (
    c_returned
    split <;> (rename_i hsplit; (try simp only [equiv_nat] at hsplit); try subst_var_eq hsplit) <;>
      try (exfalso; first | omega | off_arith)))

open Lean Elab Tactic Meta in
/-- Succeeds when the goal relates a `struct bstr` result to a slice: it
asks for a region. On any other leaf the two closers below are not tried. -/
elab "bstr_leaf" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.Region)).isSome do
    throwError "bstr_leaf: the result is not a view of bytes"

/-- Closes a leaf whose result is a `struct bstr` argument, returned as it
came: its members and its region are the hypotheses, in a memory that keeps
the caller's blocks. -/
macro "leaf_same" : tactic => `(tactic| (
      bstr_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
      refine ⟨?_, ?_, _, ?_, ?_, Equiv.region_frame ?_ ?_⟩
      on_goal 2 => assumption
      on_goal 2 => assumption
      on_goal 2 => assumption
      on_goal 2 => assumption
      on_goal 2 => frame
      first | unchanged_live | unchanged))

/-- Closes a leaf whose result is a `struct bstr` the C side built: its two
members read back, and its bytes are the part of an argument's region that
the Rust side returns. -/
macro "leaf_view" : tactic => `(tactic| (
      bstr_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
        Equiv.drop_val, Equiv.subslice_val]
      refine ⟨?_, ?_⟩
      on_goal 2 =>
        first
          | with_reducible refine Equiv.isBstr_app ?_ ?_
          | (with_reducible refine Equiv.isBstr_lit ?_ ?_ ?_
             · first | (simp only [Equiv.size_write, Array.size_replicate]; done) | assumption)
      on_goal 2 => first | (with_reducible rfl) | off_arith
      on_goal 2 =>
        each_region h =>
            first
            | (with_reducible refine Equiv.region_frame h ?_
               frame)
            | (refine Equiv.region_frame (Equiv.region_at' h _ ?_ ?_) ?_
               · off_arith
               · off_arith
               · frame)
            | (refine Equiv.region_frame (Equiv.region_sub h _ _ ?_ ?_) ?_
               · off_arith
               · off_arith
               · frame)
            | (refine Equiv.region_frame (Equiv.region_nil h ?_ ?_ ?_) ?_
               · off_arith
               · off_arith
               · off_arith
               · frame)
      first | unchanged_live | unchanged))
