import Equiv.Lemmas
import Equiv.Tables
import Equiv.Offsets
/-!
Tier 2 at offsets: the steps and leaf closers that use `Equiv.Offsets`, the
arithmetic closer, and the steps that merge branches. The scripts that list
these steps are in `Equiv/Tier2.lean`.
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

open Lean Meta Simp in
/-- `f (if c then a else b)` to `if c then f a else f b`, where `f` is a
function of that one value (a projection, a conversion, an extension): the
arithmetic of a value that a branch chose is then the arithmetic of each
choice. -/
simproc_decl Equiv.pushIte (_) := fun e => do
  if let .proj sn idx a := e then
    unless a.isAppOfArity ``ite 5 do return .continue
    let c := a.getArg! 1
    let x := a.getArg! 3
    let y := a.getArg! 4
    let ety ← inferType e
    let lvl ← getLevel ety
    let rhs := mkApp5 (mkConst ``ite [lvl]) ety c (a.getArg! 2) (.proj sn idx x) (.proj sn idx y)
    let f ← withLocalDeclD `t (a.getArg! 0) fun t => mkLambdaFVars #[t] (.proj sn idx t)
    let pf := mkApp7 (mkConst ``apply_ite [← getLevel (a.getArg! 0), lvl]) (a.getArg! 0) ety f c (a.getArg! 2) x y
    return .visit { expr := rhs, proof? := pf }
  unless e.isApp do return .continue
  if e.isAppOf ``ite || e.isAppOf ``dite then return .continue
  let args := e.getAppArgs
  let f := e.getAppFn
  unless f.isConst do return .continue
  let i := args.size - 1
  let a := args[i]!
  unless a.isAppOfArity ``ite 5 do return .continue
  let isVal (t : Expr) : Bool :=
    let h := t.getAppFn
    h.isConstOf ``BitVec || h.isConstOf ``Achates.SInt || h.isConstOf ``Achates.UInt ||
      h.isConstOf ``Aeneas.Std.IScalar || h.isConstOf ``Aeneas.Std.UScalar
  let ty := a.getArg! 0
  unless isVal (← whnfR ty) do return .continue
  for j in [0:i] do
    let t ← whnfR (← inferType args[j]!)
    if isVal t || t.isConstOf ``Int then return .continue
  let c := a.getArg! 1
  let x := a.getArg! 3
  let y := a.getArg! 4
  let ety ← inferType e
  let lvl ← getLevel ety
  let rhs := mkApp5 (mkConst ``ite [lvl]) ety c (a.getArg! 2) (mkAppN f (args.set! i x)) (mkAppN f (args.set! i y))
  let pf := mkApp7 (mkConst ``apply_ite [← getLevel ty, lvl]) ty ety (mkAppN f (args.extract 0 i)) c
    (a.getArg! 2) x y
  return .visit { expr := rhs, proof? := pf }

macro "off_simp" : tactic => `(tactic| 
  (try simp only [equiv_unfold, Achates.UInt.toInt, Achates.SInt.toInt, Achates.UInt.mk.injEq,
    Equiv.bv_eq_toNat, Aeneas.Std.core.num.Usize.wrapping_add, Aeneas.Std.UScalar.wrapping_add,
    List.length_drop, List.length_take, Aeneas.Std.Slice.length, Equiv.drop_val, Equiv.len_bv,
    Nat.cast_one, Int.mul_one, Aeneas.Std.Usize.bv,
    Equiv.trunc32_add_64, Equiv.trunc32_sext_64, Equiv.trunc32_ofNat_64, Equiv.trunc32_add_usize,
    Equiv.trunc32_sext_usize, Equiv.trunc32_ofNat_usize, Equiv.toNat_signExtend_32_64, Equiv.toNat_signExtend_32_usize, BitVec.sle_iff_toInt_le,
    BitVec.slt_iff_toInt_lt, Equiv.toInt_div8, Equiv.toInt_div16, Equiv.toInt_div32, Equiv.toInt_div64,
    bitvec_to_nat, decide_eq_true_eq, Nat.reducePow, Int.reducePow, Nat.reduceAdd, Nat.reduceSub,
    Nat.cast_ofNat, Nat.cast_zero, Int.reduceBmod, Nat.zero_div, Int.zero_mul, Int.sub_zero, Int.add_zero,
    Equiv.pushIte] at *))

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

open Lean Elab Tactic Meta in
/-- Names every `(a + b) % n` with a literal `n` in the goal and the
hypotheses, keeping only that it is below `n`: a sum that wrapped is then a
number of its own, the same one wherever both sides computed it. A
bit-vector difference, which reads as such a sum, is left as it is. Fails
when there is none. -/
elab "wrapped_sums" : tactic => withMainContext do
  let found ← IO.mkRef (#[] : Array Expr)
  let visit (e : Expr) : MetaM Unit :=
    Meta.forEachExpr e fun t => do
      if t.isAppOfArity ``HMod.hMod 6 && !t.hasLooseBVars then
        let x := t.getArg! 4
        let n := t.getArg! 5
        -- `x - y` on bit-vectors is the sum `2 ^ w - y + x`: a difference keeps its meaning.
        let isDiff (y : Expr) : Bool := y.isAppOfArity ``HSub.hSub 6 && (y.getArg! 4).isAppOfArity ``OfNat.ofNat 3
        if x.isAppOfArity ``HAdd.hAdd 6 && !isDiff (x.getArg! 4) && !isDiff (x.getArg! 5) &&
            (n.isAppOfArity ``OfNat.ofNat 3 || n.isRawNatLit) &&
            (t.getArg! 0).isConstOf ``Nat && !(← found.get).contains t then
          found.modify (·.push t)
  visit (← instantiateMVars (← getMainTarget))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    visit (← instantiateMVars d.type)
  let ts ← found.get
  if ts.isEmpty then throwError "wrapped_sums: no sum that wrapped"
  -- The larger terms first, so that a sum inside another is named with it.
  let ts := ts.qsort (fun a b => a.approxDepth > b.approxDepth)
  for t in ts do
    let tstx ← Term.exprToSyntax t
    let nstx ← Term.exprToSyntax (t.getArg! 5)
    try
      evalTactic (← `(tactic| (
        have h_wrap : $tstx < $nstx := Nat.mod_lt _ (by decide)
        generalize $tstx = r_wrap at *)))
    catch _ => pure ()

/-- Arithmetic side conditions about offsets and lengths: every bit-vector
term becomes a number with no case split (the sign bit of a signed value
or of a sign extension as a quotient), and `lia` decides; where a `usize`
is involved, at each of its two widths. -/
macro "off_arith" : tactic => `(tactic| (
  add_usize_bounds
  off_simp <;> usize_cases ((try wrapped_sums); lia)))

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

open Lean Elab Tactic Meta in
/-- Closes `a = a` where the two sides are written the same; nothing is
unfolded to find out. -/
elab "same_rfl" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Eq 3 && tgt.getArg! 1 == tgt.getArg! 2 do
    throwError "same_rfl: the sides are not written the same"
  (← getMainGoal).assign (← mkEqRefl (tgt.getArg! 1))
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is `Region _ _ ys` with `ys` written as an
application of the named function (`List.drop`, `List.take`): which lemma
gives the region is chosen on the syntax, since unifying a `take` with a
`drop` evaluates their numbers. -/
elab "region_of " n:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Equiv.Region 3 &&
      (tgt.getArg! 2).consumeMData.isAppOf (← realizeGlobalConstNoOverloadWithInfo n) do
    throwError "region_of: the bytes are not written that way"

syntax "leaf_view_core" : tactic

/-- `leaf_same` once the leaf is the relation of the two results. -/
macro "leaf_same_core" : tactic => `(tactic| (
      refine ⟨?u, ?sz, ?w, ?gp, ?gl, ?rg⟩
      case gp => with_reducible assumption
      case rg => each_region h => (with_reducible refine Equiv.region_frame h ?_; frame)
      case gl => with_reducible assumption
      case sz => with_reducible assumption
      first | unchanged_live | unchanged))

/-- Closes a leaf whose result is a `struct bstr` argument, returned as it
came: its members and its region are the hypotheses, in a memory that keeps
the caller's blocks. -/
macro "leaf_same" : tactic => `(tactic| (
      bstr_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
      leaf_same_core))

/-- Closes a leaf whose result is a `struct bstr` the C side built: its two
members read back, and its bytes are the part of an argument's region that
the Rust side returns. -/
macro "leaf_view" : tactic => `(tactic| (
      bstr_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
        Equiv.drop_val, Equiv.subslice_val]
      leaf_view_core))

/-- `leaf_view` once the leaf is the relation of the two results. -/
macro_rules | `(tactic| leaf_view_core) => `(tactic| (
      refine ⟨?_, ?_⟩
      on_goal 2 =>
        first
          | with_reducible refine Equiv.isBstr_app ?_ ?_
          | (with_reducible refine Equiv.isBstr_lit ?_ ?_ ?_
             · first | (simp only [Equiv.size_write, Array.size_replicate]; done) | assumption)
      on_goal 2 => first | same_rfl | off_arith
      on_goal 2 =>
        each_region h =>
            first
            | (with_reducible refine Equiv.region_frame h ?_
               frame)
            | (region_of List.drop
               with_reducible refine Equiv.region_frame (Equiv.region_at' h _ ?_ ?_) ?_
               · off_arith
               · off_arith
               · frame)
            | (region_of List.take
               with_reducible refine Equiv.region_frame (Equiv.region_sub h _ _ ?_ ?_) ?_
               · off_arith
               · off_arith
               · frame)
            | (with_reducible refine Equiv.region_frame (Equiv.region_nil h ?_ ?_ ?_) ?_
               · off_arith
               · off_arith
               · off_arith
               · frame)
      first | unchanged_live | unchanged))

open Lean Elab Tactic Meta in
/-- Succeeds when the goal says which block the result points into
(`SameBlock`). -/
elab "block_leaf" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.SameBlock)).isSome do
    throwError "block_leaf: the goal has no `SameBlock`"

/-- `SameBlock`: the result is an argument as it came, or a `struct bstr`
the C side built with a pointer into an argument's block. -/
macro "same_block" : tactic => `(tactic| first
      | (refine' Equiv.sameBlock_same ?hm ?ha ?hreg ?hr
         case hr => with_reducible assumption
         case ha => with_reducible assumption
         case hreg => with_reducible assumption
         case hm => simp only [List.mem_cons, eq_self, true_or, or_true])
      | (refine' Equiv.sameBlock_mk ?hm ?ha ?hr
         case hr =>
           first
             | (with_reducible exact Equiv.get_ptr_app _ _ _)
             | (with_reducible refine Equiv.get_ptr_lit ?_ _ _ _
                first | (simp only [Equiv.size_write, Array.size_replicate]; done) | assumption)
         case ha => with_reducible assumption
         case hm => simp only [List.mem_cons, eq_self, true_or, or_true]))

/-- Closes a leaf of a theorem stated for use as a step of a caller: what
`leaf_same` and `leaf_view` close, and that the result points into an
argument's block (`SameBlock`). -/
macro "leaf_any" : tactic => `(tactic| (
      block_leaf
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
        Equiv.drop_val, Equiv.subslice_val, and_assoc]
      refine Equiv.and_last ?_ ?blk
      case blk => same_block
      first | leaf_same_core | leaf_view_core))

/-! ## Branches that only assign a variable -/

open Lean Elab Tactic Meta in
elab "jp_hide" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let new ← Meta.transform tgt (pre := fun e => do
    match e with
    | .letE n t v b _ =>
      if v.isLambda then
        let k := Expr.lam n t b .default
        let e' ← mkAppM ``Equiv.JP #[v, k]
        return .visit e'
      else return .continue
    | _ => return .continue)
  replaceMainGoal [← g.replaceTargetDefEq new]

namespace Equiv.Merge
open Lean Elab Tactic Meta

/-- The step the C side of an `Agree` goal starts with. -/
def cHead (tgt : Expr) : Option Expr := do
  let tgt := tgt.consumeMData
  guard (tgt.isAppOfArity ``Equiv.Agree 5)
  let mut c := (tgt.getArg! 3).consumeMData
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := (c.getArg! 4).consumeMData
  return c

def rHead (tgt : Expr) : Option Expr := do
  let tgt := tgt.consumeMData
  guard (tgt.isAppOfArity ``Equiv.Agree 5)
  let mut c := (tgt.getArg! 4).consumeMData
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := (c.getArg! 4).consumeMData
    else if c.isAppOfArity ``Aeneas.Std.bind 4 then c := (c.getArg! 2).consumeMData
  return c

end Equiv.Merge

open Lean Elab Tactic Meta Equiv.Merge in
elab "jp_open" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some c := cHead tgt | throwError "jp_open: not an Agree goal"
  unless c.isAppOfArity ``StateT.run 5 do throwError "jp_open: no join point"
  let x := c.getArg! 3
  unless x.isAppOfArity ``Equiv.JP 4 do throwError "jp_open: no join point"
  let v := x.getArg! 2
  let (_, g') ← g.generalize #[{ expr := v, xName? := `jp, hName? := `hjp }]
  replaceMainGoal [g']
  evalTactic (← `(tactic| simp only [Equiv.JP]))

open Lean Elab Tactic Meta Equiv.Merge in
elab "jp_merge" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some c := cHead tgt | throwError "jp_merge: not an Agree goal"
  unless c.isAppOfArity ``ite 5 do throwError "jp_merge: no branch"
  let x := (c.getArg! 3).consumeMData
  let y := (c.getArg! 4).consumeMData
  unless x.isAppOfArity ``StateT.run 5 && y.isAppOfArity ``StateT.run 5 && x.getArg! 4 == y.getArg! 4 do
    throwError "jp_merge: the branches are not both at a join point in one memory"
  let fa := x.getArg! 3
  let fb := y.getArg! 3
  unless fa.getAppFn.isFVar && fa.getAppFn == fb.getAppFn && fa.getAppNumArgs == fb.getAppNumArgs do
    throwError "jp_merge: the branches are not at the same join point"
  let xs := fa.getAppArgs
  let ys := fb.getAppArgs
  let mut args := #[]
  for i in [0:xs.size] do
    if xs[i]! == ys[i]! then args := args.push xs[i]!
    else
      let ty ← inferType xs[i]!
      let lvl ← getLevel ty
      args := args.push (mkApp5 (mkConst ``ite [lvl]) ty (c.getArg! 1) (c.getArg! 2) xs[i]! ys[i]!)
  let merged := mkAppN x.getAppFn (x.getAppArgs.set! 3 (mkAppN fa.getAppFn args))
  let pf ← mkFreshExprSyntheticOpaqueMVar (← mkEq c merged)
  let saved ← getGoals
  setGoals [pf.mvarId!]
  let (pos, neg) ← pf.mvarId!.byCases (c.getArg! 1) `hc
  setGoals [pos.mvarId]
  evalTactic (← `(tactic| (rename_i hc; simp only [Equiv.ite_pos hc])))
  unless (← getGoals).isEmpty do throwError "jp_merge: the merge is not proved"
  setGoals [neg.mvarId]
  evalTactic (← `(tactic| (rename_i hc; simp only [Equiv.ite_neg hc])))
  unless (← getGoals).isEmpty do throwError "jp_merge: the merge is not proved"
  setGoals saved
  let r ← g.rewrite tgt pf
  let g' ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal (g' :: r.mvarIds)

open Lean Elab Tactic Meta Equiv.Merge in
elab "jp_close" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some c := cHead tgt | throwError "jp_close: not an Agree goal"
  unless c.isAppOfArity ``StateT.run 5 && (c.getArg! 3).getAppFn.isFVar do
    throwError "jp_close: not at a join point"
  let f := (c.getArg! 3).getAppFn
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Eq 3 && ty.getArg! 2 == f then
      let g' ← subst g d.fvarId
      replaceMainGoal [g']
      evalTactic (← `(tactic| beta_reduce))
      return
  throwError "jp_close: no definition of the join point"

open Lean Elab Tactic Meta Equiv.Merge in
/-- A case split on the branch the C side is at, or, when the C side has
returned, on the branch the Rust side is at. -/
elab "ctl_split" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some c := cHead tgt | throwError "ctl_split: not an Agree goal"
  let some r := rHead tgt | throwError "ctl_split: not an Agree goal"
  let cond ←
    if c.isAppOfArity ``ite 5 then pure (c.getArg! 1)
    else if (c.isAppOf ``Except.ok || c.isAppOf ``Pure.pure) && r.isAppOfArity ``ite 5 then pure (r.getArg! 1)
    else throwError "ctl_split: no branch to split on"
  let (pos, neg) ← g.byCases cond `hsplit
  replaceMainGoal [pos.mvarId, neg.mvarId]
  evalTactic (← `(tactic| all_goals (rename_i hsplit; first | simp only [Equiv.ite_pos hsplit] | simp only [Equiv.ite_neg hsplit])))

macro "sym_step_merge" : tactic => `(tactic| first
  | jp_open
  | jp_merge
  | jp_close
  | fail_if_no_progress simp only [Equiv.except_ite_ok, Equiv.result_ite_ok])

macro "sym_step_split" : tactic => `(tactic| (
  ctl_split <;> ((try simp only [equiv_nat] at hsplit); try subst_var_eq hsplit) <;>
    try (exfalso; first | omega | off_arith)))

macro "tier2j_intro" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
      cstr_intro
      try unfold Equiv.IsBstr at *
      try casesm* _ ∧ _, ∃ _, _
      add_len_bounds
      simp only [Aeneas.Std.Slice.length, Nat.reducePow] at *
      refine ⟨0, fun _ _ => ?_⟩
      simp -zeta only [StateT.run_bind, Equiv.except_bind_ok, Achates.Mem.storeAgg, $xs,*]
      jp_hide))

