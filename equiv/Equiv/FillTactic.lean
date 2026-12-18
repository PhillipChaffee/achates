import Equiv.Fill
import Equiv.LoopTactic
import Equiv.BstrRef
import Equiv.OrNull
/-!
The tactics of the template of a loop that decodes pairs of bytes of a
`bstr` into a talloc array allocated before it (`bstr_decode_hex`,
`src/equiv/sides/fill.rs`), over the lemmas of `Equiv/Fill.lean`:

* `fill_start`: the C side's steps up to the loop (its locals, the copy
  of the argument, the count `hex.len / 2` and the allocation), and the
  port's `Vec::with_capacity`;
* `fill_pass`: a pass of the loop, to its leaves: the next pass with a
  byte stored and pushed (`fill_leaf_yield`), the end of the loop
  (`fill_leaf_done`), a byte that is not a hex digit, where the C side
  frees the array (`fill_leaf_free`), and the undefined ones;
* `fill_begin`, `fill_fuel`, `fill_after`: the invariant at the start, the
  fuel, and the code after the loop on both of its ways out.

Only the theorems of the template import this module.
-/

set_option linter.unusedTactic false

/-- A side goal of a step on one of the loop's own blocks. -/
macro "fill_side" : tactic => `(tactic| (
    simp only [Equiv.AccessOk, Equiv.AddOk, Equiv.fillMem_hex, Equiv.fillMem_arr', Equiv.fillMem_arr rfl,
      Equiv.size_uint, Equiv.align_uint, Equiv.size_sint, Equiv.align_sint, Equiv.size_ptr,
      Equiv.align_ptr, Nat.reduceDiv]
    try simp (disch := omega) only [Equiv.fillBytes_size, Equiv.fill_toInt_ofNat]
    simp only [true_and, and_true, Nat.cast_ofNat, Bool.false_eq_true, false_implies, implies_true, *]
    first | done | omega | (simp <;> omega)))

/-- One step of a pass on the loop's own blocks. -/
macro "fill_step" : tactic => `(tactic| first
  | (rw [Equiv.Loop.u_add ?hU ?ha]
     case hU => unchanged_from_start
     case ha => fill_side)
  | (rw [Equiv.Loop.u_load ?hU ?ha]
     case hU => unchanged_from_start
     case ha => fill_side)
  | (rw [Equiv.Loop.u_loadAgg ?hU ?ha]
     case hU => unchanged_from_start
     case ha => fill_side)
  | fail_if_no_progress simp only [StateT.run_bind, StateT.run_pure, Equiv.except_bind_ok,
      Equiv.except_pure, Equiv.fillMem_blockOf_hex, Equiv.Loop.decode_ptr_at0,
      Equiv.Loop.decode_u64_at8, Equiv.Loop.aggEta, Nat.cast_ofNat, Int.zero_add, Int.reduceToNat,
      Nat.reduceAdd, Nat.reduceDiv, Equiv.size_uint, Equiv.size_ptr, Equiv.size_sint, Int.reduceAdd,
      Int.reduceMul,
      Int.mul_one, Nat.cast_one, *])

/-- A callee's `bstr`: the one the C side keeps in its local. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      target_is Equiv.IsBstr
      exact Equiv.fill_isBstr (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)))

/-- Arithmetic of the loop's positions and counts. -/
macro "fill_arith" : tactic => `(tactic| (
  try simp only [Equiv.fillPushed_val, List.length_append, List.length_singleton,
    Aeneas.Std.Slice.length, Equiv.allocBound, Equiv.fill_i32_two] at *
  try simp (disch := omega) only [Equiv.fill_toInt_ofNat, Int.zero_add, Int.mul_one,
    Int.one_mul] at *
  all_goals omega))

/-- The count, the shift and the push of a pass that decodes a byte. -/
macro "fill_arith_step" : tactic => `(tactic| first
  | (rw [Equiv.fill_sadd _ ?h]; case h => fill_arith)
  | rw [Equiv.fill_toInt_four, Equiv.fill_c_sshl]
  | (rw [Equiv.fill_rshl]; simp only [Aeneas.Std.bind_ok])
  | (rw [Equiv.fill_push_rw ?h]; case h => fill_arith))

/-- The leaf of a pass on which the C side is undefined. -/
macro "fill_leaf_undef" : tactic => `(tactic| (
  (with_reducible refine Equiv.pass_undef ?_); simp only [Equiv.Undefined]))

/-- The leaf of a pass that met a byte that is not a hex digit: the C side
freed the array and returns false, the port `none`. -/
macro "fill_leaf_free" : tactic => `(tactic| (
  refine Equiv.pass_done (Or.inr ⟨?flA, ?flV, rfl, ?flC, ?flU⟩)
  case flU => assumption
  case flC => rfl))

/-- The leaf of a pass that decoded a byte: the invariant again, two bytes
on, with the byte stored and pushed. -/
macro "fill_leaf_yield" : tactic => `(tactic| (
  (with_reducible refine Equiv.pass_yield2 _ _ ?flInv ?flMu)
  on_goal 1 => (apply Exists.intro; apply Exists.intro; refine ⟨?flU, ?flSz, ?flP, ?flL, ?flR, ?flC, ?flN⟩)
  case flU => (simp only [Equiv.fillPushed_val]; assumption)
  case flSz => assumption
  case flP => assumption
  case flL => assumption
  case flR => assumption
  case flC => simp only [Equiv.fillPushed_val, List.length_append, List.length_singleton,
    Nat.cast_add, Nat.cast_one]
  case flN => fill_arith
  case flMu => fill_arith))

/-- The leaf of the pass that finds fewer than two bytes left: the C side
leaves the loop with the array as filled, the port returns the vector. -/
macro "fill_leaf_done" : tactic => `(tactic| (
  refine Equiv.pass_done (Or.inl ⟨?flA, _, rfl, rfl, ?flU, ?flN⟩)
  case flU => assumption
  case flN => fill_arith))

open Lean Elab Tactic in
/-- Runs the tactic with elaboration errors raised, not logged: a `by` in a
term that fails makes the tactic fail, so `first` tries the next. -/
elab "fill_strict " t:tactic : tactic => Term.withoutErrToSorry (evalTactic t)

open Lean Elab Tactic Meta in
/-- The C side's first effect in a `Pass` or `Agree` goal. -/
def Equiv.fillHead (t : Expr) : Expr := Id.run do
  let t := t.consumeMData
  let mut c := t
  if t.isAppOfArity ``Equiv.Agree 5 then c := t.getArg! 3
  if t.isAppOfArity ``Equiv.Pass 10 then c := t.getArg! 8
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  return c

open Lean Elab Tactic Meta in
/-- A store of the C side into the copy of its argument or into the array,
and the C side's `ta_free` of the array: the step, with the memory after it
named and `Unchanged` from the loop's. -/
elab "fill_store" : tactic => withMainContext do
  let d := Equiv.fillHead (← instantiateMVars (← getMainTarget))
  unless d.isAppOfArity ``StateT.run 5 do throwError "fill_store: no run"
  let act := (d.getArg! 3).consumeMData
  let M ← Term.exprToSyntax (d.getArg! 4)
  if act.isAppOfArity ``Achates.Talloc.ta_free 1 then
    evalTactic (← `(tactic| (
      fill_strict obtain ⟨m'', hrun, hU''⟩ := Equiv.fill_free (m' := $M) (by assumption) (by assumption)
        (Equiv.parentOf_lt (by assumption))
      rw [hrun]
      simp only [Equiv.except_bind_ok])))
    return
  unless act.isAppOfArity ``Achates.Mem.storeBytes 3 do throwError "fill_store: not a store"
  let p := (act.getArg! 0).consumeMData
  let bsE := (act.getArg! 1).consumeMData
  let al ← Term.exprToSyntax (act.getArg! 2)
  if bsE.isAppOfArity ``Achates.CVal.encode 3 && p.isAppOfArity ``Achates.Ptr.obj 2 then
    let x ← Term.exprToSyntax (bsE.getArg! 2)
    let b ← Term.exprToSyntax (p.getArg! 0)
    let o ← Term.exprToSyntax (p.getArg! 1)
    evalTactic (← `(tactic| (
      fill_strict obtain ⟨m'', hrun, hU''⟩ := Equiv.fill_store_arr' (m' := $M) (b := $b) (o := $o) (x := $x)
        (al := $al) (by assumption) rfl (by fill_arith) (by fill_arith) (by decide)
      rw [hrun]
      simp only [Equiv.except_bind_ok])))
    return
  let bs ← Term.exprToSyntax bsE
  evalTactic (← `(tactic| (
    fill_strict obtain ⟨m'', hrun, hU''⟩ := Equiv.fill_store_hex' (bs := $bs) (m' := $M) (by assumption)
      (by assumption) (by assumption)
    rw [hrun]
    simp only [Equiv.except_bind_ok])))

open Lean Elab Tactic Meta in
/-- What `bstr_splice(hex, 2, hex.len)`'s theorem gives, in the loop's
memory: the next `bstr` is two bytes on in the same block. Takes the facts
the call's step left, once. -/
elab "fill_splice" : tactic => withMainContext do
  let mut found : Option LocalDecl := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 && (t.getArg! 0).isAppOfArity ``Equiv.IsBstr 3 then
      let r := t.getArg! 1
      if r.isAppOfArity ``And 2 && (r.getArg! 0).isAppOfArity ``Equiv.SameBlock 2 then
        found := some d
  let some d := found | throwError "fill_splice: no facts of bstr_splice"
  let h ← Term.exprToSyntax (mkFVar d.fvarId)
  evalTactic (← `(tactic| (
    obtain ⟨hi, -, ht⟩ := $h
    fill_strict obtain ⟨ht16, htP, htL, htR, hty⟩ := Equiv.fill_next (by assumption)
      (Equiv.region_lt (by assumption)) (by assumption) (by fill_arith) (by fill_arith)
      (by fill_arith) hi (ht rfl))))
  withMainContext do
    if (← getLCtx).contains d.fvarId then
      replaceMainGoal [← (← getMainGoal).clear d.fvarId]

/-- The C side's steps up to the loop: its two locals, the copy of the
`bstr` argument, the count `hex.len / 2`, the allocation under the parent
and its source line; and the port's `hex.len() / 2` and
`Vec::with_capacity`. -/
macro "fill_start" : tactic => `(tactic| (
  rw [Equiv.s_alloca]; on_goal 2 => (simp only [Achates.Mem.allocLimit]; decide)
  simp only [StateT.run_bind, Equiv.except_bind_ok]
  rw [Equiv.s_alloca]; on_goal 2 => (simp only [Achates.Mem.allocLimit]; decide)
  simp only [StateT.run_bind, Equiv.except_bind_ok]
  rw [Equiv.s_storeBytes]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega)
  simp only [StateT.run_bind, Equiv.except_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Equiv.s_add]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega)
  simp only [StateT.run_bind, Equiv.except_bind_ok]
  rw [Equiv.s_load]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega)
  simp only [StateT.run_bind, StateT.run_pure, Equiv.except_bind_ok,
    Array.size_push, equiv_mem, equiv_loop, Equiv.run_ite, Equiv.uofNat_bne_zero,
    Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
    Aeneas.Std.lift, Equiv.except_pure, Equiv.Loop.decode_ptr_at0, Equiv.Loop.decode_u64_at8,
    Equiv.except_ite_bind, Equiv.result_ite_bind, Int.add_assoc,
    Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index, *]
  rw [Equiv.udiv_ofNat _ _ (by alloc_omega) (by rw [Equiv.toU64_two]; decide), Equiv.toU64_two]
  simp only [Equiv.except_bind_ok, StateT.run_bind]
  rw [Equiv.run_ta_calc_array_size_one]
  simp only [Equiv.except_bind_ok, StateT.run_bind]
  rw [Equiv.run_ta_alloc_size (Equiv.tallocParent_frame ?hc ?fc) _ ?hs]
  case hc => assumption
  case fc => frame
  case hs => alloc_omega
  simp only [Equiv.except_bind_ok, StateT.run_bind]
  rw [Equiv.run_ta_dbg_set_loc (Equiv.tallocParent_obj ?hb ?hl ?hk)]
  case hb => (simp only [Array.size_modify, Array.size_push]; omega)
  case hl => alloc_block
  case hk => alloc_block
  simp only [Equiv.except_bind_ok, StateT.run_bind, Equiv.fill_obj_bne_null, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, StateT.run_pure, Equiv.except_pure]
  rw [Equiv.fill_rudiv _ _ (by first | decide | (rw [show (2#usize).bv.toNat = 2 from Aeneas.Std.UScalar.ofNatCore_val_eq _]; decide) | simp)]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.alloc.vec.Vec.with_capacity]
  simp (disch := alloc_omega) only [Equiv.uofNat_toNat_lt]))

/-- A pass of the loop, from the invariant to its leaves: `eq` unfolds the
port's loop once, and `h` is the hypothesis that the argument is short. -/
syntax "fill_pass " term:max term:max : tactic
macro_rules
  | `(tactic| fill_pass $eq $h) => `(tactic| (
      intro cst m1 s hinv
      have hsmall := Equiv.fill_small $h
      obtain ⟨r_hex, r_arr⟩ := s
      simp only [Equiv.FillInv] at hinv
      obtain ⟨a, o, hU, ha16, haP, haL, hreg, hcst, hlen⟩ := hinv
      subst hcst
      rw [$eq:term]
      simp only [StateT.run_bind, Equiv.except_bind_ok]
      repeat fill_step
      have hregm1 := Equiv.fill_region hU hreg
      split <;> (rename_i hsplit; (try simp only [equiv_nat, equiv_loop_nat] at hsplit))
      all_goals try rw [Nat.mod_eq_of_lt (by omega)] at hsplit
      all_goals repeat' (first | fill_leaf_done | fill_leaf_free | fill_leaf_yield | fill_leaf_undef | fill_splice | fill_store | fill_arith_step | fill_step | sym_step_loop)))

/-- The invariant where the loop starts: the copy of the argument, the
empty array, a count of 0. -/
macro "fill_begin" : tactic => `(tactic| (
  exact ⟨_, _, Equiv.fill_init, by assumption, by assumption, by assumption, by assumption,
    by first | rfl | decide | simp, by simp⟩))

/-- The fuel: one pass for each byte of the argument, and one more. -/
macro "fill_fuel" : tactic => `(tactic| (dsimp only; omega))

/-- The code after the loop, on its two ways out. Where the port has the
vector, the C side builds `(bstr){arr, len}` in its local, copies it
through the out pointer and returns true; where the port has `none`, the
C side freed the array and returns false. Either way it pops its locals.
`h` is the hypothesis that the argument is short. -/
syntax "fill_after " term:max : tactic
macro_rules
  | `(tactic| fill_after $h) => `(tactic| (
      intro cst m' y hpost
      rcases hpost with ⟨a1, v, hy, hc0, hU, hn⟩ | ⟨a1, v, hy, hc, hU⟩
      · subst hy hc0
        dsimp only
        rw [Equiv.fillMem_out] at hU
        have hsmall := Equiv.fill_small $h
        have hv31 : (↑v : List Aeneas.Std.U8).length < 2 ^ 31 := by omega
        obtain ⟨m1, h1, hU1⟩ := Equiv.fill_store_out_clear hU (by simp)
        simp only [StateT.run_bind, h1, Equiv.except_bind_ok, Array.size_push]
        obtain ⟨m2, h2, hU2⟩ := Equiv.fill_store_out_ptr hU1 (by simp [Equiv.Loop.size_write])
        rw [h2]; simp only [Equiv.except_bind_ok]
        rw [Equiv.fill_add_out hU2 (by simp [Equiv.Loop.size_write])]
        simp only [Equiv.except_bind_ok]
        rw [Equiv.fill_toU_ofNat _ hv31]
        obtain ⟨m3, h3, hU3⟩ := Equiv.fill_store_out_len hU2 (by simp [Equiv.Loop.size_write])
          (↑v : List Aeneas.Std.U8).length
        rw [h3]; simp only [Equiv.except_bind_ok]
        rw [Equiv.fill_load_out hU3 (by simp [Equiv.Loop.size_write])]
        simp only [Equiv.except_bind_ok]
        obtain ⟨M', h4, hG, hB⟩ := Equiv.fill_out_done hU3 (by assumption) (by omega)
        rw [h4]
        simp only [Equiv.except_bind_ok, StateT.run_pure, Equiv.except_pure]
        exact Or.inl ⟨_, _, rfl, _, rfl, by simp only [Equiv.orNull_some]; exact ⟨by decide, hG, hB⟩⟩
      · subst hy
        dsimp only
        rw [hc]
        simp only [StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
        exact Or.inl ⟨_, _, rfl, _, rfl, by
          simp only [Equiv.orNull_none, true_and]; exact Equiv.fill_freed_final hU⟩))
