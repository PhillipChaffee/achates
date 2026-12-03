import Equiv.Tactic
import Equiv.Libc
import Equiv.Port
import Equiv.Budget
import Equiv.CStr
import Misc
/-!
Tier 2: general lemmas, each proved once, and the tactic that uses them.
Also the one precondition that needs the emitted project: the static
objects.
-/
namespace Equiv

/-- `m'` holds every block of `m`, unchanged, and maybe more after them. -/
def Extends (m m' : Achates.Mem) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧ ∀ i (h : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]

/-- The memory starts with the static objects (string literals and
file-scope variables) as `Statics.init` leaves them; the emitted code
refers to them by their block numbers. -/
def StaticsReady (m : Achates.Mem) : Prop :=
  ∃ m0, Misc.Statics.init.run {} = .ok ((), m0) ∧ Extends m0 m

end Equiv

open Lean Elab Tactic Meta in
/-- Adds `s.val.length < 2 ^ 64` for every byte slice `s` in the context:
`omega` relates C `size_t` lengths to slice lengths only with it. -/
elab "add_len_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Aeneas.Std.Slice 1 then
      let pf ← mkAppM ``Equiv.length_lt #[d.toExpr]
      liftMetaTactic fun g => do
        let g ← g.assert `h_len (← inferType pf) pf
        let (_, g) ← g.intro1P
        return [g]

open Lean Elab Tactic Meta in
/-- Names the block and offset of one region whose pointer is a variable:
`Region m p bs` becomes `Region m (.obj b o) bs` everywhere, with fresh `b`
and `o`. Fails when every region's pointer is already an object pointer. -/
elab "obj_region" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isFVar then
      let pf ← mkAppM ``Equiv.region_obj #[d.toExpr]
      liftMetaTactic fun g => do
        let g ← g.assert `h_obj (← inferType pf) pf
        let (_, g) ← g.intro1P
        return [g]
      evalTactic (← `(tactic| obtain ⟨_, _, $(mkIdent `h_obj)⟩ := $(mkIdent `h_obj)))
      evalTactic (← `(tactic| subst $(mkIdent `h_obj):ident))
      return
  throwError "obj_region: no region with a variable pointer"

open Lean Elab Tactic Meta in
/-- Substitutes the hypothesis `h` when it equates two variables, as a case
split on `Ptr.eq` leaves `b = b'` for two blocks; anything else stays. -/
elab "subst_var_eq " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  if let some (_, a, b) := ty.eq? then
    if a.isFVar && b.isFVar then
      liftMetaTactic fun g => do return [(← substCore g d.fvarId (symm := true)).2]

/-- The caller's blocks are kept by the pushes and the changes to later
blocks that made the current memory (`Equiv.CStr.Kept`), one lemma for each. -/
macro "frame_kept" : tactic => `(tactic| (
  refine Equiv.CStr.kept_frame ?_
  try dsimp only
  repeat' (first
    | (with_reducible apply Equiv.CStr.kept_push)
    | ((with_reducible apply Equiv.CStr.kept_modify); on_goal 2 => omega)
    | (with_reducible exact Equiv.CStr.kept_refl _))
  done))

macro "frame" : tactic => `(tactic| first | frame_kept | (intro i hi; simp (disch := first | omega | (simp only [Array.size_push, Array.size_modify]; omega)) only [Array.getElem?_modify, Equiv.ite_of_not, Option.some.injEq, Array.getElem?_eq_getElem, Array.getElem_push_lt, Array.getElem_modify]))

macro "len_omega" : tactic => `(tactic| ((try simp only [Aeneas.Std.Slice.length] at *) <;> omega))

/-- An equality of blocks or offsets, from the hypotheses a case split on
`Ptr.eq` leaves (`b = b'`, or `(o == o') = true` in any of its forms). -/
macro "place" : tactic => `(tactic| first
  | rfl
  | assumption
  | omega
  | (simp only [Bool.not_eq_false, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
      Decidable.not_not] at *; first | assumption | omega))

open Lean Elab Tactic Meta in
/-- What two regions of the caller's memory say about each other's bytes,
added as hypotheses: at the same place and of the same length, they hold
the same bytes (`region_same`); of the same length, one at the end of its
block, both are empty (`region_end_or`). -/
elab "region_facts" : tactic => withMainContext do
  let regions ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty ← instantiateMVars d.type
    return if ty.isAppOfArity ``Equiv.Region 3 then acc.push d.toExpr else acc
  for i in [0:regions.size] do
    for j in [i+1:regions.size] do
      let a ← Term.exprToSyntax regions[i]!
      let b ← Term.exprToSyntax regions[j]!
      evalTactic (← `(tactic| try have := Equiv.region_same' $a $b (by place) (by place) (by len_omega)))
      evalTactic (← `(tactic| try have := Equiv.region_end_or $a $b (by len_omega) (by assumption)))
      evalTactic (← `(tactic| try have := Equiv.region_end_or $b $a (by len_omega) (by assumption)))

macro "unchanged" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_⟩
  · simp only [Array.size_modify, Array.size_push]; omega
  · intro i hi
    simp (disch := first | omega | (simp only [Array.size_push, Array.size_modify]; omega)) only
      [Array.getElem?_modify, Equiv.ite_of_not, Array.getElem?_push_lt, Array.getElem_push_lt,
        Array.getElem_modify]
  · intro i hi hk
    simp only [Array.size_modify, Array.size_push] at hi
    simp only [Array.getElem_modify]
    split_ifs <;> simp_all [Equiv.kill] <;> omega))

/-- `unchanged` in one pass over the final memory, with one lemma for each
push, store and `kill` (`Equiv.CStr.Fr`); its cost does not grow with what
the stores wrote. -/
macro "unchanged_live" : tactic => `(tactic| (
  apply Equiv.CStr.unchanged_of_fr
  · try dsimp only
    repeat' (first
      | (with_reducible apply Equiv.CStr.fr_push)
      | ((with_reducible apply Equiv.CStr.fr_kill); on_goal 2 => omega)
      | ((with_reducible apply Equiv.CStr.fr_modify)
         on_goal 2 => omega
         on_goal 2 => (intro _; rfl))
      | (with_reducible exact Equiv.CStr.fr_refl _))
  · try simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_add]
    first | rfl | decide))

/-- One step of symbolic execution of the C side's memory operations on
the caller's memory extended by the call's locals, or of the Rust side's
library calls, or one case split whose infeasible branch is dropped. -/
macro "sym_step_mem" : tactic => `(tactic| first
    | (rw [Equiv.s_alloca]; on_goal 2 => (simp only [Achates.Mem.allocLimit]; decide))
    | (rw [Equiv.s_storeBytes]; on_goal 2 => (simp only [equiv_mem, *] <;> omega))
    | (rw [Equiv.s_add]; on_goal 2 => (simp only [equiv_mem, *] <;> omega))
    | (rw [Equiv.s_load]; on_goal 2 => (simp only [equiv_mem, *] <;> omega))
    | (rw [Equiv.write_fresh']; on_goal 2 => assumption)
    | (rw [Equiv.s_loadAgg]; on_goal 2 => (simp only [equiv_mem, *] <;> omega))
    | (rw [Equiv.extract_all]; on_goal 2 => assumption)
    | fail_if_no_progress simp only [StateT.run_bind, StateT.run_pure, Equiv.except_bind_ok,
        Array.size_push, equiv_mem, Equiv.run_ite, Equiv.uofNat_bne_zero,
        Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
        Aeneas.Std.lift, Aeneas.Std.core.cmp.impls.OrdUsize.min, *]
    | (split <;> (rename_i hsplit; (try simp only [equiv_nat] at hsplit); try subst_var_eq hsplit) <;>
        try (exfalso; omega)))

/-- One use of `Ptr.eq`: on the pointers of two regions of the caller's
memory, whose blocks are named first, or on two pointers into live blocks
of the current memory, such as the call's locals. -/
macro "sym_step_eq" : tactic => `(tactic| first
    | ((repeat obj_region)
       rw [Equiv.s_eq_frame ?ra ?rb ?f]
       case ra => assumption
       case rb => assumption
       case f => frame
       rw [Equiv.eq_cases])
    | (rw [Equiv.s_eq]
       on_goal 2 => (simp only [equiv_mem, *] <;> omega)
       on_goal 2 => (simp only [equiv_mem, *] <;> omega)
       rw [Equiv.eq_cases]))

/-- One use of the `memcmp` lemmas: the C model's over two regions, the
port's over two slices. -/
macro "sym_step_memcmp" : tactic => `(tactic| first
    | (rw [Equiv.run_memcmp (Equiv.region_frame ?ra ?fa) (Equiv.region_frame ?rb ?fb)]
       case ra => assumption
       case rb => assumption
       case fa => frame
       case fb => frame
       case hna => len_omega
       case hnb => len_omega
       case hn => len_omega)
    | (rw [Equiv.memcmp_ok]
       case hna => (simp only [equiv_nat] at *; omega)
       case hnb => (simp only [equiv_nat] at *; omega)))

/-- A bound on an offset into a region or on a slice index: sizes and
literals of both sides as natural numbers, then `omega`. -/
macro "byte_omega" : tactic => `(tactic| ((try simp only [equiv_nat] at *) <;> omega))

/-- Writes a constant offset into a region and a constant slice index as
numbers, so that both sides name the same element. -/
macro "byte_norm" : tactic => `(tactic| try simp only [
    Equiv.r_ulit_val, Equiv.int_add_sub_cancel, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    Int.mul_one, Int.zero_mul, Int.add_zero, Int.sub_self, Int.reduceToNat, Int.toNat_zero,
    Int.reduceMul, Int.reduceAdd])

/-- One read of a byte of a caller's region: `p + i` on the region's
pointer or the load of the `unsigned char` or `char` there, in the memory
the call extended, or the port's index into the slice. -/
macro "sym_step_byte" : tactic => `(tactic| first
    | ((repeat obj_region)
       rw [Equiv.s_add_frame ?r ?f]
       case r => assumption
       case f => frame
       case hk => ((try simp only [equiv_nat]); rfl)
       case h0 => byte_omega
       case hn => byte_omega
       byte_norm)
    | (rw [Equiv.s_load_u8_frame ?r ?f]
       case r => assumption
       case f => frame
       case h0 => byte_omega
       case h1 => byte_omega
       byte_norm)
    | (rw [Equiv.s_load_i8_frame ?r ?f]
       case r => assumption
       case f => frame
       case h0 => byte_omega
       case h1 => byte_omega
       byte_norm)
    | (rw [Equiv.index_ok]
       case h => byte_omega
       byte_norm))

open Lean Elab Tactic Meta in
/-- The last step of symbolic execution, reached on a goal when no other
step applies to it: nothing is left to run on a leaf, and there this step
fails like any step that does not apply. When an operation of either side
is still unrun (no rule applies to it, or the rule's side condition could
not be shown) the whole proof stops here with an error that names the
operation. The error is tagged as running out of budget is, because that
is what would follow, hundreds of seconds later, in the leaf closer; and
so that no enclosing `first`, `try` or `repeat'` goes on past it. A goal
whose hypotheses `omega` refutes is left for the leaf closer. -/
elab "sym_stuck_abort" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "sym_stuck_abort: not an agreement"
  let c := t.getArg! 3
  let r := t.getArg! 4
  let op (x : Expr) : Expr :=
    if (x.isAppOf ``liftM || x.isAppOf ``monadLift || x.isAppOf ``MonadLift.monadLift) &&
        x.getAppNumArgs > 0 then x.appArg!.getAppFn else x.getAppFn
  let rustDone (x : Expr) : Bool :=
    match x.getAppFn with
    | .const n _ => n == ``Aeneas.Std.Result.ok || n == ``Aeneas.Std.Result.fail ||
        n == ``Aeneas.Std.Result.div || n == ``ite || n == ``dite || n == ``Bind.bind ||
        n == ``Pure.pure
    | _ => true
  let stuck : Option MessageData ←
    if let some e := c.find? (·.isAppOfArity ``StateT.run 5) then
      pure (some m!"`{op (e.getArg! 3)}` on the C side")
    else if let some e := r.find? (fun e => e.isAppOfArity ``Bind.bind 6 && !rustDone (e.getArg! 4)) then
      pure (some m!"`{op (e.getArg! 4)}` on the Rust side")
    else if !rustDone r && !(← isMatcherApp r) then
      pure (some m!"`{op r}` on the Rust side")
    else pure none
  let some what := stuck | throwError "sym_stuck_abort: a leaf"
  let refuted ← observing? do
    let gs ← Tactic.run g (withoutRecover (evalTactic (← `(tactic| (exfalso; first | omega | byte_omega)))))
    unless gs.isEmpty do throwError "open"
  if refuted.isSome then throwError "sym_stuck_abort: a refutable goal"
  throw <| Exception.error (← getRef) <| .tagged `runtime.maxHeartbeats
    m!"tier 2: symbolic execution stopped at {what}: no rule applies to it, or its rule's side \
      condition could not be shown{indentD (← Meta.ppGoal g)}"

/-- A leaf where both sides returned a truth value: the C side's `int`
tested against 0 and the port's `bool` say the same of the same bytes. -/
macro "leaf_bool" : tactic => `(tactic| (
      simp only [Equiv.c_truth_ne_zero]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor <;> intro _ <;> (try simp only [equiv_nat] at *) <;> bvk))
/-- One use of the `strlen` lemma: the C model's at a C string of the
caller's memory (`cstr_intro` gave its content). -/
macro "sym_step_cstr" : tactic => `(tactic| (
    rw [Equiv.run_strlen (Equiv.nulAt_frame ?hn ?f)]
    case hn => assumption
    case f => frame))

/-- A `bstr` result the C side built in a local from the pointer and the
length of a region of the caller's memory. -/
macro "bstr_result" : tactic => `(tactic| (
    refine Equiv.CStr.isBstr_mk (Equiv.region_frame (m := ?m0) ?r ?f)
    case r => assumption
    case f => frame))

/-- Closes the leaves symbolic execution leaves: both sides returned, or
both stopped. `rfl` is tried at reducible transparency only: at default
transparency it starts evaluating the `memcmp` results of a leaf that the
region facts and `simp_all` close. -/
macro "leaf_close" : tactic => `(tactic| (
      all_goals try region_facts
      all_goals simp only [Equiv.agree_ok_ok, Equiv.agree_ok_fail, Equiv.agree_err_ok,
        Equiv.agree_err_fail, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok, Equiv.Stop, Equiv.Undefined]
      all_goals try refine ⟨?_, ?_⟩
      all_goals try unchanged_live
      all_goals try unchanged
      all_goals try bstr_result
      all_goals try simp only [Aeneas.Std.Slice.len_val, Equiv.len_bv, Aeneas.Std.Slice.length,
        Aeneas.Std.UScalar.val] at *
      all_goals try simp only [equiv_unfold]
      all_goals try (with_reducible rfl)
      all_goals try (simp_all [Equiv.firstDiff_self_bv]; done)
      all_goals try bvk
      all_goals try leaf_bool))

/-- What tier 2 does first: take the representation hypotheses apart, add
the length bounds, take fuel 0 and unfold both sides. -/
macro "tier2_intro" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
      cstr_intro
      try unfold Equiv.IsBstr at *
      try casesm* _ ∧ _, ∃ _, _
      add_len_bounds
      simp only [Aeneas.Std.Slice.length, Nat.reducePow] at *
      refine ⟨0, fun _ _ => ?_⟩
      simp only [StateT.run_bind, Equiv.except_bind_ok, Achates.Mem.storeAgg, $xs,*]))

/-- Tier 2: symbolic execution of the C side's locals and loads through the
`Equiv.Mem` lemmas, of pointer equality through `s_eq_frame` and `s_eq`
(a case for each answer, the layout's included), and of `memcmp` on both
sides through the `memcmp` lemmas. Loop-free C only (fuel bound 0). -/
syntax "equiv_tier2" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_tier2 [$xs,*]) => `(tactic| (
      tier2_intro [$xs,*]
      repeat' (first | sym_step_memcmp | sym_step_cstr | sym_step_eq | sym_step_byte | sym_step_mem | sym_stuck_abort)
      leaf_close))
