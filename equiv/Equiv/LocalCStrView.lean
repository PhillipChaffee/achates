import Equiv.LocalCStr
import Equiv.LocalSlot
import Equiv.Measure
import Equiv.NullView
import Equiv.SlotView
import Equiv.Views

/-!
# A view of a view, left through a pointer

`bstrtoll` strips its argument (`bstr_lstrip`), reads a number off a copy
of what is left (`Equiv/LocalCStr.lean`), and leaves the rest (`bstr_cut`
of the stripped view) through its `rest` pointer. A caller that pops its
locals needs to know which block that rest lies in (`SlotView`,
`Equiv/SlotView.lean`): the block of `bstrtoll`'s own argument, by two
steps (`LocalCStr.sameBlock_trans`), where `SlotView`'s leaf looks for one
callee's fact.

`cstr_view_leaf` is that leaf. It is `view_store_leaf` with the two-step
facts of `Equiv/LocalCStr.lean` in place of `slot_bstr` and of the stored
view's own fact. It does not call `slot_bstr`: on the memory such a
function leaves (three locals pushed, one of them written by two stores)
the alternative of `Equiv/Views.lean` for a length stored alone unifies
without `with_reducible`, and runs out of the budget before it fails.

This module imports every module that adds a leaf for a statement with a
view's block, so that its leaf is tried before theirs in the files that
import it. It fails at once where the goal names no `SlotView`, or where
the facts are not two `SameBlock`s.
-/

namespace Equiv

/-- A `bstr` a callee returned of a view another callee returned, in a
memory that keeps the block of the first callee's argument. -/
macro "view_of_view" : tactic => `(tactic| (
    refine' Equiv.IsBstr.move_at (m := $(Lean.mkIdent `m))
      (Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption)) ?hr ?hargs
    case hr => assumption
    case hargs =>
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact ⟨_, _, _, by with_reducible assumption, by assumption,
        fun _ => by block_frame, fun _ => by block_frame⟩))

open Lean Elab Tactic Meta in
/-- The leaf of a function that stored, through a pointer of its caller's,
a view a callee returned of a view another callee returned, where the
statement says in which block that view lies, and the view it returned if
it returned one. -/
elab "cstr_view_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless (goal.find? (·.isConstOf ``Equiv.SlotView)).isSome do
      throwError "cstr_view_leaf: no `SlotView` in the goal"
    let mut blocks := 0
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).consumeMData.isAppOfArity ``Equiv.SameBlock 2 then
        blocks := blocks + 1
    unless blocks ≥ 2 do throwError "cstr_view_leaf: no view of a view"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "cstr_view_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "cstr_view_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 4 do throwError "cstr_view_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => slot_written
      case hrest =>
        intro hf
        repeat' (first
          | (target_is Equiv.BstrIn
             refine Equiv.BstrIn.frame ?_ hf
             refine Equiv.BstrIn.store ?ha ?hv ?hov
             case ha =>
               first
                 | exact Equiv.BstrIn.access (by assumption)
                 | exact Equiv.BstrSlot.access (by assumption)
             case hv => view_of_view
             case hov =>
               exact Equiv.OtherView.same (Equiv.LocalCStr.otherView_one (by assumption))
                 (Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption)))
          | (target_is Equiv.SlotView
             refine Equiv.SlotView.frame ?_ hf
             refine Equiv.SlotView.store ?_ (by assumption)
               (Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption))
             first
               | exact Equiv.BstrIn.access (by assumption)
               | exact Equiv.BstrSlot.access (by assumption))
          | (target_is Equiv.IsBstr; view_of_view)
          | (target_is Equiv.SameBlock
             exact Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption))
          | (target_is And; refine And.intro ?_ ?_)
          | rfl
          | decide))))

end Equiv

macro_rules | `(tactic| slot_leaf) => `(tactic| cstr_view_leaf)
