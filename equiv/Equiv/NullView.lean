import Equiv.SlotView
import Equiv.Measure
import Equiv.NullBstr
/-!
# A view that may be `(bstr){0}`, and a callee given NULL

`split_ext` returns a view of its argument or `(bstr){0}`
(`IsBstrOrNull`), and writes the 16 bytes `root` points to only where
`root` is not NULL. Its callers `mp_get_ext` and `mp_strip_ext` copy
their argument into a local, call it, and pop the local after. Such a
caller keeps the callee's result only if it does not point into the
local. The callee's theorem, as the caller states it again, says where it
points:

* `SameBlockOrNull args r` after `IsBstrOrNull m' r y`: a NULL `start`,
  or the block of one of the `bstr` arguments `args`.

A caller that passes NULL for the 16 bytes (`mp_get_ext`) states the
callee's theorem again without them: no `root`, no facts about it, and
`Unchanged` for the callee's frame (`unchanged_and_of_null`: `UnchangedIn`
of no bytes).

At the callee's leaves, `null_view_leaf` proves these facts (`same_block`
follows the chain of views back to the argument). At the caller's leaf,
`null_call_leaf` keeps the result past the pop (`IsBstrOrNull.move`). Both
are alternatives of `slot_leaf` that fail at once where the goal has none
of these facts.

The port passes `&path[..0]` where the C side passes NULL or `(bstr){0}`;
`ev_run` takes that step first (`index_to_zero`), so that the call after
it is the port's next step, which `ev_call` needs for a callee with a
loop.
-/
open Achates
namespace Equiv

/-- Where a `bstr` that may be `(bstr){0}` lies: a NULL `start`, or the
block of one of `args`. -/
def SameBlockOrNull (args : List Agg) (r : Agg) : Prop :=
  Agg.get Ptr r 0 = .ok .null ∨ SameBlock args r

/-- A view's `start` is not NULL: its bytes are a region of a block. -/
theorem IsBstr.not_null {m : Mem} {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m r y) (hn : Agg.get Ptr r 0 = .ok .null) : False := by
  obtain ⟨_, p, hp, _, b, o, blk, he, -⟩ := h
  rw [hn] at hp
  injection hp with hp
  subst hp
  cases he

/-- `IsBstr.move` for a result that may be `(bstr){0}`: a view of an
argument's block in a memory that keeps the caller's blocks, or
`(bstr){0}`, which no memory changes. -/
theorem IsBstrOrNull.move {m m1 m2 : Mem} {args : List Agg} {r : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hs : SameBlockOrNull args r) (hr : IsBstrOrNull m1 r y)
    (hargs : ∀ a ∈ args, ∃ b o s, Agg.get Ptr a 0 = .ok (.obj b o) ∧ Region m (.obj b o) s)
    (f1 : ∀ i, i < m.blocks.size → m1.blocks[i]? = m.blocks[i]?)
    (f2 : ∀ i, i < m.blocks.size → m2.blocks[i]? = m.blocks[i]?) : IsBstrOrNull m2 r y := by
  rcases hr with hr | hr
  · rcases hs with hn | hs
    · exact (hr.not_null hn).elim
    · exact .inl (IsBstr.move hs hr hargs f1 f2)
  · exact .inr hr

/-- `IsBstr.keep` for a result that may be `(bstr){0}`. -/
theorem IsBstrOrNull.keep {m m' : Mem} {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    {args : List Agg} (hr : IsBstrOrNull m r y) (hs : SameBlockOrNull args r)
    (hargs : ∀ a ∈ args, ∃ b o, Agg.get Ptr a 0 = .ok (.obj b o) ∧
      m'.blocks[b]? = m.blocks[b]?) : IsBstrOrNull m' r y := by
  rcases hr with hr | hr
  · rcases hs with hn | hs
    · exact (hr.not_null hn).elim
    · exact .inl (IsBstr.keep hr hs hargs)
  · exact .inr hr

/-- `SameBlock` of a `bstr` that starts where `a` starts is `SameBlock`
of `a`: a copy of an argument, as a callee was given it. -/
theorem SameBlock.congr {x a r : Agg} (h : SameBlock [x] r)
    (he : Agg.get Ptr x 0 = Agg.get Ptr a 0) : SameBlock [a] r := by
  obtain ⟨x', hm, b, o, o', hx, hr⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  exact ⟨a, List.mem_cons_self .., b, o, o', he.symm.trans hx, hr⟩

/-- A callee given NULL for the 16 bytes it may write leaves the caller's
memory as it was. -/
theorem unchanged_of_null {m m' : Mem} {n : Nat} (h : UnchangedIn m m' [(.null, n)]) :
    Unchanged m m' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi => ?_, h3⟩
  obtain ⟨blk', hb, he, hs, hd⟩ := h2 i hi
  have hdata : blk'.data = m.blocks[i].data := by
    apply Array.ext_getElem?
    intro j
    exact hd j (by simp [ApartAt])
  rw [hb, ← he, ← hdata]

/-- `unchanged_of_null`, for a statement that says more after it. -/
theorem unchanged_and_of_null {m m' : Mem} {n : Nat} {P : Prop}
    (h : UnchangedIn m m' [(.null, n)] ∧ P) : Unchanged m m' ∧ P :=
  ⟨unchanged_of_null h.1, h.2⟩

/-- The port's `&s[..0]`, which cannot fail. -/
theorem index_to_zero (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
      { «end» := 0#usize } =
      .ok (Aeneas.Std.Slice.from (s.val.slice 0 0) (by simp [List.slice])) := by
  simp [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]

end Equiv

open Lean Elab Tactic Meta in
/-- `SameBlock [a] r` for a view `r` a callee returned of a view of a view
of an argument `a` (`Equiv.Measure.blockChain`). -/
elab "same_block" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Equiv.SameBlock 2 do throwError "same_block: not a `SameBlock` goal"
  let some hs ← Equiv.Measure.blockChain (goal.getArg! 1) 4
    | throwError "same_block: no chain of blocks back to an argument"
  let hs ← Term.exprToSyntax hs
  evalTactic (← `(tactic| first
    | exact $hs
    | exact Equiv.SameBlock.congr $hs (by simp_all)))

open Lean Elab Tactic Meta in
/-- `measure_leaf` for a statement that also says where the views lie
(`SameBlockOrNull`), or whose 16 bytes the caller gave as NULL
(`Unchanged`, as `UnchangedIn` of NULL's no bytes). -/
elab "null_view_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless (goal.find? (·.isConstOf ``Equiv.SameBlockOrNull)).isSome do
      throwError "null_view_leaf: no `SameBlockOrNull` in the goal"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  evalTactic (← `(tactic| try refine Equiv.unchanged_and_of_null (n := 16) ?_))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "null_view_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "null_view_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 4 do throwError "null_view_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => measure_written
      case hrest =>
        intro hf
        repeat' (first
          | (target_is Equiv.BstrIn
             refine Equiv.BstrIn.frame ?_ hf
             first
               | assumption
               | (refine Equiv.BstrIn.store_lit ?ha ?hr ?hz ?hn ?hne
                  case ha => exact Equiv.BstrIn.access (by assumption)
                  case hr =>
                    simp only [Aeneas.Std.Slice.from_val]
                    exact Equiv.Loop.region_take (by assumption) _
                  case hz => measure_len
                  case hn => measure_len
                  case hne => assumption))
          | (target_is Equiv.IsBstrOrNull
             first
               | exact Or.inr (Equiv.nullBstr_mk (by
                   simp only [Aeneas.Std.Slice.from_val, List.take_zero]))
               | (refine Or.inl ?_
                  view_isbstr))
          | (target_is Equiv.SameBlockOrNull
             first
               | exact Or.inl rfl
               | (refine Or.inr ?_
                  same_block))
          | (target_is And
             refine And.intro ?_ ?_))
        done)))

/-- `ev_run`, with the port's `&s[..0]` taken first, so that a call
after it is the port's next step. -/
macro_rules
  | `(tactic| ev_run [$xs,*] $n) => `(tactic| focus (
      ev_intro [$xs,*]
      try simp only [Equiv.index_to_zero, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
      repeat' (ev_steps; first | ev_call $n | ev_split)
      all_goals try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))

macro_rules | `(tactic| slot_leaf) => `(tactic| null_view_leaf)

open Lean Elab Tactic Meta in
/-- The caller's leaf where it returns, after its pop, what a callee
returned that may be `(bstr){0}`: `IsBstrOrNull.move` by the callee's
`SameBlockOrNull`. Fails at once without them. -/
elab "null_call_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless (goal.find? (·.isConstOf ``Equiv.IsBstrOrNull)).isSome do
      throwError "null_call_leaf: no `IsBstrOrNull` in the goal"
    if (goal.find? (·.isConstOf ``Equiv.UnchangedIn)).isSome then
      throwError "null_call_leaf: a function that writes through a pointer"
    let mut has := false
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if (ty.find? (·.isConstOf ``Equiv.SameBlockOrNull)).isSome then has := true
    unless has do throwError "null_call_leaf: no callee's `SameBlockOrNull`"
  -- A pair the port's call returned, taken apart for its `let (a, b) := y`.
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``Prod 2 && (goal.find? (· == d.toExpr)).isSome then
        let gs ← (← getMainGoal).cases d.fvarId
        replaceMainGoal (gs.map (·.mvarId)).toList
        break
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
    (try simp only [Aeneas.Std.uncurry_apply_pair])
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
    casesm* _ ∧ _
    refine Equiv.and_of_left ?u ?b
    case u =>
      first
        | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
        | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
        | pop_frame
    case b =>
      intro hUf
      refine' Equiv.IsBstrOrNull.move (m := $(mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hs => assumption
      case hargs =>
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
      case f1 => loop_frame
      case f2 => exact Equiv.unchanged_frame hUf)))

macro_rules | `(tactic| slot_leaf) => `(tactic| null_call_leaf)

