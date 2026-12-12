import Equiv.Views
import Equiv.NullBstr

open Achates
namespace Equiv

open Aeneas.Std in
/-- The port's count-down search (`memrchr_loop`) finds a position below
the count it starts from. -/
theorem memrchr_loop_lt (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    ∀ (i p : Aeneas.Std.Usize), rmpv_misc.clib.memrchr_loop s c i = .ok (some p) → p.val < i.val := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro p hp
    rw [rmpv_misc.clib.memrchr_loop.eq_1] at hp
    split at hp
    · obtain ⟨i1, hi1, hp⟩ := bind_eq_ok hp
      have hv : i1.val + 1 = i.val := by
        have h' := Aeneas.Std.UScalar.sub_equiv i 1#usize
        rw [hi1, Result.match.ok] at h'
        have : (1#usize : Usize).val = 1 := rfl
        omega
      obtain ⟨i2, -, hp⟩ := bind_eq_ok hp
      split at hp
      · simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at hp
        subst hp
        omega
      · have := ih i1.val (by scalar_tac) i1 rfl p hp
        omega
    · simp at hp

open Aeneas.Std in
/-- The port's `bstrrchr` returns less than the length it searched: `-1`,
or a position below it (its cast to `i32` can only make it smaller). -/
theorem bstrrchr_lt {s : Aeneas.Std.Slice Aeneas.Std.U8} {c p : Aeneas.Std.I32} (h : rmpv_misc.bstr.bstrrchr s c = .ok p) :
    p.val < s.length := by
  unfold rmpv_misc.bstr.bstrrchr at h
  simp only [Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Aeneas.Std.lift] at h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
    rw [this]
    omega
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
      rw [this]
      omega
    · rename_i pos
      simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have hlt := memrchr_loop_lt s _ _ _ ho
      simp only [Aeneas.Std.Slice.len_val] at hlt
      rw [UScalar.hcast_val_eq, Int.bmod_def]
      simp only [IScalarTy.numBits, Nat.reducePow, Nat.cast_ofNat]
      split <;> omega
/-- A view in the block of a view of `args` is in a block of `args`. -/
theorem SameBlock.trans {args : List Agg} {x r : Agg} (h1 : SameBlock [x] r)
    (h2 : SameBlock args x) : SameBlock args r := by
  obtain ⟨a, ha, b, o, o', h1a, h1r⟩ := h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  obtain ⟨c, hc, b2, o2, o2', h2c, h2x⟩ := h2
  rw [h2x] at h1a
  injection h1a with h
  injection h with hb ho
  subst hb
  exact ⟨c, hc, b2, o2, o', h2c, h1r⟩

/-- Two starts of one `bstr` value are one pointer. -/
theorem start_eq {v : Agg} {b b' : Nat} {o o' : Int} (h : Agg.get Ptr v 0 = .ok (.obj b o))
    (h' : Agg.get Ptr v 0 = .ok (.obj b' o')) : b = b' ∧ o = o' := by
  rw [h] at h'
  injection h' with h'
  injection h' with h1 h2
  exact ⟨h1, h2⟩

end Equiv

open Lean Elab Tactic Meta in
/-- The start of the `bstr` value `v` as a hypothesis
`Agg.get Ptr v 0 = .ok (.obj b o)`, if there is one. -/
def Equiv.Measure.startOf (v : Expr) : TacticM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOfArity ``Achates.Agg.get 4 && rhs.isAppOfArity ``Except.ok 3 do continue
    unless (rhs.getArg! 2).isAppOfArity ``Achates.Ptr.obj 2 do continue
    unless (lhs.getArg! 0).isConstOf ``Achates.Ptr do continue
    if ← withNewMCtxDepth (isDefEq (lhs.getArg! 2) v) then return some d.toExpr
  return none

open Lean Elab Tactic Meta in
/-- Opens a relation that says where a view lies, `TailFrom a s r y j`,
whose `s` the facts at hand show shorter than 2^31 bytes, and whose `a`
has a known start: `r`'s start, in that block and `k` bytes on (`htl_r`),
`y` as `s` without its first `k` bytes (`htl_y`, and its length,
`htl_len`), and `k = j` where `j` is a position in `s` (`htl_j`). Once for
each `r`; the relation stays, for the leaves. -/
elab "tail_open" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.TailFrom 5 do continue
    let a := ty.getArg! 0
    let r := ty.getArg! 2
    if (← Equiv.Measure.startOf r).isSome then continue
    let some ha ← Equiv.Measure.startOf a | continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      let ha ← Term.exprToSyntax ha
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        obtain ⟨b, o, k, htl_a, htl_r, htl_y, htl_j⟩ := $h (by
          simp only [Aeneas.Std.Slice.length] at *
          omega)
        obtain ⟨hb, ho⟩ := Equiv.start_eq htl_a $ha
        subst hb ho
        clear htl_a
        have htl_len := (congrArg List.length htl_y).symm
        simp only [List.length_drop] at htl_len)))
      return
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  throwError "tail_open: no relation of a view to open"

open Lean Elab Tactic Meta in
/-- For a hypothesis `bstrrchr s c = .ok p` of the port's, the fact that
`p` is below `s`'s length (`bstrrchr_lt`), once. -/
elab "rrchr_fact" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, _) := ty.eq? | continue
    unless lhs.isAppOfArity ``rmpv_misc.bstr.bstrrchr 2 do continue
    let fact ← inferType (← mkAppM ``Equiv.bstrrchr_lt #[d.toExpr])
    let mut known := false
    for d' in ← getLCtx do
      if (← instantiateMVars d'.type).consumeMData == fact then known := true
    if known then continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| have hrrchr := Equiv.bstrrchr_lt $h))
    return
  throwError "rrchr_fact: no new result of `bstrrchr`"

macro_rules | `(tactic| call_facts) => `(tactic| rrchr_fact)
macro_rules | `(tactic| call_facts) => `(tactic| tail_open)

/-- A `bstr` a callee returned in the block of a view another callee
returned of an argument (`SameBlock.trans`), passed to a callee. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m))
        (Equiv.SameBlock.trans (by assumption) (by assumption)) ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hargs =>
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
      case f1 => loop_frame
      case f2 => loop_frame))

/-- `(bstr){0}`'s `len`, zeroed: a store of 8 zero bytes. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (
      goal_has Achates.Mem.zero
      simp only [Achates.Mem.zero, Achates.Mem.fill]))

/-- `ev_run`, with a store into the memory a callee left made under the
fuel bound (`store_under`), so that a callee with a loop after it fixes
the bound. -/
syntax "ev_run_store" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| ev_run_store [$xs,*] $n) => `(tactic| (
      ev_intro [$xs,*]
      repeat (ev_steps; first | ev_call $n | ((repeat call_facts); store_under))
      try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))
