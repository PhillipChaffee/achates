import Equiv.Struct
import Equiv.Tables
/-!
The struct tier, where the C side writes a member of the struct itself:
what the other members point to, and a string literal the written member
now points to, are as they were.

* `to_vec_u8`: the port's `to_vec` of bytes is a vector of the same bytes
  (a `u8` clones to itself), so that a member the port sets to the copy of
  a literal (`s->demuxer = "edl"`) is a value of the Rust side.
* `own_close`: a region a member points to, after writes to the struct's
  own bytes. The statement says each such region lies outside the struct
  (`Own_<tag>`, where the struct is given back); that fact is unfolded
  only here, at the pointer the member holds, so that it never reaches the
  `omega` calls of the tier as a disjunction to split.
* `static_close`: a string literal after the writes. A defined write
  reaches no block `Statics.init` leaves read-only (`ne_of_readonly`), and
  the literal's bytes are what `init` stores (`static_region`).

Both close what `region_frame` and `optregion_frame` leave (`struct_close`).
-/

namespace Equiv
open Achates

/-- The port's clone of a list of bytes: the same bytes. -/
theorem list_clone_u8 (l : List Aeneas.Std.U8) :
    Aeneas.Std.List.clone (Aeneas.Std.liftFun1 Aeneas.Std.core.clone.impls.CloneU8.clone) l =
      Aeneas.Std.Result.ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [Aeneas.Std.List.clone, Aeneas.Std.List.mapM_with_length] at ih ⊢
    simp [ih, Aeneas.Std.liftFun1, pure]

/-- `<[u8]>::to_vec`: a vector of the slice's bytes. -/
@[equiv_unfold] theorem to_vec_u8 (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.alloc.slice.Slice.to_vec Aeneas.Std.core.clone.CloneU8 s =
      Aeneas.Std.Result.ok ⟨s⟩ := by
  simp [Aeneas.Std.alloc.slice.Slice.to_vec, Aeneas.Std.Slice.clone, list_clone_u8]

/-- A block that `init` leaves read-only (a string literal) is no block a
defined write reaches. -/
theorem ne_of_readonly {m0 m : Mem} {b k : Nat} {o : Int} {n al : Nat} {d al' kd par dt}
    (hk : m0.blocks[k]? = some ⟨d, al', true, true, kd, par, dt⟩) (hx : Extends m0 m)
    (ha : AccessOk m b o n al true) : b ≠ k := by
  rintro rfl
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hm : m.blocks[b]? = some ⟨d, al', true, true, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hk, Array.getElem?_eq_getElem hlt]
  unfold AccessOk at ha
  rw [hm] at ha
  exact absurd (ha.2.2.2.1 rfl) (by simp)

/-- `ApartAt` for some of the `n0` bytes at `p` and some of the `k` bytes
at `o0`: the `n` first, and the `k'` from `o` on. -/
theorem apartAt_within {p : Ptr} {n n0 : Nat} {b : Nat} {o0 o : Int} {k k' : Nat}
    (h : ApartAt p n0 (.obj b o0) k) (hn : n ≤ n0) (h0 : o0 ≤ o) (h1 : o + k' ≤ o0 + k) :
    ApartAt p n (.obj b o) k' := by
  cases p <;> simp only [ApartAt] at h ⊢
  omega

/-- A C string that is not NULL: its bytes and a NUL. -/
theorem optRegion_some {m : Mem} {q : Ptr} {s : List Aeneas.Std.U8}
    (h : Region m q (s ++ [⟨0⟩])) : OptRegion m q (some s) := h

/-- The conjuncts of a proof of `A ∧ B ∧ ..`, each with its type. -/
partial def andParts (pf ty : Lean.Expr) : Lean.MetaM (Array (Lean.Expr × Lean.Expr)) := do
  if ty.isAppOfArity ``And 2 then
    let l ← andParts (← Lean.Meta.mkAppM ``And.left #[pf]) (ty.getArg! 0)
    let r ← andParts (← Lean.Meta.mkAppM ``And.right #[pf]) (ty.getArg! 1)
    return l ++ r
  return #[(pf, ty)]

end Equiv

open Lean Elab Tactic Meta in
/-- Each hypothesis `Own_<tag> m p v` of the statement, unfolded in this
goal alone into its `FieldApart` facts, then taken at the pointer each
member holds (`field_aparts`): what each region a member points to keeps
apart from the struct, as `ApartAt`. Fails when there is no such
hypothesis. -/
elab "own_facts" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut found := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some c := ty.getAppFn.constName? | continue
    unless c.getString!.startsWith "Own_" do continue
    let some body ← unfoldDefinition? ty | continue
    for (pf, t) in ← Equiv.andParts d.toExpr body do
      let (_, g') ← (← g.assert `hown t pf).intro1P
      g := g'
    found := true
  unless found do throwError "own_facts: no `Own_` hypothesis"
  replaceMainGoal [g]
  evalTactic (← `(tactic| field_aparts))

open Lean Elab Tactic Meta in
/-- `ApartAt q n (.obj b o) k'` from a hypothesis `ApartAt q n0 (.obj b o0) k`
whose `n0` bytes hold the `n` and whose `k` bytes hold the `k'`
(`apartAt_within`): each hypothesis is tried, the lengths and offsets left
to `apart_arith`. -/
elab "apart_within" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).isAppOfArity ``Equiv.ApartAt 4 do continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      focus do
        evalTactic (← `(tactic| (refine Equiv.apartAt_within $h ?_ ?_ ?_ <;> apart_arith)))
        unless (← getGoals).isEmpty do throwError "apart_within: side goals left"
      return
    catch _ => saved.restore
  throwError "apart_within: no `ApartAt` hypothesis holds the goal's bytes"

/-- A region a member points to, after the writes to the struct's own
bytes (and blocks pushed and ended): each write is apart from it, as the
member's `Own_<tag>` fact gives (`own_facts`, `apart_within`). -/
macro "own_close" : tactic => `(tactic| (
  own_facts
  repeat (first
    | (refine Equiv.optRegion_wr ?_ ?_; rotate_left; apart_within)
    | (refine Equiv.region_wr_apart ?_ ?_; rotate_left; apart_within)
    | refine Equiv.optRegion_push _ ?_
    | refine Equiv.region_push _ ?_)
  assumption))

/-- `ApartAt` of a block `Statics.init` leaves read-only and a write the C
side made: a defined write (`AccessOk .. true`, a hypothesis) reaches no
such block. -/
macro "static_apart" : tactic => do
  -- The statement's own hypothesis, by its name: not one of this macro.
  let h := Lean.mkIdent `h_statics
  `(tactic| (
    obtain ⟨m0, h0, hx⟩ := $h
    exact Or.inl (Ne.symm (Equiv.ne_of_readonly (Equiv.Eff.init (by eff_run) h0) hx
      (by assumption)))))

/-- A string literal a member points to after the writes: its bytes are
what `Statics.init` stores, in a block no write reaches. -/
macro "static_close" : tactic => do
  let h := Lean.mkIdent `h_statics
  `(tactic| (
    try refine Equiv.optRegion_some ?_
    repeat (first
      | refine Equiv.region_wr_apart ?_ (by static_apart)
      | refine Equiv.region_push _ ?_)
    static_region $h))

macro_rules | `(tactic| struct_close) => `(tactic| static_close)
macro_rules | `(tactic| struct_close) => `(tactic| own_close)
