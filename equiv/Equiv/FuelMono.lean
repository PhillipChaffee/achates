import Equiv.LoopFrame

/-!
# More fuel runs the same

The fuel of a C function bounds each of its loops (`Achates.Fuel.loop`).
A run that does not use the fuel up does the same with more fuel. A
caller that calls a function with a loop and then another needs this of
the first: the bound of the second callee depends on what the first
left, and that must be the same at every fuel above the first callee's
bound (`ev_bind_mono`). Without it, `ev_bind_fuel` fixes the caller's
fuel at the first such call, and no bound is left for the second.

The fact depends on each function's definition, so `fuel_mono` proves
it for one function, from its body: each step either does not mention
the fuel, or binds such steps, or is a loop over the fuel whose body is
such a step, or is a call of a function whose body is.
-/

namespace Equiv
open Achates

/-- `x` runs as `y` does, or runs out of fuel. -/
def FuelLe {α : Type} (x y : M α) : Prop :=
  ∀ m, x.run m = .error .outOfFuel ∨ x.run m = y.run m

/-- With one more fuel, `c` runs the same, where it did not run out. -/
def FuelMono {α : Type} (c : Nat → M α) : Prop :=
  ∀ n, FuelLe (c n) (c (n + 1))

theorem FuelLe.refl {α : Type} (x : M α) : FuelLe x x := fun _ => Or.inr rfl

theorem FuelLe.trans {α : Type} {x y z : M α} (h : FuelLe x y) (h' : FuelLe y z) :
    FuelLe x z := by
  intro m
  rcases h m with h1 | h1
  · exact Or.inl h1
  · rcases h' m with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1.trans h2)

theorem FuelMono.le {α : Type} {c : Nat → M α} (h : FuelMono c) {n n' : Nat} (hn : n ≤ n') :
    FuelLe (c n) (c n') := by
  induction hn with
  | refl => exact FuelLe.refl _
  | step _ ih => exact ih.trans (h _)

/-- A run that did not run out of fuel is the run at every larger fuel. -/
theorem FuelMono.run_eq {α : Type} {c : Nat → M α} (h : FuelMono c) {n n' : Nat}
    (hn : n ≤ n') {m : Mem} (hx : (c n).run m ≠ .error .outOfFuel) :
    (c n').run m = (c n).run m := by
  rcases h.le hn m with h1 | h1
  · exact absurd h1 hx
  · exact h1.symm

theorem FuelLe.bind {α β : Type} {x x' : M α} {f f' : α → M β} (hx : FuelLe x x')
    (hf : ∀ a, FuelLe (f a) (f' a)) : FuelLe (x >>= f) (x' >>= f') := by
  intro m
  simp only [StateT.run_bind]
  rcases hx m with h | h
  · left
    rw [h]
    rfl
  · rw [← h]
    cases hr : x.run m with
    | error e => exact Or.inr rfl
    | ok p => exact hf p.1 p.2

theorem FuelLe.ite {α : Type} {p : Prop} [Decidable p] {x x' y y' : M α} (hx : FuelLe x x')
    (hy : FuelLe y y') : FuelLe (if p then x else y) (if p then x' else y') := by
  by_cases h : p
  · rw [if_pos h, if_pos h]
    exact hx
  · rw [if_neg h, if_neg h]
    exact hy

theorem FuelLe.loop {β : Type} {body body' : β → M (ForInStep β)}
    (hb : ∀ b, FuelLe (body b) (body' b)) :
    ∀ n b, FuelLe (Fuel.loop body n b) (Fuel.loop body' (n + 1) b) := by
  intro n
  induction n with
  | zero =>
    intro b m
    exact Or.inl rfl
  | succ n ih =>
    intro b
    simp only [Fuel.loop]
    refine FuelLe.bind (hb b) (fun s => ?_)
    cases s with
    | done b => exact FuelLe.refl _
    | yield b => exact ih b

theorem FuelLe.forIn_fuel {β : Type} {n : Nat} {init : β} {f f' : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, FuelLe (f u b) (f' u b)) :
    FuelLe (forIn (Fuel.mk n) init f) (forIn (Fuel.mk (n + 1)) init f') :=
  FuelLe.loop (hf ()) n init

theorem FuelLe.forIn_once {β : Type} {init : β} {f f' : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, FuelLe (f u b) (f' u b)) :
    FuelLe (forIn Once.mk init f) (forIn Once.mk init f') := by
  show FuelLe (f () init >>= fun s => match s with | .done b => pure b | .yield b => pure b)
    (f' () init >>= fun s => match s with | .done b => pure b | .yield b => pure b)
  refine FuelLe.bind (hf () init) (fun s => ?_)
  cases s <;> exact FuelLe.refl _

open Lean Elab Tactic Meta in
/-- `e` with its outer `let` and `have` bindings substituted, and a
function it applies at its head applied. -/
partial def Equiv.fuelZeta (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => Equiv.fuelZeta (b.instantiate1 v)
  | e' =>
    if e'.isAppOfArity ``letFun 4 then
      Equiv.fuelZeta ((e'.getArg! 3).beta #[e'.getArg! 2])
    else if e'.getAppFn.consumeMData.isLambda then
      Equiv.fuelZeta e'.headBeta
    else e'

open Lean Meta in
/-- The type, the value and the body of the outer `let` or `have` of `e`. -/
def Equiv.fuelLet? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.consumeMData with
  | .letE _ t v b _ => some (t, v, b)
  | e' =>
    if e'.isAppOfArity ``letFun 4 then
      match (e'.getArg! 3).consumeMData with
      | .lam _ _ b _ => some (e'.getArg! 0, e'.getArg! 2, b)
      | _ => none
    else none

open Lean Elab Tactic Meta in
/-- Proves `FuelLe x y` where `y` is `x` at one more fuel, by the steps of
`x`: a step that does not change (`FuelLe.refl`), a bind
(`FuelLe.bind`), a loop over the fuel or a block run once
(`FuelLe.forIn_fuel`, `FuelLe.forIn_once`), a branch (`FuelLe.ite`, or
`split`), a `let` or `have` of a value that is the same on both sides (any value will do: a
`switch` reads the number of its case once per case, and that number is
as many nested tests), another `let` or `have` (substituted), or a call of
a function whose body is such steps (unfolded). -/
partial def Equiv.fuelLe : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.FuelLe 3 do throwError "fuel_le: not a FuelLe goal: {t}"
  let l := (t.getArg! 1).consumeMData
  let r := (t.getArg! 2).consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals Equiv.fuelLe
  if l == r || (← withReducible (isDefEq l r)) then
    evalTactic (← `(tactic| exact Equiv.FuelLe.refl _))
    return
  if let (some (ty, v, b), some (_, v', b')) := (Equiv.fuelLet? l, Equiv.fuelLet? r) then
    if v == v' && !ty.consumeMData.isForall then
      let g ← getMainGoal
      let all := .forallE `x ty (mkAppN t.getAppFn #[t.getArg! 0, b, b']) .default
      let g' ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
      g.assign (.app g' v)
      let (_, g') ← g'.mvarId!.intro1
      replaceMainGoal [g']
      Equiv.fuelLe
      return
  let (l', r') := (Equiv.fuelZeta l, Equiv.fuelZeta r)
  if l' != l || r' != r then
    let g ← getMainGoal
    let g' ← g.replaceTargetDefEq (mkAppN (t.getAppFn) #[t.getArg! 0, l', r'])
    replaceMainGoal [g']
    Equiv.fuelLe
    return
  if l.isAppOfArity ``Bind.bind 6 then
    again (← `(tactic| refine Equiv.FuelLe.bind ?_ (fun _ => ?_)))
    return
  if l.isAppOf ``ForIn.forIn then
    again (← `(tactic| first
      | refine Equiv.FuelLe.forIn_fuel (fun _ _ => ?_)
      | refine Equiv.FuelLe.forIn_once (fun _ _ => ?_)))
    return
  if l.isAppOf ``ite || l.isAppOf ``dite || (← isMatcherApp l) then
    -- `split` simplifies the whole goal, each `let` in it substituted.
    again (← `(tactic| first
      | refine Equiv.FuelLe.ite ?_ ?_
      | split))
    return
  let some f := l.getAppFn.constName? | throwError "fuel_le: no step for {l}"
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "fuel_le: {f} has no body"
  again (← `(tactic| unfold $(mkIdent f):ident))

/-- `FuelLe` of a step and the same step at one more fuel. -/
elab "fuel_le" : tactic => Equiv.fuelLe

/-- `FuelMono` of a C function given its arguments. -/
macro "fuel_mono" : tactic => `(tactic| (
    intro n
    simp only []
    fuel_le))

/-! ## A call that another call with a loop follows -/

/-- A call of a function with a loop whose run does not change with more
fuel: the caller's bound stays open for the rest of the caller, which
may call another function with a loop. -/
theorem ev_bind_mono {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {c : Nat → M α} {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)}
    {r r' : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (hc : FuelMono c) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ a m' y, r = .ok y → Q a m' y →
      ∃ n, ∀ fuel, n ≤ fuel → Agree R (f fuel (a, m')) (g y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) (r >>= g) := by
  subst he
  obtain ⟨n₁, hn⟩ := h
  have hx : (c n₁).run m₁ ≠ .error .outOfFuel := by
    intro hx
    rcases hn n₁ (Nat.le_refl _) with ⟨_, _, h1, _⟩ | ⟨_, h1, hu⟩ | ⟨_, h1, hs, _⟩ <;>
      rw [hx] at h1 <;> cases h1
    · exact hu
    · exact hs
  have hsame : ∀ fuel, n₁ ≤ fuel → (c fuel).run m₁ = (c n₁).run m₁ :=
    fun fuel hf => hc.run_eq hf hx
  rcases hn n₁ (Nat.le_refl _) with ⟨a, m', hx1, y, rfl, hq⟩ | ⟨e, hx1, hu⟩ |
      ⟨e, hx1, hs, f', rfl⟩
  · obtain ⟨n₂, hn₂⟩ := hk a m' y rfl hq
    refine ⟨max n₁ n₂, fun fuel hf => ?_⟩
    rw [hsame fuel (by omega), hx1]
    simpa only [except_bind_ok, result_bind_ok] using hn₂ fuel (by omega)
  · exact ⟨n₁, fun fuel hf => by
      rw [hsame fuel hf, hx1]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)⟩
  · exact ⟨n₁, fun fuel hf => by
      rw [hsame fuel hf, hx1]; exact Or.inr (Or.inr ⟨e, rfl, hs, f', result_bind_fail _ _⟩)⟩

/-- `ev_bind_mono` where the Rust side ends with the call. -/
theorem ev_bind_mono_left {α α' β : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β → Prop}
    {c : Nat → M α} {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)}
    {r r' : Aeneas.Std.Result β}
    (hc : FuelMono c) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ a m' y, r = .ok y → Q a m' y →
      ∃ n, ∀ fuel, n ≤ fuel → Agree R (f fuel (a, m')) (.ok y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) r := by
  have h' := ev_bind_mono (g := Aeneas.Std.Result.ok) hc he h hk
  rwa [show (r >>= Aeneas.Std.Result.ok) = r from bind_pure r] at h'

/-- A loop of the caller's own that a call of a function with a loop
follows (`bstr_split`'s scan before `bstrcspn`): the loop agrees at every
fuel from `N` on, and runs the same at every larger fuel, so the bound
stays open for the rest of the caller (`ev_bind_mono`). -/
theorem ev_bind_loop {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {c : Nat → M α} {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)}
    {r : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (hc : FuelMono c) (N : Nat) (h : ∀ fuel, N ≤ fuel → Agree Q ((c fuel).run m₁) r)
    (hk : ∀ a m' y, r = .ok y → Q a m' y →
      ∃ n, ∀ fuel, n ≤ fuel → Agree R (f fuel (a, m')) (g y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) (r >>= g) :=
  ev_bind_mono hc rfl ⟨N, h⟩ hk

end Equiv

