import Equiv.SimTactic

/-!
# Where the branches of an `if` meet again

`do` notation puts what comes after an `if` in a function of its own,
`__do_jp`, which each branch ends with a call of: `have __do_jp := fun _ i
d => rest; if c then (.. __do_jp () i' d') else __do_jp () i d`. The steps
of `Equiv/SimTactic.lean` write that function out where it is called, and
so take the rest of the C side once for each branch.

`sim_join` keeps it closed. It asks for a relation on the values the
branches hand on, and leaves two goals: the `if`, where a branch ends once
the relation holds of what it hands on (`sim_jump`), and the rest, for any
values the relation holds of. `sim_join Q` is for an `if` the port has no
part in. `sim_join_both R` is for one that stands for a step of the port,
whose result `R` relates too.
-/

namespace Equiv
open Achates

section
variable {α γ δ σ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
  {jp : Nat → σ → M α} {c : Nat → (σ → M α) → M α}

theorem Sim.join_here {r : Aeneas.Std.Result γ} (Q : σ → Mem → Prop)
    (h : ∀ k : Nat → σ → M α, (∀ a M', Q a M' → Sim P (fun f => k f a) M' r) →
      Sim P (fun f => c f (k f)) m r)
    (hk : ∀ a M', Q a M' → Sim P (fun f => jp f a) M' r) : Sim P (fun f => c f (jp f)) m r :=
  h jp hk

theorem Sim.join_both {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ}
    (R : σ → Mem → δ → Prop)
    (h : ∀ (k : Nat → σ → M α) (T : δ → Aeneas.Std.Result γ),
      (∀ a M' y, R a M' y → Sim P (fun f => k f a) M' (T y)) →
        Sim P (fun f => c f (k f)) m (Aeneas.Std.bind rc T))
    (hk : ∀ a M' y, R a M' y → Sim P (fun f => jp f a) M' (rk y)) :
    Sim P (fun f => c f (jp f)) m (Aeneas.Std.bind rc rk) :=
  h jp rk hk

/-- `Sim.join_here` where the branches are at different places of the port. -/
theorem Sim.join_at {r : Aeneas.Std.Result γ} (J : σ → Mem → Aeneas.Std.Result γ → Prop)
    (h : ∀ k : Nat → σ → M α, (∀ a M' r', J a M' r' → Sim P (fun f => k f a) M' r') →
      Sim P (fun f => c f (k f)) m r)
    (hk : ∀ a M' r', J a M' r' → Sim P (fun f => jp f a) M' r') :
    Sim P (fun f => c f (jp f)) m r :=
  h jp hk

/-- The branch's end, where a step added the end of a bind to it. -/
theorem Sim.untail {r : Aeneas.Std.Result γ} {c : Nat → M α} (h : Sim P c m r) :
    Sim P (fun f => c f >>= fun a => Pure.pure a) m r := by
  have e : (fun f => c f >>= fun a => Pure.pure a) = c := funext fun f => bind_pure _
  rw [e]
  exact h

end

namespace SimTactic
open Lean Elab Tactic Meta

/-- The tuple of `xs`, and `()` for none. -/
private def tuple : List Expr → MetaM Expr
  | [] => return mkConst ``Unit.unit
  | [x] => return x
  | x :: xs => do mkAppM ``Prod.mk #[x, ← tuple xs]

/-- The members of the tuple `t` of `n` values. -/
private def members (t : Expr) : Nat → MetaM (List Expr)
  | 0 => return []
  | 1 => return [t]
  | n + 1 => return (← mkAppM ``Prod.fst #[t]) :: (← members (← mkAppM ``Prod.snd #[t]) n)

/-- The body `b` up to the first function that a branch ends in: what it is,
and the body as a function of it; the values bound before are written out. -/
private partial def splitJoin (b : Expr) : MetaM (Expr × Expr) := do
  let b := b.consumeMData.headBeta
  match b with
  | .letE n _ v body _ =>
    if n.eraseMacroScopes == `__do_jp then return (v, .lam n (← inferType v) body .default)
    else splitJoin (body.instantiate1 v)
  | _ => throwError "sim_join: no function that the branches end in{indentExpr b}"

/-- `Equiv.Sim.join_here` or `join_both` (`rule`) at the C side's next
`__do_jp`, with the relation `q`. -/
def simJoin (rule : Name) (q : Term) : TacticM Unit := withMainContext do
  let c := (← goalArgs)[3]!
  let (jp, body) ← lambdaBoundedTelescope (fuelFun c) 1 fun xs b => do
    let (v, body) ← splitJoin b
    let vt := (← instantiateMVars (← inferType v)).consumeMData
    let n ← forallTelescope vt fun ys _ => return ys.size
    forallBoundedTelescope vt n fun ys ret => do
      let args := (ys.toList.drop 1)
      let ts ← args.mapM fun y => inferType y
      let σ ← match ts with
        | [] => pure (mkConst ``Unit)
        | _ => do
          let mut s := ts.getLast!
          for t in ts.dropLast.reverse do s ← mkAppM ``Prod #[t, s]
          pure s
      let jpE ← withLocalDeclD `a σ fun a => do
        let ms ← members a args.length
        mkLambdaFVars (xs.push a) ((mkAppN v ((mkConst ``Unit.unit :: ms).toArray)).headBeta)
      let cE ← withLocalDeclD `k (← mkArrow σ ret) fun k => do
        let call ← mkLambdaFVars ys (mkApp k (← tuple args))
        mkLambdaFVars (xs.push k) (← Core.betaReduce (body.beta #[call]))
      return (jpE, cE)
  let (jpS, cS) := (← Term.exprToSyntax jp, ← Term.exprToSyntax body)
  let (r, k, hk) := (mkIdent rule, mkIdent `k, mkIdent `hk)
  let br ← if rule == ``Equiv.Sim.join_both then `(fun $k T $hk => ?_) else `(fun $k $hk => ?_)
  evalTactic (← `(tactic| refine $r (jp := $jpS) (c := $cS) $q $br ?_))

/-- The next `if` of the C side, up to where its branches meet, where the
port does nothing: `q` relates the values handed on and the memory. -/
elab "sim_join " q:term : tactic => simJoin ``Equiv.Sim.join_here q

/-- The next `if` of the C side, up to where its branches meet, against the
port's next step: `q` relates the values handed on, the memory and the
step's result. -/
elab "sim_join_both " q:term : tactic => simJoin ``Equiv.Sim.join_both q

/-- The next `if` of the C side, up to where its branches meet: `q` relates
the values handed on, the memory and what is left of the port. -/
elab "sim_join_at " q:term : tactic => simJoin ``Equiv.Sim.join_at q

end SimTactic

/-- The end of a branch: `h` says what the relation asks. -/
macro "sim_jump " h:term : tactic => `(tactic| (
  sim_norm
  first
    | exact $h
    | exact Equiv.Sim.untail $h))

/-- `sim_port` that leaves an `if` of the port before what comes after it,
for `sim_join_both`. -/
macro "sim_port_keep" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| conv =>
      arg 4
      simp -failIfUnchanged only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
        Aeneas.Std.uncurry_apply_pair, Aeneas.Std.core.slice.Slice.is_empty, decide_eq_true_eq,
        Aeneas.Std.bind_assoc, $xs,*])

end Equiv
