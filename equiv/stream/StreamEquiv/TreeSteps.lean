import StreamEquiv.Tree
import Equiv.Assert
import StreamEquiv.Strings
import Equiv.ReadBuf

/-! # The steps of a read or a seek of a stream

`tree_step` takes the C side's next operation where the stream's members
are what `At` says: a load gives the member's value, a store the state with
the member changed. The values stay images of the port's (`Equiv/Image.lean`),
so the port's side needs no step of its own; `tree_port` puts it in the form
in which its next test or call is at its head.
-/

namespace Equiv
open Achates

/-- The C side's first operation, written another way. -/
theorem Sim.head {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {x x' : M β} {k : Nat → β → M α} (hx : x = x')
    (h : Sim P (fun f => x' >>= k f) m r) : Sim P (fun f => x >>= k f) m r := hx ▸ h

/-- A test whose branches give a value: both sides go on with it, `φ z` in
C where the port has `z`. -/
theorem Sim.value {α β γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    (φ : δ → β) {c : Nat → M β} {k : Nat → β → M α} {rc : Aeneas.Std.Result δ}
    {rk : δ → Aeneas.Std.Result γ}
    (h : Sim (Ret fun a M y => M = m ∧ a = φ y) c m rc)
    (hk : ∀ z, rc = .ok z → Sim P (fun f => k f (φ z)) m (rk z)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc rk) :=
  Sim.both h fun a M y hy ⟨h1, h2⟩ => by subst h1 h2; exact hk y hy

/-- `x` stops the program at `m`. -/
def Stops {β : Type} (x : M β) (m : Mem) : Prop := ∃ e, x.run m = .error e ∧ Stop e

theorem Stops.bind {β γ : Type} {x : M β} {m : Mem} (h : Stops x m) (k : β → M γ) :
    Stops (x >>= k) m := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, run_bind_of_err h1, h2⟩

theorem stops_assert {init : M Unit} {m : Mem} (hs : StaticsReady init m) {b1 b2 b3 : Nat}
    (h1 : StaticStr init b1) (h2 : StaticStr init b2) (h3 : StaticStr init b3) (line : U32) :
    Stops (Libc.«__assert_fail» (.obj b1 0) (.obj b2 0) line (.obj b3 0)) m := by
  obtain ⟨x, y, z, h⟩ := run_assert_fail line rfl rfl rfl (h1.at hs) (h2.at hs) (h3.at hs)
  exact ⟨_, h, trivial⟩

/-- C's assert, against the port's: the C stops, or the port fails too. -/
theorem Sim.assert {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {c p : Prop} [Decidable c] [Decidable p] {x : Nat → M β} {y : M β} {k : Nat → β → M α}
    {rk : Unit → Aeneas.Std.Result γ} (hc : c ↔ p) (hs : Stops y m)
    (h : p → Sim P (fun f => x f >>= k f) m (rk ())) :
    Sim P (fun f => (if c then x f else y) >>= k f) m
      (Aeneas.Std.bind (Aeneas.Std.massert p) rk) := by
  by_cases hp : p
  · have he : Aeneas.Std.bind (Aeneas.Std.massert p) rk = rk () := by
      simp [Aeneas.Std.massert, hp]
    rw [he]
    refine Sim.ite_bind (fun _ => h hp) (fun hn => absurd (hc.mpr hp) hn)
  · have he : Aeneas.Std.bind (Aeneas.Std.massert p) rk = .fail .assertionFailure := by
      simp [Aeneas.Std.massert, hp]
    rw [he]
    refine Sim.ite_bind (fun h => absurd (hc.mp h) hp) (fun _ => ?_)
    refine .inr (.inr ⟨0, fun f _ => ?_, _, rfl⟩)
    exact hs.bind (k f)

/-- A test written another way. -/
theorem Sim.cond_bind {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {c c' : Prop} [Decidable c] [Decidable c'] {x y : Nat → M β}
    {k : Nat → β → M α} (hc : c = c')
    (h : Sim P (fun f => (if c' then x f else y f) >>= k f) m r) :
    Sim P (fun f => (if c then x f else y f) >>= k f) m r := by
  subst hc
  refine Sim.port rfl ?_
  convert h

theorem Sim.cond {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {c c' : Prop} [Decidable c] [Decidable c'] {x y : Nat → M α}
    (hc : c = c') (h : Sim P (fun f => if c' then x f else y f) m r) :
    Sim P (fun f => if c then x f else y f) m r := by
  subst hc
  convert h

/-- A join point: the rest `J` of the C function that both branches of a
test go on with, against the rest `rk` of the port. Each branch is proved
for any two rests of which `S` holds, and `S` of the two once. -/
theorem Sim.join {α γ δ τ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {J : Nat → τ} {body : Nat → τ → M α} {rc : Aeneas.Std.Result δ}
    {rk : δ → Aeneas.Std.Result γ} (S : (Nat → τ) → (δ → Aeneas.Std.Result γ) → Prop)
    (hbody : ∀ J rk, S J rk → Sim P (fun f => body f (J f)) m (Aeneas.Std.bind rc rk))
    (hk : S J rk) : Sim P (fun f => body f (J f)) m (Aeneas.Std.bind rc rk) := hbody J rk hk

end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs proj nullTest instProj fuelFun nextOp withNewState newM newS)

/-- Whether a `let` holds the rest of a function that several branches go
on with. -/
def isJoin (t v : Expr) : Bool := t.consumeMData.isForall && v.consumeMData.isLambda

/-- `e` with its outer bindings substituted, but for a join point. -/
partial def zeta (joins : Bool) (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE n t v b nd =>
    if !joins && isJoin t v then .letE n t v b nd else zeta joins (b.instantiate1 (proj v))
  | e' =>
    if e'.getAppFn.consumeMData.isLambda then zeta joins e'.headBeta else e'

/-- `e` evaluated at its head as far as it takes no operation of the C side
(`Equiv.SimTactic.headNorm`), up to a join point. -/
partial def headNorm (joins : Bool) (e : Expr) : MetaM Expr := do
  let e := zeta joins e
  if e.isAppOfArity ``ite 5 then
    let c := e.getArg! 1
    if (c.hasFVar && !nullTest c) || c.hasMVar || c.hasLooseBVars then return e
    let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) c (e.getArg! 2))
    if d.isConstOf ``Bool.true then headNorm joins (e.getArg! 3)
    else if d.isConstOf ``Bool.false then headNorm joins (e.getArg! 4)
    else return e
  else if (← isMatcherApp e) then
    match ← reduceMatcher? e with
    | .reduced e' => headNorm joins e'
    | _ => return e
  else if let some e' ← instProj e then headNorm joins e'
  else return e

partial def bodyNorm (joins : Bool) (b : Expr) : MetaM Expr := do
  let b ← headNorm joins b
  if b.isAppOfArity ``Bind.bind 6 then
    let x ← headNorm joins (b.getArg! 4)
    return mkApp2 (b.getBoundedAppFn 2) x (b.getArg! 5)
  else return b

/-- The C side with its next operation at its head. -/
def simNorm (joins : Bool := false) : TacticM Unit := withMainContext do
  let args ← goalArgs
  let c := args[3]!
  let c' ← lambdaBoundedTelescope (fuelFun c) 1 fun xs b => do
    mkLambdaFVars xs (← bodyNorm joins b)
  unless c' == c do
    let g ← getMainGoal
    let t := mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c')
    replaceMainGoal [← g.replaceTargetDefEq t]

elab "tree_norm" : tactic => simNorm

/-- The join point at the head of the C side, in place of its uses. -/
elab "tree_inline" : tactic => simNorm true

/-- The C function of the goal by its body. -/
elab "tree_unfold" : tactic => withMainContext do
  let args ← goalArgs
  let c' ← lambdaBoundedTelescope (fuelFun args[3]!) 1 fun xs b => do
    let some b' ← delta? b | throwError "tree_unfold: no definition at the head of{indentExpr b}"
    mkLambdaFVars xs (← bodyNorm false b'.headBeta)
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c'))]

/-- The join point at the head of the C side, against the port's: `S J rk`
says of any two rests what the branches need of them. The goals are the
branches, then the rests. -/
elab "tree_join " S:term : tactic => do
  simNorm
  withMainContext do
    let args ← goalArgs
    let .lam n fn b bi := args[3]! | throwError "tree_join: no function of the fuel"
    let .letE _ t v b' _ := b.consumeMData | throwError "tree_join: no join point{indentExpr b}"
    if t.hasLooseBVars then throwError "tree_join: a type of the fuel"
    let J := Expr.lam n fn v bi
    let body := Expr.lam n fn (.lam `J t b' .default) bi
    let r := args[5]!.consumeMData
    unless r.isAppOfArity ``Aeneas.Std.bind 4 do throwError "tree_join: no bind in the port{indentExpr r}"
    let δ := r.getArg! 0
    let sty ← mkArrow (← mkArrow (mkConst ``Nat) t)
      (← mkArrow (← mkArrow δ (← inferType r)) (mkSort .zero))
    let s ← Term.withSynthesize <| Term.elabTermEnsuringType S sty
    let e ← mkAppOptM ``Equiv.Sim.join #[args[0]!, args[1]!, δ, t, args[2]!, args[4]!, J, body,
      r.getArg! 2, r.getArg! 3, s]
    let gs ← (← getMainGoal).apply e
    replaceMainGoal gs
  let hJ := mkIdent `hJ
  evalTactic (← `(tactic| focus (first
    | (intro $(mkIdent `J) $(mkIdent `rk) $hJ; try beta_reduce at $hJ:ident)
    | skip)))

/-- `e` with the C side's operations on images of the port's values read as
the port's (`img`), and a test as the proposition it decides. -/
def imgSimp (e : Expr) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `img | throwError "tree: no simp set `img`"
  let mut thms ← ext.getTheorems
  for n in [``decide_eq_true_eq, ``Bool.not_eq_true', ``decide_eq_false_iff_not, ``Bool.not_not,
      ``Bool.not_eq_eq_eq_not, ``Bool.not_true, ``Bool.not_false, ``Bool.or_eq_true, ``bne_iff_ne, ``ne_eq,
      ``Bool.and_eq_true, ``Bool.false_eq_true, ``ite_true, ``ite_false, ``decide_not, ``not_not] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp e ctx).1

/-- The first operation of the C side with its values as images. -/
def imgHead : TacticM Unit := withMainContext do
  let some x ← nextOp | return
  if x.hasLooseBVars then return
  let r ← imgSimp x
  if r.expr == x then return
  let h ← Term.exprToSyntax (← r.getProof)
  evalTactic (← `(tactic| refine Equiv.Sim.head $h ?_))

/-- The members of a `struct stream` by their offset: the lemma that loads
one, and the one that stores one. -/
def members : List (Nat × Name × Name) :=
  [(8, ``StreamGen.At.load_fill, .anonymous), (24, ``StreamGen.At.load_seek, .anonymous),
   (32, ``StreamGen.At.load_get_size, .anonymous),
   (56, ``StreamGen.At.load_pos, ``StreamGen.Held.store_pos),
   (64, ``StreamGen.At.load_eof, ``StreamGen.Held.store_eof),
   (68, ``StreamGen.At.load_mode, .anonymous), (80, ``StreamGen.At.load_priv, .anonymous),
   (176, ``StreamGen.At.load_read, ``StreamGen.Held.store_read),
   (184, ``StreamGen.At.load_seeks, ``StreamGen.Held.store_seeks),
   (192, ``StreamGen.At.load_requested, .anonymous),
   (196, ``StreamGen.At.load_start, ``StreamGen.Held.store_start),
   (200, ``StreamGen.At.load_cur, ``StreamGen.Held.store_cur),
   (204, ``StreamGen.At.load_stop, ``StreamGen.Held.store_stop),
   (208, ``StreamGen.At.load_mask, ``StreamGen.Held.store_mask),
   (216, ``StreamGen.At.load_buffer, .anonymous)]

/-- The offset of a pointer to a member: `.obj b off`. -/
def offset (p : Expr) : Option Nat := do
  let p := p.consumeMData
  guard (p.isAppOfArity ``Achates.Ptr.obj 2)
  (p.getArg! 1).nat? <|> ((p.getArg! 1).int?.map Int.toNat)

/-- One operation of the C side that needs no choice. -/
def treeStep : TacticM Unit := do
  simNorm
  let hS := mkIdent `hS
  let some x ← withMainContext nextOp | throwError "tree_step: no operation"
  let some op := x.getAppFn.constName? | throwError "tree_step: no rule for{indentExpr x}"
  match op with
  | ``Bind.bind => evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
  | ``Pure.pure => imgHead; evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
  | ``Achates.Ptr.add =>
    evalTactic (← `(tactic| refine Equiv.Sim.step (Equiv.StreamGen.At.add ($hS).struct _ (by decide)) ?_))
  | ``Achates.Mem.load =>
    let some off := offset (x.getArg! 2) | throwError "tree_step: a load{indentExpr x}"
    let some (_, l, _) := members.find? (·.1 == off) | throwError "tree_step: no member{indentExpr x}"
    evalTactic (← `(tactic| refine Equiv.Sim.step ($(mkIdent l) ($hS).struct) ?_))
  | ``Achates.Mem.loadBits =>
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_seekable ($hS).struct) ?_
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_fast_skip ($hS).struct) ?_))
  | ``Achates.Mem.store =>
    let some off := offset (x.getArg! 2) | throwError "tree_step: a store{indentExpr x}"
    let some (_, _, l) := members.find? (·.1 == off) | throwError "tree_step: no member{indentExpr x}"
    if l.isAnonymous then throwError "tree_step: no store{indentExpr x}"
    imgHead
    withNewState ``Equiv.StreamGen.Held do evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex ($(mkIdent l) $hS _) (fun $newM $newS => ?_)))
  | _ => throwError "tree_step: no rule for{indentExpr x}"

elab "tree_step" : tactic => treeStep

/-- As many operations of the C side as need no choice. -/
macro "tree_steps" : tactic => `(tactic| repeat tree_step)

/-- The checked `int` operation the C side does next: undefined, or the
port's value `x`, with the port's operation `hx` and its number `hv`. -/
elab "tree_math " x:ident hx:ident hv:ident : tactic => do
  simNorm
  imgHead
  evalTactic (← `(tactic| first
    | refine Equiv.Sim.add32 (fun $x $hx $hv => ?_)
    | refine Equiv.Sim.sub32 (fun $x $hx $hv => ?_)
    | refine Equiv.Sim.mul32 (fun $x $hx $hv => ?_)
    | refine Equiv.Sim.half32 (fun $x $hx $hv => ?_)
    | refine Equiv.Sim.add64 (fun $x $hx $hv => ?_)
    | refine Equiv.Sim.sub64 (fun $x $hx $hv => ?_)))

/-- The C side's next test as the port writes it. -/
elab "tree_cond" : tactic => do
  simNorm
  withMainContext do
    let c := (← goalArgs)[3]!
    let .lam _ _ b _ := c | return
    let b := b.consumeMData
    let (e, rule) := if b.isAppOfArity ``Bind.bind 6 then ((b.getArg! 4).consumeMData, ``Equiv.Sim.cond_bind)
      else (b, ``Equiv.Sim.cond)
    unless e.isAppOfArity ``ite 5 do throwError "tree_cond: no test{indentExpr e}"
    let r ← imgSimp (e.getArg! 1)
    let h ← Term.exprToSyntax (← r.getProof)
    evalTactic (← `(tactic| refine $(mkIdent rule) $h ?_))

/-- The port's side in the form its next step shows in. -/
macro "tree_port" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (sim_port [Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq, ite_not, $xs,*]))

set_option hygiene false in
/-- The test both sides do next, on conditions that are the same after
`tree_cond`, or each other's negation. -/
macro "tree_if" : tactic => `(tactic| (
  tree_cond
  first
    | refine Equiv.Sim.ite_same Iff.rfl (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_same Iff.rfl (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_flip Iff.rfl (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_flip Iff.rfl (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_same (by simp) (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_same (by simp) (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_flip (by simp) (fun hc hq => ?_) (fun hc hq => ?_)
    | refine Equiv.Sim.ite_bind_flip (by simp) (fun hc hq => ?_) (fun hc hq => ?_)))

/-- The fact that the literal at the pointer `p` of the statics is a string. -/
def literal (p : Expr) : TacticM Term := do
  let some n := p.consumeMData.constName? | throwError "tree_assert: no literal{indentExpr p}"
  let .str q s := n | throwError "tree_assert: {n}"
  return mkIdent (.str q ("c" ++ s))

/-- C's assert against the port's `massert` at its head. -/
elab "tree_assert" : tactic => do
  evalTactic (← `(tactic| tree_cond))
  let hp := mkIdent `hp
  evalTactic (← `(tactic| refine Equiv.Sim.assert (by first | exact Iff.rfl | simp) ?_ (fun $hp => ?_)))
  let gs ← getGoals
  match gs with
  | g :: rest =>
    setGoals [g]
    withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      let some e := t.find? fun e => e.isAppOfArity ``Achates.Libc.«__assert_fail» 4
        | throwError "tree_assert: no assert{indentExpr t}"
      let (a, b, c) := (← literal (e.getArg! 0), ← literal (e.getArg! 1), ← literal (e.getArg! 3))
      evalTactic (← `(tactic| first
        | exact Equiv.stops_assert (hS).kept.ready $a $b $c _
        | exact (Equiv.stops_assert (hS).kept.ready $a $b $c _).bind _))
    setGoals ((← getGoals) ++ rest)
  | _ => return

end Equiv.TreeTactic
