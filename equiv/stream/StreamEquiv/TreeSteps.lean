import StreamEquiv.Tree
import Equiv.Assert
import StreamEquiv.Strings
import Equiv.ReadBuf
import Equiv.ImageOmega
import Equiv.SimSeen
import Equiv.HostSeen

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

/-- A load whose value is known by what is said of it. -/
theorem Sim.step_known {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {x : M β} {k : Nat → β → M α} {Q : β → Prop}
    (hx : ∃ a, x.run m = .ok (a, m) ∧ Q a) (hk : ∀ a, Q a → Sim P (fun f => k f a) m r) :
    Sim P (fun f => x >>= k f) m r := by
  obtain ⟨a, h1, h2⟩ := hx
  exact Sim.step h1 (hk a h2)

/-- The C side's first operation written another way, at every fuel. -/
theorem Sim.head_at {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {x x' : Nat → M β} {k : Nat → β → M α} (hx : ∀ f, x f = x' f)
    (h : Sim P (fun f => x' f >>= k f) m r) : Sim P (fun f => x f >>= k f) m r := by
  rwa [show x = x' from funext hx]

/-- The port's `massert` of what holds. -/
theorem massert_ok {p : Prop} [Decidable p] (h : p) : Aeneas.Std.massert p = .ok () := by
  simp [Aeneas.Std.massert, h]

/-- The C side's first operation, which needs no fuel, written another way. -/
theorem Sim.head_fuel {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {x : Nat → M β} {x' : M β} {k : Nat → β → M α} (hx : ∀ f, x f = x')
    (h : Sim P (fun f => x' >>= k f) m r) : Sim P (fun f => x f >>= k f) m r := by
  rwa [show (fun f => x f >>= k f) = fun f => x' >>= k f from funext fun f => by rw [hx]]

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
theorem Sim.assert {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {c p : Prop} [Decidable c] [Decidable p] {x y : Nat → M α}
    {rk : Unit → Aeneas.Std.Result γ} (hc : c ↔ p) (hs : ∀ f, Stops (y f) m)
    (h : p → Sim P x m (rk ())) :
    Sim P (fun f => if c then x f else y f) m
      (Aeneas.Std.bind (Aeneas.Std.massert p) rk) := by
  by_cases hp : p
  · have he : Aeneas.Std.bind (Aeneas.Std.massert p) rk = rk () := by
      simp [Aeneas.Std.massert, hp]
    rw [he]
    exact Sim.ite (fun _ => h hp) (fun hn => absurd (hc.mpr hp) hn)
  · have he : Aeneas.Std.bind (Aeneas.Std.massert p) rk = .fail .assertionFailure := by
      simp [Aeneas.Std.massert, hp]
    rw [he]
    exact Sim.ite (fun h => absurd (hc.mp h) hp)
      (fun _ => .inr (.inr ⟨0, fun f _ => hs f, _, rfl⟩))

/-- A join point of the C side alone: `S J r` says what the branches need of
the rest `J` of the C side, against the port's side `r` as it stands. -/
theorem Sim.join_alone {α γ τ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {J : Nat → τ} {body : Nat → τ → M α} {r : Aeneas.Std.Result γ}
    (S : (Nat → τ) → Aeneas.Std.Result γ → Prop)
    (hbody : ∀ J, S J r → Sim P (fun f => body f (J f)) m r)
    (hk : S J r) : Sim P (fun f => body f (J f)) m r := hbody J hk

theorem Sim.if_true {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {c : Prop} [Decidable c] {x y : Nat → M α} (hc : c)
    (h : Sim P x m r) : Sim P (fun f => if c then x f else y f) m r :=
  Sim.ite (fun _ => h) (fun hn => absurd hc hn)

theorem Sim.if_false {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {c : Prop} [Decidable c] {x y : Nat → M α} (hc : ¬ c)
    (h : Sim P y m r) : Sim P (fun f => if c then x f else y f) m r :=
  Sim.ite (fun hp => absurd hp hc) (fun _ => h)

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

/-- The port's next call by its value. -/
theorem bind_ok_of {γ δ : Type} {x : Aeneas.Std.Result δ} {a : δ} (h : x = .ok a)
    (f : δ → Aeneas.Std.Result γ) : Aeneas.Std.bind x f = f a := by
  rw [h]; exact Aeneas.Std.bind_ok _ _

namespace StreamGen
section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 : List Nat} {b r : Nat} {pp : Ptr} {P : List Nat} {v : rmpv_stream.stream_h.Stream} {n : Nums}
  {buf : List Aeneas.Std.U8} {e mk : Nat} {bd : Nat} {od : Int}

/-- A function that runs to its `memcpy` out of the ring: `j` bytes from
byte `i` of the ring to the caller's buffer, of which `k` are filled. It is
undefined where the ring ends before them. -/
theorem Held.copy {k len j i : Int} {s s1 : List Aeneas.Std.U8} {p q : Ptr} {c : Aeneas.Std.U64}
    (h : Held init wd K d m0 N0 (Span (.obj bd od) k.toNat) b r pp P v n buf e mk m)
    (hF : BufFilled m (.obj bd od) len k s s1) (hk : 0 ≤ k) (hj : 0 ≤ j) (hi : 0 ≤ i)
    (hw : Host.Writable m0 (.obj bd od) len.toNat 1) (hlen : len ≤ s.length)
    (h0 : bd ∉ N0) (hoff : bd ∉ b :: r :: P ∧ ¬ K bd)
    (hp : p = .obj bd (od + k)) (hq : q = .obj r i) (hc : (c.val : Int) = j) (hle : k + j ≤ len)
    (he : i + j ≤ buf.length → j = 0 ∨ i + j ≤ e) :
    (∃ a m', (Libc.memcpy p q (imU64 c)).run m = .ok (a, m') ∧
      (i + j ≤ buf.length ∧
        Held init wd K d m0 N0 (Span (.obj bd od) (k + j).toNat) b r pp P v n buf e mk m' ∧
        BufFilled m' (.obj bd od) len (k + j) s
          (s1.setSlice! k.toNat ((buf.drop i.toNat).take j.toNat)))) ∨
    ∃ e, (Libc.memcpy p q (imU64 c)).run m = .error e ∧ Undefined e := by
  subst hp hq
  have hbr : bd ≠ r := fun h => hoff.1 (by simp [h])
  have hi' : i = (i.toNat : Int) := by omega
  have hj' : k + j = k + (j.toNat : Int) := by omega
  have h2 := hF.ring hk (h.moved.writable h0 hw) hlen (i := i.toNat) (j := j.toNat) h.ring.1 hbr
    (c := imU64 c) (by rw [img_utoNat64]; omega) (by omega) (by omega)
  rw [← hi', ← hj'] at h2
  rcases h2 with ⟨a, m', h1, h2, h3, h4⟩ | h2
  · refine .inl ⟨a, m', h1, by omega, h.wrote h4 ?_ _ ?_ ?_, h3⟩
    · rintro i j ⟨rfl, -⟩; exact hoff
    · rintro i j ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
    · rintro i j ⟨h1, h2, h3⟩; exact ⟨h1, by omega, by omega⟩
  · exact .inr h2

end
end StreamGen

end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs proj nullTest instProj fuelFun nextOp stateHyp newM newS)

/-- The numbers `n` of a stream written out: what each store left. -/
partial def normNums (n : Expr) : MetaM Expr := do
  let n := n.consumeMData
  if n.isAppOfArity ``Equiv.StreamGen.numsOf 1 then
    let some n' ← delta? n | return n
    return n'.headBeta
  if n.isAppOf ``Equiv.StreamGen.Nums.mk then
    let args ← n.getAppArgs.mapM field
    return mkAppN n.getAppFn args
  return n
where
  field (x : Expr) : MetaM Expr := do
    let some (.str ``Equiv.StreamGen.Nums f) := x.consumeMData.getAppFn.constName? | return x
    let i := (getStructureFields (← getEnv) ``Equiv.StreamGen.Nums).idxOf (.mkSimple f)
    let n ← normNums (x.consumeMData.getArg! 0)
    if n.isAppOf ``Equiv.StreamGen.Nums.mk then return n.getArg! i else return x

/-- The state of the goal's memory: `Held`, or `Loose` where the function
has no ring. -/
def theState : TacticM LocalDecl := do
  try stateHyp ``Equiv.StreamGen.Held catch _ => stateHyp ``Equiv.StreamGen.Loose

/-- Writes out the numbers of the state after a step. -/
def normHeld : TacticM Unit := withMainContext do
  let d ← theState
  let t := (← instantiateMVars d.type).consumeMData
  let args := t.getAppArgs
  let i := args.size - if t.isAppOf ``Equiv.StreamGen.Held then 5 else 2
  let n ← normNums args[i]!
  unless n == args[i]! do
    replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq d.fvarId (mkAppN t.getAppFn (args.set! i n))]

/-- Runs `tac`, which gives a new memory `M` and a new state `hS`, and drops
the old ones where nothing else mentions them. -/
def withNewHeld (tac : TacticM Unit) : TacticM Unit := do
  let old ← theState
  let M := (← goalArgs)[4]!
  tac
  normHeld
  let g ← getMainGoal
  let g ← g.tryClear old.fvarId
  let g ← if M.isFVar then g.tryClear M.fvarId! else pure g
  replaceMainGoal [g]

/-- Whether a `let` holds the rest of a function that several branches go
on with. -/
def isJoin (t v : Expr) : Bool := t.consumeMData.isForall && v.consumeMData.isLambda

/-- `e` with its outer bindings substituted, but for a join point. -/
partial def zeta (joins : Bool) (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE n t v b dep =>
    if !joins && isJoin t v then .letE n t v b dep else zeta joins (b.instantiate1 (proj v))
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

/-- The port's side `r` with its next step at the head of its first bind:
bindings, a pair taken apart, a `match` on a constructor and a value
lifted, each by definition; then a value bound, and a bind in a bind. -/
partial def portNorm : TacticM Unit := do
  withMainContext do
    let args ← goalArgs
    let r := args[5]!
    let r' ← portHead r
    unless r' == r do
      let g ← getMainGoal
      replaceMainGoal [← g.replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 5 r'))]
    if r'.isAppOfArity ``Aeneas.Std.bind 4 then
      let x := (r'.getArg! 2).consumeMData
      if x.isAppOfArity ``Aeneas.Std.Result.ok 2 then
        evalTactic (← `(tactic| refine Equiv.Sim.port (Aeneas.Std.bind_ok _ _) ?_))
        portNorm
      else if x.isAppOfArity ``Aeneas.Std.bind 4 then
        evalTactic (← `(tactic| refine Equiv.Sim.port (Aeneas.Std.bind_assoc _ _ _) ?_))
        portNorm
where
  portHead (e : Expr) : MetaM Expr := do
    let e := e.consumeMData.headBeta
    if e.isAppOfArity ``Bind.bind 6 then
      -- The `do` notation's bind is the port's.
      return ← portHead (mkAppN (mkConst ``Aeneas.Std.bind (← binds e)) #[e.getArg! 2, e.getArg! 3, e.getArg! 4, e.getArg! 5])
    if e.isLet then return ← portHead (e.letBody!.instantiate1 e.letValue!)
    if e.isAppOfArity ``Aeneas.Std.bind 4 then
      let x ← portHead (e.getArg! 2)
      return mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, x, e.getArg! 3]
    if e.isAppOf ``Aeneas.Std.lift || e.isAppOf ``Aeneas.Std.uncurry || e.isAppOf ``Pure.pure then
      if let some e' ← unfoldDefinition? e then return ← portHead e'
    if (← isMatcherApp e) then
      match ← reduceMatcher? e with
      | .reduced e' => return ← portHead e'
      | _ => return e
    return e
  binds (e : Expr) : MetaM (List Level) := do
    let some f := (← whnfI (mkConst ``Aeneas.Std.bind)).constName? | return []
    let info ← getConstInfo f
    let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let _ := e
    return us

elab "tree_port" : tactic => portNorm

/-- The join point at the head of the C side, against the port's: `S J rk`
says of any two rests what the branches need of them. The goals are the
branches, then the rests. -/
elab "tree_join " S:term : tactic => do
  portNorm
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
    let [g1, g2] ← (← getMainGoal).apply e | throwError "tree_join: the rule has two parts"
    let (#[_, _, hJ], g1) ← g1.introN 3 [`J, `rk, `hJ] | throwError "tree_join: the rests"
    let g1 ← g1.withContext do
      g1.replaceLocalDeclDefEq hJ (← instantiateMVars (← hJ.getType)).headBeta
    let g2 ← g2.replaceTargetDefEq (← instantiateMVars (← g2.getType)).headBeta
    replaceMainGoal [g1, g2]

/-- The join point at the head of the C side alone: `S J r` says of the
rest `J` what the branches need, against the port's side `r`. -/
elab "tree_join_c " S:term : tactic => do
  simNorm
  withMainContext do
    let args ← goalArgs
    let .lam n fn b bi := args[3]! | throwError "tree_join_c: no function of the fuel"
    let .letE _ t v b' _ := b.consumeMData | throwError "tree_join_c: no join point{indentExpr b}"
    if t.hasLooseBVars then throwError "tree_join_c: a type of the fuel"
    let J := Expr.lam n fn v bi
    let body := Expr.lam n fn (.lam `J t b' .default) bi
    let r := args[5]!
    let sty ← mkArrow (← mkArrow (mkConst ``Nat) t) (← mkArrow (← inferType r) (mkSort .zero))
    let s ← Term.withSynthesize <| Term.elabTermEnsuringType S sty
    let e ← mkAppOptM ``Equiv.Sim.join_alone #[args[0]!, args[1]!, t, args[2]!, args[4]!, J, body, r, s]
    let [g1, g2] ← (← getMainGoal).apply e | throwError "tree_join_c: the rule has two parts"
    let (#[_, hJ], g1) ← g1.introN 2 [`J, `hJ] | throwError "tree_join_c: the rest"
    let g1 ← g1.withContext do
      g1.replaceLocalDeclDefEq hJ (← instantiateMVars (← hJ.getType)).headBeta
    let g2 ← g2.replaceTargetDefEq (← instantiateMVars (← g2.getType)).headBeta
    replaceMainGoal [g1, g2]

/-- `e` with the C side's operations on images of the port's values read as
the port's (`img`), and a test as the proposition it decides. -/
def imgSimp (e : Expr) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `img | throwError "tree: no simp set `img`"
  let tests := [``decide_eq_true_eq, ``Bool.not_eq_true', ``decide_eq_false_iff_not, ``Bool.not_not,
      ``Bool.not_eq_eq_eq_not, ``Bool.not_true, ``Bool.not_false, ``Bool.or_eq_true, ``bne_iff_ne,
      ``ne_eq, ``Bool.and_eq_true, ``Bool.false_eq_true, ``ite_true, ``ite_false, ``decide_not, ``not_not]
  let run (thms : SimpTheorems) (e : Expr) : MetaM Simp.Result := do
    let mut thms := thms
    for n in tests do thms ← thms.addConst n
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    return (← Meta.simp e ctx).1
  -- The tests first: a decision whose operands are rewritten has an
  -- instance the rules for tests do not know.
  let r ← run {} e
  r.mkEqTrans (← run (← ext.getTheorems) r.expr)

/-- The first operation of the C side with its values as images. -/
def imgHead : TacticM Unit := withMainContext do
  let some x ← nextOp | return
  if x.hasLooseBVars then return
  let r ← imgSimp x
  if r.expr == x then return
  let h ← Term.exprToSyntax (← mkExpectedTypeHint (← r.getProof) (← mkEq x r.expr))
  evalTactic (← `(tactic| refine Equiv.Sim.head $h ?_))

/-- The members of a `struct stream` by their offset: the lemma that loads
one, and the one that stores one. -/
def members : List (Nat × Name × Name) :=
  [(8, ``StreamGen.At.load_fill, .anonymous), (16, ``StreamGen.At.load_write_buffer, .anonymous),
   (24, ``StreamGen.At.load_seek, .anonymous),
   (32, ``StreamGen.At.load_get_size, .anonymous),
   (56, ``StreamGen.At.load_pos, `store_pos),
   (64, ``StreamGen.At.load_eof, `store_eof),
   (68, ``StreamGen.At.load_mode, .anonymous), (80, ``StreamGen.At.load_priv, .anonymous),
   (176, ``StreamGen.At.load_read, `store_read),
   (184, ``StreamGen.At.load_seeks, `store_seeks),
   (192, ``StreamGen.At.load_requested, .anonymous),
   (196, ``StreamGen.At.load_start, `store_start),
   (200, ``StreamGen.At.load_cur, `store_cur),
   (204, ``StreamGen.At.load_stop, `store_stop),
   (208, ``StreamGen.At.load_mask, `store_mask),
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
    if off == 152 then
      return ← evalTactic (← `(tactic| first
        | refine Equiv.Sim.step (Equiv.FieldIs.load (by assumption)) ?_
        | refine Equiv.Sim.step (Equiv.FieldIs.load
            (Equiv.fieldIs_of_block (Equiv.StreamGen.SameBlock.same (by assumption)) (by assumption))) ?_
        | refine Equiv.Sim.step_known (Equiv.StreamGen.At.load_log ($hS).struct) (fun _ _ => ?_)))
    if off == 168 then
      let hn := mkIdent `hcancel
      return ← evalTactic (← `(tactic|
        refine Equiv.Sim.step_known (Equiv.StreamGen.At.load_cancel ($hS).struct) (fun _ $hn => ?_)))
    let some (_, l, _) := members.find? (·.1 == off) | throwError "tree_step: no member{indentExpr x}"
    evalTactic (← `(tactic| refine Equiv.Sim.step ($(mkIdent l) ($hS).struct) ?_))
  | ``Achates.Mem.loadBits =>
    evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_seekable ($hS).struct) ?_
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_fast_skip ($hS).struct) ?_
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_is_directory ($hS).struct) ?_
      | refine Equiv.Sim.step (Equiv.StreamGen.At.load_allow_partial_read ($hS).struct) ?_))
  | ``Achates.Mem.store =>
    let some off := offset (x.getArg! 2) | throwError "tree_step: a store{indentExpr x}"
    let some (_, _, l) := members.find? (·.1 == off) | throwError "tree_step: no member{indentExpr x}"
    if l.isAnonymous then throwError "tree_step: no store{indentExpr x}"
    imgHead
    Equiv.SimTactic.carry <| withNewHeld do evalTactic (← `(tactic|
      refine Equiv.Sim.step_ex (($hS).$(mkIdent l) _) (fun $newM $newS => ?_)))
  | _ => throwError "tree_step: no rule for{indentExpr x}"

elab "tree_step" : tactic => treeStep

/-- As many operations of the C side as need no choice. -/
macro "tree_steps" : tactic => `(tactic| repeat tree_step)

/-- The checked operations and their rules for `int` and `int64_t`. -/
def mathRules : List (Name × Name × Name) :=
  [(``Achates.SInt.add, ``Equiv.Sim.add32, ``Equiv.Sim.add64),
   (``Achates.SInt.sub, ``Equiv.Sim.sub32, ``Equiv.Sim.sub64),
   (``Achates.SInt.mul, ``Equiv.Sim.mul32, .anonymous),
   (``Achates.SInt.div, ``Equiv.Sim.half32, .anonymous)]

/-- The checked `int` operation the C side does next: undefined, or the
port's value `x`, with the port's operation `hx` and its number `hv`. -/
elab "tree_math " z:ident hx:ident hv:ident : tactic => do
  simNorm
  imgHead
  let some x ← withMainContext nextOp | throwError "tree_math: no operation"
  let some e := x.find? fun e => mathRules.any fun (n, _) => e.isAppOf n
    | throwError "tree_math: no checked operation{indentExpr x}"
  let some (_, r32, r64) := mathRules.find? fun (n, _) => e.isAppOf n | return
  let rule := mkIdent (if (e.getArg! 0).nat? == some 32 then r32 else r64)
  evalTactic (← `(tactic| refine $rule (fun $z $hx $hv => ?_)))

theorem ok_again {δ : Type} {x : Aeneas.Std.Result δ} {a b : δ} (h : x = .ok a) (h' : x = .ok b) : a = b := by
  rw [h, Aeneas.Std.Result.ok.injEq] at h'; exact h'

/-- The checked operation the C side does next, which `h` gives the value of
already: the port computed it once. -/
macro "tree_again " h:term : tactic => `(tactic| (
  tree_math z' hz' hzv'
  have he' := Equiv.TreeTactic.ok_again $h hz'
  clear hz' hzv'
  subst he'))

/-- The C side's next test as the port writes it. -/
elab "tree_cond" : tactic => do
  simNorm true
  withMainContext do
    let c := (← goalArgs)[3]!
    let .lam _ _ b _ := c | return
    let b := b.consumeMData
    let (e, rule) := if b.isAppOfArity ``Bind.bind 6 then ((b.getArg! 4).consumeMData, ``Equiv.Sim.cond_bind)
      else (b, ``Equiv.Sim.cond)
    unless e.isAppOfArity ``ite 5 do throwError "tree_cond: no test{indentExpr e}"
    let r ← imgSimp (e.getArg! 1)
    let h ← Term.exprToSyntax (← mkExpectedTypeHint (← r.getProof) (← mkEq (e.getArg! 1) r.expr))
    evalTactic (← `(tactic| refine $(mkIdent rule) $h ?_))

/-- Two tests that are the same after the round trips of a cast. -/
macro "img_iff" : tactic => `(tactic| first | exact Iff.rfl | (simp only [img]; done) | (simp; done))

set_option hygiene false in
/-- The test both sides do next, on conditions that are the same after
`tree_cond`, or each other's negation. -/
macro "tree_if" : tactic => `(tactic| (
  tree_port
  try refine Equiv.Sim.port (Equiv.port_ite_bind _ _ _) ?_
  tree_cond
  first
    | refine Equiv.Sim.ite_same Iff.rfl (fun _ hq => ?_) (fun _ hq => ?_)
    | refine Equiv.Sim.ite_bind_same Iff.rfl (fun _ hq => ?_) (fun _ hq => ?_)
    | refine Equiv.Sim.ite_flip Iff.rfl (fun _ hq => ?_) (fun _ hq => ?_)
    | refine Equiv.Sim.ite_bind_flip Iff.rfl (fun _ hq => ?_) (fun _ hq => ?_)
    | (refine Equiv.Sim.ite_same ?h_iff (fun _ hq => ?_) (fun _ hq => ?_); case h_iff => img_iff)
    | (refine Equiv.Sim.ite_bind_same ?h_iff (fun _ hq => ?_) (fun _ hq => ?_); case h_iff => img_iff)
    | (refine Equiv.Sim.ite_flip ?h_iff (fun _ hq => ?_) (fun _ hq => ?_); case h_iff => img_iff)
    | (refine Equiv.Sim.ite_bind_flip ?h_iff (fun _ hq => ?_) (fun _ hq => ?_); case h_iff => img_iff)))

/-- The C side's next test holds, or does not, by the proof given of it as
the port writes it. -/
macro "tree_yes " h:term : tactic =>
  `(tactic| (tree_cond; refine Equiv.Sim.if_true $h ?_))
macro "tree_no " h:term : tactic =>
  `(tactic| (tree_cond; refine Equiv.Sim.if_false $h ?_))

/-- The port's next test holds, or does not. -/
macro "port_yes " h:term : tactic => `(tactic| (
  tree_port
  try refine Equiv.Sim.port (Equiv.port_ite_bind _ _ _) ?_
  refine Equiv.Sim.port (ite_eq_left $h) ?_
  tree_port))
macro "port_no " h:term : tactic => `(tactic| (
  tree_port
  try refine Equiv.Sim.port (Equiv.port_ite_bind _ _ _) ?_
  refine Equiv.Sim.port (ite_eq_right $h) ?_
  tree_port))

/-- C's `!!x` as a `bool`. -/
theorem bool_int (x : Aeneas.Std.I32) :
    ((Achates.SInt.ofBool 32 (!(!(imI32 x != imI32 0#i32)))) != imI32 0#i32) = (x != 0#i32) := by
  have h : ∀ b : Bool, ((Achates.SInt.ofBool 32 (!(!b))) != imI32 0#i32) = b := by decide
  rw [h, img_sbne32]
  by_cases hx : x = 0#i32 <;> simp [hx]

/-- A bit-field of one bit against the port's `bool`. -/
@[img] theorem bit_ne (x : Bool) : (x.toNat != 0) = x := by cases x <;> rfl

/-- A test against 0 that both sides return. -/
theorem is_none (x : Aeneas.Std.I32) : (x != 0#i32) = (imI32 x != imI32 0#i32) := by
  rw [img_sbne32]
  by_cases h : x = 0#i32 <;> simp [h]

@[img] theorem bit_zero (x : Bool) : (x.toNat = 0) = (x = false) := by cases x <;> simp

/-- C's `int` of a test against 0. -/
@[img] theorem ofBool_ne (x : Bool) : (Achates.SInt.ofBool 32 x != imI32 0#i32) = x := by
  cases x <;> decide

/-- `0` cast to an `int64_t`. -/
@[img] theorem cast_none : Aeneas.Std.IScalar.cast .I64 (0#i32 : Aeneas.Std.I32) = 0#i64 := rfl

/-- The members of the streams the port writes out, each read as it is:
`stream_h.Stream` is one of several inductive types, so its members are
functions by a `match`. -/
elab "tree_proj" : tactic => do
 portNorm
 withMainContext do
  let args ← goalArgs
  let e ← Core.transform args[5]! (post := fun e => do
    if e.isAppOfArity ``Equiv.StreamGen.withNums 3 then
      if let some e' ← delta? e then return .visit e'.headBeta
    if let some (.str ``rmpv_stream.stream_h.Stream _) := e.getAppFn.constName? then
      if e.getAppNumArgs == 1 && e.appArg!.isAppOf ``rmpv_stream.stream_h.Stream.mk then
        if let some e' ← delta? e then return .done (← whnfCore e'.headBeta)
    return .continue)
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 5 e))]

/-- The port's next call by the equation given of it. -/
macro "port_ok " h:term : tactic => `(tactic| (
  tree_port
  refine Equiv.Sim.port (Equiv.bind_ok_of $h _) ?_
  tree_port))

/-- The C side with each value as an image of the port's. -/
macro "tree_img" : tactic => `(tactic| try conv => arg 2; simp -zeta -zetaUnused only [img])

/-- `Vec::is_empty` of a vector with bytes in it. -/
theorem vec_some {T : Type} {v : Aeneas.Std.alloc.vec.Vec T} (h : v.val.length ≠ 0) :
    Aeneas.Std.alloc.vec.Vec.is_empty v = .ok false := by
  simp [Aeneas.Std.alloc.vec.Vec.is_empty, Aeneas.Std.alloc.vec.Vec.length, h]

/-- `STREAM_MAX_BUFFER_SIZE`, which the port computes. -/
theorem max_port : rmpv_stream.stream_h.STREAM_MAX_BUFFER_SIZE = .ok 536870912#i32 := by
  unfold rmpv_stream.stream_h.STREAM_MAX_BUFFER_SIZE
  rw [show (512#i32 * 1024#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok 524288#i32 by
    with_unfolding_all rfl, Aeneas.Std.bind_ok]
  with_unfolding_all rfl

/-- The end of a branch at its join point `J`, by what `S` says of it. -/
macro "tree_rest " h:term : tactic => `(tactic| (
  tree_port
  tree_norm
  have hl := $h
  try simp only [img] at hl
  try simp only [img]
  exact hl))

/-- The fact that the literal at the pointer `p` of the statics is a string. -/
def literal (p : Expr) : TacticM Term := do
  let some n := p.consumeMData.constName? | throwError "tree_assert: no literal{indentExpr p}"
  let .str q s := n | throwError "tree_assert: {n}"
  return mkIdent (.str q ("c" ++ s))

/-- What the numbers known so far decide. -/
macro "tree_num" : tactic => `(tactic| first
  | assumption
  | (simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at *; img_omega)
  | img_omega
  | (simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, *]; done)
  | (simp [*]; done)
  | (simp only [Classical.not_not, Bool.not_eq_true, Bool.not_eq_false] at *; first | assumption | simp [*]; done))

/-- `STREAM_WRITE`, which the port computes. -/
theorem write_port : rmpv_stream.stream_h.STREAM_WRITE = .ok 1#i32 := by
  unfold rmpv_stream.stream_h.STREAM_WRITE
  with_unfolding_all rfl

/-- `1 << 0`. -/
theorem run_shl_none (m : Achates.Mem) :
    (liftM (Achates.SInt.shl (imI32 1#i32) ((0#i32 : Aeneas.Std.I32).val)) : Achates.M Achates.I32).run m =
      .ok (imI32 1#i32, m) := rfl

/-- C's assert against the port's `massert` at its head. -/
elab "tree_assert" : tactic => do
  portNorm
  evalTactic (← `(tactic| tree_cond))
  let hp := mkIdent `hp
  evalTactic (← `(tactic| refine Equiv.Sim.assert (by first | img_iff | (constructor <;> intro _ <;> tree_num)) ?_ (fun $hp => ?_)))
  let gs ← getGoals
  match gs with
  | g :: rest =>
    setGoals [g]
    withMainContext do
      let t ← instantiateMVars (← getMainTarget)
      let some e := t.find? fun e => e.isAppOfArity ``Achates.Libc.«__assert_fail» 4
        | throwError "tree_assert: no assert{indentExpr t}"
      let (a, b, c) := (← literal (e.getArg! 0), ← literal (e.getArg! 1), ← literal (e.getArg! 3))
      let hS := mkIdent `hS
      evalTactic (← `(tactic| exact fun _ => (Equiv.stops_assert ($hS).kept.ready $a $b $c _).bind _))
    setGoals ((← getGoals) ++ rest)
  | _ => return

end Equiv.TreeTactic
