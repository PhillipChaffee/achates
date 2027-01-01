import Equiv.FuelMono

/-!
# What a program's own steps leave of the world outside

`Achates.Mem.world` is the state of what lies outside the program, as a
number. Only a call of a function outside changes it. `Inward x` says that
`x` makes no such call: where it returns, the number is what it was. The
steps of the model are all of this kind, and so is an emitted function that
calls nothing outside.

The fact depends on each function's definition, so `inward` proves it for
one function, from its body, step by step, as `fuel_mono` does for its fuel.
For a step `f` with a name it takes a hypothesis about it, or else the
theorem `f.inward`, and where there is none it opens the definition.
-/

namespace Equiv
open Achates

/-- Where `x` returns, the world outside is as it was. -/
def Inward {α : Type} (x : M α) : Prop :=
  ∀ m a m', x.run m = .ok (a, m') → m'.world = m.world

/-- What is known of the world before a step holds after it. -/
theorem seen_carry {H : Type} {sees : Nat → H → Prop} {m m' : Mem} {h : H}
    (hw : sees m.world h) (he : m'.world = m.world) : sees m'.world h := he ▸ hw

namespace Inward

theorem pure {α : Type} (a : α) : Inward (Pure.pure a : M α) := by
  intro m b m' h
  cases h
  rfl

theorem throw {α : Type} (e : Err) : Inward (throw e : M α) := by
  intro m b m' h
  cases h

theorem ub {α : Type} (s : String) : Inward (Achates.ub s : M α) := throw _

theorem unsupported {α : Type} (s : String) : Inward (Achates.unsupported s : M α) := throw _

theorem lift {α : Type} (x : Except Err α) : Inward (liftM x : M α) := by
  intro m b m' h
  cases x with
  | error e => cases h
  | ok a => cases h; rfl

theorem get : Inward (get : M Mem) := by
  intro m b m' h
  cases h
  rfl

theorem modify {f : Mem → Mem} (hf : ∀ m, (f m).world = m.world) : Inward (modify f : M Unit) := by
  intro m b m' h
  cases h
  exact hf m

theorem bind {α β : Type} {x : M α} {k : α → M β} (hx : Inward x) (hk : ∀ a, Inward (k a)) :
    Inward (x >>= k) := by
  intro m b m' h
  rw [StateT.run_bind] at h
  cases hr : x.run m with
  | error e => rw [hr] at h; cases h
  | ok p =>
    rw [hr] at h
    exact (hk p.1 p.2 b m' h).trans (hx m p.1 p.2 hr)

theorem map {α β : Type} {x : M α} {f : α → β} (hx : Inward x) : Inward (f <$> x) := by
  rw [map_eq_pure_bind]
  exact bind hx fun _ => pure _

theorem ite {α : Type} {p : Prop} [Decidable p] {x y : M α} (hx : Inward x) (hy : Inward y) :
    Inward (if p then x else y) := by
  by_cases h : p
  · rwa [if_pos h]
  · rwa [if_neg h]

theorem loop {β : Type} {body : β → M (ForInStep β)} (hb : ∀ b, Inward (body b)) :
    ∀ n b, Inward (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ => throw _
  | succ n ih =>
    intro b
    refine bind (hb b) fun s => ?_
    cases s with
    | done b => exact pure _
    | yield b => exact ih b

theorem forIn_fuel {β : Type} {n : Nat} {init : β} {f : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, Inward (f u b)) : Inward (forIn (Fuel.mk n) init f) := loop (hf ()) n init

theorem forIn_once {β : Type} {init : β} {f : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, Inward (f u b)) : Inward (forIn Once.mk init f) := by
  refine bind (hf () init) fun s => ?_
  cases s <;> exact pure _

theorem foldrM {α β : Type} {f : α → β → M β} (hf : ∀ a b, Inward (f a b)) (init : β) (l : Array α) :
    Inward (l.foldrM f init) := by
  rw [← Array.foldrM_toList]
  induction l.toList with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.foldrM_cons]
    exact bind ih fun _ => hf _ _

theorem listMapM {α β : Type} {f : α → M β} (hf : ∀ a, Inward (f a)) (l : List α) :
    Inward (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact bind (hf a) fun _ => bind ih fun _ => pure _

theorem arrayMapM {α β : Type} {f : α → M β} (hf : ∀ a, Inward (f a)) (l : Array α) :
    Inward (l.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact map (listMapM hf _)

end Inward

namespace InwardTactic
open Lean Elab Tactic Meta

/-- Proves `Inward x` by the steps of `x`. -/
partial def inward : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return ← inward
  unless t.isAppOfArity ``Equiv.Inward 2 do throwError "inward: not an Inward goal{indentExpr t}"
  let x := t.appArg!.consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals inward
  let change (x' : Expr) : TacticM Unit := do
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (.app t.appFn! x')]
    inward
  -- A binding: a join point, proved once for every argument, or a value.
  if let some (ty, v, b) := Equiv.fuelLet? x then
    if ty.consumeMData.isForall then
      let g ← getMainGoal
      let α := t.getArg! 0
      let S ← withLocalDeclD `J ty fun J => do
        let p ← forallTelescope ty fun xs _ => do
          mkForallFVars xs (mkApp2 (mkConst ``Equiv.Inward) α (mkAppN J xs))
        mkLambdaFVars #[J] p
      let isM ← forallTelescope ty fun _ u => do
        return (← whnfR u).isAppOfArity ``StateT 4 || (← withReducible <| isDefEq u (.app (mkConst ``Achates.M) α))
      if isM then
        let all ← withLocalDeclD `J ty fun J => do
          withLocalDeclD `hJ (S.beta #[J]) fun hJ =>
            mkForallFVars #[J, hJ] (mkApp2 (mkConst ``Equiv.Inward) α (b.instantiate1 J))
        let g1 ← mkFreshExprSyntheticOpaqueMVar (S.beta #[v]) (← g.getTag)
        let g2 ← mkFreshExprSyntheticOpaqueMVar all (← g.getTag)
        g.assign (mkApp2 g2 v g1)
        let (_, g1) ← g1.mvarId!.intros
        let (_, g2) ← g2.mvarId!.introN 2
        let g1 ← g1.withContext do
          let u := (← g1.getType).consumeMData
          g1.replaceTargetDefEq (.app u.appFn! u.appArg!.headBeta)
        setGoals [g1]
        inward
        setGoals [g2]
        inward
        return
  let x' := Equiv.fuelZeta x
  if x' != x then return ← change x'
  if x.isAppOfArity ``Bind.bind 6 then
    return ← again (← `(tactic| refine Equiv.Inward.bind ?_ (fun _ => ?_)))
  if x.isAppOf ``Functor.map || x.isAppOf ``Functor.discard then
    return ← again (← `(tactic| (try unfold Functor.discard; refine Equiv.Inward.map ?_)))
  if x.isAppOf ``Pure.pure then return ← evalTactic (← `(tactic| exact Equiv.Inward.pure _))
  if x.isAppOf ``liftM then return ← evalTactic (← `(tactic| exact Equiv.Inward.lift _))
  if x.isAppOf ``MonadExcept.throw || x.isAppOf ``MonadExceptOf.throw then
    return ← evalTactic (← `(tactic| exact Equiv.Inward.throw _))
  if x.isAppOf ``MonadState.get || x.isAppOf ``MonadStateOf.get then
    return ← evalTactic (← `(tactic| exact Equiv.Inward.get))
  if x.isAppOf ``modify then return ← evalTactic (← `(tactic| exact Equiv.Inward.modify (fun _ => rfl)))
  if x.isAppOf ``Array.foldrM then return ← again (← `(tactic| refine Equiv.Inward.foldrM (fun _ _ => ?_) _ _))
  if x.isAppOf ``Array.mapM then return ← again (← `(tactic| refine Equiv.Inward.arrayMapM (fun _ => ?_) _))
  if x.isAppOf ``List.mapM then return ← again (← `(tactic| refine Equiv.Inward.listMapM (fun _ => ?_) _))
  if x.isAppOf ``ForIn.forIn then
    return ← again (← `(tactic| first
      | refine Equiv.Inward.forIn_fuel (fun _ _ => ?_)
      | refine Equiv.Inward.forIn_once (fun _ _ => ?_)))
  if x.isAppOf ``ite then return ← again (← `(tactic| refine Equiv.Inward.ite ?_ ?_))
  if x.isAppOf ``dite || (← isMatcherApp x) then return ← again (← `(tactic| split))
  -- What a hypothesis says: of a join point, or of a function outside.
  let head := x.getAppFn.consumeMData
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let u ← instantiateMVars d.type
    let fits ← forallTelescope u fun _ u => return u.isAppOfArity ``Equiv.Inward 2 && u.appArg!.headBeta.getAppFn == head
    if fits then
      let s ← saveState
      try
        setGoals (← g.apply d.toExpr)
        allGoals inward
        return
      catch _ => s.restore
  let some f := head.constName? | throwError "inward: no step for{indentExpr x}"
  let known := f ++ `inward
  if (← getEnv).contains known then
    let gs ← g.apply (← mkConstWithFreshMVarLevels known)
    setGoals gs
    return ← allGoals inward
  -- The function in an instance.
  if let some i := (← getEnv).getProjectionFnInfo? f then
    if i.fromClass then
      let some x' ← unfoldDefinition? x | throwError "inward: nothing is known of{indentExpr x}"
      let x' ← whnfCore x'
      if x' == x || x'.getAppFn.isConstOf f || x'.getAppFn.isProj then
        throwError "inward: nothing is known of{indentExpr x}"
      return ← change x'
  let some _ := ((← getEnv).find? f).bind (·.value?) | throwError "inward: {f} has no body"
  again (← `(tactic| unfold $(mkIdent f):ident))

/-- `Inward` of a program, by its steps. -/
elab "inward" : tactic => inward

end InwardTactic

/-! ## The model's own steps -/

namespace Inward
open InwardTactic

theorem _root_.Achates.Mem.access.inward (p : Ptr) (n al : Nat) (w : Bool) : Inward (Mem.access p n al w) := by inward
theorem _root_.Achates.Mem.loadBytes.inward (p : Ptr) (n al : Nat) : Inward (Mem.loadBytes p n al) := by inward
theorem _root_.Achates.Mem.storeBytes.inward (p : Ptr) (bs : Array MByte) (al : Nat) : Inward (Mem.storeBytes p bs al) := by
  inward
theorem _root_.Achates.Mem.load.inward (α : Type) [CVal α] (p : Ptr) : Inward (Mem.load α p) := by inward
theorem _root_.Achates.Mem.store.inward {α : Type} [CVal α] (p : Ptr) (v : α) : Inward (Mem.store p v) := by inward
theorem _root_.Achates.Mem.loadByte.inward (p : Ptr) : Inward (Mem.loadByte p) := by inward
theorem _root_.Achates.Mem.loadBits.inward (p : Ptr) (s w : Nat) : Inward (Mem.loadBits p s w) := by inward
theorem _root_.Achates.Mem.storeBits.inward (p : Ptr) (s w v : Nat) : Inward (Mem.storeBits p s w v) := by inward
theorem _root_.Achates.Mem.alloc.inward (k : BlockKind) (s al : Nat) (f : MByte) : Inward (Mem.alloc k s al f) := by inward
theorem _root_.Achates.Mem.popFrame.inward (ps : List Ptr) : Inward (Mem.popFrame ps) := by inward
theorem _root_.Achates.Ptr.live.inward (p : Ptr) : Inward p.live := by inward
theorem _root_.Achates.Ptr.add.inward (p : Ptr) (es : Nat) (i : Int) : Inward (p.add es i) := by inward
theorem _root_.Achates.Ptr.diff.inward (p q : Ptr) (es : Nat) : Inward (p.diff q es) := by inward
theorem _root_.Achates.Ptr.eq.inward [Adjacency] (p q : Ptr) : Inward (Ptr.eq p q) := by inward
theorem _root_.Achates.Ptr.cmp.inward (p q : Ptr) (f : Int → Int → Bool) : Inward (Ptr.cmp p q f) := by inward
theorem _root_.Achates.Ptr.toNat.inward (p : Ptr) : Inward p.toNat := by inward

theorem _root_.Achates.Talloc.strnBytes.inward (s : Ptr) : ∀ n i acc, Inward (Talloc.strnBytes s n i acc) := by
  intro n
  induction n with
  | zero => intro i acc; exact pure _
  | succ n ih => intro i acc; unfold Talloc.strnBytes; inward

theorem _root_.Achates.Libc.memchr.go.inward (s : Ptr) (c : UInt8) : ∀ n i, Inward (Libc.memchr.go s c n i) := by
  intro n
  induction n with
  | zero => intro i; exact pure _
  | succ n ih => intro i; unfold Libc.memchr.go; inward

theorem _root_.Achates.Libc.cstr.go.inward (s : Ptr) : ∀ n i acc, Inward (Libc.cstr.go s n i acc) := by
  intro n
  induction n with
  | zero => intro i acc; exact throw _
  | succ n ih => intro i acc; unfold Libc.cstr.go; inward

theorem _root_.Achates.Libc.strncmp.go.inward (a b : Ptr) : ∀ n i, Inward (Libc.strncmp.go a b n i) := by
  intro n
  induction n with
  | zero => intro i; exact pure _
  | succ n ih => intro i; unfold Libc.strncmp.go; inward

theorem _root_.Achates.Libc.cstr.inward (s : Ptr) : Inward (Libc.cstr s) := by inward
theorem _root_.Achates.Libc.memcpy.inward (p q : Ptr) (n : U64) : Inward (Libc.memcpy p q n) := by inward
theorem _root_.Achates.Libc.memcmp.inward (p q : Ptr) (n : U64) : Inward (Libc.memcmp p q n) := by inward
theorem _root_.Achates.Talloc.block.inward (s : String) (p : Ptr) : Inward (Talloc.block s p) := by inward
theorem _root_.Achates.Talloc.ta_alloc_size.inward (p : Ptr) (n : U64) : Inward (Talloc.ta_alloc_size p n) := by inward
theorem _root_.Achates.Talloc.ta_free.inward (p : Ptr) : Inward (Talloc.ta_free p) := by inward
theorem _root_.Achates.Talloc.ta_realloc_size.inward (p q : Ptr) (n : U64) : Inward (Talloc.ta_realloc_size p q n) := by inward

end Inward
end Equiv
