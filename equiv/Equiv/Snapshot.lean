import Equiv.Tables

/-!
# What the static initialiser leaves in memory, in one walk

`eff_run` (`Equiv/Tables.lean`) follows `Statics.init` for one block. A
table whose entries point to other static objects asks for dozens of
blocks. `snapshot` follows `init` once and keeps every block: the memory as
a function of the block's number (`Snap`), one `set` for each operation.
The function and the proof are declared as auxiliary constants, so a
goal that reads a block holds only a name.
-/

namespace Equiv
open Achates

/-- The memory by its blocks. -/
abbrev Snap := Nat → Option Block

/-- `s` with block `e` changed by `g`. -/
def Snap.set (s : Snap) (e : Nat) (g : Option Block → Option Block) : Snap :=
  fun b => bif Nat.beq b e then g (s b) else s b

/-- The memory before the first static object. -/
def Snap.empty : Snap := fun _ => none

/-- If `f` succeeds from a memory whose blocks are `pre`, it returns `v` and
the blocks are `post`. -/
structure Walk {α : Type} (f : M α) (v : α) (pre post : Snap) : Prop where
  out : ∀ m a m', f.run m = .ok (a, m') → (∀ b, m.blocks[b]? = pre b) →
    a = v ∧ ∀ b, m'.blocks[b]? = post b

theorem Walk.bind {α β : Type} {f : M α} {k : α → M β} {v : α} {w : β} {pre mid post : Snap}
    (hf : Walk f v pre mid) (hk : Walk (k v) w mid post) : Walk (f >>= k) w pre post := by
  refine ⟨fun m r m' h hpre => ?_⟩
  simp only [StateT.run_bind] at h
  cases hfm : f.run m with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, m1⟩ := p
    rw [hfm] at h
    obtain ⟨rfl, h1⟩ := hf.out _ _ _ hfm hpre
    exact hk.out _ _ _ h h1

theorem Walk.pure {α : Type} (a : α) (pre : Snap) : Walk (Pure.pure a : M α) a pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  cases h
  exact ⟨rfl, hpre⟩

/-- From the rules for one block. -/
theorem Walk.of_eff {f : M Unit} {e : Nat} {g : Option Block → Option Block} {pre : Snap}
    (hs : ∀ m a m', f.run m = .ok (a, m') → m.blocks[e]? = pre e → m'.blocks[e]? = g (pre e))
    (ho : ∀ b, b ≠ e → Eff b f (fun _ => True) (pre b) (pre b)) : Walk f () pre (pre.set e g) := by
  refine ⟨fun m r m' h hpre => ⟨rfl, fun b => ?_⟩⟩
  unfold Snap.set
  by_cases hb : b = e
  · subst hb
    rw [Nat.beq_refl]
    exact hs _ _ _ h (hpre _)
  · have hn : Nat.beq b e = false := by
      rw [← Bool.not_eq_true]
      exact fun h => hb (Nat.eq_of_beq_eq_true h)
    rw [hn]
    exact ((ho b hb).out _ _ _ h (hpre b)).2

theorem Walk.allocStatic (e size align : Nat) (pre : Snap) :
    Walk (Mem.allocStatic e size align) () pre (pre.set e fun _ =>
      some ⟨Array.replicate size (.byte 0), align, true, false, .static, none, none⟩) :=
  .of_eff (fun _ _ _ h _ => ((Eff.allocStatic_same e size align _).out _ _ _ h rfl).2)
    fun _ hb => .allocStatic_other _ _ _ hb

theorem Walk.allocString (e : Nat) (bytes : List Nat) (size : Nat) (pre : Snap) :
    Walk (Mem.allocString e bytes size) () pre (pre.set e fun _ =>
      some ⟨write (Array.replicate size (.byte 0)) 0 (rawBytes bytes), 1, true, true, .static,
        none, none⟩) :=
  .of_eff (fun _ _ _ h _ => ((Eff.allocString_same e bytes size _).out _ _ _ h rfl).2)
    fun _ hb => .allocString_other _ _ _ hb

theorem Walk.allocOpaque (e size align : Nat) (pre : Snap) :
    Walk (Mem.allocOpaque e size align) () pre (pre.set e fun _ =>
      some ⟨write (Array.replicate size (.byte 0)) 0 (Array.replicate size Mem.opaqueByte), align,
        true, false, .static, none, none⟩) :=
  .of_eff (fun _ _ _ h _ => ((Eff.allocOpaque_same e size align _).out _ _ _ h rfl).2)
    fun _ hb => .allocOpaque_other _ _ _ hb

/-- `blk` read-only. -/
def Snap.lock (blk : Option Block) : Option Block := blk.map fun blk => { blk with readonly := true }

theorem Walk.setReadonly (e : Nat) (pre : Snap) :
    Walk (Mem.setReadonly e) () pre (pre.set e Snap.lock) :=
  .of_eff (fun _ _ _ h hp => by
    rw [setReadonly_ok h, Array.getElem?_modify, if_pos rfl, hp]
    rfl) fun _ hb => .setReadonly_other _ hb

/-- `blk` with the bytes `bs` from `off` on. -/
def Snap.write (off : Int) (bs : Array MByte) (blk : Option Block) : Option Block :=
  blk.map fun blk => { blk with data := Equiv.write blk.data off.toNat bs }

theorem Walk.storeBytes (e : Nat) (off : Int) (bs : Array MByte) (al : Nat) (pre : Snap) :
    Walk (Mem.storeBytes (.obj e off) bs al) () pre (pre.set e (Snap.write off bs)) :=
  .of_eff (fun _ _ _ h hp => by
    rw [storeBytes_ok h, Array.getElem?_modify, if_pos rfl, hp]
    rfl) fun _ hb => .storeBytes_other _ _ _ _ hb

theorem Walk.storeList {α : Type} [CVal α] (e : Nat) (off : Int) (vs : List α) (pre : Snap) :
    Walk (Mem.storeList (.obj e off) vs) () pre (pre.set e (Snap.write off (encList vs))) :=
  ⟨fun m r m' h hp => (Walk.storeBytes e off _ _ pre).out m r m' (storeList_ok h) hp⟩

theorem Walk.store {α : Type} [CVal α] (e : Nat) (off : Int) (v : α) (pre : Snap) :
    Walk (Mem.store (.obj e off) v) () pre (pre.set e (Snap.write off (CVal.encode v))) :=
  ⟨fun m r m' h hp => (Walk.storeBytes e off _ _ pre).out m r m' (store_ok h) hp⟩

theorem Walk.storeRaw (e : Nat) (off : Int) (bytes : List Nat) (pre : Snap) :
    Walk (Mem.storeRaw (.obj e off) bytes) () pre (pre.set e (Snap.write off (rawBytes bytes))) :=
  Walk.storeBytes e off _ _ pre

theorem Walk.zero (e : Nat) (off : Int) (n : Nat) (pre : Snap) :
    Walk (Mem.zero (.obj e off) n) () pre
      (pre.set e (Snap.write off (Array.replicate n (.byte 0)))) :=
  Walk.storeBytes e off _ _ pre

theorem Walk.add (e : Nat) (off : Int) (es : Nat) (i : Int) (pre : Snap) :
    Walk (Ptr.add (.obj e off) es i) (.obj e (off + i * es)) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  obtain ⟨rfl, rfl⟩ := add_ok h
  exact ⟨rfl, hpre⟩

/-- The value of an integer operation that did not fail. -/
def liftedValue {α : Type} [Inhabited α] (e : Except Err α) : α :=
  match e with
  | .ok a => a
  | .error _ => default

theorem Walk.lift {α : Type} [Inhabited α] (e : Except Err α) (pre : Snap) :
    Walk (liftM e : M α) (liftedValue e) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  cases e with
  | error _ => cases h
  | ok a => cases h; exact ⟨rfl, hpre⟩

/-- What `f`, run from the empty memory, leaves in block `b`. -/
theorem Walk.init {f : M Unit} {post : Snap} (h : Walk f () Snap.empty post) {m0 : Mem}
    (h0 : f.run {} = .ok ((), m0)) (b : Nat) {blk : Option Block} (hb : post b = blk) :
    m0.blocks[b]? = blk :=
  hb ▸ (h.out {} () m0 h0 fun _ => rfl).2 b

end Equiv

open Lean Meta in
/-- What `f` returns, the blocks after it, and the proof, from the blocks
`pre`. -/
partial def Equiv.walk (f pre : Expr) : MetaM (Expr × Expr × Expr) := do
  let f := f.headBeta
  let block (p : Expr) : MetaM (Expr × Expr) := do
    let p ← whnfD p
    unless p.isAppOfArity ``Achates.Ptr.obj 2 do throwError "snapshot: no object pointer{indentExpr p}"
    return (p.getArg! 0, p.getArg! 1)
  let rule (n : Name) (args : Array Expr) : MetaM (Expr × Expr × Expr) := do
    let h ← mkAppM n (args.push pre)
    let ty ← instantiateMVars (← inferType h)
    return (ty.getArg! 2, ty.getArg! 4, h)
  match f.getAppFnArgs with
  | (``Bind.bind, #[_, _, α, β, x, k]) =>
    let (v, mid, h1) ← walk x pre
    let (w, post, h2) ← walk (mkApp k v) mid
    let h := mkAppN (mkConst ``Equiv.Walk.bind) #[α, β, x, k, v, w, pre, mid, post, h1, h2]
    return (w, post, h)
  | (``Pure.pure, #[_, _, _, a]) => rule ``Equiv.Walk.pure #[a]
  | (``Achates.Mem.allocStatic, #[e, s, a]) => rule ``Equiv.Walk.allocStatic #[e, s, a]
  | (``Achates.Mem.allocString, #[e, b, s]) => rule ``Equiv.Walk.allocString #[e, b, s]
  | (``Achates.Mem.allocOpaque, #[e, s, a]) => rule ``Equiv.Walk.allocOpaque #[e, s, a]
  | (``Achates.Mem.setReadonly, #[e]) => rule ``Equiv.Walk.setReadonly #[e]
  | (``Achates.Mem.storeList, #[_, _, p, vs]) =>
    let (e, o) ← block p
    rule ``Equiv.Walk.storeList #[e, o, vs]
  | (``Achates.Mem.store, #[_, _, p, v]) =>
    let (e, o) ← block p
    rule ``Equiv.Walk.store #[e, o, v]
  | (``Achates.Mem.storeRaw, #[p, b]) =>
    let (e, o) ← block p
    rule ``Equiv.Walk.storeRaw #[e, o, b]
  | (``Achates.Mem.zero, #[p, n]) =>
    let (e, o) ← block p
    rule ``Equiv.Walk.zero #[e, o, n]
  | (``Achates.Ptr.add, #[p, es, i]) =>
    let (e, o) ← block p
    rule ``Equiv.Walk.add #[e, o, es, i]
  | (``liftM, _) => rule ``Equiv.Walk.lift #[f.appArg!]
  | (n, #[]) =>
    let some f' ← delta? f | throwError "snapshot: no rule for {n}"
    walk f' pre
  | (n, _) => throwError "snapshot: no rule for {n}"

open Lean Elab Tactic Meta in
/-- `snapshot h0 as hw`: from `h0 : init.run {} = .ok ((), m0)`, the blocks of
`m0` as `hw : Walk init () Snap.empty post`, where `post` is an auxiliary
constant. -/
elab "snapshot " h0:ident " as " hw:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h0.getId).type
  let some (_, l, _) := ty.eq? | throwError "snapshot: no run of an initialiser"
  let some init := l.find? fun e => e.isConst && e.constName!.getString! == "init"
    | throwError "snapshot: no initialiser"
  let (v, post, h) ← Equiv.walk init (mkConst ``Equiv.Snap.empty)
  let post' ← mkAuxDefinition (← mkAuxDeclName `_snap) (mkConst ``Equiv.Snap) post (compile := false)
  let stmt ← mkAppM ``Equiv.Walk #[init, v, mkConst ``Equiv.Snap.empty, post']
  let pf ← mkAuxLemma [] stmt h
  let g ← (← getMainGoal).assert hw.getId stmt (mkConst pf)
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

open Lean Meta in
/-- Block `b` of the blocks `s`, written out. -/
partial def Equiv.snapBlock (s : Expr) (b : Nat) : MetaM Expr := do
  let some s ← (if s.isConst then delta? s else return some s) | throwError "snapshot: no blocks{indentExpr s}"
  let (``Equiv.Snap.set, #[s, e, g]) := s.getAppFnArgs
    | throwError "snapshot: block {b} is never made"
  let some e := (← whnfD e).nat? <|> (← whnfD e).rawNatLit? <|> e.nat?
    | throwError "snapshot: no number for a block{indentExpr e}"
  unless e == b do return ← snapBlock s b
  if g.isLambda then return g.bindingBody!
  let old ← snapBlock s b
  let some (blk) := old.app2? ``Option.some |>.map (·.2) | throwError "snapshot: no block{indentExpr old}"
  let f := blk.getAppArgs
  let f' ← match g.getAppFnArgs with
    | (``Equiv.Snap.write, #[off, bs]) =>
      pure (f.set! 0 (mkApp3 (mkConst ``Equiv.write) f[0]! (mkApp (mkConst ``Int.toNat) off) bs))
    | (``Equiv.Snap.lock, #[]) => pure (f.set! 3 (mkConst ``Bool.true))
    | _ => throwError "snapshot: no change{indentExpr g}"
  return mkApp2 old.getAppFn (old.getArg! 0) (mkAppN blk.getAppFn f')

open Lean Elab Tactic Meta in
/-- `block_of hw` proves `post b = ?blk` for a closed `b` and the blocks `post` of a
`snapshot`. -/
elab "block_of" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, l, r) := ty.eq? | throwError "block_of: no equation"
  let .app s b := l | throwError "block_of: no block asked for"
  let bn ← whnfD b
  let some n := bn.nat? <|> bn.rawNatLit? <|> b.nat? | throwError "block_of: no number{indentExpr b}"
  let v ← Equiv.snapBlock s n
  unless ← isDefEq r v do throwError "block_of: another shape than{indentExpr r}"
  g.assign (← mkEqRefl v)
