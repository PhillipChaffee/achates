import Equiv.Lemmas
/-!
Static tables: a C `static const` array of integers against the Aeneas
constant array the port reads.

* `Eff`, `eff_run`: what `Statics.init` leaves in one block, found by
  following the initialiser rule by rule on that block alone. Nothing is
  evaluated: the block's data comes out as the chain of writes made to it.
* `Holds`, `HoldsPre`, `holds_run`: that chain of writes as a list of
  integers.
* `TabView`, `IsTable`, `static_table`: the statement that a C object is a
  Rust constant, and its proof; the only computation is the kernel's
  comparison of the two lists.
* `Table.load_u`, `Table.load_s`, `Table.add`, `r_index*`: reading a table
  on either side, as an `if` over the index.
* `use_table`, `equiv_tables`: the proof script for loop-free functions
  with scalar arguments that read tables. `tab_split` follows the `if`s of
  both sides one at a time, `tab_close` is `bvk` with the bounds of masked
  values, `idx_unify1` reconciles the index of `t[a][b]`.
* `equiv_tables_auto`: the same from a generated theorem's unfold list
  alone; it finds the table pairs by name.
-/
open Achates
namespace Equiv

/-- If `f` succeeds from a memory whose block `b` is `pre`, its result
satisfies `Q` and block `b` is `post` afterwards. -/
structure Eff {α : Type} (b : Nat) (f : M α) (Q : α → Prop) (pre post : Option Block) : Prop where
  out : ∀ m a m', f.run m = .ok (a, m') → m.blocks[b]? = pre → Q a ∧ m'.blocks[b]? = post

theorem Eff.bind {α β : Type} {b : Nat} {f : M α} {k : α → M β} {Q : α → Prop} {Q' : β → Prop}
    {pre mid post : Option Block}
    (hf : Eff b f Q pre mid) (hk : ∀ a, Q a → Eff b (k a) Q' mid post) :
    Eff b (f >>= k) Q' pre post := by
  refine ⟨fun m r m' h hpre => ?_⟩
  simp only [StateT.run_bind] at h
  cases hfm : f.run m with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, m1⟩ := p
    rw [hfm] at h
    obtain ⟨qa, e1⟩ := hf.out m a m1 hfm hpre
    exact (hk a qa).out m1 r m' h e1

theorem Eff.pure {α : Type} (b : Nat) (a : α) (pre : Option Block) :
    Eff b (Pure.pure a : M α) (fun _ => True) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  cases h
  exact ⟨trivial, hpre⟩

theorem alloc_ok {kind size align fill} {m : Mem} {p m'}
    (h : (Mem.alloc kind size align fill).run m = .ok (p, m')) :
    p = .obj m.blocks.size 0 ∧
      m'.blocks = m.blocks.push { data := Array.replicate size fill, align, kind } := by
  by_cases hs : size < Mem.allocLimit
  · rw [run_alloc _ _ _ _ _ hs] at h
    cases h
    exact ⟨rfl, rfl⟩
  · unfold Mem.alloc at h
    rw [if_pos (Nat.le_of_not_lt hs)] at h
    cases h

theorem allocStatic_ok {e size align} {m : Mem} {u m'}
    (h : (Mem.allocStatic e size align).run m = .ok (u, m')) :
    m.blocks.size = e ∧
      m'.blocks = m.blocks.push { data := Array.replicate size (.byte 0), align, kind := .static } := by
  unfold Mem.allocStatic at h
  simp only [StateT.run_bind] at h
  cases ha : (Mem.alloc .static size align (.byte 0)).run m with
  | error e => rw [ha] at h; cases h
  | ok p =>
    obtain ⟨p, m1⟩ := p
    rw [ha] at h
    obtain ⟨rfl, hm1⟩ := alloc_ok ha
    simp only [Equiv.except_bind_ok] at h
    by_cases hp : (Ptr.obj m.blocks.size 0 != Ptr.obj e 0) = true
    · rw [if_pos hp] at h; cases h
    · rw [if_neg hp] at h
      cases h
      simp only [bne_iff_ne, ne_eq, Ptr.obj.injEq, and_true, Decidable.not_not] at hp
      exact ⟨hp, hm1⟩

theorem Eff.allocStatic_same (b size align : Nat) (pre : Option Block) :
    Eff b (Mem.allocStatic b size align) (fun _ => True) pre
      (some ⟨Array.replicate size (.byte 0), align, true, false, .static, none, none⟩) := by
  refine ⟨fun m r m' h _ => ?_⟩
  obtain ⟨hs, hb⟩ := allocStatic_ok h
  refine ⟨trivial, ?_⟩
  rw [hb, ← hs]
  simp

theorem Eff.allocStatic_other {b e : Nat} (size align : Nat) (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.allocStatic e size align) (fun _ => True) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  obtain ⟨hs, hb⟩ := allocStatic_ok h
  refine ⟨trivial, ?_⟩
  rw [hb, ← hpre, Array.getElem?_push]
  rw [if_neg (by omega)]

theorem setReadonly_ok {e} {m : Mem} {u m'} (h : (Mem.setReadonly e).run m = .ok (u, m')) :
    m'.blocks = m.blocks.modify e fun blk => { blk with readonly := true } := by
  cases h; rfl

theorem Eff.setReadonly_same (b : Nat) (d al lv ro kd par dt) :
    Eff b (Mem.setReadonly b) (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨d, al, lv, true, kd, par, dt⟩) := by
  refine ⟨fun m r m' h hpre => ?_⟩
  refine ⟨trivial, ?_⟩
  rw [setReadonly_ok h, Array.getElem?_modify, if_pos rfl, hpre]; rfl

theorem Eff.setReadonly_other {b e : Nat} (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.setReadonly e) (fun _ => True) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  refine ⟨trivial, ?_⟩
  rw [setReadonly_ok h, Array.getElem?_modify, if_neg (Ne.symm hne), hpre]

theorem access_ok {p : Ptr} {n al : Nat} {w : Bool} {m : Mem} {x m'}
    (h : (Mem.access p n al w).run m = .ok (x, m')) :
    m' = m ∧ ∃ b off, p = .obj b off ∧ x = (b, off.toNat) := by
  unfold Mem.access at h
  cases p with
  | null => cases h
  | fn _ => cases h
  | addr a => cases h
  | obj b off =>
    simp only [StateT.run_bind, StateT.run_get, Equiv.except_bind_ok, Equiv.except_pure] at h
    split at h
    · split_ifs at h <;> first | (cases h; exact ⟨rfl, _, _, rfl, rfl⟩) | cases h
    · cases h

theorem storeBytes_ok {b : Nat} {off : Int} {bs : Array MByte} {al : Nat} {m : Mem} {u m'}
    (h : (Mem.storeBytes (.obj b off) bs al).run m = .ok (u, m')) :
    m'.blocks = m.blocks.modify b fun blk => { blk with data := write blk.data off.toNat bs } := by
  unfold Mem.storeBytes at h
  simp only [StateT.run_bind] at h
  cases ha : (Mem.access (.obj b off) bs.size al true).run m with
  | error e => rw [ha] at h; cases h
  | ok p =>
    obtain ⟨x, m1⟩ := p
    rw [ha] at h
    obtain ⟨rfl, b', off', hp, rfl⟩ := access_ok ha
    cases hp
    cases h
    rfl

theorem Eff.storeBytes_same (b : Nat) (off : Int) (bs : Array MByte) (al' : Nat) (d al lv ro kd par dt) :
    Eff b (Mem.storeBytes (.obj b off) bs al') (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨write d off.toNat bs, al, lv, ro, kd, par, dt⟩) := by
  refine ⟨fun m r m' h hpre => ?_⟩
  refine ⟨trivial, ?_⟩
  rw [storeBytes_ok h, Array.getElem?_modify, if_pos rfl, hpre]; rfl

theorem Eff.storeBytes_other {b e : Nat} (off : Int) (bs : Array MByte) (al' : Nat)
    (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.storeBytes (.obj e off) bs al') (fun _ => True) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  refine ⟨trivial, ?_⟩
  rw [storeBytes_ok h, Array.getElem?_modify, if_neg (Ne.symm hne), hpre]

/-- The bytes `Mem.storeList` writes. -/
def encList {α : Type} [CVal α] (vs : List α) : Array MByte :=
  vs.foldl (init := #[]) fun acc v => acc ++ CVal.encode v

theorem storeList_ok {α : Type} [CVal α] {p : Ptr} {vs : List α} {m : Mem} {u m'}
    (h : (Mem.storeList p vs).run m = .ok (u, m')) :
    (Mem.storeBytes p (encList vs) (CVal.align α)).run m = .ok (u, m') := by
  unfold Mem.storeList at h
  split at h
  · cases h
  · exact h

theorem Eff.storeList_same {α : Type} [CVal α] (b : Nat) (off : Int) (vs : List α) (d al lv ro kd par dt) :
    Eff b (Mem.storeList (.obj b off) vs) (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨write d off.toNat (encList vs), al, lv, ro, kd, par, dt⟩) :=
  ⟨fun m r m' h hpre => (Eff.storeBytes_same b off _ _ d al lv ro kd par dt).out m r m' (storeList_ok h) hpre⟩

theorem Eff.storeList_other {α : Type} [CVal α] {b e : Nat} (off : Int) (vs : List α)
    (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.storeList (.obj e off) vs) (fun _ => True) pre pre :=
  ⟨fun m r m' h hpre => (Eff.storeBytes_other off _ _ pre hne).out m r m' (storeList_ok h) hpre⟩

theorem store_ok {α : Type} [CVal α] {p : Ptr} {v : α} {m : Mem} {u m'}
    (h : (Mem.store p v).run m = .ok (u, m')) :
    (Mem.storeBytes p (CVal.encode v) (CVal.align α)).run m = .ok (u, m') := by
  unfold Mem.store at h
  split at h
  · cases h
  · exact h

theorem Eff.store_same {α : Type} [CVal α] (b : Nat) (off : Int) (v : α) (d al lv ro kd par dt) :
    Eff b (Mem.store (.obj b off) v) (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨write d off.toNat (CVal.encode v), al, lv, ro, kd, par, dt⟩) :=
  ⟨fun m r m' h hpre => (Eff.storeBytes_same b off _ _ d al lv ro kd par dt).out m r m' (store_ok h) hpre⟩

theorem Eff.store_other {α : Type} [CVal α] {b e : Nat} (off : Int) (v : α)
    (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.store (.obj e off) v) (fun _ => True) pre pre :=
  ⟨fun m r m' h hpre => (Eff.storeBytes_other off _ _ pre hne).out m r m' (store_ok h) hpre⟩

theorem Eff.zero_same (b : Nat) (off : Int) (n : Nat) (d al lv ro kd par dt) :
    Eff b (Mem.zero (.obj b off) n) (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨write d off.toNat (Array.replicate n (.byte 0)), al, lv, ro, kd, par, dt⟩) :=
  Eff.storeBytes_same b off _ _ d al lv ro kd par dt

theorem Eff.zero_other {b e : Nat} (off : Int) (n : Nat) (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.zero (.obj e off) n) (fun _ => True) pre pre :=
  Eff.storeBytes_other off _ _ pre hne

/-- The bytes `Mem.storeRaw` writes. -/
def rawBytes (bytes : List Nat) : Array MByte := bytes.toArray.map fun b => .byte (UInt8.ofNat b)

theorem Eff.storeRaw_same (b : Nat) (off : Int) (bytes : List Nat) (d al lv ro kd par dt) :
    Eff b (Mem.storeRaw (.obj b off) bytes) (fun _ => True) (some ⟨d, al, lv, ro, kd, par, dt⟩)
      (some ⟨write d off.toNat (rawBytes bytes), al, lv, ro, kd, par, dt⟩) :=
  Eff.storeBytes_same b off _ _ d al lv ro kd par dt

theorem Eff.storeRaw_other {b e : Nat} (off : Int) (bytes : List Nat) (pre : Option Block)
    (hne : b ≠ e) : Eff b (Mem.storeRaw (.obj e off) bytes) (fun _ => True) pre pre :=
  Eff.storeBytes_other off _ _ pre hne

theorem Eff.allocString_same (b : Nat) (bytes : List Nat) (size : Nat) (pre : Option Block) :
    Eff b (Mem.allocString b bytes size) (fun _ => True) pre
      (some ⟨write (Array.replicate size (.byte 0)) 0 (rawBytes bytes), 1, true, true, .static, none, none⟩) :=
  Eff.bind (Eff.allocStatic_same b size 1 pre) fun _ _ =>
    Eff.bind (Eff.storeBytes_same b 0 _ _ _ _ _ _ _ _ _) fun _ _ => Eff.setReadonly_same b _ _ _ _ _ _ _

theorem Eff.allocString_other {b e : Nat} (bytes : List Nat) (size : Nat) (pre : Option Block)
    (hne : b ≠ e) : Eff b (Mem.allocString e bytes size) (fun _ => True) pre pre :=
  Eff.bind (Eff.allocStatic_other size 1 pre hne) fun _ _ =>
    Eff.bind (Eff.storeBytes_other 0 _ _ pre hne) fun _ _ => Eff.setReadonly_other pre hne

theorem Eff.allocOpaque_same (b size align : Nat) (pre : Option Block) :
    Eff b (Mem.allocOpaque b size align) (fun _ => True) pre
      (some ⟨write (Array.replicate size (.byte 0)) 0 (Array.replicate size Mem.opaqueByte), align,
        true, false, .static, none, none⟩) :=
  Eff.bind (Eff.allocStatic_same b size align pre) fun _ _ => Eff.storeBytes_same b 0 _ _ _ _ _ _ _ _ _

theorem Eff.allocOpaque_other {b e : Nat} (size align : Nat) (pre : Option Block) (hne : b ≠ e) :
    Eff b (Mem.allocOpaque e size align) (fun _ => True) pre pre :=
  Eff.bind (Eff.allocStatic_other size align pre hne) fun _ _ => Eff.storeBytes_other 0 _ _ pre hne

theorem live_ok {b : Nat} {off : Int} {m : Mem} {x m'}
    (h : (Ptr.live (.obj b off)).run m = .ok (x, m')) :
    m' = m ∧ ∃ size : Nat, x = some (b, off, size) := by
  unfold Ptr.live at h
  simp only [StateT.run_bind, StateT.run_get, Equiv.except_bind_ok, Equiv.except_pure] at h
  split at h
  · split_ifs at h <;> first | (cases h; exact ⟨rfl, _, rfl⟩) | cases h
  · cases h

theorem add_ok {b : Nat} {off : Int} {es : Nat} {i : Int} {m : Mem} {q m'}
    (h : (Ptr.add (.obj b off) es i).run m = .ok (q, m')) :
    m' = m ∧ q = .obj b (off + i * es) := by
  unfold Ptr.add at h
  simp only [StateT.run_bind] at h
  cases hl : (Ptr.live (.obj b off)).run m with
  | error e => rw [hl] at h; cases h
  | ok p =>
    obtain ⟨x, m1⟩ := p
    rw [hl] at h
    obtain ⟨rfl, size, rfl⟩ := live_ok hl
    simp only [Equiv.except_bind_ok] at h
    split_ifs at h <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem Eff.add (b e : Nat) (off : Int) (es : Nat) (i : Int) (pre : Option Block) :
    Eff b (Ptr.add (.obj e off) es i) (fun q => q = .obj e (off + i * es)) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  obtain ⟨rfl, rfl⟩ := add_ok h
  exact ⟨rfl, hpre⟩

/-- An integer operation that can fail (`SInt.shl`), lifted into `M`:
no block changes. -/
theorem Eff.lift {α : Type} (b : Nat) (e : Except Err α) (pre : Option Block) :
    Eff b (liftM e : M α) (fun _ => True) pre pre := by
  refine ⟨fun m r m' h hpre => ?_⟩
  cases e with
  | error _ => cases h
  | ok a => cases h; exact ⟨trivial, hpre⟩

/-- What `f`, run from the empty memory, leaves in block `b`. -/
theorem Eff.init {b : Nat} {f : M Unit} {Q post} (h : Eff b f Q none post) {m0 : Mem}
    (h0 : f.run {} = .ok ((), m0)) : m0.blocks[b]? = post :=
  (h.out {} () m0 h0 rfl).2

end Equiv

open Lean Elab Tactic Meta in
/-- Runs `rule` on the goals until none is left, each goal's subgoals in
order before the next goal, so that what the first fixes (by unification)
is known in the second. No info trees are kept: a step's would hold the whole
goal, and there are hundreds of steps. -/
def Equiv.runRules (rule : Syntax) : TacticM Unit := withEnableInfoTree false do
  let mut stack ← getGoals
  let mut fuel := 1000000
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := stack.head!
    stack := stack.tail!
    if ← g.isAssigned then continue
    setGoals [g]
    evalTactic rule
    stack := (← getGoals) ++ stack
  setGoals []

open Lean Elab Tactic Meta in
/-- One rule of the effect of a static initialiser on one block, chosen by
the head of the computation (never by unification, which would unfold the
runtime's definitions): a bind, a `pure`, one of the runtime's operations
on a block that is or is not the one followed, an integer operation lifted
into `M`, or a constant of `Statics`, which is unfolded. -/
elab "eff_rule" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    evalTactic (← `(tactic| (intro _ h; first | (beta_reduce at h; subst h) | clear h)))
    return
  unless t.isAppOfArity ``Equiv.Eff 6 do throwError "eff_rule: not an Eff goal"
  let b := t.getArg! 1
  let f := t.getArg! 2
  -- is the block `e` the block followed?
  let lit (e : Expr) : MetaM Nat := do
    if let some x := e.nat? then return x
    let e' ← whnfD e
    if let some x := e'.nat? then return x
    if let some x := e'.rawNatLit? then return x
    if e'.isConstOf ``Nat.zero then return 0
    throwError "eff_rule: block number {e} is not a literal"
  let same (e : Expr) : MetaM Bool := do return (← lit e) == (← lit b)
  let block (p : Expr) : MetaM Expr := do
    let p ← whnfD p
    unless p.isAppOfArity ``Achates.Ptr.obj 2 do throwError "eff_rule: {p} is not an object pointer"
    return p.getArg! 0
  if f.isConst then
    let some f' ← delta? f | throwError "eff_rule: cannot unfold {f}"
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! 2 f'))]
  else if f.isAppOfArity ``Bind.bind 6 then
    let e ← mkConstWithFreshMVarLevels ``Equiv.Eff.bind
    let (args, _, concl) ← forallMetaTelescope (← inferType e)
    unless ← isDefEq concl t do throwError "eff_rule: the bind rule does not apply"
    g.assign (mkAppN e args)
    replaceMainGoal [args[args.size - 2]!.mvarId!, args[args.size - 1]!.mvarId!]
  else if f.isAppOfArity ``Pure.pure 4 then
    evalTactic (← `(tactic| exact Equiv.Eff.pure _ _ _))
  else if f.isAppOfArity ``Achates.Mem.allocStatic 3 then
    if ← same (f.getArg! 0) then evalTactic (← `(tactic| exact Equiv.Eff.allocStatic_same _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.allocStatic_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.allocString 3 then
    if ← same (f.getArg! 0) then evalTactic (← `(tactic| exact Equiv.Eff.allocString_same _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.allocString_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.allocOpaque 3 then
    if ← same (f.getArg! 0) then evalTactic (← `(tactic| exact Equiv.Eff.allocOpaque_same _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.allocOpaque_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.setReadonly 1 then
    if ← same (f.getArg! 0) then evalTactic (← `(tactic| exact Equiv.Eff.setReadonly_same _ _ _ _ _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.setReadonly_other _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.storeList 4 then
    if ← same (← block (f.getArg! 2)) then
      evalTactic (← `(tactic| exact Equiv.Eff.storeList_same _ _ _ _ _ _ _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.storeList_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.store 4 then
    if ← same (← block (f.getArg! 2)) then
      evalTactic (← `(tactic| exact Equiv.Eff.store_same _ _ _ _ _ _ _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.store_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.storeRaw 2 then
    if ← same (← block (f.getArg! 0)) then
      evalTactic (← `(tactic| exact Equiv.Eff.storeRaw_same _ _ _ _ _ _ _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.storeRaw_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Mem.zero 2 then
    if ← same (← block (f.getArg! 0)) then
      evalTactic (← `(tactic| exact Equiv.Eff.zero_same _ _ _ _ _ _ _ _ _ _))
    else evalTactic (← `(tactic| exact Equiv.Eff.zero_other _ _ _ (by decide)))
  else if f.isAppOfArity ``Achates.Ptr.add 3 then
    evalTactic (← `(tactic| exact Equiv.Eff.add _ _ _ _ _ _))
  else if f.isAppOfArity ``liftM 5 then
    evalTactic (← `(tactic| exact Equiv.Eff.lift _ _ _))
  else throwError "eff_rule: no rule for {f.getAppFn}"

open Lean Elab Tactic in
/-- Follows a static initialiser on one block: `eff_rule` until done. -/
elab "eff_run" : tactic => do Equiv.runRules (← `(tactic| eff_rule))

namespace Equiv

/-! ## What a write leaves -/

theorem write_step_size (d : Array MByte) (off : Nat) (bs : Array MByte) (k : Nat) :
    ((List.range k).foldl (fun d i => d.setIfInBounds (off + i) (bs[i]?.getD .undef)) d).size = d.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append]; simp [ih]

theorem write_step_get (d : Array MByte) (off : Nat) (bs : Array MByte) (k : Nat) (hk : k ≤ bs.size)
    (j : Nat) :
    ((List.range k).foldl (fun d i => d.setIfInBounds (off + i) (bs[i]?.getD .undef)) d)[j]? =
      if off ≤ j ∧ j < off + k ∧ j < d.size then bs[j - off]? else d[j]? := by
  induction k with
  | zero => simp only [List.range_zero, List.foldl_nil]; rw [if_neg (by omega)]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_setIfInBounds, write_step_size, ih (by omega)]
    by_cases h1 : off + k = j
    · subst h1
      by_cases h2 : off + k < d.size
      · simp [h2, Array.getElem?_eq_getElem (show k < bs.size by omega)]
      · simp [h2]
    · simp only [h1, ite_false]
      by_cases h3 : off ≤ j ∧ j < off + k ∧ j < d.size
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]

theorem write_toList (d : Array MByte) (off : Nat) (bs : Array MByte) (h : off + bs.size ≤ d.size) :
    (write d off bs).toList = d.toList.take off ++ bs.toList ++ d.toList.drop (off + bs.size) := by
  apply List.ext_getElem?
  intro j
  rw [Array.getElem?_toList]
  unfold write
  rw [write_step_get d off bs bs.size (Nat.le_refl _) j]
  by_cases h1 : j < off
  · rw [if_neg (by omega), List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [h1]
  · by_cases h2 : j < off + bs.size
    · rw [if_pos (by omega), List.append_assoc, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp; omega)]
      simp [show min off d.size = off by omega]
    · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega)]
      simp [show min off d.size = off by omega]
      congr 1; omega

theorem encList_toList {α : Type} [CVal α] (vs : List α) :
    (encList vs).toList = vs.flatMap fun v => (CVal.encode v).toList := by
  unfold encList
  suffices ∀ (acc : Array MByte), (vs.foldl (fun acc v => acc ++ CVal.encode v) acc).toList =
      acc.toList ++ vs.flatMap fun v => (CVal.encode v).toList by simpa using this #[]
  induction vs with
  | nil => intro acc; simp
  | cons v vs ih => intro acc; simp [ih, List.append_assoc]

/-! ## Integers as bytes -/

theorem leBytes_size (n v : Nat) : (leBytes n v).size = n := by simp [leBytes]

theorem leBytes_succ (n v : Nat) :
    leBytes (n + 1) v = #[.byte (UInt8.ofNat v)] ++ leBytes n (v >>> 8) := by
  unfold leBytes
  rw [Array.ofFn_succ']
  simp only [Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero, Fin.val_succ]
  congr 2
  funext i
  rw [← Nat.shiftRight_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- `leNat`'s fold, with the size it tests fixed. -/
def leStep (sz : Nat) (b : MByte) (acc : Nat) : Except Err Nat :=
  match b with
  | .byte v => pure (acc * 256 + v.toNat)
  | .undef =>
    if sz = 1 then
      throw (.unsupported "read of an uninitialised byte through a character type (unspecified value)")
    else throw (.ub "read of uninitialised memory")
  | .frag _ _ => throw (.unsupported "read of a stored pointer's bytes as an integer")
  | .va _ _ => throw (.unsupported "read of a va_list object's bytes as an integer")

theorem leStep_fold (sz n v : Nat) :
    (leBytes n v).foldrM (leStep sz) 0 = .ok (v % 2 ^ (8 * n)) := by
  induction n generalizing v with
  | zero => simp [leBytes, Nat.mod_one]; rfl
  | succ n ih =>
    rw [leBytes_succ, Array.foldrM_append, ih]
    simp [leStep]
    rw [Nat.shiftRight_eq_div_pow, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.mod_mul]
    generalize v / 2 ^ 8 % 2 ^ (8 * n) = x
    omega

theorem leNat_leBytes (n v : Nat) : leNat (leBytes n v) = .ok (v % 2 ^ (8 * n)) :=
  leStep_fold _ n v

theorem leBytes_zero (n : Nat) : leBytes n 0 = Array.replicate n (.byte 0) := by
  apply Array.ext
  · simp [leBytes]
  · intro i h1 h2; simp [leBytes]


/-! ## A block as a list of integers -/

/-- The bytes of a list of `w`-bit integers, as C lays an array out. -/
def bytesOf (w : Nat) (V : List (BitVec w)) : List MByte :=
  V.flatMap fun v => (leBytes (w / 8) v.toNat).toList

theorem bytesOf_length (w : Nat) (V : List (BitVec w)) : (bytesOf w V).length = V.length * (w / 8) := by
  induction V with
  | nil => simp [bytesOf]
  | cons v V ih =>
    simp only [bytesOf, List.flatMap_cons, List.length_append, Array.length_toList, leBytes_size,
      List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem bytesOf_append (w : Nat) (A B : List (BitVec w)) :
    bytesOf w (A ++ B) = bytesOf w A ++ bytesOf w B := by
  simp [bytesOf]

/-- `V` with the elements from `k` on replaced by `L`. -/
def splice {α : Type} (V : List α) (k : Nat) (L : List α) : List α :=
  V.take k ++ L ++ V.drop (k + L.length)

/-- The data `d` of a block is the `n` integers `V`. -/
def Holds (w : Nat) (d : Array MByte) (n : Nat) (V : List (BitVec w)) : Prop :=
  V.length = n ∧ d.toList = bytesOf w V

theorem Holds.zero (w N : Nat) (h : N % (w / 8) = 0) :
    Holds w (Array.replicate N (.byte 0)) (N / (w / 8)) (List.replicate (N / (w / 8)) 0) := by
  refine ⟨by simp, ?_⟩
  have hN : N = N / (w / 8) * (w / 8) := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
  generalize N / (w / 8) = k at hN
  subst hN
  clear h
  have h0 : (0 : BitVec w).toNat = 0 := by simp
  induction k with
  | zero => simp [bytesOf]
  | succ k ih =>
    rw [List.replicate_succ, bytesOf, List.flatMap_cons, ← bytesOf, ← ih]
    rw [h0, leBytes_zero]
    simp only [Array.toList_replicate, List.replicate_append_replicate]
    congr 1
    rw [Nat.succ_mul]; omega

theorem Holds.write {w : Nat} {d : Array MByte} {n : Nat} {V : List (BitVec w)} (h : Holds w d n V)
    (off : Nat) (bs : Array MByte) (L : List (BitVec w)) (hbs : bs.toList = bytesOf w L)
    (hoff : off % (w / 8) = 0) (hn : off / (w / 8) + L.length ≤ n) :
    Holds w (Equiv.write d off bs) n (splice V (off / (w / 8)) L) := by
  obtain ⟨hV, hd⟩ := h
  have hoff' : off = off / (w / 8) * (w / 8) := by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hoff)]
  generalize off / (w / 8) = k at hoff' hn
  subst hoff'
  have hbsz : bs.size = L.length * (w / 8) := by
    rw [← Array.length_toList, hbs, bytesOf_length]
  have hdsz : d.size = n * (w / 8) := by
    rw [← Array.length_toList, hd, bytesOf_length, hV]
  refine ⟨by simp [splice]; omega, ?_⟩
  rw [write_toList d _ bs (by rw [hbsz, hdsz, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ hn)]
  have hlist : V = V.take k ++ ((V.drop k).take L.length ++ V.drop (k + L.length)) := by
    conv_lhs => rw [← List.take_append_drop k V, ← List.take_append_drop L.length (V.drop k),
      List.drop_drop]
  have h1 : d.toList = bytesOf w (V.take k) ++
      (bytesOf w ((V.drop k).take L.length) ++ bytesOf w (V.drop (k + L.length))) := by
    rw [hd, ← bytesOf_append, ← bytesOf_append, ← hlist]
  have hA : (bytesOf w (V.take k)).length = k * (w / 8) := by
    rw [bytesOf_length, List.length_take, Nat.min_eq_left (by omega)]
  have hM : (bytesOf w ((V.drop k).take L.length)).length = bs.size := by
    rw [bytesOf_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega), hbsz]
  rw [h1, List.take_left' hA]
  rw [← List.append_assoc (bytesOf w (V.take k)), List.drop_left' (by rw [List.length_append, hA, hM])]
  simp [splice, bytesOf_append, hbs]


theorem Holds.write_u {w : Nat} {d : Array MByte} {n : Nat} {V : List (BitVec w)} (h : Holds w d n V)
    (off : Nat) (L : List (UInt w)) (hoff : off % (w / 8) = 0) (hn : off / (w / 8) + L.length ≤ n) :
    Holds w (Equiv.write d off (encList L)) n (splice V (off / (w / 8)) (L.map fun x => x.bv)) :=
  h.write off _ _ (by rw [encList_toList]; unfold bytesOf; rw [List.flatMap_map]; rfl) hoff (by simpa using hn)

theorem Holds.write_s {w : Nat} {d : Array MByte} {n : Nat} {V : List (BitVec w)} (h : Holds w d n V)
    (off : Nat) (L : List (SInt w)) (hoff : off % (w / 8) = 0) (hn : off / (w / 8) + L.length ≤ n) :
    Holds w (Equiv.write d off (encList L)) n (splice V (off / (w / 8)) (L.map fun x => x.bv)) :=
  h.write off _ _ (by rw [encList_toList]; unfold bytesOf; rw [List.flatMap_map]; rfl) hoff (by simpa using hn)

theorem Holds.write_zero {w : Nat} {d : Array MByte} {n : Nat} {V : List (BitVec w)} (h : Holds w d n V)
    (off N : Nat) (hN : N % (w / 8) = 0) (hoff : off % (w / 8) = 0)
    (hn : off / (w / 8) + N / (w / 8) ≤ n) :
    Holds w (Equiv.write d off (Array.replicate N (.byte 0))) n
      (splice V (off / (w / 8)) (List.replicate (N / (w / 8)) 0)) :=
  h.write off _ _ (Holds.zero w N hN).2 hoff (by simpa using hn)

/-- `Holds`, for a block written from its start on, as initialisers
are: the first `k` integers are `pre`, the rest still zero. The list is
then a chain of appends, which the kernel evaluates in one pass (a chain of
`splice` makes it walk the list once per write, twice over). -/
def HoldsPre (w : Nat) (d : Array MByte) (n k : Nat) (pre : List (BitVec w)) : Prop :=
  Holds w d n (pre ++ List.replicate (n - k) 0) ∧ pre.length = k ∧ k ≤ n

theorem HoldsPre.zero (w N : Nat) (h : N % (w / 8) = 0) :
    HoldsPre w (Array.replicate N (.byte 0)) (N / (w / 8)) 0 [] :=
  ⟨Holds.zero w N h, rfl, Nat.zero_le _⟩

theorem HoldsPre.write {w : Nat} {d : Array MByte} {n k : Nat} {pre : List (BitVec w)}
    (h : HoldsPre w d n k pre) (off : Nat) (bs : Array MByte) (L : List (BitVec w))
    (hbs : bs.toList = bytesOf w L) (hk : off / (w / 8) = k) (hoff : off % (w / 8) = 0)
    (hn : k + L.length ≤ n) :
    HoldsPre w (Equiv.write d off bs) n (k + L.length) (pre ++ L) := by
  obtain ⟨hd, hp, hkn⟩ := h
  refine ⟨?_, by simp [hp], hn⟩
  have := hd.write off bs L hbs hoff (by rw [hk]; exact hn)
  rw [hk] at this
  have he : splice (pre ++ List.replicate (n - k) 0) k L =
      pre ++ L ++ List.replicate (n - (k + L.length)) 0 := by
    unfold splice
    rw [List.take_left' hp, show k + L.length = pre.length + L.length by rw [hp],
      List.drop_append, List.drop_replicate]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega
  rw [he] at this
  exact this

theorem HoldsPre.write_u {w : Nat} {d : Array MByte} {n k : Nat} {pre : List (BitVec w)}
    (h : HoldsPre w d n k pre) (off : Nat) (L : List (UInt w)) (hk : off / (w / 8) = k)
    (hoff : off % (w / 8) = 0) (hn : k + L.length ≤ n) :
    HoldsPre w (Equiv.write d off (encList L)) n (k + L.length) (pre ++ L.map fun x => x.bv) := by
  have := h.write off (encList L) (L.map fun x => x.bv)
    (by rw [encList_toList]; unfold bytesOf; rw [List.flatMap_map]; rfl) hk hoff (by simpa using hn)
  simpa using this

theorem HoldsPre.write_s {w : Nat} {d : Array MByte} {n k : Nat} {pre : List (BitVec w)}
    (h : HoldsPre w d n k pre) (off : Nat) (L : List (SInt w)) (hk : off / (w / 8) = k)
    (hoff : off % (w / 8) = 0) (hn : k + L.length ≤ n) :
    HoldsPre w (Equiv.write d off (encList L)) n (k + L.length) (pre ++ L.map fun x => x.bv) := by
  have := h.write off (encList L) (L.map fun x => x.bv)
    (by rw [encList_toList]; unfold bytesOf; rw [List.flatMap_map]; rfl) hk hoff (by simpa using hn)
  simpa using this

theorem HoldsPre.write_zero {w : Nat} {d : Array MByte} {n k : Nat} {pre : List (BitVec w)}
    (h : HoldsPre w d n k pre) (off N : Nat) (hN : N % (w / 8) = 0) (hk : off / (w / 8) = k)
    (hoff : off % (w / 8) = 0) (hn : k + N / (w / 8) ≤ n) :
    HoldsPre w (Equiv.write d off (Array.replicate N (.byte 0))) n (k + N / (w / 8))
      (pre ++ List.replicate (N / (w / 8)) 0) := by
  have := h.write off _ (List.replicate (N / (w / 8)) 0) (Holds.zero w N hN).2 hk hoff
    (by simpa using hn)
  simpa using this

theorem HoldsPre.done {w : Nat} {d : Array MByte} {n k : Nat} {pre : List (BitVec w)}
    (h : HoldsPre w d n k pre) : Holds w d n (pre ++ List.replicate (n - k) 0) := h.1

/-! ## Tables -/

/-- Block `b` of `m` is a live array of `n` integers of `w` bits, the `i`th
being `get i`: a C table of a scalar type. -/
def Table (w : Nat) (m : Mem) (b n : Nat) (get : Nat → BitVec w) : Prop :=
  0 < w / 8 ∧ w = 8 * (w / 8) ∧ ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.align % (w / 8) = 0 ∧ blk.data.size = n * (w / 8) ∧
    ∀ i, i < n → blk.data.extract (i * (w / 8)) (i * (w / 8) + w / 8) = leBytes (w / 8) (get i).toNat

theorem Holds.extract {w : Nat} {d : Array MByte} {n : Nat} {V : List (BitVec w)} (h : Holds w d n V)
    (i : Nat) (hi : i < n) :
    d.extract (i * (w / 8)) (i * (w / 8) + w / 8) = leBytes (w / 8) (V[i]!).toNat := by
  obtain ⟨hV, hd⟩ := h
  subst hV
  apply Array.ext'
  rw [Array.toList_extract, hd, List.extract_eq_take_drop]
  have hlist : V = V.take i ++ ([V[i]] ++ V.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop i V, List.drop_eq_getElem_cons hi]
    rfl
  have hA : (bytesOf w (V.take i)).length = i * (w / 8) := by
    rw [bytesOf_length, List.length_take, Nat.min_eq_left (by omega)]
  have hE : (bytesOf w [V[i]]).length = w / 8 := by simp [bytesOf, leBytes_size]
  conv_lhs => rw [hlist, bytesOf_append, bytesOf_append]
  rw [List.drop_left' hA, Nat.add_sub_cancel_left, List.take_left' hE, getElem!_pos V i hi]
  simp [bytesOf]

/-- How a Rust constant is a C table: its `n` integers of `w` bits, row
after row. -/
class TabView (α : Type) (w : outParam Nat) where
  n : Nat
  get : α → Nat → BitVec w
  toList : α → List (BitVec w)
  length_toList : ∀ a, (toList a).length = n
  get_toList : ∀ a i, i < n → (toList a)[i]! = get a i


theorem flatMap_getElem! {α β : Type} [Inhabited α] [Inhabited β] (f : α → List β) (c : Nat)
    (l : List α) (hc : ∀ a, (f a).length = c) (i : Nat) (hi : i < l.length * c) :
    (l.flatMap f)[i]! = (f (l[i / c]!))[i % c]! := by
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hi
    · exact h
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    by_cases h : i < c
    · rw [getElem!_pos _ i (by simp [hc]; omega), List.getElem_append_left (by simp [hc]; exact h)]
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp only [List.getElem!_cons_zero]
      rw [getElem!_pos _ i (by rw [hc]; exact h)]
    · have hi' : i - c < l.length * c := by
        rw [List.length_cons, Nat.succ_mul] at hi; omega
      have h1 : i / c = (i - c) / c + 1 := by
        rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.add_div_right _ hc0, Nat.add_sub_cancel]
      have h2 : i % c = (i - c) % c := by
        rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.add_mod_right, Nat.add_sub_cancel]
      rw [h1, h2, List.getElem!_cons_succ, ← ih (i - c) hi']
      have hlen : (f a ++ l.flatMap f).length = c + (l.flatMap f).length := by simp [hc]
      have hlt : i - c < (l.flatMap f).length := by
        have : (l.flatMap f).length = l.length * c := by
          clear ih hi hi' h1 h2 hlen
          induction l with
          | nil => simp
          | cons b l ih => simp [List.flatMap_cons, hc, ih, Nat.succ_mul, Nat.add_comm]
        omega
      rw [getElem!_pos _ i (by omega), getElem!_pos _ (i - c) hlt,
        List.getElem_append_right (by rw [hc]; omega)]
      simp [hc]

instance : TabView Aeneas.Std.U8 8 := ⟨1, fun a _ => Aeneas.Std.UScalar.bv a, fun a => [Aeneas.Std.UScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.U16 16 := ⟨1, fun a _ => Aeneas.Std.UScalar.bv a, fun a => [Aeneas.Std.UScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.U32 32 := ⟨1, fun a _ => Aeneas.Std.UScalar.bv a, fun a => [Aeneas.Std.UScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.U64 64 := ⟨1, fun a _ => Aeneas.Std.UScalar.bv a, fun a => [Aeneas.Std.UScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.I8 8 := ⟨1, fun a _ => Aeneas.Std.IScalar.bv a, fun a => [Aeneas.Std.IScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.I16 16 := ⟨1, fun a _ => Aeneas.Std.IScalar.bv a, fun a => [Aeneas.Std.IScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.I32 32 := ⟨1, fun a _ => Aeneas.Std.IScalar.bv a, fun a => [Aeneas.Std.IScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩
instance : TabView Aeneas.Std.I64 64 := ⟨1, fun a _ => Aeneas.Std.IScalar.bv a, fun a => [Aeneas.Std.IScalar.bv a], fun _ => rfl, fun a i h => by
  obtain rfl : i = 0 := by omega
  rfl⟩

instance {α : Type} {w : Nat} [Inhabited α] [TabView α w] (n : Aeneas.Std.Usize) :
    TabView (Aeneas.Std.Array α n) w where
  n := n.val * TabView.n α
  get R i := TabView.get (R.val[i / TabView.n α]!) (i % TabView.n α)
  toList R := R.val.flatMap TabView.toList
  length_toList R := by
    have : ∀ l : List α, (l.flatMap TabView.toList).length = l.length * TabView.n α := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih => simp [List.flatMap_cons, TabView.length_toList, ih, Nat.succ_mul, Nat.add_comm]
    rw [this, Aeneas.Std.Array.property]
  get_toList R i hi := by
    rw [flatMap_getElem! TabView.toList (TabView.n α) R.val TabView.length_toList i
      (by rw [Aeneas.Std.Array.property]; exact hi)]
    exact TabView.get_toList _ _ (Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos (TabView.n α) with h | h
      · rw [h] at hi; simp at hi
      · exact h))

/-- The C object `p` points to is the Rust constant `R`, as a table. -/
def IsTable {α : Type} {w : Nat} [TabView α w] (m : Mem) (p : Ptr) (R : α) : Prop :=
  match p with
  | .obj b off => off = 0 ∧ Table w m b (TabView.n α) (TabView.get R)
  | _ => False

theorem Table.of_holds {α : Type} {w : Nat} [TabView α w] {m0 m : Mem} {b n : Nat}
    {V : List (BitVec w)} {R : α} {d al ro kd par dt}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hd : Holds w d n V) (hw : 0 < w / 8 ∧ w = 8 * (w / 8) ∧ al % (w / 8) = 0)
    (hV : V = TabView.toList R) : Table w m b (TabView.n α) (TabView.get R) := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hn : n = TabView.n α := by rw [← hd.1, hV, TabView.length_toList]
  subst hn
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  refine ⟨hw1, hw2, _, hm, rfl, hw3, ?_, ?_⟩
  · show d.size = _
    rw [← Array.length_toList, hd.2, bytesOf_length, hd.1]
  · intro i hi
    show d.extract _ _ = _
    rw [hd.extract i hi, hV, TabView.get_toList R i hi]

theorem Table.of_holds' {α : Type} {w : Nat} [TabView α w] {m0 m : Mem} {b : Nat}
    {R : α} {d al ro kd par dt}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (h : ∃ (n : Nat) (V : List (BitVec w)), Holds w d n V ∧
      (0 < w / 8 ∧ w = 8 * (w / 8) ∧ al % (w / 8) = 0) ∧ V = TabView.toList R) :
    Table w m b (TabView.n α) (TabView.get R) := by
  obtain ⟨n, V, hd, hw, hV⟩ := h
  exact Table.of_holds hb hx hd hw hV

end Equiv

open Lean Elab Tactic Meta in
/-- One rule of what a chain of writes leaves in a block of integers: the
zero-initialised block, a write of a list of integers, a write of zeros;
or a side condition of these, which `decide` computes. -/
elab "holds_rule" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Equiv.Holds 4 do
    evalTactic (← `(tactic| decide))
    return
  let d := t.getArg! 1
  if d.isAppOfArity ``Array.replicate 3 then
    evalTactic (← `(tactic| apply Equiv.Holds.zero))
  else if d.isAppOfArity ``Equiv.write 3 then
    let bs := d.getArg! 2
    if bs.isAppOfArity ``Equiv.encList 3 then
      let α ← whnfR (bs.getArg! 0)
      if α.isAppOf ``Achates.UInt then
        evalTactic (← `(tactic| apply Equiv.Holds.write_u))
      else if α.isAppOf ``Achates.SInt then
        evalTactic (← `(tactic| apply Equiv.Holds.write_s))
      else throwError "holds_rule: a list of {α} is not a list of integers"
    else if bs.isAppOfArity ``Array.replicate 3 then
      evalTactic (← `(tactic| apply Equiv.Holds.write_zero))
    else throwError "holds_rule: no rule for a write of {bs.getAppFn}"
  else throwError "holds_rule: no rule for {d.getAppFn}"

open Lean Elab Tactic Meta in
/-- `holds_rule` for a block written from its start on (`HoldsPre`). -/
elab "holdspre_rule" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Equiv.HoldsPre 5 do
    evalTactic (← `(tactic| decide))
    return
  let d := t.getArg! 1
  if d.isAppOfArity ``Array.replicate 3 then
    evalTactic (← `(tactic| apply Equiv.HoldsPre.zero))
  else if d.isAppOfArity ``Equiv.write 3 then
    let bs := d.getArg! 2
    if bs.isAppOfArity ``Equiv.encList 3 then
      let α ← whnfR (bs.getArg! 0)
      if α.isAppOf ``Achates.UInt then
        evalTactic (← `(tactic| apply Equiv.HoldsPre.write_u))
      else if α.isAppOf ``Achates.SInt then
        evalTactic (← `(tactic| apply Equiv.HoldsPre.write_s))
      else throwError "holdspre_rule: a list of {α} is not a list of integers"
    else if bs.isAppOfArity ``Array.replicate 3 then
      evalTactic (← `(tactic| apply Equiv.HoldsPre.write_zero))
    else throwError "holdspre_rule: no rule for a write of {bs.getAppFn}"
  else throwError "holdspre_rule: no rule for {d.getAppFn}"

open Lean Elab Tactic in
elab "holdspre_run" : tactic => do Equiv.runRules (← `(tactic| holdspre_rule))

open Lean Elab Tactic in
elab "holds_run" : tactic => do Equiv.runRules (← `(tactic| holds_rule))

/-- Proves `IsTable m p R` from `h : StaticsReady init m`: follows `init`
on the block of `p` (`eff_run`), reads the writes it finds there as a list
of integers (`holds_run`), and has the kernel compare that list with the
Rust constant's. -/
macro "static_table " h:ident : tactic => `(tactic| (
  obtain ⟨m0, h0, hx⟩ := $h
  show (0 : Int) = 0 ∧ Equiv.Table _ _ _ _ _
  refine ⟨rfl, ?_⟩
  refine Equiv.Table.of_holds' (Equiv.Eff.init (by eff_run) h0) hx ?_
  apply Exists.intro
  apply Exists.intro
  apply And.intro
  · first | (apply Equiv.HoldsPre.done; holdspre_run) | holds_run
  apply And.intro
  · decide
  decide +kernel))

namespace Equiv

/-! ## Reading a table -/

/-- The message of an undefined-behaviour stop. -/
def ubMsg {α : Type} : Except Err α → String
  | .error (.ub s) => s
  | _ => ""

/-- The message `Mem.load` stops with. A name for it, so that a rule can
state the failing case as an equation. -/
def loadMsg (α : Type) [CVal α] (b : Nat) (off : Int) (m : Mem) : String :=
  ubMsg ((Mem.load α (.obj b off)).run m)

/-- The message `Ptr.add` stops with. -/
def addMsg (b : Nat) (off : Int) (es : Nat) (i : Int) (m : Mem) : String :=
  ubMsg ((Ptr.add (.obj b off) es i).run m)

theorem access_fail {m : Mem} {b : Nat} {off : Int} {n al : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk)
    (h : ¬ (0 ≤ off ∧ off + n ≤ blk.data.size ∧ (al ≤ 1 ∨ (off.toNat % al = 0 ∧ blk.align % al = 0)))) :
    ∃ s, (Mem.access (.obj b off) n al false).run m = .error (.ub s) := by
  unfold Mem.access
  simp only [StateT.run_bind, StateT.run_get, Equiv.except_bind_ok, Equiv.except_pure, hb]
  split_ifs
  any_goals exact ⟨_, rfl⟩
  rename_i h1 h2 h3 h4
  exfalso; apply h
  refine ⟨by omega, by omega, ?_⟩
  by_cases ha : al ≤ 1
  · exact Or.inl ha
  · right
    simp only [gt_iff_lt, bne_iff_ne, ne_eq, not_and, not_or, Decidable.not_not] at h4
    exact h4 (by omega)

theorem load_fail {α : Type} [CVal α] {m : Mem} {b : Nat} {off : Int} {blk : Block}
    (hb : m.blocks[b]? = some blk)
    (h : ¬ (0 ≤ off ∧ off + CVal.size α ≤ blk.data.size ∧
      (CVal.align α ≤ 1 ∨ (off.toNat % CVal.align α = 0 ∧ blk.align % CVal.align α = 0)))) :
    (Mem.load α (.obj b off)).run m = .error (.ub (loadMsg α b off m)) := by
  obtain ⟨s, hs⟩ := access_fail hb h
  have : (Mem.load α (.obj b off)).run m = .error (.ub s) := by
    unfold Mem.load Mem.loadBytes
    simp only [StateT.run_bind, hs]
    rfl
  rw [loadMsg, this]
  rfl

theorem add_fail {m : Mem} {b : Nat} {off : Int} {es : Nat} {i : Int} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true)
    (h : ¬ (0 ≤ off + i * es ∧ off + i * es ≤ blk.data.size)) :
    (Ptr.add (.obj b off) es i).run m = .error (.ub (addMsg b off es i m)) := by
  have : ∃ s, (Ptr.add (.obj b off) es i).run m = .error (.ub s) := by
    unfold Ptr.add
    simp only [StateT.run_bind, run_live hb hl, Equiv.except_bind_ok]
    rw [if_pos (by omega)]
    exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := this
  rw [addMsg, hs]
  rfl

theorem decode_u {w : Nat} (hw : w = 8 * (w / 8)) (v : BitVec w) :
    CVal.decode (α := UInt w) (leBytes (w / 8) v.toNat) = .ok ⟨v⟩ := by
  show (do pure (UInt.ofNat w (← leNat (leBytes (w / 8) v.toNat)))) = _
  rw [leNat_leBytes]
  have : v.toNat % 2 ^ (8 * (w / 8)) = v.toNat := by
    rw [← hw]; exact Nat.mod_eq_of_lt v.isLt
  rw [this]
  simp [UInt.ofNat]

theorem decode_s {w : Nat} (hw : w = 8 * (w / 8)) (v : BitVec w) :
    CVal.decode (α := SInt w) (leBytes (w / 8) v.toNat) = .ok ⟨v⟩ := by
  show (do pure (⟨BitVec.ofNat w (← leNat (leBytes (w / 8) v.toNat))⟩ : SInt w)) = _
  rw [leNat_leBytes]
  have : v.toNat % 2 ^ (8 * (w / 8)) = v.toNat := by
    rw [← hw]; exact Nat.mod_eq_of_lt v.isLt
  rw [this]
  simp


/-- Where a table's element at byte offset `off` is, if it is one. -/
theorem Table.elem {w : Nat} {m : Mem} {b n : Nat} {get : Nat → BitVec w} (h : Table w m b n get)
    {m' : Mem} (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (off : Int) :
    ∃ blk, m'.blocks[b]? = some blk ∧ blk.live = true ∧ blk.data.size = n * (w / 8) ∧
      ((0 ≤ off ∧ off.toNat % (w / 8) = 0 ∧ off.toNat / (w / 8) < n) ↔
        (0 ≤ off ∧ off + (w / 8 : Nat) ≤ blk.data.size ∧
          (w / 8 ≤ 1 ∨ (off.toNat % (w / 8) = 0 ∧ blk.align % (w / 8) = 0)))) ∧
      ((0 ≤ off ∧ off.toNat % (w / 8) = 0 ∧ off.toNat / (w / 8) < n) →
        blk.data.extract off.toNat (off.toNat + w / 8) =
          leBytes (w / 8) (get (off.toNat / (w / 8))).toNat) := by
  obtain ⟨hw1, hw2, blk, hb, hl, hal, hsz, hx⟩ := h
  have hb' : m'.blocks[b]? = some blk := by
    rw [hf b (Array.getElem?_eq_some_iff.mp hb).1, hb]
  refine ⟨blk, hb', hl, hsz, ?_, ?_⟩
  · constructor
    · rintro ⟨h0, hmod, hlt⟩
      have hoff : off.toNat = off.toNat / (w / 8) * (w / 8) :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
      have : off.toNat + w / 8 ≤ blk.data.size := by
        rw [hoff, hsz, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
      exact ⟨h0, by omega, Or.inr ⟨hmod, hal⟩⟩
    · rintro ⟨h0, hle, hor⟩
      have hmod : off.toNat % (w / 8) = 0 := by
        rcases hor with h1 | h1
        · have : w / 8 = 1 := by omega
          rw [this]; exact Nat.mod_one _
        · exact h1.1
      have hoff : off.toNat = off.toNat / (w / 8) * (w / 8) :=
        (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
      refine ⟨h0, hmod, ?_⟩
      have : (off.toNat / (w / 8) + 1) * (w / 8) ≤ n * (w / 8) := by
        rw [Nat.succ_mul, ← hoff, ← hsz]; omega
      exact Nat.le_of_mul_le_mul_right this hw1
  · rintro ⟨h0, hmod, hlt⟩
    have hoff : off.toNat = off.toNat / (w / 8) * (w / 8) :=
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
    rw [← hx _ hlt, ← hoff]

/-- A load of an unsigned integer from a table: its element, or undefined. -/
theorem Table.load_u {w : Nat} {m : Mem} {b n : Nat} {get : Nat → BitVec w} (h : Table w m b n get)
    {m' : Mem} (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (off : Int) :
    (Mem.load (UInt w) (.obj b off)).run m' =
      if 0 ≤ off ∧ off.toNat % (w / 8) = 0 ∧ off.toNat / (w / 8) < n then
        .ok (⟨get (off.toNat / (w / 8))⟩, m')
      else .error (.ub (loadMsg (UInt w) b off m')) := by
  obtain ⟨blk, hb, hl, hsz, hiff, hval⟩ := h.elem hf off
  split
  · rename_i hc
    obtain ⟨h0, hle, hor⟩ := hiff.mp hc
    exact run_load hb hl h0 hle hor (by
      show CVal.decode (blk.data.extract off.toNat (off.toNat + w / 8)) = _
      rw [hval hc]; exact decode_u h.2.1 _)
  · rename_i hc
    exact load_fail hb (fun hh => hc (hiff.mpr hh))

/-- The same, of a signed integer. -/
theorem Table.load_s {w : Nat} {m : Mem} {b n : Nat} {get : Nat → BitVec w} (h : Table w m b n get)
    {m' : Mem} (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (off : Int) :
    (Mem.load (SInt w) (.obj b off)).run m' =
      if 0 ≤ off ∧ off.toNat % (w / 8) = 0 ∧ off.toNat / (w / 8) < n then
        .ok (⟨get (off.toNat / (w / 8))⟩, m')
      else .error (.ub (loadMsg (SInt w) b off m')) := by
  obtain ⟨blk, hb, hl, hsz, hiff, hval⟩ := h.elem hf off
  split
  · rename_i hc
    obtain ⟨h0, hle, hor⟩ := hiff.mp hc
    exact run_load hb hl h0 hle hor (by
      show CVal.decode (blk.data.extract off.toNat (off.toNat + w / 8)) = _
      rw [hval hc]; exact decode_s h.2.1 _)
  · rename_i hc
    exact load_fail hb (fun hh => hc (hiff.mpr hh))

/-- Pointer arithmetic in a table: within it or one past its end, or undefined. -/
theorem Table.add {w : Nat} {m : Mem} {b n : Nat} {get : Nat → BitVec w} (h : Table w m b n get)
    {m' : Mem} (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (off : Int) (es : Nat)
    (i : Int) :
    (Ptr.add (.obj b off) es i).run m' =
      if 0 ≤ off + i * es ∧ off + i * es ≤ (n * (w / 8) : Nat) then .ok (.obj b (off + i * es), m')
      else .error (.ub (addMsg b off es i m')) := by
  obtain ⟨blk, hb, hl, hsz, -, -⟩ := h.elem hf off
  split
  · rename_i hc
    exact run_add hb hl hc.1 (by rw [hsz]; exact hc.2)
  · rename_i hc
    exact add_fail hb hl (by rw [hsz]; exact hc)

/-! ## The Rust side's indexing -/

open Aeneas.Std in
theorem r_index {α : Type} [Inhabited α] {n : Usize} (R : Aeneas.Std.Array α n) (i : Usize) :
    R.index_usize i = if i.val < n.val then .ok (R.val[i.val]!) else .fail .arrayOutOfBounds := by
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq]
  by_cases hc : i.val < n.val
  · have hlt : i.val < R.val.length := by rw [Aeneas.Std.Array.property]; exact hc
    rw [if_pos hc, List.getElem?_eq_getElem hlt, getElem!_pos R.val i.val hlt]
  · rw [if_neg hc, List.getElem?_eq_none (by rw [Aeneas.Std.Array.property]; omega)]

theorem two_pow_32_le : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] <;> decide

open Aeneas.Std in
theorem cast_usize_val {ty : UScalarTy} (x : UScalar ty) (hty : ty.numBits ≤ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
  apply Nat.mod_eq_of_lt
  have h1 : x.bv.toNat < 2 ^ ty.numBits := x.bv.isLt
  have h2 : 2 ^ ty.numBits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hty
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 two_pow_32_le)

open Aeneas.Std in
/-- Indexing by an unsigned integer of at most 32 bits, widened to `usize`. -/
theorem r_index_cast {α : Type} [Inhabited α] {n : Usize} (R : Aeneas.Std.Array α n)
    {ty : UScalarTy} (x : UScalar ty) (hty : ty.numBits ≤ 32) :
    R.index_usize (UScalar.cast .Usize x) =
      if x.val < n.val then .ok (R.val[x.val]!) else .fail .arrayOutOfBounds := by
  rw [r_index, cast_usize_val x hty]


open Aeneas.Std in
theorem hcast_usize_val {ty : IScalarTy} (s : IScalar ty) (hty : ty.numBits ≤ 32) :
    (0 ≤ s.val → (IScalar.hcast .Usize s).val = s.val.toNat) ∧
    (s.val < 0 → 2 ^ 31 ≤ (IScalar.hcast .Usize s).val) := by
  have h3 := two_pow_32_le
  have hN : ty.numBits ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h' | h' <;> omega
  have hpos : 0 < ty.numBits := by cases ty <;> simp [IScalarTy.numBits] <;>
    rcases System.Platform.numBits_eq with h' | h' <;> omega
  simp only [IScalar.hcast, UScalar.val, IScalar.val, UScalarTy.numBits]
  have hP : 2 ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hP32 : 2 ^ ty.numBits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hty
  have ha : s.bv.toNat < 2 ^ ty.numBits := s.bv.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_trans hP32 h3)), BitVec.msb_eq_decide,
    BitVec.toInt_eq_toNat_cond]
  generalize 2 ^ System.Platform.numBits = Q at *
  generalize 2 ^ (ty.numBits - 1) = H at *
  generalize 2 ^ ty.numBits = P at *
  generalize s.bv.toNat = a at *
  subst hP
  constructor <;> intro h <;> split_ifs at * <;> simp only [decide_eq_true_eq] at * <;> omega


open Aeneas.Std in
/-- Indexing by a signed integer of at most 32 bits, converted to `usize`:
a negative one is beyond any array of at most `2 ^ 31` elements. -/
theorem r_index_hcast {α : Type} [Inhabited α] {n : Usize} (R : Aeneas.Std.Array α n)
    {ty : IScalarTy} (s : IScalar ty) (hty : ty.numBits ≤ 32) (hn : n.val ≤ 2 ^ 31) :
    R.index_usize (IScalar.hcast .Usize s) =
      if 0 ≤ s.val ∧ s.val.toNat < n.val then .ok (R.val[s.val.toNat]!)
      else .fail .arrayOutOfBounds := by
  obtain ⟨h1, h2⟩ := hcast_usize_val s hty
  rw [r_index]
  by_cases h0 : 0 ≤ s.val
  · rw [h1 h0]; simp only [h0, true_and]
  · have := h2 (by omega)
    rw [if_neg (by omega), if_neg (by omega)]

/-- The elements of a table, as the Rust side names them. -/
theorem tabGet_arr {α : Type} {w : Nat} [Inhabited α] [TabView α w] {n : Aeneas.Std.Usize}
    (R : Aeneas.Std.Array α n) (i : Nat) :
    TabView.get R i = TabView.get (R.val[i / TabView.n α]!) (i % TabView.n α) := rfl
theorem tabGet_arr_fun {α : Type} {w : Nat} [Inhabited α] [TabView α w] {n : Aeneas.Std.Usize}
    (R : Aeneas.Std.Array α n) :
    TabView.get R = fun i => TabView.get (R.val[i / TabView.n α]!) (i % TabView.n α) := rfl
theorem tabN_arr {α : Type} {w : Nat} [Inhabited α] [TabView α w] (n : Aeneas.Std.Usize) :
    TabView.n (Aeneas.Std.Array α n) = n.val * TabView.n α := rfl
theorem tabGet_u8 (a : Aeneas.Std.U8) (i : Nat) : TabView.get a i = Aeneas.Std.UScalar.bv a := rfl
theorem tabGet_u16 (a : Aeneas.Std.U16) (i : Nat) : TabView.get a i = Aeneas.Std.UScalar.bv a := rfl
theorem tabGet_u32 (a : Aeneas.Std.U32) (i : Nat) : TabView.get a i = Aeneas.Std.UScalar.bv a := rfl
theorem tabGet_u64 (a : Aeneas.Std.U64) (i : Nat) : TabView.get a i = Aeneas.Std.UScalar.bv a := rfl
theorem tabGet_i8 (a : Aeneas.Std.I8) (i : Nat) : TabView.get a i = Aeneas.Std.IScalar.bv a := rfl
theorem tabGet_i16 (a : Aeneas.Std.I16) (i : Nat) : TabView.get a i = Aeneas.Std.IScalar.bv a := rfl
theorem tabGet_i32 (a : Aeneas.Std.I32) (i : Nat) : TabView.get a i = Aeneas.Std.IScalar.bv a := rfl
theorem tabGet_i64 (a : Aeneas.Std.I64) (i : Nat) : TabView.get a i = Aeneas.Std.IScalar.bv a := rfl
theorem tabN_u8 : TabView.n Aeneas.Std.U8 = 1 := rfl
theorem tabN_u16 : TabView.n Aeneas.Std.U16 = 1 := rfl
theorem tabN_u32 : TabView.n Aeneas.Std.U32 = 1 := rfl
theorem tabN_u64 : TabView.n Aeneas.Std.U64 = 1 := rfl
theorem tabN_i8 : TabView.n Aeneas.Std.I8 = 1 := rfl
theorem tabN_i16 : TabView.n Aeneas.Std.I16 = 1 := rfl
theorem tabN_i32 : TabView.n Aeneas.Std.I32 = 1 := rfl
theorem tabN_i64 : TabView.n Aeneas.Std.I64 = 1 := rfl

theorem and_lit_le {w : Nat} (x : BitVec w) (n : Nat) : (x &&& BitVec.ofNat w n).toNat ≤ n := by
  rw [BitVec.toNat_and]
  exact Nat.le_trans Nat.and_le_right (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)

/-- A value masked with a literal below the sign bit is its own signed
value. -/
theorem and_lit_toInt {w : Nat} (x : BitVec w) (n : Nat) (h : 2 * n < 2 ^ w) :
    (x &&& BitVec.ofNat w n).toInt = ((x &&& BitVec.ofNat w n).toNat : Int) := by
  have := and_lit_le x n
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end Equiv

/-! ## The script for functions that read tables -/

namespace Equiv

/-- `if` under the Rust side's bind. The Aeneas `do` notation elaborates to
`Aeneas.Std.bind` itself, which `result_ite_bind` (stated with `>>=`) does
not match. -/
theorem result_ite_bind' {α β : Type} (c : Prop) [Decidable c] (x y : Aeneas.Std.Result α)
    (f : α → Aeneas.Std.Result β) :
    Aeneas.Std.bind (ite c x y) f = ite c (Aeneas.Std.bind x f) (Aeneas.Std.bind y f) := by
  split <;> rfl

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : ite c a b = a := by
  simp only [h, ite_true]
theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : ite c a b = b := by
  simp only [h, ite_false]

theorem result_bind_fail' {α β : Type} (e : Aeneas.Std.Error) (f : α → Aeneas.Std.Result β) :
    Aeneas.Std.bind (.fail e) f = .fail e := Aeneas.Std.bind_fail e f

/-- Where the C side is undefined, the goal holds whatever the Rust side is. -/
theorem agree_ub {α β : Type} (R : α → Achates.Mem → β → Prop) (s : String)
    (r : Aeneas.Std.Result β) : Agree R (.error (.ub s)) r := by
  simp [Agree, Undefined]

theorem c_utoInt {w : Nat} (a : Achates.UInt w) : a.toInt = (a.bv.toNat : Int) := rfl

/-- The index of `base[i]` for elements of `k + 1` bytes, from its byte offset. -/
theorem idx_div (n k : Nat) : ((0 : Int) + (n : Int) * ((k + 1 : Nat) : Int)).toNat / (k + 1) = n := by
  rw [Int.zero_add, ← Int.natCast_mul, Int.toNat_natCast, Nat.mul_div_cancel _ (Nat.succ_pos k)]
theorem idx_mod (n k : Nat) : ((0 : Int) + (n : Int) * ((k + 1 : Nat) : Int)).toNat % (k + 1) = 0 := by
  rw [Int.zero_add, ← Int.natCast_mul, Int.toNat_natCast, Nat.mul_mod_left]
theorem idx_one (n : Nat) : ((0 : Int) + (n : Int) * ((1 : Nat) : Int)).toNat = n := by
  simp
theorem idx_nonneg (n k : Nat) : ((0 : Int) ≤ 0 + (n : Int) * (k : Int)) = True := by
  simp only [Int.zero_add, eq_iff_iff, iff_true]
  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
theorem zext_eq {w : Nat} (v : Nat) (x : BitVec w) : BitVec.zeroExtend v x = BitVec.setWidth v x := rfl

attribute [equiv_tab] r_index_cast r_index_hcast Aeneas.Std.lift Aeneas.Std.bind_ok
  Equiv.result_bind_ok Aeneas.Std.UScalar.ofNatCore_val_eq Aeneas.Std.UScalarTy.numBits
  Aeneas.Std.IScalarTy.numBits Nat.reduceLeDiff Nat.reducePow

attribute [equiv_tabn] tabGet_arr tabGet_arr_fun result_bind_fail' tabGet_u8 tabGet_u16 tabGet_u32 tabGet_u64 tabGet_i8 tabGet_i16
  tabGet_i32 tabGet_i64 tabN_arr tabN_u8 tabN_u16 tabN_u32 tabN_u64 tabN_i8 tabN_i16 tabN_i32 tabN_i64
  Aeneas.Std.UScalar.ofNatCore_val_eq Nat.mul_one Nat.div_one Nat.mod_one Nat.reduceDiv Nat.reduceMul
  BitVec.reduceToInt Int.reduceToNat ge_iff_le Int.reduceLE Int.reduceLT Nat.reduceLT
  BitVec.ushiftRight_eq BitVec.ushiftRight_zero BitVec.reduceSignExtend c_utoInt idx_div idx_mod
  idx_one idx_nonneg zext_eq result_ite_bind' true_and and_true ite_true ite_false
  false_or or_false reduceIte

end Equiv

open Lean Elab Tactic Meta in
/-- For every `x &&& lit` in the goal and the hypotheses, adds
`(x &&& lit).toNat ≤ lit`: `omega` does not know `&&&`. -/
elab "and_bounds" : tactic => withMainContext do
  let mut es : Array Expr := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let mut found : Array Expr := #[]
  for e in es do
    let (_, s) ← (e.forEach' fun sub => do
        if sub.isAppOfArity ``HAnd.hAnd 6 && !sub.hasLooseBVars then
          let b := sub.getArg! 5
          if b.isAppOfArity ``BitVec.ofNat 2 then
            modify fun (s : Array Expr) => if s.contains sub then s else s.push sub
        return true : StateT (Array Expr) MetaM Unit).run #[]
    for x in s do unless found.contains x do found := found.push x
  for sub in found do
    let a := sub.getArg! 4
    let n := (sub.getArg! 5).getArg! 1
    let pf ← mkAppM ``Equiv.and_lit_le #[a, n]
    liftMetaTactic fun g => do
      let g ← g.assert `h_and (← inferType pf) pf
      let (_, g) ← g.intro1P
      return [g]

/-- `bvk`, knowing the bounds of masked values. -/
macro "tab_close" : tactic => `(tactic| (
  and_bounds
  try simp only [Equiv.and_lit_toInt, BitVec.reduceToInt, Nat.reduceMul, Nat.reducePow,
    Nat.reduceLT] at *
  bvk))

open Lean Elab Tactic Meta in
/-- Clears the rewrite rules `use_table` added (the universally quantified
hypotheses), so that the closing tactics do not rewrite in them. -/
elab "clear_rules" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      if ty.isForall && (← isProp ty) then
        try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- One step through `Agree R c r` when `c` or `r` is an `if`, or a chain of
binds that starts with one: decides its condition from the path so far
when `tab_close` can, and splits on it otherwise. Unlike `split`, it never
visits the branches. -/
elab "tab_split" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "tab_split: not an Agree goal"
  let cond? (e : Expr) : Option Expr := Id.run do
    let mut e := e
    for _ in [0:64] do
      if e.isAppOfArity ``ite 5 then return some (e.getArg! 1)
      else if e.isAppOfArity ``Aeneas.Std.bind 4 then e := e.getArg! 2
      else if e.isAppOfArity ``Bind.bind 6 then e := e.getArg! 4
      else return none
    return none
  let some c := (cond? (t.getArg! 3)).orElse fun _ => cond? (t.getArg! 4)
    | throwError "tab_split: no if"
  let cs ← Term.exprToSyntax c
  let pos ← `(tactic| (first | rw [Equiv.ite_pos' h_if]
                              | simp only [h_if, ↓reduceIte, and_self, ite_true]))
  let neg ← `(tactic| (first | rw [Equiv.ite_neg' h_if]
                              | simp only [h_if, ↓reduceIte, ite_false]))
  evalTactic (← `(tactic| first
    | (have h_if : $cs := by tab_close
       $pos; try clear h_if)
    | (have h_if : ¬ $cs := by tab_close
       $neg; try clear h_if)
    | (by_cases h_if : $cs <;> [$pos; $neg])))
  evalTactic (← `(tactic| all_goals try simp only [Aeneas.Std.bind_ok, Equiv.result_bind_ok,
    Equiv.result_bind_fail, Equiv.result_bind_fail']))

open Lean Elab Tactic Meta in
/-- Rewrites one index of a `xs[i]!` in the goal to a smaller index `j` of
another one, when `tab_close` proves `i = j` on this path. The C side
computes the index of `t[a][b]` from one byte offset, the Rust side from
`a` and `b`. -/
elab "idx_unify1" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let (_, idxs) ← (t.forEach' fun sub => do
      if sub.isAppOfArity ``getElem! 8 && !sub.hasLooseBVars then
        let i := sub.getArg! 7
        if (sub.getArg! 1).isConstOf ``Nat then
          modify fun (s : Array Expr) => if s.contains i then s else s.push i
      return true : StateT (Array Expr) MetaM Unit).run #[]
  for i in idxs do
    for j in idxs do
      if i != j && j.approxDepth < i.approxDepth && !(j.find? (· == i)).isSome then
        let si ← Term.exprToSyntax i
        let sj ← Term.exprToSyntax j
        let s ← saveState
        try
          Tactic.withoutRecover <| evalTactic (← `(tactic| (
            have h_idx : $si = $sj := by tab_close
            rw [h_idx]; try clear h_idx)))
          return
        catch _ => s.restore
  throwError "idx_unify1: no two indices are provably equal"

/-- Puts a table fact `t : IsTable m p R` to use: the rules for reading and
indexing that C object in the caller's memory, as hypotheses for `simp`. -/
syntax "use_table " "[" Lean.Parser.Tactic.simpLemma,* "] " term : tactic
macro_rules
  | `(tactic| use_table [$xs,*] $t) => `(tactic| (
      have h_tab := $t
      simp only [Equiv.IsTable, equiv_tabn, $xs,*] at h_tab
      have := Equiv.Table.load_u h_tab (fun _ _ => rfl)
      have := Equiv.Table.load_s h_tab (fun _ _ => rfl)
      have := Equiv.Table.add h_tab (fun _ _ => rfl)
      clear h_tab))

/-- The tier for loop-free functions with scalar arguments that read static
tables: the reads on both sides become `if`s over the index, and the
`if`s are then followed one at a time. The table facts come first, one `use_table` each. -/
syntax "equiv_tables" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_tables [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      try simp only [equiv_tab, $xs,*]
      simp only [equiv_unfold, equiv_tabn, $xs,*, *]
      clear_rules
      repeat' (first | exact Equiv.agree_ub _ _ _ | tab_split)
      all_goals try simp only [equiv_unfold, Equiv.unchanged_refl, and_true, true_and]
      all_goals try first | rfl | tab_close | ((repeat idx_unify1) <;> first | rfl | (simp_all; done) | tab_close)))

/-! ## Static byte strings -/

namespace Equiv

/-- A static block whose data starts with the bytes `bs` is a `Region` of
them, in every memory that extends the initial one. -/
theorem Region.of_block {m0 m : Achates.Mem} {b : Nat} {d : Array Achates.MByte} {al ro kd par dt}
    {bs : List Aeneas.Std.U8}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hd : d.toList.take bs.length = bs.map byte) : Region m (.obj b 0) bs := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  have hlen : bs.length ≤ d.size := by
    have := congrArg List.length hd
    simp only [List.length_take, List.length_map, Array.length_toList] at this
    omega
  refine ⟨b, 0, _, rfl, hm, rfl, Int.le_refl 0, ?_, ?_⟩
  · show (0 : Int) + (bs.length : Int) ≤ (d.size : Int)
    omega
  · intro i hi
    show d[(0 : Int).toNat + i]? = some (byte bs[i])
    have h1 := congrArg (fun l => l[i]?) hd
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Array.getElem?_toList] at h1
    simpa using h1

end Equiv

/-- Proves `Region m p bs` (or `IsCStr m p s`) for a static object `p` (a
string literal or a `static const char` array) from `h : StaticsReady init m`:
follows `init` on the block of `p` (`eff_run`) and has the kernel
compare the block's first bytes with `bs`. -/
macro "static_region " h:ident : tactic => `(tactic| (
  obtain ⟨m0, h0, hx⟩ := $h
  try unfold Equiv.IsCStr
  refine Equiv.Region.of_block (Equiv.Eff.init (by eff_run) h0) hx ?_
  decide +kernel))

/-- The fixed script for a generated theorem that reads static tables. From
the theorem's unfold list it pairs each C object (a constant of type
`Achates.Ptr`) with the Aeneas array constant of the same name (compared
without case and underscores, the C name ending in the Rust one), proves
the table fact of each pair from `h_statics`, and runs `equiv_tables` with
the Rust table constants left out of the unfold list, so that neither table
is ever unfolded in the goal. -/
syntax "equiv_tables_auto" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| equiv_tables_auto [$xs,*]) => withMainContext do
    let norm (n : Name) : String :=
      String.ofList ((n.getString!.toList.filter (· != '_')).map Char.toLower)
    let mut cs : Array (Ident × Name) := #[]
    let mut rs : Array (Ident × Name) := #[]
    let mut keep : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
    for x in xs.getElems do
      let t := x.raw[2]
      if t.isIdent then
        let n ← realizeGlobalConstNoOverload t
        let ty := (← getConstInfo n).type
        if ty.isConstOf ``Achates.Ptr then
          cs := cs.push (⟨t⟩, n)
          keep := keep.push x
        else if ty.isAppOf ``Aeneas.Std.Array then
          rs := rs.push (⟨t⟩, n)
        else keep := keep.push x
      else keep := keep.push x
    let h := mkIdent `h_statics
    let some hd := (← getLCtx).findFromUserName? `h_statics
      | throwError "equiv_tables_auto: no hypothesis h_statics"
    let hty ← whnfR (← instantiateMVars hd.type)
    unless hty.isAppOfArity ``Equiv.StaticsReady 2 do
      throwError "equiv_tables_auto: h_statics is not StaticsReady"
    let m ← Term.exprToSyntax (hty.getArg! 1)
    for (c, cn) in cs do
      for (r, rn) in rs do
        if (norm cn).endsWith (norm rn) then
          evalTactic (← `(tactic|
            use_table [$c:ident] (show Equiv.IsTable $m $c $r from by static_table $h)))
    let kept : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma "," := .ofElems keep
    evalTactic (← `(tactic| equiv_tables [$kept,*]))
