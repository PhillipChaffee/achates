import Equiv.Host

/-! # Locals a function hands to the outside world

The struct tier's steps for a C function that hands the address of one
of its locals to a callee of the outside world (`struct stat st;
fstat(fd, &st)` in `stream_file.c`'s `get_size`):

* the local is a block pushed on the memory and left undefined
  (`Mem.undefine`, `run_undefine_new`); a contract asks for room there
  (`Writable`), which `local_room` gives from the new block's size;
* the C side's call sits in the block of the function's locals (its body,
  then `Mem.popFrame`), so `local_assoc` brings it to the front, where
  `host_call` takes it;
* a callee that answers several values gives a pair, which `local_pairs`
  takes apart, so the port's `let (a, b, c) := ..` reduces;
* a contract's facts that hold under a condition (`fstat` fills `st` when
  it returns 0) are taken once the condition holds (`local_post`);
* the call writes only in the local (`UnchangedIn`), so the blocks of the
  caller's memory are as they were (`Kept`): `local_carry` carries every
  fact about them past the call and to the memory where the function ends
  its locals, and drops the old ones, which no later step reads;
* at the end, the memory is the caller's but for the regions the
  statement names, through the blocks made, written, handed to a callee
  and ended (`local_frame`). -/

namespace Equiv
open Achates Equiv.Host

theorem push_modify_size {α : Type} (a : Array α) (x : α) (f : α → α) :
    (a.push x).modify a.size f = a.push (f x) := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_modify, Array.getElem?_push, Array.getElem?_push]
  by_cases h : i = a.size
  · subst h; simp
  · simp [h, Ne.symm h]

/-- A new local left undefined: the block is pushed with undefined bytes
already, so the memory stays as it is. -/
@[equiv_unfold] theorem run_undefine_new (m : Mem) (n al : Nat) :
    (Mem.undefine (.obj m.blocks.size 0) n).run { m with
      blocks := m.blocks.push { data := .replicate n .undef, align := al, kind := .stack } } =
    .ok ((), { m with
      blocks := m.blocks.push { data := .replicate n .undef, align := al, kind := .stack } }) := by
  unfold Mem.undefine Mem.fill
  rw [s_storeBytes ((accessOk_push_new _ _ _ _ _ _).mpr (by simp))]
  simp only [push_modify_size, Int.toNat_zero, write_fresh' _ _ n (Array.size_replicate ..)]

/-- A new local of `n` bytes has room for `k ≤ n` bytes at alignment `al'`. -/
theorem writable_new (m : Mem) (n al k al' : Nat) (hk : k ≤ n) (ha : al' ≤ 1 ∨ al % al' = 0) :
    Writable { m with
        blocks := m.blocks.push { data := .replicate n .undef, align := al, kind := .stack } }
      (.obj m.blocks.size 0) k al' := by
  refine ⟨_, _, rfl, (accessOk_push_new _ _ _ _ _ _).mpr
    ⟨rfl, Int.le_refl _, ?_, fun _ => rfl, ?_⟩⟩
  · simp only [Array.size_replicate]; omega
  rcases ha with h | h
  · exact .inl h
  · exact .inr ⟨by simp, h⟩

/-- Every block of `m` is in `m'` as it was. -/
def Kept (m m' : Mem) : Prop :=
  ∀ (b : Nat) (blk : Block), m.blocks[b]? = some blk → m'.blocks[b]? = some blk

theorem kept_refl (m : Mem) : Kept m m := fun _ _ h => h

theorem kept_push {m M : Mem} (h : Kept m M) (blk : Block) :
    Kept m { M with blocks := M.blocks.push blk } := by
  intro b blk' hb
  have h' := h b blk' hb
  have hlt : b < M.blocks.size := (Array.getElem?_eq_some_iff.mp h').1
  rw [push_get_lt M blk hlt, h']

theorem kept_wr_new {m M : Mem} (h : Kept m M) {b : Nat} (hb : m.blocks.size ≤ b) (o : Int)
    (bs : Array MByte) : Kept m (wr M b o bs) := by
  intro i blk hi
  have hlt : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hi).1
  rw [wr_getElem?, ite_eq_right_iff.mpr (fun hc => absurd hc (by omega)), h i blk hi]

theorem kept_kill {m M : Mem} (h : Kept m M) {k : Nat} (hk : m.blocks.size ≤ k) :
    Kept m { M with blocks := M.blocks.modify k kill } := by
  intro b blk hb
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  rw [kill_get_ne M (by omega), h b blk hb]

/-- A call that writes only in blocks made after `m` keeps `m`'s. -/
theorem kept_call {m M M' : Mem} {rs : List (Ptr × Nat)} (h : Kept m M) (hu : UnchangedIn M M' rs)
    (hr : ∀ r ∈ rs, ∃ k o, r.1 = .obj k o ∧ m.blocks.size ≤ k) : Kept m M' := by
  intro b blk hb
  have hb' := h b blk hb
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hltM : b < M.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
  obtain ⟨blk', h1, h2, -, h4⟩ := hu.2.1 b hltM
  have hMb : M.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hltM] at hb'; exact Option.some.inj hb'
  rw [h1]
  have hd : blk'.data = blk.data := by
    apply Array.ext_getElem?
    intro j
    rw [h4 j ?_, hMb]
    intro r hrr
    obtain ⟨k, o, hk, hk'⟩ := hr r hrr
    rw [hk]
    simp only [ApartAt]
    omega
  congr 1
  have he : blk' = { blk' with data := blk.data } := by
    cases blk'; simp only at hd; subst hd; rfl
  rw [he]; rw [hMb] at h2; exact h2

theorem kept_get {m m' : Mem} (hk : Kept m m') {b : Nat} (hb : b < m.blocks.size) :
    m'.blocks[b]? = m.blocks[b]? := by
  rw [Array.getElem?_eq_getElem hb]; exact hk b _ (Array.getElem?_eq_getElem hb)

theorem accessOk_kept {m m' : Mem} (hk : Kept m m') {b : Nat} {off : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b off n al w) : AccessOk m' b off n al w := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb; rw [hk b blk hb]; exact h
  · exact h.elim

theorem addOk_kept {m m' : Mem} (hk : Kept m m') {b : Nat} {off : Int} {es : Nat} {i : Int}
    (h : AddOk m b off es i) : AddOk m' b off es i := by
  unfold AddOk at h ⊢
  split at h
  · rename_i blk hb; rw [hk b blk hb]; exact h
  · exact h.elim

theorem add_kept {m m' m0 : Mem} (hk : Kept m m') {p q : Ptr} {es : Nat} {i : Int}
    (h : (Ptr.add p es i).run m = .ok (q, m0)) : (Ptr.add p es i).run m' = .ok (q, m') := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  exact s_add (addOk_kept hk hok)

theorem blockOf_kept_of {m m' : Mem} (hk : Kept m m') {b : Nat} {off : Int} {n al : Nat}
    {w : Bool} (ha : AccessOk m b off n al w) : blockOf m' b = blockOf m b := by
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb; rw [blockOf_eq hb, blockOf_eq (hk b blk hb)]
  · exact ha.elim

theorem loadBytes_kept {m m' m0 : Mem} (hk : Kept m m') {b : Nat} {off : Int} {n al : Nat}
    {bs : Array MByte} (h : (Mem.loadBytes (.obj b off) n al).run m = .ok (bs, m0)) :
    (Mem.loadBytes (.obj b off) n al).run m' = .ok (bs, m') := by
  rw [run_loadBytes_if] at h
  split at h
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hok' := accessOk_kept hk hok
    simp only [run_loadBytes_if, hok', ite_true, bytesAt, blockOf_kept_of hk hok]
  · cases h

theorem load_kept {α : Type} [CVal α] {m m' m0 : Mem} (hk : Kept m m') {b : Nat}
    {off : Int} {x : α} (h : (Mem.load α (.obj b off)).run m = .ok (x, m0)) :
    (Mem.load α (.obj b off)).run m' = .ok (x, m') := by
  unfold Mem.load at h ⊢
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    have hc := loadBytes_kept hk (show (Mem.loadBytes _ _ _).run m = _ from hb)
    simp only [StateT.run] at hc
    rw [hb] at h
    rw [hc]
    simp only [Except.bind, MonadLift.monadLift, liftM, monadLift] at h ⊢
    revert h
    cases CVal.decode (α := α) bs <;>
      simp (config := { contextual := true }) [StateT.lift, bind, Except.bind, pure, Except.pure]

theorem loadBits_kept {m m' m0 : Mem} (hk : Kept m m') {b : Nat} {off : Int}
    {shift width n : Nat} (h : (Mem.loadBits (.obj b off) shift width).run m = .ok (n, m0)) :
    (Mem.loadBits (.obj b off) shift width).run m' = .ok (n, m') := by
  have hrest : ∀ bs : Array MByte, Frozen (do
      let n ← bs.foldrM (init := 0) fun b acc => do pure (acc * 256 + (← Mem.bitByte b))
      pure ((n >>> shift) % 2 ^ width) : M Nat) := by
    intro bs
    refine frozen_bind ?_ (fun _ => frozen_pure _)
    rw [← Array.foldrM_toList]
    exact frozen_foldrM (fun x y => frozen_bind (frozen_bitByte x) (fun _ => frozen_pure _)) 0 _
  unfold Mem.loadBits at h ⊢
  rw [StateT.run_bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (Mem.bitBytes shift width) 1).run m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    rw [hb] at h
    rw [loadBytes_kept hk hb]
    exact (hrest bs m1 n m0 h).2 m'

theorem region_kept {m m' : Mem} (hk : Kept m m') {p : Ptr}
    {bs : List Aeneas.Std.U8} (h : Region m p bs) : Region m' p bs :=
  region_frame h (fun _ hi => kept_get hk hi)

theorem isCStr_kept {m m' : Mem} (hk : Kept m m') {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) : IsCStr m' p s :=
  region_kept hk h

theorem optRegion_kept {m m' : Mem} (hk : Kept m m') {q : Ptr}
    {s : Option (List Aeneas.Std.U8)} (h : OptRegion m q s) : OptRegion m' q s := by
  cases s with
  | none => exact h
  | some s => exact region_kept hk h

theorem bstrAt_kept {m m' : Mem} (hk : Kept m m') {p : Ptr}
    {s : List Aeneas.Std.U8} (h : BstrAt m p s) : BstrAt m' p s := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (region_kept hk h)

theorem blockOf_kept {m m' : Mem} (hk : Kept m m') {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} {k : Nat} (hr : Region m (.obj b o) bs)
    (h : (blockOf m b).data.size = k) : (blockOf m' b).data.size = k := by
  obtain ⟨b', o', blk, he, hb, -⟩ := hr
  simp only [Ptr.obj.injEq] at he
  obtain ⟨rfl, -⟩ := he
  rw [blockOf_eq (hk _ _ hb)]
  rw [blockOf_eq hb] at h
  exact h

/-- `UnchangedExcept` through a call that writes only in blocks made
after `m`. -/
theorem except_call {m M M' : Mem} {rs rs' : List (Ptr × Nat)} {ks : List Nat}
    (h : UnchangedExcept m M rs ks) (hu : UnchangedIn M M' rs')
    (hr : ∀ r ∈ rs', ∃ k o, r.1 = .obj k o ∧ m.blocks.size ≤ k) :
    UnchangedExcept m M' rs ks := by
  obtain ⟨hs, hk, hd, hks⟩ := h
  obtain ⟨hs', hk', hd'⟩ := hu
  refine ⟨by omega, fun i hi => ?_, fun i hi hi' hn => ?_, hks⟩
  · obtain ⟨blk, hb, he, hsz, hj⟩ := hk i hi
    have hiM : i < M.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨blk', hb', he', -, hj'⟩ := hk' i hiM
    have hMi : M.blocks[i] = blk := by
      rw [Array.getElem?_eq_getElem hiM] at hb; exact Option.some.inj hb
    have hdata : blk'.data = blk.data := by
      apply Array.ext_getElem?
      intro j
      rw [hj' j ?_, hMi]
      intro r hrr
      obtain ⟨k, o, hk1, hk2⟩ := hr r hrr
      rw [hk1]; simp only [ApartAt]; omega
    have he2 : blk' = blk := by
      have he3 : blk' = { blk' with data := blk.data } := by
        cases blk'; simp only at hdata; subst hdata; rfl
      rw [he3]; rw [hMi] at he'; exact he'
    exact ⟨blk, by rw [hb', he2], he, hsz, hj⟩
  · by_cases hiM : i < M.blocks.size
    · obtain ⟨blk', hb', he', -, -⟩ := hk' i hiM
      have hl := hd i hiM hi' hn
      have hM' : M'.blocks[i] = blk' := by
        rw [Array.getElem?_eq_getElem hi] at hb'; exact Option.some.inj hb'
      rw [hM']
      have hlive := congrArg Block.live he'
      simp only at hlive
      rw [hlive]; exact hl
    · exact hd' i hi (by omega)

/-- The C side's step in a block, brought to the front. -/
theorem agree_assoc {α β γ δ : Type} {Q : γ → Mem → δ → Prop}
    (x : Except Err (α × Mem)) (f : α × Mem → Except Err (β × Mem))
    (k : β × Mem → Except Err (γ × Mem)) (r : Aeneas.Std.Result δ)
    (h : Agree Q (x >>= fun a => f a >>= k) r) :
    Agree Q ((x >>= f) >>= k) r := by
  rw [bind_assoc]; exact h

/-- An `int` whose bits are those of a number is that number. -/
theorem sint_eq_of_bv {w : Nat} {a : SInt w} {n : Nat} (h : a.bv = BitVec.ofNat w n) :
    a = OfNat.ofNat n := by
  cases a
  simp only at h
  subst h
  simp only [OfNat.ofNat, SInt.ofInt, SInt.mk.injEq]
  exact (BitVec.ofInt_natCast w n).symm

/-- A field of an object, as the room for its offset and the read there. -/
theorem fieldIs_obj_iff {α : Type} [CVal α] (m : Mem) (b : Nat) (o k : Int) (v : α) :
    FieldIs m (.obj b o) k α v ↔
      AddOk m b o 1 k ∧ (Mem.load α (.obj b (o + k))).run m = .ok (v, m) := by
  unfold FieldIs
  rw [run_add_if]
  constructor
  · rintro ⟨q, hq, hl⟩
    split at hq
    · rename_i hok
      simp only [Except.ok.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simp only [Nat.cast_one, Int.mul_one] at hl
      exact ⟨hok, hl⟩
    · cases hq
  · rintro ⟨hok, hl⟩
    refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
    · simp only [hok, ite_true]
    · simpa only [Nat.cast_one, Int.mul_one] using hl

end Equiv

namespace Equiv.Locals
open Lean Elab Tactic Meta

/-- The memory `M` is made from by pushes of blocks and writes: the
caller's, whose facts the hypotheses state. -/
partial def baseMem (M : Expr) : Expr :=
  if M.isAppOfArity ``Equiv.wr 4 then baseMem (M.getArg! 0)
  else if M.isAppOfArity ``Achates.Mem.mk 4 then
    let bs := M.getArg! 0
    if bs.isAppOfArity ``Array.push 3 then
      let inner := bs.getArg! 1
      if inner.isAppOfArity ``Achates.Mem.blocks 1 then baseMem inner.appArg!
      else match inner with
        | .proj ``Achates.Mem 0 b => baseMem b
        | _ => M
    else M
  else M

/-- The sizes and alignments of the `Writable` premises of the theorem's
contracts with the world. -/
def writableAsks : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.getAppFn.constName?.any (`Equiv.Host).isPrefixOf do continue
    let some body ← unfoldDefinition? ty | continue
    let found ← IO.mkRef (#[] : Array (Expr × Expr))
    body.forEach fun e => do
      if e.isAppOfArity ``Equiv.Host.Writable 4 then
        let (n, al) := (e.getArg! 2, e.getArg! 3)
        unless n.hasLooseBVars || al.hasLooseBVars do found.modify (·.push (n, al))
    for x in ← found.get do
      unless out.contains x do out := out.push x
  return out

/-- The room a contract asks for (`Writable`) in each new local the goal's
next call is handed: from the local's size (`writable_new`). -/
elab "local_room" : tactic => withMainContext do
  let g ← getMainGoal
  let some e := Equiv.Host.extCall? (← instantiateMVars (← g.getType))
    | throwError "local_room: no call at a known memory"
  let mem := e.getArg! 4
  if baseMem mem == mem then throwError "local_room: no local"
  let ptrs := (e.getArg! 3).getAppArgs.filter (·.isAppOfArity ``Achates.Ptr.obj 2)
  let asks ← writableAsks
  let mut g := g
  let mut added := false
  for p in ptrs do
    for (n, al) in asks do
      let t := mkApp4 (mkConst ``Equiv.Host.Writable) mem p n al
      if (← Equiv.Host.hypOf? t).isSome then continue
      let mv ← mkFreshExprMVar t
      let ok ← try
          pure (← Tactic.run mv.mvarId! (evalTactic (← `(tactic|
            exact Equiv.writable_new _ _ _ _ _ (by decide) (by decide))))).isEmpty
        catch _ => pure false
      unless ok do continue
      let (_, g') ← (← g.assert `hroom t (← instantiateMVars mv)).intro1P
      g := g'
      added := true
  unless added do throwError "local_room: nothing to add"
  replaceMainGoal [g]

/-- The lemma that carries a read of `m` through `Kept`. -/
def keptLemma? : Name → Option Name
  | ``Achates.Ptr.add => some ``Equiv.add_kept
  | ``Achates.Mem.load => some ``Equiv.load_kept
  | ``Achates.Mem.loadBits => some ``Equiv.loadBits_kept
  | ``Achates.Mem.loadBytes => some ``Equiv.loadBytes_kept
  | _ => none

/-- The read (`(act).run m0 = .ok ..`) or block size
(`(blockOf m0 b).data.size = k`) the hypothesis `h` of type `ty` states,
for the memory `hk : Kept m0 _` names. -/
def keptEq? (hk m0 ty h : Expr) : MetaM (Option Expr) := do
  let some (_, l, _) := ty.eq? | return none
  let h ← mkExpectedTypeHint h ty
  if l.isAppOfArity ``StateT.run 5 && l.getArg! 4 == m0 then
    let some lem := (l.getArg! 3).getAppFn.constName?.bind keptLemma? | return none
    return some (← mkAppM lem #[hk, h])
  if l.isAppOfArity ``Array.size 2 then
    let blk := (l.getArg! 1).getAppArgs.back?.getD l
    if blk.isAppOfArity ``Equiv.blockOf 2 && blk.getArg! 0 == m0 then
      for r in ← getLCtx do
        let rt ← instantiateMVars r.type
        if rt.isAppOfArity ``Equiv.Region 3 && rt.getArg! 0 == m0 &&
            (rt.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 &&
            (rt.getArg! 1).getArg! 0 == blk.getArg! 1 then
          return some (← mkAppM ``Equiv.blockOf_kept #[hk, r.toExpr, h])
  return none

/-- The fact the hypothesis `d` states of `m0`, for the memory
`hk : Kept m0 _` names. -/
def keptCarried? (hk m0 : Expr) (d : LocalDecl) : MetaM (Option Expr) := do
  let ty ← instantiateMVars d.type
  if ty.isAppOfArity ``Equiv.Known 1 then
    let some pf ← keptEq? hk m0 ty.appArg! d.toExpr | return none
    return some (← mkExpectedTypeHint pf (mkApp (mkConst ``Equiv.Known) (← inferType pf)))
  if ty.isEq then return ← keptEq? hk m0 ty d.toExpr
  if ty.getAppNumArgs == 0 || ty.getArg! 0 != m0 then return none
  let lem? := match ty.getAppFn.constName? with
    | some ``Equiv.Region => some ``Equiv.region_kept
    | some ``Equiv.IsCStr => some ``Equiv.isCStr_kept
    | some ``Equiv.OptRegion => some ``Equiv.optRegion_kept
    | some ``Equiv.BstrAt => some ``Equiv.bstrAt_kept
    | some ``Equiv.AccessOk => some ``Equiv.accessOk_kept
    | some ``Equiv.AddOk => some ``Equiv.addOk_kept
    | _ => none
  lem?.mapM fun lem => mkAppM lem #[hk, d.toExpr]

/-- The memories in `t` where the function ends its locals
(`Mem.popFrame`, `kill`) after the memory `M'`: the goal's last step with
its memory, the answer of a step still to run, taken to be `M'`. -/
def endMems (t M' : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  t.forEach fun e => do
    unless e.isAppOfArity ``Achates.Mem.mk 4 do return
    let bs := e.getArg! 0
    unless bs.isAppOfArity ``Array.modify 4 && (bs.getArg! 3).isConstOf ``Equiv.kill do return
    let inner := bs.getArg! 1
    let x? := if inner.isAppOfArity ``Achates.Mem.blocks 1 then some inner.appArg!
      else match inner with
        | .proj ``Achates.Mem 0 b => some b
        | _ => none
    let some x := x? | return
    let e' := if x.hasLooseBVars then e.replace fun y => if y == x then some M' else none else e
    if e'.hasLooseBVars then return
    unless (← r.get).contains e' do r.modify (·.push e')
  r.get

/-- After a call that writes only in the function's locals (`UnchangedIn`
from a memory made of the caller's `m` by pushes and writes to the pushed
blocks, of regions in those blocks): every fact about `m` for the memory
after the call (`Kept`), and for the memories where the function then
ends its locals. The facts about `m` but the bounds of its blocks are
dropped then: no step reads `m` again. -/
elab "local_carry" : tactic => withMainContext do
  let mut g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let mut added := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
    let (M, M') := (ty.getArg! 0, ty.getArg! 1)
    let m := baseMem M
    if m == M then continue
    let keptTy := mkApp2 (mkConst ``Equiv.Kept) m M'
    if (← Equiv.Host.hypOf? keptTy).isSome then continue
    let mv ← mkFreshExprMVar keptTy
    let hu ← Term.exprToSyntax d.toExpr
    let ok ← try
        pure (← Tactic.run mv.mvarId! (evalTactic (← `(tactic| (
          refine Equiv.kept_call ?_ $hu (by simp)
          repeat (first | refine Equiv.kept_wr_new ?_ (by omega) _ _ | refine Equiv.kept_push ?_ _)
          exact Equiv.kept_refl _))))).isEmpty
      catch _ => pure false
    unless ok do continue
    let hk ← instantiateMVars mv
    let mut keeps : Array (Expr × Expr) := #[(M', hk)]
    for K in ← endMems target M' do
      let kt := mkApp2 (mkConst ``Equiv.Kept) m K
      let mk ← mkFreshExprMVar kt
      let hks ← Term.exprToSyntax hk
      let ok ← try
          pure (← Tactic.run mk.mvarId! (evalTactic (← `(tactic| (
            repeat (refine Equiv.kept_kill ?_ (by omega))
            exact $hks))))).isEmpty
        catch _ => pure false
      if ok then keeps := keeps.push (K, ← instantiateMVars mk)
    let mut hs : Array Hypothesis := #[]
    let mut used : Array FVarId := #[]
    for (K, h) in keeps do
      hs := hs.push { userName := `hkept, type := mkApp2 (mkConst ``Equiv.Kept) m K, value := h }
      for d' in ← getLCtx do
        if d'.isImplementationDetail then continue
        let some pf ← (try keptCarried? h m d' catch _ => pure none) | continue
        let fresh ← mkFreshUserName `kept
        hs := hs.push { userName := fresh, type := ← inferType pf, value := pf }
        let t' ← instantiateMVars d'.type
        unless t'.isAppOf ``Equiv.AddOk || t'.isAppOf ``Equiv.AccessOk || used.contains d'.fvarId do
          used := used.push d'.fvarId
    let (_, g') ← g.assertHypotheses hs
    g ← g'.tryClearMany used
    added := true
  unless added do throwError "local_carry: nothing to carry"
  replaceMainGoal [g]

/-- Whether `x` is a call of a callee left a parameter, run at a known
memory (as `Equiv.Host.extCall?` finds one). -/
def isExtCall (x : Expr) : Bool :=
  x.isAppOfArity ``StateT.run 5 && !x.hasLooseBVars &&
    match (x.getArg! 3).getAppFn with
    | .const n _ => (n matches .str (.str (.str _ "Ext") _) "call")
    | _ => false

/-- The C side's call in the block of the function's locals, brought to
the front (`agree_assoc`), where `host_call` takes it. -/
elab "local_assoc" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "local_assoc: no Agree"
  let c := t.getArg! 3
  unless c.isAppOfArity ``Bind.bind 6 do throwError "local_assoc: no bind"
  let inner := c.getArg! 4
  unless inner.isAppOfArity ``Bind.bind 6 && isExtCall (inner.getArg! 4) do
    throwError "local_assoc: no call in a block"
  evalTactic (← `(tactic| refine Equiv.agree_assoc _ _ _ _ ?_))

/-- The fields of the pair `x`, recursively, as `cases` gives them. -/
partial def splitProd (g : MVarId) (x : FVarId) : MetaM MVarId := g.withContext do
  let ty ← whnfR (← instantiateMVars (← x.getType))
  unless ty.isAppOfArity ``Prod 2 do return g
  let #[sg] ← g.cases x | throwError "no pair"
  let mut g := sg.mvarId
  for f in sg.fields do
    if let .fvar y := f then g ← splitProd g y
  return g

/-- Each pair the goal mentions (a callee's answer of several values),
taken apart, and the hypotheses about its parts reduced, so the Rust
side's `let` of the tuple reduces. -/
elab "local_pairs" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut xs : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !t.containsFVar d.fvarId then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Prod 2 then xs := xs.push d.fvarId
  if xs.isEmpty then throwError "local_pairs: no pair"
  let mut g := g
  for x in xs do g ← splitProd g x
  let split ← g.withContext do
    let mut g' := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let ty' ← Equiv.Host.reduceAnswer ty
      if ty' != ty then g' ← g'.replaceLocalDeclDefEq d.fvarId ty'
    return g'
  replaceMainGoal [split]

/-- A proof of the condition `p` of a contract's fact: a hypothesis, or
through a hypothesis `p ↔ r` one of `r`, which for `r` an `int` equal to a
number is the C side's test of its bits (`sint_eq_of_bv`). -/
def condProof? (p : Expr) : MetaM (Option Expr) := do
  if let some h ← Equiv.Host.hypOf? p then return some h
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (l, r) := ty.iff? | continue
    unless ← isDefEq l p do continue
    if let some h ← Equiv.Host.hypOf? r then return some (← mkAppM ``Iff.mpr #[d.toExpr, h])
    for d' in ← getLCtx do
      if d'.isImplementationDetail then continue
      let some pf ← observing? (mkAppM ``Equiv.sint_eq_of_bv #[d'.toExpr]) | continue
      if ← isDefEq (← inferType pf) r then return some (← mkAppM ``Iff.mpr #[d.toExpr, pf])
  return none

/-- The fields a contract's fact gives once its condition holds
(`p → .. FieldIs ..`), as the reads they are (`fieldIs_obj_iff`). -/
elab "local_post" : tactic => withMainContext do
  let mut done := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let .forallE _ p q _ := ty | continue
    if q.hasLooseBVars || !(← isProp p) then continue
    unless (q.find? (·.isConstOf ``Equiv.FieldIs)).isSome do continue
    let some hp ← condProof? p | continue
    let g ← getMainGoal
    let (_, g) ← (← g.assert `hpost q (mkApp d.toExpr hp)).intro1P
    let g ← g.clear d.fvarId
    replaceMainGoal [g]
    done := true
    break
  unless done do throwError "local_post: no fact of a contract whose condition holds"
  let hpost := mkIdent `hpost
  evalTactic (← `(tactic| (
    simp only [Equiv.fieldIs_obj_iff, Int.zero_add, Int.add_zero, Int.reduceAdd] at $hpost:ident
    casesm* _ ∧ _
    hide_reads)))

end Equiv.Locals

/-- The memory at the end is the caller's but for the regions the
statement names: through the blocks the function made, wrote, handed to
a callee that writes only in them, and ended. -/
macro "local_frame" : tactic => `(tactic| (
  refine Equiv.unchangedIn_of_except ?_
  repeat (first
    | refine Equiv.except_kill ?_
    | refine Equiv.except_wr_new ?_ (by omega)
    | refine Equiv.except_wr_in ?_ (by covers_arith)
    | refine Equiv.except_push _ ?_
    | refine Equiv.except_call ?_ (by assumption) (by simp))
  exact Equiv.except_refl _ _))

macro_rules | `(tactic| struct_case) => `(tactic| local_post)
macro_rules | `(tactic| struct_case) => `(tactic| local_pairs)
macro_rules | `(tactic| struct_step) => `(tactic| local_assoc)
macro_rules | `(tactic| struct_case) => `(tactic| local_carry)
macro_rules | `(tactic| struct_step) => `(tactic| local_room)
macro_rules | `(tactic| struct_close) => `(tactic| local_frame)
