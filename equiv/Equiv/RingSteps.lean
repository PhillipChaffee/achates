import Equiv.Ring
import Equiv.Alloc
/-!
# The talloc calls of a path that replaces a ring buffer

`stream_resize_buffer` allocates the new ring under the stream
(`ta_alloc_size`), gives it a debug name (`ta_dbg_set_loc`), and frees the
old ring (`ta_free`). The struct tier steps these calls here, as cases of
its `struct_case`, in the theorems that import `Equiv.Rebuffer`:

* `ta_alloc_step`: `ta_alloc_size` under a parent that talloc accepts
  (`TallocParent`) pushes a block (`run_ta_alloc_size`). Under any other
  parent it is undefined (`run_ta_alloc_size_ub`), which agrees with
  anything. An allocation of 64 MiB or more, which the C model refuses
  (`unsupported`), is refuted by the arithmetic on the facts near it
  (`clear_far`, `bv_close` with the size's `UInt.toNat` unfolded), or
  left as a goal. The check for a failed allocation that follows is
  refuted by `simp` on its condition alone (`obj_bne_null`).
* `ta_dbg_step`: `ta_dbg_set_loc` of the block just pushed returns it
  (`run_ta_dbg_set_loc`).
* `ta_free_step`: `ta_free` of a ring (`RingAt`, carried to the memory of
  the call by `ring_frame`, or through the new ring's push under the
  struct by `ring_frame_free`) kills that block alone and runs no
  destructor (`run_ta_free_ring`, from `TaLeaf`).
* `map_call`: before a call of the outside world (`MP_DBG`'s `mp_msg`) in
  a function whose caller drops its result, or that is inlined into its
  caller's `do`, the drop's map moves inside the C side's binds and both
  sides' binds are reassociated, so that `host_call` finds the call at
  the head of both sides.
* `ta_free_step` also states that the ring is not the block of a struct
  the function reads (`ring_ne_of_apart`, from the struct's `Own_`
  facts), so that `simp` reads the struct's fields through the end of
  the ring (`run_load_kill`).

`unchangedRun`, a `simp` procedure in `equiv_unfold`, reads after a call
of the outside world (`Unchanged m0 m1`, from the call's contract): a
read of a block `m0` had, in `m1` or in `m1` with a block pushed
(`ta_alloc_size`'s), is the same read in `m0` (`unchanged_get`), whose
facts the context has. That `m0` had the block is a fact of the context
(`AddOk` or `AccessOk` of a memory that `m0` is writes on). It reads the
C side's steps and the relation's fields at the end alike.
`access_call`, a discharger of the memory lemmas (`wr_disch`), gives
an access in a memory built on `m1` (stores, blocks pushed and ended,
then the call) from the same access in `m0`: `simp` reads a field after
a store to it on the memory with the new ring pushed only with it.

For these theorems the port's new ring, `vec![0; n]`, is its `n` zeros
(`from_elem_u8`, in `equiv_unfold`). The vector steps of the port's
`ring_copy` (`is_empty`, `deref_mut`) are unfolded once the C side has
come to its result (`port_vec`): unfolded by each `simp` of the loop,
they made `simp` pass its recursion limit on `stream_drop_buffers`.

These theorems also refute a split's branch by `simp` on its condition
alone (`revert_last`), or on the facts near it (`split_refute`,
`clear_lets`, `clear_far`): `simp_all` on those can fail on another fact.
-/

namespace Equiv
open Achates

/-! ## `Talloc.block` and `ta_alloc_size` -/

theorem run_discard_error {α : Type} {x : M α} {m : Mem} {e : Err} (h : x.run m = .error e) :
    (discard x).run m = .error e := by
  simp only [discard, Functor.mapConst, StateT.run, StateT.map, Function.comp_apply,
    Function.const] at h ⊢
  rw [h]
  rfl

/-- `Talloc.block` of a pointer that talloc does not accept as a parent is
undefined: it is not NULL and not the start of a live talloc block. -/
theorem run_block_ub {m : Mem} {ctx : Ptr} (h : ¬ TallocParent m ctx) (what : String) :
    ∃ s, (Talloc.block what ctx).run m = .error (.ub s) := by
  unfold Talloc.block
  split
  · exact absurd (Or.inl rfl) h
  · rename_i b
    cases hb : m.blocks[b]? with
    | none =>
      simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, ub,
        throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure]
    | some blk =>
      by_cases hl : blk.live = true
      · by_cases hk : blk.kind = .talloc
        · exact absurd (Or.inr ⟨b, blk, rfl, hb, hl, hk⟩) h
        · simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, hl,
            hk, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure,
            Except.pure]
      · simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb, hl,
          ub, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure]
  · exact ⟨_, rfl⟩

/-- `ta_alloc_size` under a parent talloc does not accept is undefined. -/
theorem run_ta_alloc_size_ub {m : Mem} {ctx : Ptr} (h : ¬ TallocParent m ctx) (size : U64) :
    ∃ s, (Talloc.ta_alloc_size ctx size).run m = .error (.ub s) := by
  obtain ⟨s, hs⟩ := run_block_ub h "ta_alloc_size"
  refine ⟨s, ?_⟩
  unfold Talloc.ta_alloc_size
  simp only [StateT.run_bind, run_discard_error hs, except_bind_error]

/-- `ta_alloc_size` of 64 MiB or more under a parent talloc accepts: the C
model refuses it. -/
theorem run_ta_alloc_size_big {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (size : U64)
    (hs : Mem.allocLimit ≤ size.toNat) :
    ∃ s, (Talloc.ta_alloc_size ctx size).run m = .error (.unsupported s) := by
  unfold Talloc.ta_alloc_size
  simp only [StateT.run_bind, run_discard (run_block h _), except_bind_ok]
  unfold Mem.alloc
  rw [ite_eq_left hs]
  exact ⟨_, rfl⟩

/-! ## `ta_free` of a ring -/

theorem foldl_fix {α β : Type} (f : α → α) (a : α) (hf : f a = a) (l : List β) :
    l.foldl (fun acc _ => f acc) a = a := by
  induction l with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, hf, ih]

theorem filter_range_beq_of_le (b n : Nat) (h : n ≤ b) :
    (List.range n).filter (fun i => i == b) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih (by omega)]
    simp only [List.filter_cons, List.filter_nil, List.nil_append]
    have : (n == b) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [this]; rfl

theorem filter_range_beq (b n : Nat) (h : b < n) :
    (List.range n).filter (fun i => i == b) = [b] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hb : b < n
    · rw [ih hb]
      have : (n == b) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.filter_cons, List.filter_nil, this]; rfl
    · have hn : b = n := by omega
      subst hn
      rw [filter_range_beq_of_le b b (Nat.le_refl b)]
      simp

/-- The descendants of a ring: itself alone. -/
theorem descendants_leaf {m : Mem} {b : Nat} (h : TaLeaf m b) (hb : b < m.blocks.size) :
    Talloc.descendants m b = [b] := by
  obtain ⟨-, -, hc⟩ := h
  unfold Talloc.descendants
  simp only []
  refine foldl_fix _ _ ?_ _
  refine Eq.trans ?_ (filter_range_beq b m.blocks.size hb)
  apply List.filter_congr
  intro i hi
  have hi' : i < m.blocks.size := List.mem_range.mp hi
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Array.getElem?_eq_getElem hi']
  cases hp : m.blocks[i].parent with
  | none => simp
  | some q =>
    by_cases hl : m.blocks[i].live = true
    · by_cases hk : m.blocks[i].kind = .talloc
      · have hqb : q ≠ b := (hc i hi' hl hk q hp).2
        simp [hqb]
      · simp [hk]
    · simp [hl]

/-- `ta_free` of a ring frees that block alone: it has no destructor and
no talloc block is under it (`TaLeaf`). -/
theorem run_ta_free_leaf {m : Mem} {b : Nat} (h : TaLeaf m b) (hb : b < m.blocks.size)
    (hl : (m.blocks[b]'hb).live = true) :
    (Talloc.ta_free (.obj b 0)).run m = .ok ((), { m with blocks := m.blocks.modify b kill }) := by
  have hkd : (m.blocks[b]'hb).kind = .talloc := by
    have := h.1; rwa [blockOf, Array.getElem?_eq_getElem hb, Option.getD_some] at this
  have hd : (m.blocks[b]'hb).dtor = none := by
    have := h.2.1; rwa [blockOf, Array.getElem?_eq_getElem hb, Option.getD_some] at this
  unfold Talloc.ta_free
  simp only [StateT.run_bind, run_block (tallocParent_obj hb hl hkd), except_bind_ok, parentOf]
  simp only [StateT.run, bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, pure,
    Except.pure]
  rw [descendants_leaf h hb]
  unfold Talloc.freeBlocks
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind,
    List.any_cons, List.any_nil, Bool.or_false, Array.getElem?_eq_getElem hb, Option.bind_some,
    hd, Option.isSome_none, Bool.false_eq_true, ite_false, pure, Except.pure, List.map_cons,
    List.map_nil]
  rfl

/-- `ta_free` of a ring frees that block alone. -/
theorem run_ta_free_ring {m : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (h : RingAt m b s n k) :
    (Talloc.ta_free (.obj b 0)).run m = .ok ((), { m with blocks := m.blocks.modify b kill }) := by
  have hb := ringAt_lt h
  have hl : (m.blocks[b]'hb).live = true := by
    obtain ⟨b', off, blk, he, hbk, hl, -⟩ := h.1
    simp only [Ptr.obj.injEq] at he
    obtain ⟨rfl, -⟩ := he
    rw [Array.getElem?_eq_getElem hb] at hbk
    rw [Option.some.inj hbk]
    exact hl
  exact run_ta_free_leaf h.2.2.2.2 hb hl

/-- The pointer `ta_alloc_size` returns, an object, is not NULL: the
branch of `stream_resize_buffer`'s check for a failed allocation is
refuted by `simp_all`. -/
@[simp] theorem obj_bne_null (b : Nat) (o : Int) : (Ptr.obj b o != Ptr.null) = true := rfl

/-- A map of what a computation returns (`f <$> x`, as a caller drops
the result of a call it makes: `stream_drop_buffers` drops
`stream_resize_buffer`'s) moves inside the computation's first bind. -/
theorem except_map_bind {α β γ : Type} (f : β → γ) (x : Except Err α)
    (K : α → Except Err β) : f <$> (x >>= K) = x >>= fun a => f <$> K a := by
  cases x <;> rfl

/-! ## A read after a call of the outside world -/

/-- A call that leaves the memory `Unchanged` keeps each block it had. -/
theorem unchanged_get {m0 m1 : Mem} (hu : Unchanged m0 m1) {b : Nat} (hb : b < m0.blocks.size) :
    m1.blocks[b]? = m0.blocks[b]? := by
  rw [hu.2.1 b hb, Array.getElem?_eq_getElem hb]

/-- And so does that memory with a block pushed. -/
theorem unchanged_push_get {m0 m1 : Mem} (hu : Unchanged m0 m1) {b : Nat}
    (hb : b < m0.blocks.size) (x : Block) :
    ({ m1 with blocks := m1.blocks.push x } : Mem).blocks[b]? = m0.blocks[b]? := by
  rw [push_get_lt m1 x (Nat.lt_of_lt_of_le hb hu.1)]
  exact unchanged_get hu hb


/-- A call that leaves the memory `Unchanged` keeps its blocks' number. -/
theorem unchanged_size {m0 m1 : Mem} (hu : Unchanged m0 m1) :
    m0.blocks.size ≤ m1.blocks.size :=
  hu.1

/-- A ring's length: one more than its mask. -/
theorem ringAt_length {m : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (h : RingAt m b s n k) : s.length = k + 1 :=
  h.2.2.1

/-! ## The ring and the struct's block -/

/-- A ring a member of a struct points to is not in the struct's block:
the ring takes its whole block (`RingAt`), and the struct's bytes, which
hold a byte `o` past their start (`AddOk`), are apart from it (the
`FieldApart` of `Own_<tag>`, at the member's pointer). The block
`ta_alloc_size` pushes under the struct is then not under the ring, as
`TaLeaf` of the ring asks. -/
theorem ring_ne_of_apart {m : Mem} {w b : Nat} {off o : Int} {s : List Aeneas.Std.U8}
    {n k K : Nat} (hr : RingAt m w s n k) (ha : ApartAt (.obj w 0) s.length (.obj b off) K)
    (hok : AddOk m b off 1 o) (ho : 0 < o) (hoK : o < K) : b ≠ w := by
  intro h
  subst h
  have hs := hr.2.1
  unfold AddOk at hok
  split at hok
  · rename_i blk hb
    rw [blockOf_eq hb] at hs
    simp only [ApartAt, ne_eq, not_true_eq_false, false_or, Int.mul_one] at ha hok
    omega
  · exact hok.elim

/-! ## The port's new ring -/

section
open Aeneas.Std

/-- A list cloned an element at a time, where each element's clone is
itself (a scalar's): the list. -/
theorem list_clone_self {α : Type} {clone : α → Result α} (h : ∀ x, clone x = .ok x)
    (l : List α) : List.clone clone l = .ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.clone] at ih ⊢
    simp only [List.mapM_with_length, ih, h, bind_tc_ok]
    rfl

theorem replicate_length_le {α : Type} (n : Usize) (x : α) :
    (List.replicate n.val x).length ≤ Usize.max := by
  simp only [List.length_replicate]; scalar_tac

/-- `vec![x; n]` of a byte, as the port makes a new ring: `n` copies of
`x`. The bound is a lemma's, so that the goals stay small. -/
@[equiv_unfold] theorem from_elem_u8 (x : Aeneas.Std.U8) (n : Usize) :
    alloc.vec.from_elem core.clone.CloneU8 x n =
      .ok (alloc.vec.Vec.from (List.replicate n.val x) (replicate_length_le n x)) := by
  unfold alloc.vec.from_elem
  rw [list_clone_self (fun _ => rfl)]
  simp

end

end Equiv

/-! ## The steps -/

section
open Lean Elab Tactic Meta

/-- `m0.blocks.size ≤ m1.blocks.size` for each call of the outside world
the context has (`Unchanged m0 m1`), with the writes in `m0` stepped over
(`wr_size`). -/
elab "unchanged_sizes" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    let hs ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| (
      have hsz := Equiv.unchanged_size $hs
      try simp only [Equiv.wr_size] at hsz)))

end

/-- The block `ta_alloc_size` pushed under the struct's block
(`parentOf`), in the frame of the struct's ring: its parent is a block
of the memory before the push (arithmetic, with what each call of the
outside world kept, `unchanged_sizes`), and not the ring's
(`ring_ne_of_apart`). No `·`: it runs inside a step's proof of a fact,
where a `·` that fails would log its error and admit its goal. -/
macro "ring_push_parent" : tactic => `(tactic| (
  intro _ _ q hq
  simp only [Equiv.parentOf, Option.some.injEq] at hq
  subst hq
  refine ⟨?_, ?_⟩
  focus ((first | omega_near | (mem_facts; omega_near) | (unchanged_sizes; mem_facts; omega)); done)
  exact Equiv.ring_ne_of_apart (by assumption) (by assumption) (by assumption) (by decide)
    (by decide)))

/-- `ring_frame`, and through a block `ta_alloc_size` pushed under the
struct (`ring_push_parent`), as `ta_free` of the old ring needs it after
the new one is allocated. -/
macro "ring_frame_free" : tactic => `(tactic| (
  goal_is [Equiv.RingAt]
  ring_lts
  first
    | (ring_frame; done)
    | (own_facts
       repeat (first
        | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
        | (mem_form wr; refine Equiv.ringAt_wr ?_ ?_; rotate_left; apart_within)
        | (mem_form push; refine Equiv.ringAt_push _ ?_ (by ring_push_ok))
        | (mem_form push; refine Equiv.ringAt_push _ ?_ (by ring_push_parent))
        | ring_through)
       assumption)))


namespace Equiv.RingSteps
open Lean Elab Tactic Meta

/-- The number of fields of `n` where it is a record Aeneas writes as an
inductive type of one constructor, with a function for each field
(`T.f x`), as it writes the port's recursive structs (`stream_h.Stream`):
Lean does not take such a type for a structure. -/
def recordFields? (env : Environment) (n : Name) : Option Nat :=
  match env.find? n with
  | some (.inductInfo i) =>
    match i.ctors, i.numIndices with
    | [c], 0 => match env.find? c with
      | some (.ctorInfo ci) => some ci.numFields
      | _ => none
    | _, _ => none
  | _ => none

/-- Whether `t` is a record of more than four fields (the port's `Stream`),
or a memory: a local of such a type is in nearly every fact, so sharing it
says nothing about whether two facts bear on each other. -/
def isWide (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isConstOf ``Achates.Mem then return true
  let some n := t.getAppFn.constName? | return false
  let env ← getEnv
  if isStructure env n then return (getStructureFields env n).size > 4
  return (recordFields? env n).any (· > 4)

/-- The local `e` reads a field of, a field of one of its fields, and so
on (`x` of `x`, `x.f`, `x.f.g`), as projections, a projection function's
applications, or a field function of a record Aeneas writes as an
inductive type (`recordFields?`): none where `e` is no such path. -/
partial def pathRoot? (env : Environment) (e : Expr) : Option Expr :=
  if e.isFVar then some e else
    match e with
    | .proj _ _ b => pathRoot? env b
    | _ =>
      match e.getAppFn.constName? with
      | some f =>
        match env.getProjectionFnInfo? f with
        | some info =>
          if e.getAppNumArgs == info.numParams + 1 then pathRoot? env e.appArg! else none
        | none =>
          if e.getAppNumArgs == 1 && (recordFields? env f.getPrefix).isSome then
            pathRoot? env e.appArg!
          else none
      | none => none

/-- `e` is a field of a local, at any depth, and that local is not a
memory: a memory's fields are in nearly every fact. -/
def isPath (e : Expr) : MetaM Bool := do
  if e.isFVar then return false
  let some r := pathRoot? (← getEnv) e | return false
  return !(← whnfR (← inferType r)).isConstOf ``Achates.Mem

/-- The values `e` is about: each local in it, and each field of a local
it reads (`x.f`, `x.f.g`, ..), but not a wide local itself (`isWide`). -/
partial def valueAtoms (e : Expr) : MetaM (Std.HashSet Expr) := do
  let mut out : Std.HashSet Expr := {}
  let mut todo : Array Expr := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .fvar _ =>
      unless ← isWide (← inferType x) do out := out.insert x
    | .proj _ _ b =>
      if ← isPath x then out := out.insert x
      todo := todo.push b
    | .app f a =>
      if ← isPath x then out := out.insert x
      todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- Clears every local definition (the join points `c_jp_hide` names)
where the goal is `False`: a contradiction does not need the code after
the split, and a fact only a join point's code names (a condition the C
side tests on its way, `intro_cond`) can then be cleared too. -/
elab "clear_lets" : tactic => withMainContext do
  let g ← getMainGoal
  unless (← instantiateMVars (← g.getType)).isConstOf ``False do return
  let lets := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
    d.isLet && !d.isImplementationDetail
  replaceMainGoal [← g.tryClearMany (lets.map (·.fvarId))]

/-- Clears the facts that share no value (`valueAtoms`) with the last
fact, the condition a split has just added, or with the facts that share
one with it: what a contradiction of that condition can use. -/
elab "clear_far" : tactic => withMainContext do
  let g ← getMainGoal
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut atoms : Array (FVarId × Std.HashSet Expr) := #[]
  for d in decls do
    unless ← isProp d.type do continue
    atoms := atoms.push (d.fvarId, ← valueAtoms (← instantiateMVars d.type))
  let some (last, lastAtoms) := atoms.back? | return
  let mut near := lastAtoms
  let mut keep : Std.HashSet FVarId := {last}
  for _ in [0:2] do
    let mut grown := near
    for (f, fa) in atoms do
      if keep.contains f then continue
      if fa.toArray.any near.contains then
        keep := keep.insert f
        for a in fa do grown := grown.insert a
    near := grown
  let far := atoms.filterMap fun (f, _) => if keep.contains f then none else some f
  replaceMainGoal [← g.tryClearMany far]

/-- The first call of `f` (with `n` arguments) that the goal runs on a
known memory, outside every binder (`StateT.run (f ..) M`): its arguments
and the memory. -/
def callAt? (t : Expr) (f : Name) (n : Nat) : Option (Array Expr × Expr) := do
  let e ← t.find? fun e =>
    e.isAppOfArity ``StateT.run 5 && !e.hasLooseBVars && (e.getArg! 3).isAppOfArity f n
  return ((e.getArg! 3).getAppArgs, e.getArg! 4)

/-- `ta_alloc_size` at the goal's C side: under a parent talloc accepts,
the block it pushes (the case where the size is 64 MiB or more, which the
C model refuses, left as a goal to refute); under any other, undefined.
Each case is run on its own goal, so that a case left open does not make
the step fail. -/
elab "ta_alloc_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := callAt? t ``Achates.Talloc.ta_alloc_size 2
    | throwError "ta_alloc_step: no call of ta_alloc_size"
  let ctx ← Term.exprToSyntax args[0]!
  let size ← Term.exprToSyntax args[1]!
  let m ← Term.exprToSyntax mem
  let on (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
    setGoals [g]
    evalTactic tac
    getGoals
  evalTactic (← `(tactic| by_cases hpar : Equiv.TallocParent $m $ctx))
  let [gPar, gNot] ← getGoals | throwError "ta_alloc_step: the parent's cases"
  let restNot ← on gNot (← `(tactic| (
    obtain ⟨_, hrun⟩ := Equiv.run_ta_alloc_size_ub ‹¬ Equiv.TallocParent $m $ctx› $size
    rw [hrun]
    clear hrun
    try simp only [Equiv.except_bind_error, Equiv.agree_ub_iff])))
  setGoals [gPar]
  evalTactic (← `(tactic| by_cases hbig : 67108864 ≤ Achates.UInt.toNat $size))
  let [gBig, gSmall] ← getGoals | throwError "ta_alloc_step: the size's cases"
  let restBig ← on gBig (← `(tactic| (
    obtain ⟨_, hrun⟩ := Equiv.run_ta_alloc_size_big ‹Equiv.TallocParent $m $ctx› $size
      ‹67108864 ≤ Achates.UInt.toNat $size›
    rw [hrun]
    clear hrun
    first
      | (exfalso; clear_layout; clear_reads; clear_lets; clear_far;
          (try simp only [Achates.UInt.toNat] at *); hb_guard 150000 bv_close; done)
      | skip)))
  let restSmall ← on gSmall (← `(tactic|
    rw [Equiv.run_ta_alloc_size ‹Equiv.TallocParent $m $ctx› $size
      (Nat.lt_of_not_le ‹¬ 67108864 ≤ Achates.UInt.toNat $size›)]))
  setGoals (restSmall ++ restBig ++ restNot)

/-- A call of the outside world at the goal's C side, where the C side
maps what it returns (`f <$> x`, `except_map_bind`), reaches the call
through a nested bind (`bind_assoc`: a function inlined into its
caller's `do`, as `stream_drop_buffers` is in `stream_rebase_position`),
or the port reaches its call through a nested bind
(`Aeneas.Std.bind_assoc`): each moved so that the call heads both sides,
as `host_call` takes it. -/
elab "map_call" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "map_call: not an `Agree` goal"
  let some x := Equiv.cStep? t | throwError "map_call: no step"
  let isCall := match x.consumeMData.getAppFn with
    | .const n _ => (n matches .str (.str (.str _ "Ext") _) "call")
    | _ => false
  unless isCall do throwError "map_call: not a call of the outside world"
  let c := (t.getArg! 3).consumeMData
  let r := (t.getArg! 4).consumeMData
  let nested (e : Expr) : Bool :=
    e.isAppOfArity ``Bind.bind 6 &&
      ((e.getArg! 4).consumeMData.isAppOfArity ``Bind.bind 6 ||
        (e.getArg! 4).consumeMData.isAppOfArity ``Functor.map 6)
  unless c.isAppOfArity ``Functor.map 6 || nested c ||
      (r.isAppOfArity ``Aeneas.Std.bind 4 &&
        (r.getArg! 2).consumeMData.isAppOfArity ``Aeneas.Std.bind 4) do
    throwError "map_call: the call heads both sides"
  evalTactic (← `(tactic|
    simp only [Equiv.except_map_bind, bind_assoc, Aeneas.Std.bind_assoc]))

/-- `ta_dbg_set_loc` at the goal's C side, of the block just pushed: a
talloc allocation (`Array.getElem?_push_size`), which it returns. -/
elab "ta_dbg_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := callAt? t ``Achates.Talloc.ta_dbg_set_loc 2
    | throwError "ta_dbg_step: no call of ta_dbg_set_loc"
  let m ← Term.exprToSyntax mem
  let p ← Term.exprToSyntax args[0]!
  let loc ← Term.exprToSyntax args[1]!
  evalTactic (← `(tactic|
    rw [Equiv.run_ta_dbg_set_loc (m := $m) (p := $p)
      (Or.inr ⟨_, _, rfl, Array.getElem?_push_size, rfl, rfl⟩) $loc]))

/-- `ty` proved by `tac`, its errors thrown rather than logged
(`withoutRecover`): a `·` in `tac` whose goal fails fails, where in a
nested `by` it would log the error and admit the goal. -/
def proveStrict (ty : Expr) (tac : Syntax) : TacticM Expr := do
  let mv ← mkFreshExprMVar ty
  let gs ← Tactic.run mv.mvarId! (withoutRecover (evalTactic tac))
  unless gs.isEmpty do throwError "proveStrict: goals left"
  instantiateMVars mv

/-- The main goal with the fact `pf` as a hypothesis. -/
def addFact (pf : Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let (_, g) ← (← g.assert `hfact (← inferType pf) pf).intro1P
  replaceMainGoal [g]

/-- The memory whose blocks `bs` are (`m.blocks`). -/
def memOfBlocks? (bs : Expr) : Option Expr :=
  if bs.isAppOfArity ``Achates.Mem.blocks 1 then some bs.appArg!
  else match bs with
    | .proj _ _ m => some m
    | _ => none

/-- The top layer of a memory: a store (`wr`), a block ended (`kill`) or a
block pushed (`push`), with the memory under it and, for an ended or a
pushed block, the block. -/
def memLayer? (M : Expr) : Option (Name × Expr × Expr) := Id.run do
  let M := M.consumeMData
  if M.isAppOfArity ``Equiv.wr 4 then return some (`wr, M.getArg! 0, M)
  unless M.isAppOfArity ``Achates.Mem.mk 4 do return none
  let bl := (M.getArg! 0).consumeMData
  if bl.isAppOfArity ``Array.push 3 then
    let some m := memOfBlocks? (bl.getArg! 1).consumeMData | return none
    return some (`push, m, bl.getArg! 2)
  if bl.isAppOfArity ``Array.modify 4 && bl.appArg!.isConstOf ``Equiv.kill then
    let some m := memOfBlocks? (bl.getArg! 1).consumeMData | return none
    return some (`kill, m, bl.getArg! 2)
  return none

/-- `w ≠ b` for each block `b` other than the ring's (`hr : RingAt m w ..`)
that a fact of the context in `m` reads (`AddOk m b off 1 o`), where the
struct's `Own_` facts put the ring apart from it (`ring_ne_of_apart`). -/
def ringApart (w hr : Expr) : TacticM Unit := withMainContext do
  let m := (← instantiateMVars (← inferType hr)).getArg! 0
  let mut seen : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.AddOk 5 && ty.getArg! 0 == m do continue
    let b := ty.getArg! 1
    if b == w || seen.contains b then continue
    let s ← saveState
    try
      let hrs ← Term.exprToSyntax hr
      let hos ← Term.exprToSyntax d.toExpr
      addFact (← proveStrict (← mkAppM ``Ne #[w, b]) (← `(tactic| (
        own_facts
        exact (Equiv.ring_ne_of_apart $hrs (by assumption) $hos (by decide) (by decide)).symm))))
      seen := seen.push b
    catch _ => s.restore

/-- `ta_free` at the goal's C side, of a ring the context has (`RingAt`
of a memory before), carried to the memory of the call
(`ring_frame_free`); then that the ring is not the block of a struct the
context reads (`ringApart`). -/
elab "ta_free_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := callAt? t ``Achates.Talloc.ta_free 1
    | throwError "ta_free_step: no call of ta_free"
  let p := args[0]!
  unless p.isAppOfArity ``Achates.Ptr.obj 2 do throwError "ta_free_step: not an object"
  let b := p.getArg! 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAt 5 && ty.getArg! 1 == b do continue
    let s ← saveState
    try
      let ring ← mkAppM ``Equiv.RingAt #[mem, b, ty.getArg! 2, ty.getArg! 3, ty.getArg! 4]
      let hring ← Term.exprToSyntax
        (← proveStrict ring (← `(tactic| (ring_frame_free; done))))
      evalTactic (← `(tactic| rw [Equiv.run_ta_free_ring $hring]))
      ringApart b d.toExpr
      return
    catch _ => s.restore
  throwError "ta_free_step: no ring at the block freed"

/-- `m` under its writes (`wr`), and that `m` has as many blocks. -/
partial def underWrites (m : Expr) : MetaM (Expr × Expr) := do
  if m.isAppOfArity ``Equiv.wr 4 then
    let (base, pf) ← underWrites (m.getArg! 0)
    let step ← mkAppM ``Equiv.wr_size #[m.getArg! 0, m.getArg! 1, m.getArg! 2, m.getArg! 3]
    return (base, ← mkEqTrans step pf)
  else
    return (m, ← mkEqRefl (← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[m]]))

/-- `b < m.blocks.size` from a fact of the context that the block is in
the memory `m` is writes on (`AddOk`, `AccessOk`). -/
def blockLt? (m b : Expr) : MetaM (Option Expr) := do
  let (base, pf) ← underWrites m
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let lem := if ty.isAppOfArity ``Equiv.AddOk 5 then ``Equiv.addOk_lt
      else if ty.isAppOfArity ``Equiv.AccessOk 6 then ``Equiv.accessOk_lt else .anonymous
    if lem.isAnonymous then continue
    unless ty.getArg! 0 == base && ty.getArg! 1 == b do continue
    let lt ← mkAppM lem #[d.toExpr]
    return some (← mkAppM ``Nat.lt_of_lt_of_eq #[lt, ← mkEqSymm pf])
  return none

/-- The memory `M` is `m1`, or `m1` with a block pushed: the block's
lookup in `M` as in `m0` (`unchanged_get`, `unchanged_push_get`). -/
def unchangedBlock? (hu m1 M hb : Expr) : MetaM (Option Expr) := do
  if M == m1 then return some (← mkAppM ``Equiv.unchanged_get #[hu, hb])
  if M.isAppOfArity ``Achates.Mem.mk 4 then
    let bs := M.getArg! 0
    if bs.isAppOfArity ``Array.push 3 && bs.getArg! 1 == (← mkAppM ``Achates.Mem.blocks #[m1]) &&
        M.getArg! 1 == (← mkAppM ``Achates.Mem.vaArgs #[m1]) then
      return some (← mkAppM ``Equiv.unchanged_push_get #[hu, hb, bs.getArg! 2])
  return none

/-- A read (`Mem.load`, `Ptr.add`, `Mem.loadBits` of an object) after a
call of the outside world (`Unchanged m0 m1`), in `m1` or in `m1` with a
block pushed, of a block `m0` had: the same read in `m0`
(`run_load_local` and the like). -/
simproc_decl unchangedRun (StateT.run _ _) := fun e => do
  unless e.isAppOfArity ``StateT.run 5 do return .continue
  let act := e.getArg! 3
  let M := e.getArg! 4
  let fn := act.getAppFn.constName?.getD .anonymous
  let p ← if fn == ``Achates.Mem.load && act.getAppNumArgs == 3 then pure (act.getArg! 2)
    else if (fn == ``Achates.Ptr.add || fn == ``Achates.Mem.loadBits) &&
        act.getAppNumArgs == 3 then pure (act.getArg! 0)
    else return .continue
  unless p.isAppOfArity ``Achates.Ptr.obj 2 do return .continue
  let b := p.getArg! 0
  let off := p.getArg! 1
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    let m1 := ty.getArg! 1
    unless (M.find? (· == m1)).isSome do continue
    let some hb ← blockLt? (ty.getArg! 0) b | continue
    let some hblk ← unchangedBlock? d.toExpr m1 M hb | continue
    let pf ← if fn == ``Achates.Mem.load then
        mkAppOptM ``Equiv.run_load_local
          #[some (act.getArg! 0), some (act.getArg! 1), none, none, none, some hblk, some off]
      else if fn == ``Achates.Ptr.add then
        mkAppM ``Equiv.run_add_local #[hblk, off, act.getArg! 1, act.getArg! 2]
      else mkAppM ``Equiv.run_loadBits_local #[hblk, off, act.getArg! 1, act.getArg! 2]
    let some (_, _, rhs) := (← instantiateMVars (← inferType pf)).eq? | continue
    return .visit { expr := rhs, proof? := pf }
  return .continue

attribute [equiv_unfold] unchangedRun

/-- After a call of the outside world (`Unchanged m0 m1`), that `m1` has
at least the blocks of the memory `m0` is writes on (`unchanged_size`):
the arithmetic of the steps and closers after the call (a block pushed
after it is none of the caller's) needs it. Fails where each such fact is
in the context. -/
elab "call_sizes" : tactic => withMainContext do
  let mut added := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    let (base, _) ← underWrites (ty.getArg! 0)
    let szTy ← mkAppM ``LE.le #[← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[base]],
      ← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[ty.getArg! 1]]]
    let mut known := false
    for d' in ← getLCtx do
      if !d'.isImplementationDetail && (← instantiateMVars d'.type) == szTy then known := true
    if known then continue
    let hs ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| (
      have hsz := Equiv.unchanged_size $hs
      try simp only [Equiv.wr_size] at hsz)))
    added := true
  unless added do throwError "call_sizes: nothing to add"

/-- Where the C side has come to its result, the port's vector steps
that `simp` does not take on its own (`is_empty`, `deref_mut`, as the
port's `ring_copy` takes them), with the length of each ring the context
has (`ringAt_length`): a ring is not empty, so the port's branch for an
empty one is refuted. -/
elab "port_vec" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let t := t.consumeMData
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "port_vec: not an `Agree` goal"
  let c := (t.getArg! 3).consumeMData
  unless c.isAppOf ``Except.ok || c.isAppOf ``Except.error do
    throwError "port_vec: the C side has steps left"
  unless ((t.getArg! 4).find? fun e => e.isAppOf ``Aeneas.Std.alloc.vec.Vec.is_empty ||
      e.isAppOf ``Aeneas.Std.alloc.vec.Vec.deref_mut).isSome do
    throwError "port_vec: no vector step"
  let mut seen : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAt 5 do continue
    let l := ty.getArg! 2
    unless l.isAppOf ``Aeneas.Std.alloc.vec.Vec.val && !seen.contains l do continue
    seen := seen.push l
    addFact (← mkAppM ``Equiv.ringAt_length #[d.toExpr])
  evalTactic (← `(tactic| simp only [Aeneas.Std.alloc.vec.Vec.is_empty,
    Aeneas.Std.alloc.vec.Vec.deref_mut]))

/-- Reverts the last fact, the condition a split has just added, so that
`simp` reads it alone. -/
elab "revert_last" : tactic => withMainContext do
  let some d := (← getLCtx).lastDecl | throwError "revert_last: no fact"
  let (_, g) ← (← getMainGoal).revert #[d.fvarId]
  replaceMainGoal [g]

end Equiv.RingSteps

open Lean Elab Tactic Meta in
/-- An access (`AccessOk`) or a pointer addition (`AddOk`) in a memory
built on the one after a call of the outside world (`Unchanged m0 m1` in
the context): through the stores, the blocks ended and pushed since, and
the call, the same in `m0` (`unchanged_get`, `unchanged_push_get`), which
the context gives through the stores before the call. A discharger of the
memory lemmas (`wr_disch`): `simp` reads a struct's field after a store
on the memory with the new ring pushed only with it. It fails at once
where the memory is not built on a call's. -/
elab "access_call" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let acc := t.isAppOfArity ``Equiv.AccessOk 6
  unless acc || t.isAppOfArity ``Equiv.AddOk 5 do throwError "access_call: not an access"
  let mut calls : Array (Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Unchanged 2 then
      calls := calls.push (ty.getArg! 0, ty.getArg! 1, d.toExpr)
  if calls.isEmpty then throwError "access_call: no call"
  let b := t.getArg! 1
  -- The layers down to a call's memory, found before any step is taken.
  let mut M := (t.getArg! 0).consumeMData
  let mut layers : Array (Name × Expr × Expr) := #[]
  let mut call := none
  for _ in [0:256] do
    if let some c := calls.find? (·.2.1 == M) then
      call := some c
      break
    let some (k, M', x) := Equiv.RingSteps.memLayer? M | break
    layers := layers.push (k, M', x)
    M := M'.consumeMData
  let some (m0, _, hu) := call | throwError "access_call: no call under the memory"
  let hus ← Term.exprToSyntax hu
  let local_ := if acc then mkIdent ``Equiv.accessOk_local else mkIdent ``Equiv.addOk_local
  let lt0 ← mkAppM ``LT.lt #[b, ← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[m0]]]
  let arith ← `(tactic|
    ((try simp only [Equiv.wr_size, Array.size_push, Array.size_modify]); wr_arith; done))
  let mut atCall := false
  for i in [0:layers.size] do
    let (k, M', x) := layers[i]!
    match k with
    | `wr =>
      evalTactic (← if acc then `(tactic| rw [Equiv.accessOk_wr]) else `(tactic| rw [Equiv.addOk_wr]))
    | `kill =>
      let hne ← Term.exprToSyntax (← Equiv.RingSteps.proveStrict (← mkAppM ``Ne #[x, b]) arith)
      evalTactic (← `(tactic| rw [$local_:ident (Equiv.kill_get_ne _ $hne)]))
    | _ =>
      if i + 1 == layers.size then
        -- The block pushed on the call's memory: down to `m0` at once.
        let hb ← Term.exprToSyntax (← Equiv.RingSteps.proveStrict lt0 arith)
        evalTactic (← `(tactic| rw [$local_:ident (Equiv.unchanged_push_get $hus $hb _)]))
        atCall := true
      else
        let lt ← mkAppM ``LT.lt #[b, ← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[M']]]
        let hb ← Term.exprToSyntax (← Equiv.RingSteps.proveStrict lt arith)
        evalTactic (← `(tactic| rw [$local_:ident (Equiv.push_get_lt _ _ $hb)]))
  unless atCall do
    let hb ← Term.exprToSyntax (← Equiv.RingSteps.proveStrict lt0 arith)
    evalTactic (← `(tactic| rw [$local_:ident (Equiv.unchanged_get $hus $hb)]))
  -- The sizes as numbers, as the context states them: `simp` runs its
  -- discharger at reducible transparency, where `(CVal.encode v).size` is
  -- not `4`.
  evalTactic (← `(tactic|
    ((try simp only [Equiv.accessOk_wr, Equiv.addOk_wr]); (try wr_sizes); assumption)))

macro_rules | `(tactic| wr_disch) => `(tactic| access_call)

/-- The split closer of a theorem that may replace a ring: `simp` on the
split's condition alone (`revert_last`, under 20,000 heartbeats), then
`simp_all`, then the bit-vector arithmetic (`bv_close`), each on only the
facts that bear on the split's condition (`clear_lets`, `clear_far`).
`simp_all` fails where it fails on any of those facts, as on
`stream_drop_buffers`'s check for a failed allocation. Where all fail it closes
nothing, and a branch that survives is refuted at its end, by the
closers' `bvk` on every fact. The struct tier's own closer, `bv_close` on
every fact, is not tried: on `stream_drop_buffers` a split with it cost
up to 1.6M heartbeats. `bv_close` on the near facts alone cost up to
543,000 there on a branch it did not refute, so it runs under the struct
tier's budget for it, 150,000 heartbeats (`hb_guard`). -/
macro_rules | `(tactic| split_refute) => `(tactic| first
  | (exfalso; revert_last; hb_guard 20000 simp; done)
  | (exfalso; clear_layout; clear_reads; clear_lets; clear_far; (rec_guard simp_all; done))
  | (exfalso; clear_layout; clear_reads; clear_lets; clear_far; hb_guard 150000 bv_close; done)
  | skip)

macro_rules | `(tactic| struct_case) => `(tactic| ta_alloc_step)
macro_rules | `(tactic| struct_case) => `(tactic| ta_dbg_step)
macro_rules | `(tactic| struct_case) => `(tactic| ta_free_step)
macro_rules | `(tactic| struct_case) => `(tactic| map_call)
macro_rules | `(tactic| struct_case) => `(tactic| port_vec)
macro_rules | `(tactic| struct_case) => `(tactic| call_sizes)

/-! ## Each step on a small goal

A step that fails, or leaves a case it should close, fails the build. -/

section Tests
open Achates Equiv

/-- Under a parent: the block pushed, and the case of 64 MiB or more
refuted from a bound on the size. -/
example (m : Mem) (ctx : Ptr) (size : U64) (hp : TallocParent m ctx)
    (hs : UInt.toNat size < 100) (P : Except Err (Ptr × Mem) → Prop)
    (hP : ∀ m', P (.ok (.obj m.blocks.size 0, m'))) :
    P ((Talloc.ta_alloc_size ctx size).run m) := by
  ta_alloc_step
  · exact hP _
  · exact absurd hp ‹¬ TallocParent m ctx›

/-- The size as `stream_resize_buffer` passes it, a 32-bit length sign
extended: the case of 64 MiB or more refuted from a bound on the length. -/
example (m : Mem) (ctx : Ptr) (x : BitVec 32) (hx : x.toNat ≤ 2 ^ 24) (hp : TallocParent m ctx)
    (P : Except Err (Ptr × Mem) → Prop) (hP : ∀ m', P (.ok (.obj m.blocks.size 0, m'))) :
    P ((Talloc.ta_alloc_size ctx { bv := BitVec.signExtend 64 x }).run m) := by
  ta_alloc_step
  · exact hP _
  · exact absurd hp ‹¬ TallocParent m ctx›

/-- The branch of a failed allocation, where the pointer is an object:
refuted on its condition alone, whatever the other facts. -/
example (m : Mem) (P : Prop) (hp : P) (h : (Ptr.obj m.blocks.size 0 != Ptr.null) = false) :
    m.blocks.size = 7 := by
  split_refute

/-- Under any other parent: undefined, which agrees with anything. -/
example (m : Mem) (ctx : Ptr) (size : U64) (hp : ¬ TallocParent m ctx) (r : Nat) :
    Agree (fun (_ : Ptr) (_ : Mem) (_ : Nat) => True) ((Talloc.ta_alloc_size ctx size).run m)
      (.ok r) := by
  ta_alloc_step
  all_goals exact absurd ‹TallocParent m ctx› hp

/-- Inside `first`, as in the struct tier's loop, it leaves its open
cases: the block pushed, the case of 64 MiB or more, undefined. -/
example (m : Mem) (ctx : Ptr) (size : U64) (P : Except Err (Ptr × Mem) → Prop)
    (hP : ∀ c, P c) : P ((Talloc.ta_alloc_size ctx size).run m) := by
  first | ta_alloc_step | fail "ta_alloc_step failed"
  all_goals exact hP _

/-- The block just pushed. -/
example (m : Mem) (loc : Ptr) (P : Except Err (Ptr × Mem) → Prop)
    (hP : P (.ok (.obj m.blocks.size 0,
      { m with blocks := m.blocks.push ({ data := #[], align := 16, kind := .talloc } : Block) }))) :
    P ((Talloc.ta_dbg_set_loc (.obj m.blocks.size 0) loc).run
      { m with blocks := m.blocks.push ({ data := #[], align := 16, kind := .talloc } : Block) }) := by
  ta_dbg_step
  exact hP

/-- A ring: that block alone dies. -/
example (m : Mem) (b : Nat) (s : List Aeneas.Std.U8) (n k : Nat) (h : RingAt m b s n k)
    (P : Except Err (Unit × Mem) → Prop)
    (hP : P (.ok ((), { m with blocks := m.blocks.modify b kill }))) :
    P ((Talloc.ta_free (.obj b 0)).run m) := by
  ta_free_step
  exact hP

/-- After a call of the outside world and a push, a read of a block the
memory had before the call: the read before the call. -/
example (m m1 : Mem) (b : Nat) (o : Int) (hu : Unchanged m m1) (hb : AddOk m b o 1 0)
    (x : Block) (R : U32 → Mem → Nat → Prop) (r : Aeneas.Std.Result Nat)
    (h : Agree R (withMem ((Mem.load U32 (.obj b o)).run m)
      { m1 with blocks := m1.blocks.push x }) r) :
    Agree R ((Mem.load U32 (.obj b o)).run { m1 with blocks := m1.blocks.push x }) r := by
  simp only [Equiv.RingSteps.unchangedRun]
  exact h

/-- The same in the memory after the call itself, under a `withMem`, as
`run_load_push` leaves it; and pointer arithmetic. -/
example (m m1 m2 : Mem) (b : Nat) (o : Int) (hu : Unchanged m m1) (hb : AddOk m b o 1 0)
    (R : Ptr → Mem → Nat → Prop) (r : Aeneas.Std.Result Nat)
    (h : Agree R (withMem ((Ptr.add (.obj b o) 1 8).run m) m2) r) :
    Agree R (withMem ((Ptr.add (.obj b o) 1 8).run m1) m2) r := by
  simp only [Equiv.RingSteps.unchangedRun, withMem_withMem]
  exact h

/-- The block pushed is not one the memory had: no step. -/
example (m m1 : Mem) (o : Int) (hu : Unchanged m m1) (x : Block)
    (R : U32 → Mem → Nat → Prop) (r : Aeneas.Std.Result Nat)
    (h : Agree R ((Mem.load U32 (.obj m1.blocks.size o)).run
      { m1 with blocks := m1.blocks.push x }) r) :
    Agree R ((Mem.load U32 (.obj m1.blocks.size o)).run
      { m1 with blocks := m1.blocks.push x }) r := by
  fail_if_success simp only [Equiv.RingSteps.unchangedRun]
  exact h

/-- An access after a call of the outside world, a block pushed and a
store: the access the context has before the call and its stores. -/
example (m m1 : Mem) (b : Nat) (o : Int) (hu : Unchanged (wr m b 8 #[]) m1)
    (ha : AccessOk m b o 4 4 true) (x : Block) (bs : Array MByte) :
    AccessOk (wr { m1 with blocks := m1.blocks.push x } b 0 bs) b o 4 4 true := by
  access_call

/-- Not after a call: no step. -/
example (m : Mem) (b : Nat) (o : Int) (ha : AccessOk m b o 4 4 true) (x : Block) :
    AccessOk { m with blocks := m.blocks.push x } b o 4 4 true := by
  fail_if_success access_call
  exact (accessOk_push m x (accessOk_lt ha) o 4 4 true).mpr ha

/-- The facts near the last one are kept, the others cleared. -/
example (x y z : Nat) (h1 : x < 5) (_h2 : z = 7) (h3 : y = x) (h4 : 10 ≤ y) : False := by
  clear_far
  fail_if_success (have := _h2)
  omega

end Tests
