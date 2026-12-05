import Equiv.Tactic
import Equiv.Write
/-!
A C struct in memory against a Rust struct value, member by member. The
generator writes one relation for each struct a theorem takes by pointer
(`Rel_<tag>`, in the selection's `Structs` module), as a conjunction of
the predicates below, one for each member it relates, at the place clang
gave the member. Nothing here names a struct.

Each predicate says what reading the member gives, as the C side reads it
(`Ptr.add` to the member, then `Mem.load` or `Mem.loadBits`), and that
the read leaves the memory as it is: the struct tier rewrites the C side's
reads with them. A member the relation leaves out is not constrained: a
theorem then holds whatever the C side keeps there.
-/

namespace Equiv
open Achates

/-- The member of type `α` at byte `o` of the struct at `p` holds `x`. -/
def FieldIs (m : Mem) (p : Ptr) (o : Int) (α : Type) [CVal α] (x : α) : Prop :=
  ∃ q, (Ptr.add p 1 o).run m = .ok (q, m) ∧ (Mem.load α q).run m = .ok (x, m)

/-- The bit-field of `width` bits that starts `shift` bits into byte `o`
of the struct at `p` holds `n`. -/
def BitsAre (m : Mem) (p : Ptr) (o : Int) (shift width n : Nat) : Prop :=
  ∃ q, (Ptr.add p 1 o).run m = .ok (q, m) ∧ (Mem.loadBits q shift width).run m = .ok (n, m)

/-- `p + 0`, when it is defined, is `p`, and leaves the memory as it is. -/
theorem add_zero_run {p q : Ptr} {es : Nat} {m m' : Mem}
    (h : (Ptr.add p es 0).run m = .ok (q, m')) : q = p ∧ m' = m := by
  cases p with
  | obj b off =>
    unfold Ptr.add Ptr.live at h
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, Except.bind] at h
    cases hb : m.blocks[b]? with
    | none => simp [hb] at h; cases h
    | some blk =>
      simp only [hb] at h
      cases hl : blk.live
      · simp [hl] at h; cases h
      · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, zero_mul, add_zero] at h
        split at h
        · cases h
        · rename_i heq
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq] at heq
          subst heq
          simp only at h
          split at h
          · simp [StateT.bind, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
            cases h
          · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            exact ⟨h.1.symm, h.2.symm⟩
  | _ =>
    unfold Ptr.add Ptr.live at h
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h

/-- A member at byte 0 is read at the struct's own address, which is how
the C side reads it: the emitted code adds no offset there. -/
theorem fieldIs_zero {m : Mem} {p : Ptr} {α : Type} [CVal α] {x : α} :
    FieldIs m p 0 α x ↔ (Ptr.add p 1 0).run m = .ok (p, m) ∧ (Mem.load α p).run m = .ok (x, m) := by
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨rfl, -⟩ := add_zero_run h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, h1, h2⟩

/-- `fieldIs_zero` for a bit-field in byte 0. -/
theorem bitsAre_zero {m : Mem} {p : Ptr} {shift width n : Nat} :
    BitsAre m p 0 shift width n ↔
      (Ptr.add p 1 0).run m = .ok (p, m) ∧ (Mem.loadBits p shift width).run m = .ok (n, m) := by
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨rfl, -⟩ := add_zero_run h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p, h1, h2⟩

/-- The `char *` member at byte `o` points to the bytes of `s` and then a
NUL, as `IsCStr` says of an argument. -/
def CStrField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ q, FieldIs m p o Ptr q ∧ Region m q (s ++ [⟨0⟩])

/-- The `char *` member at byte `o` is NULL for `none`, and for `some s`
points to the bytes of `s` and then a NUL. -/
def OptCStrField (m : Mem) (p : Ptr) (o : Int) : Option (List Aeneas.Std.U8) → Prop
  | none => FieldIs m p o Ptr .null
  | some s => CStrField m p o s

/-- The block `b` holds the bytes of `s` and nothing else: its first byte
is the first of `s`, and it is as long as `s`. -/
def WholeRegion (m : Mem) (b : Nat) (s : List Aeneas.Std.U8) : Prop :=
  Region m (.obj b 0) s ∧ (blockOf m b).data.size = s.length

/-- The `unsigned char *` member at byte `o` points to a block that holds
the bytes of `s`, each of them written, and nothing else: a buffer the
port holds as a vector of its length, which the C side allocates on its
own. Out of the vector, the C side's access is then undefined, where the
port's panics. -/
def BytesField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ b, FieldIs m p o Ptr (.obj b 0) ∧ WholeRegion m b s

/-- A `bstr`'s `start` for the bytes of `s`: it points to them (`Region`),
or it is NULL and there are none, as `talloc_zero` leaves a struct's
`bstr` members before anything is appended. -/
def BstrAt (m : Mem) (p : Ptr) (s : List Aeneas.Std.U8) : Prop :=
  (p = .null ∧ s = []) ∨ Region m p s

/-- The `struct bstr` member at byte `o` (`unsigned char *start`, then
`size_t len`: 16 bytes) is a view of the bytes of `s`: `len` is their
number and `start` is where they are (`BstrAt`). -/
def BstrField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ q, FieldIs m p o Ptr q ∧ FieldIs m p (o + 8) U64 (UInt.ofNat 64 s.length) ∧ BstrAt m q s

/-- A `start` that was where some bytes were is where no bytes are. -/
theorem bstrAt_nil_of {m : Mem} {p : Ptr} {s : List Aeneas.Std.U8} (h : BstrAt m p s) :
    BstrAt m p [] := by
  rcases h with ⟨hp, -⟩ | h
  · exact .inl ⟨hp, rfl⟩
  · exact .inr (region_nil_of h)

/-- No bytes stay no bytes through any write. -/
theorem bstrAt_nil_wr {m : Mem} {b : Nat} {o : Int} {bs : Array MByte} {p : Ptr}
    (h : BstrAt m p []) : BstrAt (wr m b o bs) p [] := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (region_nil_wr h)

/-- A vector's length, as the port's `usize` widened or narrowed to `w`
bits, is the length as `w` bits: what the C side reads from a `size_t`
member that holds it. -/
theorem zeroExtend_vec_len {α : Type} (w : Nat) (v : Aeneas.Std.alloc.vec.Vec α) :
    BitVec.zeroExtend w (Aeneas.Std.alloc.vec.Vec.len v).bv = BitVec.ofNat w v.val.length := by
  apply BitVec.eq_of_toNat_eq
  have h : (Aeneas.Std.alloc.vec.Vec.len v).bv.toNat = v.val.length :=
    Aeneas.Std.alloc.vec.Vec.len_val v
  rw [BitVec.toNat_ofNat, ← h]
  simp [BitVec.toNat_setWidth]

/-- Whatever pointer the member at byte `o` of the struct at `p` holds, its
`n` bytes share none with the `k` bytes at `q`. -/
def FieldApart (m : Mem) (p : Ptr) (o : Int) (n : Nat) (q : Ptr) (k : Nat) : Prop :=
  ∀ r, FieldIs m p o Ptr r → ApartAt r n q k

/-- The bytes an optional C string takes: none for NULL, its bytes and the
NUL otherwise. -/
def optLen : Option (List Aeneas.Std.U8) → Nat
  | none => 0
  | some s => s.length + 1

end Equiv

namespace Equiv
open Lean Elab Tactic Meta

/-- Each pointer a member read goes through, as a block and an offset: a
defined `p + o` names an object (`run_add_ok_obj`). With the pointers
substituted, the memory steps below find the C side's writes and reads at
places they can compare. -/
elab "struct_objs" : tactic => do
  let mut fuel := 1000
  let mut again := true
  while again && fuel > 0 do
    again := false
    fuel := fuel - 1
    let g ← getMainGoal
    let found ← g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let some (_, lhs, rhs) := ty.eq? | continue
        unless lhs.isAppOfArity ``StateT.run 5 do continue
        let act := lhs.getArg! 3
        unless act.isAppOfArity ``Achates.Ptr.add 3 do continue
        unless rhs.isAppOfArity ``Except.ok 3 do continue
        let pr := rhs.getArg! 2
        unless pr.isAppOfArity ``Prod.mk 4 do continue
        if (act.getArg! 0).isFVar || (pr.getArg! 2).isFVar then return some d.fvarId
      return none
    if let some h := found then
      g.withContext do
        let hs ← Term.exprToSyntax (mkFVar h)
        evalTactic (← `(tactic| (
          obtain ⟨b, off, hp, hq, hok⟩ := Equiv.run_add_ok_obj $hs
          first
            | subst hp
            | (simp only [Achates.Ptr.obj.injEq] at hp; obtain ⟨h1, h2⟩ := hp; subst h1; subst h2)
          first | subst hq | clear hq)))
      again := true

/-- Rewrites the first step of the C side that adds to an object pointer or
writes through one, at a memory that is known (no step still to run gives
it), into its `_if` form: what it gives when it is defined, and `ub`
otherwise. The struct tier then splits on the condition. -/
elab "mem_if" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let isStep (e : Expr) : Bool :=
      e.isAppOfArity ``StateT.run 5 && !e.hasLooseBVars &&
        (let act := e.getArg! 3
         (act.isAppOfArity ``Achates.Ptr.add 3 || act.isAppOfArity ``Achates.Mem.storeBytes 3) &&
           (act.getArg! 0).isAppOfArity ``Achates.Ptr.obj 2)
    let some e := t.find? isStep | throwError "mem_if: no memory step"
    let act := e.getArg! 3
    let p := act.getArg! 0
    let lem := if act.isAppOfArity ``Achates.Ptr.add 3 then ``Equiv.run_add_if else ``Equiv.run_storeBytes_if
    let pf ← mkAppM lem #[e.getArg! 4, p.getArg! 0, p.getArg! 1, act.getArg! 1, act.getArg! 2]
    let r ← g.rewrite t pf
    let g' ← g.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g' :: r.mvarIds)

/-- The goals of a conjunction as written, without unfolding a definition
whose body is one (`UnchangedIn`). -/
partial def splitConjCore (g : MVarId) : MetaM (List MVarId) := do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM splitConjCore).flatten
  else return [g]

elab "split_conj" : tactic => liftMetaTactic splitConjCore

/-- Once the Rust side's `match` on a field is reduced: each hypothesis
`h : v.f = C ..` (a field of the Rust struct `v`, a constructor) is used
backwards in the goal and dropped, so that the struct the port gives back
is `v`'s fields again, which the relation's facts are about, rather than
one field replaced by its value. -/
elab "fields_back" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    -- `f v`: one argument, as Aeneas's field functions take.
    unless l.getAppFn.isConst && l.getAppNumArgs == 1 && l.appArg!.isFVar && r.isApp do continue
    unless (← isConstructorApp r) do continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| try simp only [← $h:term]))
    liftMetaTactic fun g => do return [← g.clear d.fvarId]

/-- A field of a Rust struct the port builds (`T.mk ..`) and gives back,
read back as the value it was built from: with the lemma Aeneas writes
for each field (`T.f._simpLemma_`), for each `T` whose `mk` is in the
goal. -/
elab "proj_mk" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let tys := goal.foldConsts (#[] : Array Name) fun c acc =>
    if c.isStr && c.getString! == "mk" && !acc.contains c.getPrefix then acc.push c.getPrefix
    else acc
  if tys.isEmpty then throwError "proj_mk: no struct built in the goal"
  let names := (← getEnv).constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    if n.isStr && n.getString! == "_simpLemma_" && tys.contains n.getPrefix.getPrefix then
      acc.push n
    else acc
  if names.isEmpty then throwError "proj_mk: no field lemmas for {tys}"
  let lemmas ← names.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  evalTactic (← `(tactic| simp only [$lemmas,*]))

end Equiv

/-- The byte counts and alignments of scalar stores and loads, as numbers. -/
macro "wr_sizes" : tactic => `(tactic| simp only [Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr,
  Equiv.size_bool, Equiv.align_uint, Equiv.align_sint, Equiv.align_ptr, Equiv.align_bool,
  Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr,
  Equiv.size_encode_bool, Nat.reduceDiv, Nat.cast_ofNat, Nat.cast_one, Int.mul_one])

/-- Offsets and sizes: linear arithmetic once the sizes are numbers. The
goal can close while the sizes are rewritten, so `omega` runs only on what
is left (not with `<;>`, whose recovery would admit a failed goal). -/
macro "wr_arith" : tactic => `(tactic| ((try wr_sizes); (first | done | omega)))

/-- The side conditions of the memory lemmas: an access the C side made
before (a hypothesis, once the writes since are seen through), a decode of
what was encoded, or arithmetic. -/
macro "wr_disch" : tactic => `(tactic| first
  | assumption
  | ((try simp only [Equiv.accessOk_wr, Equiv.addOk_wr]); (try wr_sizes); assumption)
  | (exact Equiv.Loop.decode_encode_uint (by decide) _)
  | (exact Equiv.Loop.decode_encode_sint (by decide) _)
  | (exact Equiv.decode_encode_bool _)
  | (exact Equiv.Loop.decode_encode_obj _ _)
  | wr_arith)

/-- A write inside one of the listed regions (`Covers`), as arithmetic. -/
macro "covers_arith" : tactic =>
  `(tactic| (simp only [Equiv.Covers, true_and, and_true, or_false, false_or]; wr_arith))

/-- `UnchangedIn m m' rs` where `m'` is `m` and then writes, each inside one
of the regions `rs`. -/
macro "unchanged_wr" : tactic => `(tactic| (
  repeat (refine Equiv.unchangedIn_wr_of ?_ (by covers_arith))
  exact Equiv.unchangedIn_refl _ _))

/-- A `bstr` member the port empties, where the C side sets `len` to 0 and
keeps `start`: `start` is where no bytes are, after the writes, as it was
where the member's bytes were before them. -/
macro "bstr_nil" : tactic => `(tactic| (
  repeat (refine Equiv.bstrAt_nil_wr ?_)
  apply Equiv.bstrAt_nil_of
  assumption))

/-- A step a later module gives the struct tier (with `macro_rules`), tried
after the others: none here. -/
syntax "struct_step" : tactic
macro_rules | `(tactic| struct_step) => `(tactic| fail "no further step")

/-- The struct tier: the relation of each struct argument (in the unfold
list) is taken apart into its members' reads, which then rewrite the C
side's own; the rest is tier 1. A read the relation gives is one fact
about the pointer and one about the value: the existential each member's
predicate states is solved as soon as the C side's read is rewritten, so
the relation at the end is closed member by member rather than split over
the variants of every enum it maps.

Writes: each pointer is an object at an offset (`struct_objs`); a write
or an addition the relation does not give is split into its defined case
and `ub` (`mem_if`), which agrees with anything; reads after writes see
through the writes they are apart from (`run_load_wr_apart`) to the one
that wrote them (`run_load_wr_encode`); the memory at the end is the
one at the start but for writes inside the regions the statement names
(`unchanged_wr`); and a `bstr` member the port empties keeps its `start`
(`bstr_nil`). Loop-free functions only: the fuel bound is taken to
be 0. -/
syntax "equiv_struct" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_struct [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp only [$xs,*, Equiv.CStrField, Equiv.OptCStrField, Equiv.BytesField,
        Equiv.WholeRegion, Equiv.BstrField, Int.reduceAdd] at *
      try simp only [Equiv.fieldIs_zero, Equiv.bitsAre_zero] at *
      try simp only [Equiv.FieldIs, Equiv.BitsAre] at *
      casesm* _ ∧ _, ∃ _, _
      struct_objs
      try simp only [Nat.cast_ofNat, Nat.cast_one, Int.mul_one] at *
      simp only [equiv_unfold, $xs,*, *, Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq,
          exists_eq_left, exists_eq_left', and_true, true_and, Equiv.zeroExtend_vec_len,
          BitVec.setWidth_eq]
      fields_back
      try proj_mk
      repeat' (first
        | (fail_if_no_progress simp (disch := wr_disch) only [equiv_unfold, $xs,*,
          Equiv.Loop.store_uint, Equiv.Loop.store_sint, Equiv.Loop.store_ptr, Equiv.store_bool,
          Equiv.run_add_wr, Equiv.addOk_wr, Equiv.run_load_wr_apart, Equiv.run_load_wr_encode,
          Equiv.accessOk_wr, Equiv.withMem_ok, Equiv.withMem_error, Equiv.withMem_withMem,
          Equiv.agree_ub_iff, Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr, Equiv.size_bool,
          Equiv.align_uint, Equiv.align_sint, Equiv.align_ptr, Equiv.align_bool,
          Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr,
          Equiv.size_encode_bool, Nat.reduceDiv, Nat.cast_ofNat, Nat.cast_one, Int.mul_one,
          Equiv.zeroExtend_vec_len, BitVec.setWidth_eq, *,
          Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq, exists_eq_left, exists_eq_left',
          and_true, true_and])
        | (split <;> try (exfalso; first | (simp_all; done) | bvk))
        | mem_if
        | struct_step)
      all_goals try simp only [equiv_unfold, Equiv.unchanged_refl, Equiv.unchangedIn_refl,
        and_true, true_and]
      all_goals try split_conj
      all_goals try unchanged_wr
      all_goals try bstr_nil
      all_goals try first | rfl | (simp_all; done) | bvk))
