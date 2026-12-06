import Equiv.Tactic
import Equiv.Write
import Equiv.Copy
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

/-! ## Members through a function's writes and locals

What a member predicate says survives the C side's steps that miss its
bytes: the struct tier takes each one apart into reads and regions, and
the lemmas of `Equiv.Copy` carry those through blocks pushed, written
and ended. An optional C string is taken apart the same way whether it
is NULL or not: the pointer the member holds, then what it points to
(`OptRegion`), so that its read is a fact like any other member's. -/

/-- A C string or NULL: `none` is NULL, `some s` points to the bytes of `s`
and then a NUL. -/
def OptRegion (m : Mem) (q : Ptr) : Option (List Aeneas.Std.U8) → Prop
  | none => q = .null
  | some s => Region m q (s ++ [⟨0⟩])

theorem optCStrField_iff {m : Mem} {p : Ptr} {o : Int} {s : Option (List Aeneas.Std.U8)} :
    OptCStrField m p o s ↔ ∃ q, FieldIs m p o Ptr q ∧ OptRegion m q s := by
  cases s with
  | none =>
    constructor
    · intro h; exact ⟨.null, h, rfl⟩
    · rintro ⟨q, h, rfl⟩; exact h
  | some s => exact Iff.rfl

theorem optRegion_push {m : Mem} {q : Ptr} {s : Option (List Aeneas.Std.U8)} (blk : Block)
    (h : OptRegion m q s) : OptRegion { m with blocks := m.blocks.push blk } q s := by
  cases s with
  | none => exact h
  | some s => exact region_push blk h

/-- The block an `OptRegion` of the caller's memory points into is not one
the function pushed. -/
theorem optRegion_kill {m M : Mem} {q : Ptr} {s : Option (List Aeneas.Std.U8)} {k : Nat}
    (h : OptRegion M q s) (h0 : OptRegion m q s) (hk : m.blocks.size ≤ k) :
    OptRegion { M with blocks := M.blocks.modify k kill } q s := by
  cases s with
  | none => exact h
  | some s =>
    obtain ⟨b, o, rfl⟩ := region_obj h
    exact region_kill h (by have := region_lt h0; omega)

theorem optRegion_wr {M : Mem} {q : Ptr} {s : Option (List Aeneas.Std.U8)} {b : Nat} {o : Int}
    {bs : Array MByte} (h : OptRegion M q s) (ha : ApartAt q (optLen s) (.obj b o) bs.size) :
    OptRegion (wr M b o bs) q s := by
  cases s with
  | none => exact h
  | some s => exact region_wr_apart h (by simpa [optLen] using ha)

theorem optRegion_apart_new {m : Mem} {q : Ptr} {s : Option (List Aeneas.Std.U8)}
    (h : OptRegion m q s) {k : Nat} (hk : m.blocks.size ≤ k) (o : Int) (n : Nat) :
    ApartAt q (optLen s) (.obj k o) n := by
  cases s with
  | none =>
    simp only [OptRegion] at h
    subst h
    trivial
  | some s => simpa [optLen] using region_apart_new h hk o n

/-- What a `FieldApart` keeps apart, at the pointer the member holds. -/
theorem fieldApart_at {m : Mem} {p q q' r : Ptr} {o : Int} {n k : Nat}
    (h : FieldApart m p o n q k) (ha : (Ptr.add p 1 o).run m = .ok (q', m))
    (hl : (Mem.load Ptr q').run m = .ok (r, m)) : ApartAt r n q k :=
  h r ⟨q', ha, hl⟩

/-- `ApartAt` of two objects, as arithmetic. Only this case is unfolded,
so that a pointer still unknown keeps `ApartAt` rather than a `match`. -/
theorem apartAt_obj {b b' : Nat} {o o' : Int} {n k : Nat} :
    ApartAt (.obj b o) n (.obj b' o') k ↔ (b ≠ b' ∨ o + n ≤ o' ∨ o' + k ≤ o) := Iff.rfl

/-- A fact kept out of `simp`'s hypotheses. `simp [*]` indexes a
hypothesis by its head symbol alone, so each member read the relation
gives (`(p + o).run m = .ok ..`, `(load q).run m = .ok ..`) would be tried
at every step of the C side; `knownRead` finds them by the step instead. -/
def Known (p : Prop) : Prop := p

theorem known_eq {α : Type} {a b : α} (h : Known (a = b)) : a = b := h

/-- A member read in the caller's memory: the bytes of its value. -/
theorem decode_of_run_load {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o : Int} {v : α}
    (h : (Mem.load α (.obj b o)).run m = .ok (v, m')) :
    CVal.decode (α := α) (bytesAt m b o (CVal.size α)) = .ok v := by
  rw [run_load_if] at h
  split at h
  · split at h
    · rename_i v' hd
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [hd, h.1]
    · cases h
  · cases h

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

/-- The `bstr` whose `start` the C side adds to (a variable pointer `p`,
with `p + i` in the goal), split into its two cases: a NULL `start` with
no bytes, or a region. Fails when there is none. -/
elab "bstr_case" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.BstrAt 3 do continue
    let p := ty.getArg! 1
    unless p.isFVar do continue
    unless (goal.find? fun e => e.isAppOfArity ``Achates.Ptr.add 3 && e.getArg! 0 == p).isSome do
      continue
    replaceMainGoal [← (← getMainGoal).rename d.fvarId `hbstr]
    evalTactic (← `(tactic| (rcases $(mkIdent `hbstr):ident with ⟨hp, hn⟩ | hr <;> try subst hp)))
    return
  throwError "bstr_case: no bstr at a pointer the C side adds to"

/-- One region's pointer, a variable, as a block and an offset
(`region_obj`). Fails when there is none. -/
elab "region_obj1" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isFVar do continue
    let hs ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| (obtain ⟨b, o, hpo⟩ := Equiv.region_obj $hs; subst hpo)))
    return
  throwError "region_obj1: no region at a variable"

/-- The subterms of `e` that apply `c` to `n` arguments. -/
def collectApps (e : Expr) (c : Name) (n : Nat) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  e.forEach fun t => do
    if t.isAppOfArity c n then r.modify (·.push t)
  r.get

/-- `(act).run m = .ok (v, m)`: the action and the value. -/
def runOk? (t : Expr) : Option (Expr × Expr × Expr) := Id.run do
  let t := if t.isAppOfArity ``Equiv.Known 1 then t.appArg! else t
  let some (_, l, r) := t.eq? | return none
  unless l.isAppOfArity ``StateT.run 5 do return none
  unless r.isAppOfArity ``Except.ok 3 && (r.getArg! 2).isAppOfArity ``Prod.mk 4 do return none
  return some (l.getArg! 3, l.getArg! 4, (r.getArg! 2).getArg! 2)

/-- Each `FieldApart` taken at the pointer its member holds, which the
member's read in the hypotheses gives: what the regions the member points
to keep apart from. -/
elab "field_aparts" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let tys ← decls.mapM fun d => return (d, ← instantiateMVars d.type)
  let mut g ← getMainGoal
  for (d, ty) in tys do
    unless ty.isAppOfArity ``Equiv.FieldApart 6 do continue
    let m := ty.getArg! 0
    let p := ty.getArg! 1
    let o := ty.getArg! 2
    -- `(p + o).run m = .ok (q, m)`, then `(load Ptr q).run m = .ok (r, m)`.
    let some (ha, q) := tys.findSome? fun (d', t) => do
        let (act, m', q) ← runOk? t
        guard (m' == m && act.isAppOfArity ``Achates.Ptr.add 3 && act.getArg! 0 == p &&
          act.getArg! 2 == o)
        return (d', q)
      | continue
    let some hl := tys.findSome? fun (d', t) => do
        let (act, m', _) ← runOk? t
        guard (m' == m && act.isAppOfArity ``Achates.Mem.load 3 && act.getArg! 2 == q &&
          (act.getArg! 0).isConstOf ``Achates.Ptr)
        return d'
      | continue
    let pf ← mkAppM ``Equiv.fieldApart_at #[d.toExpr, ha.toExpr, hl.toExpr]
    let (_, g') ← (← g.assert `hfa (← inferType pf) pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- The facts the hypotheses give about blocks and offsets, for `omega`:
each block a defined access, a defined `p + i` or a region names is one
of the memory's (`accessOk_lt`, ...), with its offsets in it, and the
bytes a defined access reads are as many as it reads (`size_bytesAt_of`).
Each fact once. -/
elab "mem_facts" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let mut seen : Std.HashSet Expr := {}
  for d in decls do
    seen := seen.insert (← instantiateMVars d.type)
  let mut facts : Array Expr := #[]
  for d in decls do
    let ty ← instantiateMVars d.type
    let cands : List Name :=
      if ty.isAppOfArity ``Equiv.AccessOk 6 then
        [``Equiv.accessOk_lt, ``Equiv.accessOk_facts, ``Equiv.size_bytesAt_of]
      else if ty.isAppOfArity ``Equiv.AddOk 5 then [``Equiv.addOk_lt, ``Equiv.addOk_facts]
      else if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        [``Equiv.region_lt, ``Equiv.region_facts]
      else []
    for c in cands do
      let some pf ← observing? (mkAppM c #[d.toExpr]) | continue
      let t ← instantiateMVars (← inferType pf)
      unless seen.contains t do
        seen := seen.insert t
        facts := facts.push pf
  if facts.isEmpty then throwError "mem_facts: nothing to add"
  let mut g ← getMainGoal
  for pf in facts do
    let (_, g') ← (← g.assert `hmf (← inferType pf) pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- The bytes of each member the goal decodes from the caller's memory
(`CVal.decode (bytesAt m b o n)`, where the C side reads a copy of a
`struct`), from the read of that member the hypotheses give
(`decode_of_run_load`), with its size as a number. Fails when it adds
nothing. -/
elab "decode_facts" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  let tys ← decls.mapM fun d => return (d, ← instantiateMVars d.type)
  let mut added := false
  for e in ← collectApps goal ``Achates.CVal.decode 3 do
    let bs := e.getArg! 2
    unless bs.isAppOfArity ``Equiv.bytesAt 4 && !e.hasLooseBVars do continue
    let (m, b, o) := (bs.getArg! 0, bs.getArg! 1, bs.getArg! 2)
    if tys.any fun (_, t) => match t.eq? with
        | some (_, l, _) => l == e
        | none => false then continue
    let some h := tys.findSome? fun (d, t) => do
        let (act, m', _) ← runOk? t
        guard (m' == m && act.isAppOfArity ``Achates.Mem.load 3 &&
          act.getArg! 2 == mkApp2 (mkConst ``Achates.Ptr.obj) b o)
        return d
      | continue
    let hs ← Term.exprToSyntax h.toExpr
    evalTactic (← `(tactic| (
      have hdec := Equiv.decode_of_run_load $hs
      try simp only [Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr, Equiv.size_bool,
        Nat.reduceDiv] at hdec)))
    added := true
  unless added do throwError "decode_facts: nothing to add"

/-- Each step result the hypotheses give (`(act).run m = .ok (v, m')`, the
member reads), kept out of `simp`'s `*` as `Known`, for `knownRead`. -/
elab "hide_reads" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Known 1 || (runOk? ty).isNone then continue
    g ← g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``Equiv.Known) ty)
  replaceMainGoal [g]

open Lean Meta Simp in
/-- A step whose result a hidden hypothesis gives (`Known (e = r)`, from
`hide_reads`): `e` to `r`, the hypothesis found by the step itself. -/
simproc_decl knownRead (StateT.run _ _) := fun e => do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless d.type.isAppOfArity ``Equiv.Known 1 do continue
    let some (α, l, r) := d.type.appArg!.eq? | continue
    if l == e then
      return .visit { expr := r, proof? := mkApp4 (mkConst ``Equiv.known_eq) α l r d.toExpr }
  return .continue

/-- The condition under which the C side's step is defined
(`agree_ite_ub`), as a hypothesis: the goal `c → ..`. -/
elab "intro_cond" : tactic => withMainContext do
  let .forallE _ c b _ := (← instantiateMVars (← getMainTarget)).consumeMData
    | throwError "intro_cond: no condition"
  unless !b.hasLooseBVars && (← isProp c) do throwError "intro_cond: no condition"
  evalTactic (← `(tactic| intro))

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
  let t := (← instantiateMVars (← g.getType)).consumeMData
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
read back as the value it was built from: each `T.f (T.mk ..)` in the
goal, with the lemma Aeneas writes for that field (`T.f._simpLemma_`).
Fails when there is none. -/
elab "proj_mk" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  let r ← IO.mkRef (#[] : Array Name)
  goal.forEach fun e => do
    let .const f _ := e.getAppFn | return
    unless e.getAppNumArgs == 1 && e.appArg!.isAppOf (f.getPrefix ++ `mk) do return
    let n := f ++ `_simpLemma_
    if env.contains n then r.modify fun ns => if ns.contains n then ns else ns.push n
  let names ← r.get
  if names.isEmpty then throwError "proj_mk: no field of a struct built in the goal"
  let lemmas ← names.mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  evalTactic (← `(tactic| simp only [$lemmas,*]))

/-- Clears the hypotheses a contradiction between two branch conditions
does not need (member reads, `AddOk`, apartness, regions, accesses), before
`simp_all` looks for one: it simplifies every hypothesis with every other. -/
elab "clear_reads" : tactic => withMainContext do
  let heads := [``Equiv.Known, ``Equiv.AddOk, ``Equiv.FieldApart, ``Equiv.ApartAt,
    ``Equiv.OptRegion, ``Equiv.Region, ``Equiv.AccessOk, ``Equiv.UnchangedIn, ``Equiv.BstrAt]
  let mut fvs : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if heads.any (ty.isAppOf ·) then fvs := fvs.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany fvs]

/-- For a question about `usize` values: each slice or vector whose
length the goal or a hypothesis takes is shorter than `2 ^ numBits`
(`slice_length_lt`, `vec_length_lt`), and `numBits` is generalized and
split into its two cases, 32 and 64, where every bit vector has a number
for its width and `omega` can read its powers. Neither width is assumed.
Fails where no `numBits` occurs. -/
elab "width_cases" : tactic => withMainContext do
  let mut exprs : Array Expr := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do exprs := exprs.push (← instantiateMVars d.type)
  unless exprs.any (·.containsConst (· == ``System.Platform.numBits)) do
    throwError "width_cases: no usize width"
  let mut seen : Std.HashSet Expr := {}
  let mut g ← getMainGoal
  for e in exprs do
    let cands := (← collectApps e ``Aeneas.Std.Slice.val 2) ++
      (← collectApps e ``Aeneas.Std.alloc.vec.Vec.val 2) ++
      (← collectApps e ``Aeneas.Std.Slice.length 2) ++
      (← collectApps e ``Aeneas.Std.alloc.vec.Vec.length 2)
    for v in cands do
      if v.hasLooseBVars || seen.contains v then continue
      seen := seen.insert v
      let isSlice := v.isAppOf ``Aeneas.Std.Slice.val || v.isAppOf ``Aeneas.Std.Slice.length
      let pf ← mkAppM (if isSlice then ``Equiv.slice_length_lt else ``Equiv.vec_length_lt) #[v.appArg!]
      -- `(val x).length < 2 ^ numBits`, or with `x.length` (an `abbrev`) as found
      let t ← instantiateMVars (← inferType pf)
      let ty := if v.isAppOf ``Aeneas.Std.Slice.length || v.isAppOf ``Aeneas.Std.alloc.vec.Vec.length then
          mkApp4 t.getAppFn (t.getArg! 0) (t.getArg! 1) v (t.getArg! 3) else t
      let (_, g') ← (← g.assert `hlen ty (← mkExpectedTypeHint pf ty)).intro1P
      g := g'
  replaceMainGoal [g]
  evalTactic (← `(tactic| (
    have hnb := System.Platform.numBits_eq
    generalize System.Platform.numBits = nb at *
    rcases hnb with hnb | hnb <;> subst hnb <;> try simp only [Nat.reducePow] at *)))

/-- For each write of copied bytes the C side made (`wr _ b o (bytesAt ..
n)`) and each region the statement lets it write in the same block, that
the write lies in the region, when the arithmetic of the two sides shows
it (`omega`, or `bvk` on their bit vectors once the member reads are
cleared, at each `usize` width if one occurs): then `omega` sees where the
write is wherever a step asks. Fails when it adds nothing. -/
elab "write_bounds" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let mut writes : Array (Expr × Expr × Expr) := #[]
  for e in ← collectApps goal ``Equiv.wr 4 do
    let bs := e.getArg! 3
    unless bs.isAppOfArity ``Equiv.bytesAt 4 && !e.hasLooseBVars do continue
    writes := writes.push (e.getArg! 1, e.getArg! 2, bs.getArg! 3)
  let mut regions : Array (Expr × Expr × Expr) := #[]
  for u in ← collectApps goal ``Equiv.UnchangedIn 3 do
    let mut rs := u.getArg! 2
    if rs.hasLooseBVars then continue
    while rs.isAppOfArity ``List.cons 3 do
      let r := rs.getArg! 1
      rs := rs.getArg! 2
      unless r.isAppOfArity ``Prod.mk 4 do continue
      let p := r.getArg! 2
      unless p.isAppOfArity ``Achates.Ptr.obj 2 do continue
      regions := regions.push (p.getArg! 0, p.getArg! 1, r.getArg! 3)
  let decls := (← getLCtx).decls.toArray.filterMap id
  let known ← decls.mapM fun d => instantiateMVars d.type
  let mut added := false
  for (b, o, n) in writes do
    for (b', o0, k) in regions do
      unless b == b' do continue
      let nI ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, n]
      let kI ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, k]
      let t ← mkAppM ``And #[← mkAppM ``LE.le #[o0, o],
        ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[o, nI], ← mkAppM ``HAdd.hAdd #[o0, kI]]]
      if known.contains t then continue
      let mv ← mkFreshExprMVar t
      let ok ← try
          pure (← Tactic.run mv.mvarId!
            (withoutRecover (evalTactic
              (← `(tactic| first | omega | (clear_reads; (try simp only [Achates.SInt.toInt,
                Achates.UInt.toInt] at *) <;> first | bvk | (width_cases <;> bvk))))))).isEmpty
        catch _ => pure false
      unless ok do continue
      let (_, g) ← (← (← getMainGoal).assert `hwb t mv).intro1P
      replaceMainGoal [g]
      added := true
  unless added do throwError "write_bounds: nothing to add"


end Equiv

/-- The byte counts and alignments of scalar stores and loads, as numbers. -/
macro "wr_sizes" : tactic => `(tactic| simp only [Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr,
  Equiv.size_bool, Equiv.align_uint, Equiv.align_sint, Equiv.align_ptr, Equiv.align_bool,
  Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr,
  Equiv.size_encode_bool, Nat.reduceDiv, Nat.cast_ofNat, Nat.cast_one, Int.mul_one])

/-- Offsets and sizes: linear arithmetic once the sizes are numbers. The
goal can close while the sizes are rewritten, so `omega` runs only on what
is left (not with `<;>`, whose recovery would admit a failed goal). -/
macro "wr_arith" : tactic => `(tactic| ((try wr_sizes); (first | done | omega | (mem_facts; omega))))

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
  | (exact Equiv.size_bytesAt_of (by assumption))
  | wr_arith)

/-- A write inside one of the listed regions (`Covers`), as arithmetic. -/
macro "covers_arith" : tactic =>
  `(tactic| (simp only [Equiv.Covers, true_and, and_true, or_false, false_or]; wr_arith))

/-- `bvk` on a question about the integers of both sides: a C `int` as
its bit vector's (`SInt.toInt`), the length of a subslice the port takes
(`List.slice_length`), and a `usize` at each of its widths where one
occurs (`width_cases`). -/
macro "bv_close" : tactic => `(tactic| ((try simp only [Achates.SInt.toInt, Achates.UInt.toInt,
    Aeneas.Std.Slice.len, Aeneas.Std.UScalar.ofNatCore_bv, Aeneas.Std.Slice.from_val,
    List.slice_length] at *) <;>
  first | (width_cases <;> bvk) | bvk))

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

/-- Two places apart, as arithmetic: `ApartAt` of two objects, and the
lengths of strings with their NUL. -/
macro "apart_arith" : tactic => `(tactic| (
  try simp only [Equiv.apartAt_obj, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  wr_arith))

/-- `UnchangedIn m m' rs` where `m'` is `m` and then blocks pushed, writes
to those blocks or inside the regions `rs`, and the pushed blocks ended
(`UnchangedExcept`). -/
macro "unchanged_frame" : tactic => `(tactic| (
  refine Equiv.unchangedIn_of_except ?_
  repeat (first
    | refine Equiv.except_kill ?_
    | refine Equiv.except_wr_new ?_ (by omega)
    | refine Equiv.except_wr_in ?_ (by covers_arith)
    | refine Equiv.except_push _ ?_)
  exact Equiv.except_refl _ _))

/-- A region of the caller's memory after blocks pushed, writes apart from
it and the pushed blocks ended. -/
macro "region_frame" : tactic => `(tactic| (
  repeat (first
    | refine Equiv.region_kill ?_ (by wr_arith)
    | refine Equiv.region_wr_apart ?_ (by apart_arith)
    | refine Equiv.region_push _ ?_)
  assumption))

/-- An optional C string of the caller's memory, likewise: its pointer is
apart from a pushed block (`optRegion_apart_new`) and, as `FieldApart`
gave it, from a buffer the function writes. -/
macro "optregion_frame" : tactic => `(tactic| (
  repeat (first
    | (refine Equiv.optRegion_kill ?_ ?_ ?_; rotate_left; assumption; wr_arith)
    | (refine Equiv.optRegion_wr ?_ ?_; rotate_left; first
        | (refine Equiv.optRegion_apart_new ?_ ?_ _ _; assumption; omega)
        | (refine Equiv.apartAt_mono ?_ ?_; assumption; apart_arith))
    | refine Equiv.optRegion_push _ ?_)
  assumption))

/-- A `bstr`'s `start` of the caller's memory, likewise: NULL with no
bytes, or a region. -/
macro "bstr_frame" : tactic => `(tactic| first
  | exact Or.inl ⟨rfl, by assumption⟩
  | (refine Or.inr ?_; region_frame))

/-- A buffer that `memcpy`s wrote, against the slice the port's
`copy_from_slice`s into its subslices give back (`region_wr_copy`), from
the last copy back to the region the buffer was. -/
syntax "region_copy" : tactic
macro_rules
  | `(tactic| region_copy) => `(tactic| (
  repeat (first
    | refine Equiv.region_kill ?_ (by wr_arith)
    | refine Equiv.region_push _ ?_)
  -- Only a write of copied bytes: unifying another write's bytes with
  -- `bytesAt` unfolds both, for minutes (a pointer member's encoding).
  guard_target = Equiv.Region (Equiv.wr _ _ _ (Equiv.bytesAt _ _ _ _)) _ _
  refine Equiv.region_wr_copy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · first | region_copy | region_frame
  · assumption
  all_goals first | omega | bvk))

/-- A step a later module gives the struct tier (with `macro_rules`), tried
after the others: none here. -/
syntax "struct_step" : tactic
macro_rules | `(tactic| struct_step) => `(tactic| fail "no further step")

/-- A case split a later module gives the struct tier (with `macro_rules`),
tried before it splits a `match`: none here. -/
syntax "struct_case" : tactic
macro_rules | `(tactic| struct_case) => `(tactic| fail "no case step")

/-- A way to close a part of the relation at the end that a later module
gives the struct tier (with `macro_rules`), tried after the others: none
here. -/
syntax "struct_close" : tactic
macro_rules | `(tactic| struct_close) => `(tactic| fail "no further closer")

/-- The struct tier: the relation of each struct argument (in the unfold
list) is taken apart into its members' reads, which then rewrite the C
side's own; the rest is tier 1. A read the relation gives is one fact
about the pointer and one about the value: the existential each member's
predicate states is solved as soon as the C side's read is rewritten, so
the relation at the end is closed member by member rather than split over
the variants of every enum it maps.

Writes: each pointer is an object at an offset (`struct_objs`,
`region_obj1`); a write or an addition the relation does not give is
split into its defined case and `ub` (`mem_if`), which agrees with
anything; reads after writes see through the writes they are apart from
(`run_load_wr_apart`) to the one that wrote them (`run_load_wr_encode`);
the memory at the end is the one at the start but for writes inside the
regions the statement names (`unchanged_wr`); and a `bstr` member the port
empties keeps its `start` (`bstr_nil`).

Copies: a local is a block pushed and then ended (`s_alloca_lt`,
`s_popFrame`), which no step on the caller's blocks sees
(`run_load_push`, ...); a `struct` copied into it is read back as its
source (`run_load_wr_bytesAt`); a `bstr`'s `start` is split into NULL and
a region where the C side adds to it (`bstr_case`); a `memcpy` is defined
or `ub` (`run_memcpy_if`), and where it writes is bounded by the regions
the statement names (`write_bounds`); at the end, the regions and members
it missed are as they were (`region_frame`, `optregion_frame`), the
buffer holds what the port's `copy_from_slice` gives (`region_copy`), and
the frame holds through the blocks made and ended (`unchanged_frame`).
Loop-free functions only: the fuel bound is taken to be 0. -/
syntax "equiv_struct" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_struct [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp only [$xs,*, Equiv.CStrField, Equiv.optCStrField_iff, Equiv.BytesField,
        Equiv.WholeRegion, Equiv.BstrField, Int.reduceAdd] at *
      try simp only [Equiv.fieldIs_zero, Equiv.bitsAre_zero] at *
      try simp only [Equiv.FieldIs, Equiv.BitsAre] at *
      casesm* _ ∧ _, ∃ _, _
      struct_objs
      try simp only [Nat.cast_ofNat, Nat.cast_one, Int.mul_one] at *
      repeat region_obj1
      field_aparts
      try simp only [Equiv.apartAt_obj, Nat.cast_ofNat] at *
      simp only [equiv_unfold, $xs,*, *, Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq,
          exists_eq_left, exists_eq_left', and_true, true_and, Equiv.zeroExtend_vec_len,
          BitVec.setWidth_eq]
      fields_back
      try proj_mk
      hide_reads
      repeat' (first
        | (fail_if_no_progress simp (disch := wr_disch) only [equiv_unfold, $xs,*,
          Equiv.Loop.store_uint, Equiv.Loop.store_sint, Equiv.Loop.store_ptr, Equiv.store_bool,
          Equiv.run_add_wr, Equiv.addOk_wr, Equiv.run_load_wr_apart, Equiv.run_load_wr_encode,
          Equiv.accessOk_wr, Equiv.withMem_ok, Equiv.withMem_error, Equiv.withMem_withMem,
          Equiv.agree_ub_iff, Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr, Equiv.size_bool,
          Equiv.align_uint, Equiv.align_sint, Equiv.align_ptr, Equiv.align_bool,
          Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr,
          Equiv.size_encode_bool, Nat.reduceDiv, Nat.cast_ofNat, Nat.cast_one, Int.mul_one,
          Equiv.zeroExtend_vec_len, BitVec.setWidth_eq,
          Equiv.s_alloca_lt, Equiv.s_popFrame, List.foldl_cons, List.foldl_nil,
          Achates.Mem.storeAgg, Equiv.run_loadAgg_if, Equiv.run_memcpy_if,
          Equiv.run_add_push, Equiv.run_load_push, Equiv.run_loadBits_push, Equiv.accessOk_push,
          Equiv.addOk_push, Equiv.bytesAt_push, Equiv.blockOf_push, Equiv.accessOk_push_new,
          Equiv.addOk_push_new, Equiv.run_add_kill, Equiv.run_load_kill, Equiv.run_loadBits_kill,
          Equiv.blockOf_kill, Equiv.run_load_wr_bytesAt, Equiv.run_loadBits_wr_apart,
          Equiv.bytesAt_wr_apart, Equiv.blockOf_wr_size, Equiv.withMem_ite, Array.size_replicate,
          Int.sub_self, Int.sub_zero, Int.add_zero, Int.zero_add,
          Aeneas.Std.core.slice.index.Slice.index_mut,
          Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice,
          Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
          Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice,
          Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index,
          Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
          Aeneas.Std.alloc.vec.Vec.index, Aeneas.Std.core.slice.Slice.copy_from_slice,
          Aeneas.Std.Slice.from_val, Equiv.knownRead, Equiv.agree_ite_ub, Equiv.agree_ite_ub',
          Equiv.run_add_null,
          implies_true, Bool.false_eq_true, false_implies, or_true, true_or, *,
          Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq, exists_eq_left, exists_eq_left',
          and_true, true_and])
        | intro_cond
        | decode_facts
        | proj_mk
        | struct_case
        | (split <;> try (exfalso; clear_reads; first | (simp_all; done) | bv_close))
        | mem_if
        | (bstr_case <;> repeat region_obj1)
        | write_bounds
        | struct_step)
      all_goals try simp only [equiv_unfold, Equiv.unchanged_refl, Equiv.unchangedIn_refl,
        and_true, true_and]
      all_goals try split_conj
      all_goals try unchanged_wr
      all_goals try unchanged_frame
      all_goals try bstr_nil
      all_goals try region_copy
      all_goals try region_frame
      all_goals try optregion_frame
      all_goals try bstr_frame
      all_goals try struct_close
      all_goals try first | rfl | (simp_all; done) | bvk))
