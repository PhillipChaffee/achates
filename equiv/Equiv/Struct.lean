import Equiv.Tactic
import Equiv.CachedSimp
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

theorem decide_true_eq (p : Prop) (h : Decidable p) : (@decide p h = true) = p := by
  cases h <;> simp [*]

theorem decide_false_eq (p : Prop) (h : Decidable p) : (@decide p h = false) = ¬p := by
  cases h <;> simp [*]

/-- An `if` on a negation, as the `if` on what it negates, so that a split
on it gives the condition and its negation as hypotheses (rather than a
double negation, which `simp` does not use to rewrite the condition). -/
theorem ite_not_eq {α : Sort _} (p : Prop) (h : Decidable (¬p)) (a b : α) :
    @ite α (¬p) h a b = @ite α p (Classical.propDecidable p) b a := by
  by_cases hp : p <;> simp [hp]

open Lean Meta Simp in
/-- A C condition (`decide p = true`, `decide p = false`) as the
proposition it decides, `p` or `¬p`, whatever the instance. The C side's
was found for the comparison as the C model states it (`a < b` of
`UInt`), and the comparison has since been rewritten to its bit vectors
by definitional steps, which keep the instance: its type is `p` only once
unfolded, and `decide_eq_true_eq` does not match it. -/
simproc_decl decideEq (@Eq Bool (decide _) _) := fun e => do
  let_expr Eq _ l r := e | return .continue
  let_expr Decidable.decide p h := l | return .continue
  if r.isConstOf ``Bool.true then
    return .visit { expr := p, proof? := mkApp2 (mkConst ``Equiv.decide_true_eq) p h }
  if r.isConstOf ``Bool.false then
    return .visit { expr := mkNot p, proof? := mkApp2 (mkConst ``Equiv.decide_false_eq) p h }
  return .continue

/-- A write of `n` bytes at the start of a region of `k` bytes, without
the region's offset: what is left of the bound once the offset is
cleared with the layout. -/
theorem wb_at_start {o0 n k : Int} (h : o0 ≤ o0 ∧ o0 + n ≤ o0 + k) : n ≤ k := by omega

/-- A write of `n` bytes at `d` into a region of `k` bytes, likewise. -/
theorem wb_at {o0 d n k : Int} (h : o0 ≤ o0 + d ∧ o0 + d + n ≤ o0 + k) : 0 ≤ d ∧ d + n ≤ k := by
  omega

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

/-- `split`, when the `if` or `match` it would take is on the C side of the
`Agree` goal. The struct tier splits the port's branches only once the C
side has no step left to take: the C side is then followed once, rather
than once in each branch of the port. -/
elab "split_c" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``Equiv.Agree 5 do throwError "split_c: not an `Agree` goal"
  let some e ← findSplit? tgt | throwError "split_c: nothing to split"
  unless ((tgt.getArg! 3).find? (· == e)).isSome do
    throwError "split_c: the next split is on the Rust side"
  evalTactic (← `(tactic| cached_split))

/-- Whether the local `x` occurs in `e` only as the function of an
application (`x a b`), as a join point of a `do` block does. -/
partial def onlyApplied (x : Expr) (e : Expr) : Bool :=
  if !e.containsFVar x.fvarId! then true
  else match e with
    | .app .. => (e.getAppFn == x || onlyApplied x e.getAppFn) && e.getAppArgs.all (onlyApplied x)
    | .lam _ t b _ | .forallE _ t b _ => onlyApplied x t && onlyApplied x b
    | .letE _ t v b _ => onlyApplied x t && onlyApplied x v && onlyApplied x b
    | .mdata _ b | .proj _ _ b => onlyApplied x b
    | _ => false

/-- Whether `e` branches: an `if`, or a join point of its own. The code of
a join point that does not branch costs less copied into both branches
than kept (`close_f`'s `pure ()`: 7K heartbeats). -/
def branches (e : Expr) : Bool :=
  (e.find? fun e => e.isAppOf ``ite || e.isAppOf ``dite ||
    (e.isLet && e.letValue!.consumeMData.isLambda)).isSome

/-- `e` with each join point (`let jp := fun x => ..; b`, where `b` only
calls `jp`) whose code branches written `JP (fun x => ..) (fun jp => b)`. -/
partial def hideJPs (e : Expr) : MetaM Expr := do
  if (e.find? (·.isLet)).isNone then return e
  match e with
  | .letE n t v b _ =>
    let v' ← hideJPs v
    let jp? ← withLocalDeclD n t fun x => do
      let bx := b.instantiate1 x
      unless v.consumeMData.isLambda && branches v && onlyApplied x bx do return none
      return some (← mkAppM ``Equiv.JP #[v', ← mkLambdaFVars #[x] (← hideJPs bx)])
    if let some e' := jp? then return e'
    withLetDecl n t v' fun x => do mkLetFVars #[x] (← hideJPs (b.instantiate1 x))
  | .app f a => return e.updateApp! (← hideJPs f) (← hideJPs a)
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← hideJPs (b.instantiate1 x))
  | .mdata _ b => return e.updateMData! (← hideJPs b)
  | _ => return e

/-- The C side's join points as `JP` (`hideJPs`), which `simp` does not
inline. Inlined, the code after an `if` that assigns a variable is copied
into both of its branches, and a function with `n` such `if`s in a row
holds `2 ^ n` copies of its end before its first `if` is split, which each
`simp` of the struct tier rewrites (`ring_copy`'s: 100 thousand terms).
The struct tier takes up a join point once it is the C side's step
(`c_jp_open`), and its code in each branch that reaches it
(`c_jp_close`). Fails where the C side has none. -/
elab "c_jp_hide" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "c_jp_hide: not an `Agree` goal"
  let c ← hideJPs (t.getArg! 3)
  unless (c.find? (·.isAppOf ``Equiv.JP)).isSome do
    throwError "c_jp_hide: the C side has no join point"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! 3 c))]

/-- The computation the C side of an `Agree` goal runs first, under the
binds whose continuations run after it and the maps of its result
(`f <$> x`, as a call whose result the caller drops ends: the
`stream_resize_buffer` that `stream_drop_buffers` calls). -/
def cStep? (t : Expr) : Option Expr := Id.run do
  let t := t.consumeMData
  unless t.isAppOfArity ``Equiv.Agree 5 do return none
  let mut c := (t.getArg! 3).consumeMData
  while c.isAppOfArity ``Bind.bind 6 || c.isAppOfArity ``Functor.map 6 do
    c := (if c.isAppOfArity ``Bind.bind 6 then c.getArg! 4 else c.getArg! 5).consumeMData
  return some (if c.isAppOfArity ``StateT.run 5 then c.getArg! 3 else c)

/-- A join point the C side is at (`JP v k`): `v`, the code after the
`if`, as a local definition `jp`, and the step as `k jp`, the `if` whose
branches each end at `jp`. -/
elab "c_jp_open" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some x := cStep? tgt | throwError "c_jp_open: not an `Agree` goal"
  let x' := x.consumeMData
  unless x'.isAppOfArity ``Equiv.JP 4 && !x.hasLooseBVars do
    throwError "c_jp_open: the C side is not at a join point"
  let (jp, g) ← (← g.define `jp (← inferType (x'.getArg! 2)) (x'.getArg! 2)).intro1P
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let k := (x'.getArg! 3).beta #[mkFVar jp]
    replaceMainGoal [← g.replaceTargetDefEq (tgt.replace fun e => if e == x then some k else none)]

/-- The C side at the end of a branch, a call of a join point (`jp a ..`,
a local definition `c_jp_open` made): the code after the `if`, for the
values this branch gives. -/
elab "c_jp_close" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some x := cStep? tgt | throwError "c_jp_close: not an `Agree` goal"
  let .fvar f := x.consumeMData.getAppFn | throwError "c_jp_close: not at a join point"
  let some v := (← f.getDecl).value? | throwError "c_jp_close: not at a join point"
  let code := v.beta x.consumeMData.getAppArgs
  replaceMainGoal [← g.replaceTargetDefEq (tgt.replace fun e => if e == x then some code else none)]

/-- One step of `rustCanon`: a fixed-width Rust integer type's width
(`ty.numBits`) as a number, and `usize`'s and `isize`'s as the platform's
(`System.Platform.numBits`); `zeroExtend` as `setWidth`; a value's bits
read through the type's own name (`I64.bv x`, an `abbrev`) as through the
structure (`IScalar.bv x`); a vector's elements and length as the list
`Vec.val` gives (`v.slice.val`, `v.slice.length` and `v.length` are the
forms the port's indexing and the relations write); and a slice's length
(`s.length`, an `abbrev`) as its list's (`s.val.length`, the form its
subslices' lengths take). -/
def rustCanonStep? (e : Expr) : Option Expr := Id.run do
  let .const f us := e.getAppFn | return none
  let n := e.getAppNumArgs
  if n == 1 && (f == ``Aeneas.Std.UScalarTy.numBits || f == ``Aeneas.Std.IScalarTy.numBits) then
    let .const c _ := e.appArg! | return none
    let w? : Option Nat := match c with
      | ``Aeneas.Std.UScalarTy.U8 | ``Aeneas.Std.IScalarTy.I8 => some 8
      | ``Aeneas.Std.UScalarTy.U16 | ``Aeneas.Std.IScalarTy.I16 => some 16
      | ``Aeneas.Std.UScalarTy.U32 | ``Aeneas.Std.IScalarTy.I32 => some 32
      | ``Aeneas.Std.UScalarTy.U64 | ``Aeneas.Std.IScalarTy.I64 => some 64
      | ``Aeneas.Std.UScalarTy.U128 | ``Aeneas.Std.IScalarTy.I128 => some 128
      | _ => none
    if let some w := w? then return some (mkNatLit w)
    -- `usize`'s and `isize`'s: the platform's, as `width_cases` generalizes it
    if c == ``Aeneas.Std.UScalarTy.Usize || c == ``Aeneas.Std.IScalarTy.Isize then
      return some (mkConst ``System.Platform.numBits)
    return none
  -- `zeroExtend`, an `abbrev` of `setWidth`: one atom for one value
  if n == 3 && f == ``BitVec.zeroExtend then
    return some (mkAppN (mkConst ``BitVec.setWidth) e.getAppArgs)
  -- `Slice.val (Vec.slice v)`, `Slice.length s` and `Vec.length v`
  if n == 2 && (f == ``Aeneas.Std.Slice.val || f == ``Aeneas.Std.Slice.length) then
    let s := e.appArg!
    let ofVec := s.isAppOfArity ``Aeneas.Std.alloc.vec.Vec.slice 2
    let val := if ofVec then mkApp2 (mkConst ``Aeneas.Std.alloc.vec.Vec.val us) (e.getArg! 0) s.appArg!
      else mkApp2 (mkConst ``Aeneas.Std.Slice.val us) (e.getArg! 0) s
    if f == ``Aeneas.Std.Slice.val then return if ofVec then some val else none
    return some (mkApp2 (mkConst ``List.length us) (e.getArg! 0) val)
  if n == 2 && f == ``Aeneas.Std.alloc.vec.Vec.length then
    return some (mkApp2 (mkConst ``List.length us) (e.getArg! 0)
      (mkApp2 (mkConst ``Aeneas.Std.alloc.vec.Vec.val us) (e.getArg! 0) e.appArg!))
  unless n == 1 do return none
  let tys : List (Name × Name × Name) := [
    (``Aeneas.Std.U8.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.U8),
    (``Aeneas.Std.U16.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.U16),
    (``Aeneas.Std.U32.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.U32),
    (``Aeneas.Std.U64.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.U64),
    (``Aeneas.Std.U128.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.U128),
    (``Aeneas.Std.Usize.bv, ``Aeneas.Std.UScalar.bv, ``Aeneas.Std.UScalarTy.Usize),
    (``Aeneas.Std.I8.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.I8),
    (``Aeneas.Std.I16.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.I16),
    (``Aeneas.Std.I32.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.I32),
    (``Aeneas.Std.I64.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.I64),
    (``Aeneas.Std.I128.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.I128),
    (``Aeneas.Std.Isize.bv, ``Aeneas.Std.IScalar.bv, ``Aeneas.Std.IScalarTy.Isize)]
  for (a, s, ty) in tys do
    if f == a then return some (mkApp2 (mkConst s) (mkConst ty) e.appArg!)
  return none

/-- `e` with every `rustCanonStep?` taken, in every place. -/
partial def rustCanon (e : Expr) : Expr :=
  e.replace fun t => (rustCanonStep? t).map fun r => mkAppN r.getAppFn (r.getAppArgs.map rustCanon)

/-- The goal `g` with its hypotheses and target in the forms `rustCanon`
gives, in every place, implicit arguments and instances included, which
`simp` does not rewrite (so that `omega` sees one atom for a length or a
width written two ways), or `none` when they are in them already. Each
change is a definitional one. -/
def rustCanonGoal (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut g := g
  let mut changed := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ty' := rustCanon ty
    if ty' != ty then
      g ← g.replaceLocalDeclDefEq d.fvarId ty'
      changed := true
  let t ← instantiateMVars (← g.getType)
  let t' := rustCanon t
  if t' != t then
    g ← g.replaceTargetDefEq t'
    changed := true
  return if changed then some g else none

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

/-- Clears the hypotheses about the C side's memory and its layout: each
one that mentions a memory, a pointer, or a block or offset of an object
(`Ptr.obj b o`). A condition of the port's (a bounds check, an overflow)
is about values, and the facts that decide it are too, while the layout's
are disjunctions (`b ≠ b' ∨ o + n ≤ o' ∨ ..`) that `omega` would split
on, at each case of the bit vectors' signs, before it gives up on a
branch it cannot refute. -/
elab "clear_layout" : tactic => withMainContext do
  let mut lay : Std.HashSet FVarId := {}
  let mut tys : Array (LocalDecl × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    tys := tys.push (d, ty)
    if ty.isConstOf ``Achates.Mem || ty.isConstOf ``Achates.Ptr then lay := lay.insert d.fvarId
  for (_, ty) in tys do
    for e in ← collectApps ty ``Achates.Ptr.obj 2 do
      for a in e.getAppArgs do
        if let .fvar f := a then lay := lay.insert f
  let mut fvs : Array FVarId := #[]
  for (d, ty) in tys do
    unless ← isProp ty do continue
    if ty.hasAnyFVar (lay.contains ·) then fvs := fvs.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany fvs]

/-- Whether `ty` is a comparison of numbers (`Nat`, `Int`), or a negation,
conjunction, disjunction or equivalence of such: a fact `omega` reads. -/
partial def isNumFact (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Not 1 then isNumFact ty.appArg!
  else if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 then
    isNumFact (ty.getArg! 0) && isNumFact (ty.getArg! 1)
  else
    (ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Ne 3 || ty.isAppOfArity ``LE.le 4 ||
      ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4) &&
    ((ty.getArg! 0).isConstOf ``Nat || (ty.getArg! 0).isConstOf ``Int)

/-- Whether `omega` splits the fact `ty` into cases: a disjunction, an
equivalence, a negated equation or conjunction, or a conjunction of one. -/
partial def isSplitFact (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Iff 2 || ty.isAppOfArity ``Ne 3 then true
  else if ty.isAppOfArity ``And 2 then isSplitFact (ty.getArg! 0) || isSplitFact (ty.getArg! 1)
  else if ty.isAppOfArity ``Not 1 then
    let a := ty.appArg!.consumeMData
    a.isAppOfArity ``Eq 3 || a.isAppOfArity ``And 2 || a.isAppOfArity ``Iff 2
  else false

/-- The local variables of `e` that are numbers. -/
def numFVars (e : Expr) : MetaM (Array FVarId) :=
  (collectFVars {} e).fvarIds.filterM fun f => do
    let t ← instantiateMVars (← f.getType)
    return t.isConstOf ``Nat || t.isConstOf ``Int

/-- `omega` on the facts that bear on the goal. `omega` splits each fact
that is a disjunction into its cases (the layout's `b ≠ b' ∨ o + n ≤ o'
∨ ..`, one for each two objects), every combination of them when the
goal does not follow without, and its proof keeps each case. A fact that
splits is kept here only when each number it is about (a block, an
offset) is one the goal is about, or one the facts that do not split tie
to those; the others are cleared first. Fails where `omega` fails on
what is left. -/
elab "omega_near" : tactic => withMainContext do
  let g ← getMainGoal
  let mut near : Std.HashSet FVarId := {}
  for f in ← numFVars (← instantiateMVars (← g.getType)) do near := near.insert f
  let mut facts : Array (FVarId × Bool × Array FVarId) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless isNumFact ty do continue
    facts := facts.push (d.fvarId, isSplitFact ty, ← numFVars ty)
  let mut grew := true
  while grew do
    grew := false
    for (_, split, fs) in facts do
      if split || !fs.any near.contains || fs.all near.contains then continue
      for f in fs do near := near.insert f
      grew := true
  let far := facts.filterMap fun (d, split, fs) =>
    if split && !fs.all near.contains then some d else none
  replaceMainGoal [← g.tryClearMany far]
  evalTactic (← `(tactic| omega))

/-- Fails unless the goal applies one of the constants `cs`: the shape a
closer of the struct tier needs, tested before it tries its steps, so that
it fails at once on a goal of another shape. -/
elab "goal_is " "[" cs:ident,+ "]" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  for c in cs.getElems do
    if t.isAppOf (← realizeGlobalConstNoOverload c) then return
  throwError "goal_is: the goal applies none of {cs.getElems}"

/-- The memory a goal of the struct tier's closers is about: the last
argument of its head that is a memory (`m'` of `UnchangedIn m m' rs`). -/
def goalMem? (t : Expr) : MetaM (Option Expr) := do
  let mut r := none
  for a in t.getAppArgs do
    if (← instantiateMVars (← inferType a)).isConstOf ``Achates.Mem then r := some a
  return r

/-- Fails unless the memory the goal is about is, at its top, a store
(`wr`), a block ended (`kill`, `{ m with blocks := m.blocks.modify k kill }`)
or a block pushed (`push`). A closer takes the step for that form only:
the lemma for another form would not fail at once, since `wr` unfolds to
a structure of the same shape and the unifier compares the two blocks'
bytes before it gives up. -/
elab "mem_form " f:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m ← goalMem? t | throwError "mem_form: no memory in the goal"
  let m := m.consumeMData
  let blocks := if m.isAppOfArity ``Achates.Mem.mk 4 then (m.getArg! 0).consumeMData else m
  let ok := match f.getId.eraseMacroScopes with
    | `wr => m.isAppOfArity ``Equiv.wr 4
    | `kill => blocks.isAppOfArity ``Array.modify 4 && blocks.appArg!.isConstOf ``Equiv.kill
    | `push => blocks.isAppOfArity ``Array.push 3
    | _ => false
  unless ok do throwError "mem_form: not {f.getId.eraseMacroScopes}"

/-- Fails unless the goal is a region whose bytes are a list the port
copied into (`Region _ _ (List.setSlice! ..)`), as `region_copy` needs. -/
elab "copied_region" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.Region 3 && (t.getArg! 2).consumeMData.isAppOf ``List.setSlice! do
    throwError "copied_region: not a region the port copied into"

/-- For a question about `usize` values: each slice or vector whose
length the goal or a hypothesis takes is shorter than `2 ^ numBits`
(`slice_length_lt`, `vec_length_lt`), and `numBits` is generalized and
split into its two cases, 32 and 64, where every bit vector has a number
for its width and `omega` can read its powers. Neither width is assumed.
The widths are first in one form (`rustCanon`), as `generalize` needs:
`UScalarTy.numBits .Usize`, which a `usize` lemma writes, is the
platform's. Fails where no `numBits` occurs. -/
def widthCasesCore : TacticM Unit := withMainContext do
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

@[inherit_doc widthCasesCore]
elab "width_cases" : tactic => do
  if let some g ← rustCanonGoal (← getMainGoal) then replaceMainGoal [g]
  widthCasesCore

/-- The goal in the forms `rustCanon` gives (`rustCanonGoal`), as
`width_cases` puts it, for a goal with no `usize` in it: a member of the
port's `I32` read through `I32.bv` (an `abbrev`) and through `IScalar.bv`
is then one atom for `omega`, not two. Never fails. -/
elab "rust_canon" : tactic => do
  if let some g ← rustCanonGoal (← getMainGoal) then replaceMainGoal [g]

/-- `bvk` with one case split for each bit vector whose sign matters. A
value's sign comes up in its sign extension (`toNat_signExtend`) and in
its integer (`toInt_eq_msb_cond`), both as its `msb`, which
`bitvec_to_nat` writes as one bound on its natural number
(`msb_eq_decide`), so that `split_ifs` splits on it once; `bvk` writes
the integer's sign as `2 * x < 2 ^ w` and the extension's as
`2 ^ (w - 1) ≤ x`, two conditions that `split_ifs` splits on apart, which
doubles `omega`'s cases for each value. -/
macro "bvk_msb" : tactic => `(tactic| ((try simp only [BitVec.reduceToInt, Int.reduceToNat,
    BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceUShiftRight,
    BitVec.reduceHShiftRight, BitVec.reduceSShiftRight, bitvec_to_nat,
    BitVec.toNat_signExtend, BitVec.msb_zero, BitVec.toInt_zero,
    BitVec.sle_iff_toInt_le, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_msb_cond,
    BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.uaddOverflow, BitVec.usubOverflow,
    BitVec.smulOverflow, BitVec.umulOverflow, Bool.or_eq_true, decide_eq_true_eq] at *) <;>
  (try split_ifs at *) <;>
  (try simp only [bitvec_to_nat, decide_eq_true_eq] at *) <;> omega))

/-- `bvk` on a question about the integers of both sides: a C `int` as
its bit vector's (`SInt.toInt`), the length of a subslice the port takes
(`List.slice_length`), and a `usize` at each of its widths where one
occurs (`width_cases`). Each value the port reads is in one form
(`width_cases`, or `rust_canon` where there is no `usize`). -/
macro "bv_close" : tactic => `(tactic| ((try simp only [Achates.SInt.toInt, Achates.UInt.toInt,
    Aeneas.Std.Slice.len, Aeneas.Std.Usize.ofNatCore, Aeneas.Std.UScalar.ofNatCore_bv,
    Aeneas.Std.Slice.from_val, List.slice_length] at *) <;>
  first | (width_cases <;> bvk_msb) | (rust_canon; bvk_msb)))

/-- For each write of copied bytes the C side made (`wr _ b o (bytesAt ..
n)`) and each region the statement lets it write in the same block, that
the write lies in the region, when the arithmetic of the two sides shows
it (`omega` on the facts near it, or `bv_close` once the layout and the
member reads are cleared): then `omega` sees where the write is wherever a
step asks. The bound is also kept without the region's offset (`wb_at`),
which a bounds check of the port's needs once `clear_layout` has cleared
every fact that names an offset. Fails when it adds nothing. -/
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
              (← `(tactic| first | omega_near | (clear_layout; clear_reads; bv_close) | omega))))).isEmpty
        catch _ => pure false
      unless ok do continue
      let (h, g) ← (← (← getMainGoal).assert `hwb t mv).intro1P
      let pf? ← g.withContext do
        observing? (mkAppM (if o == o0 then ``Equiv.wb_at_start else ``Equiv.wb_at) #[mkFVar h])
      let g ← match pf? with
        | some pf => g.withContext do
            return (← (← g.assert `hwb (← inferType pf) pf).intro1P).2
        | none => pure g
      replaceMainGoal [g]
      added := true
  unless added do throwError "write_bounds: nothing to add"


end Equiv

/-- The byte counts and alignments of scalar stores and loads, and the
bytes a bit-field read spans (`Mem.bitBytes`), as numbers. -/
macro "wr_sizes" : tactic => `(tactic| simp only [Equiv.size_uint, Equiv.size_sint, Equiv.size_ptr,
  Equiv.size_bool, Equiv.align_uint, Equiv.align_sint, Equiv.align_ptr, Equiv.align_bool,
  Equiv.Loop.size_encode_uint, Equiv.Loop.size_encode_sint, Equiv.Loop.size_encode_ptr,
  Equiv.size_encode_bool, Achates.Mem.bitBytes, Nat.reduceAdd, Nat.reduceDiv, Nat.cast_ofNat,
  Nat.cast_one, Int.mul_one])

/-- Offsets and sizes: linear arithmetic once the sizes are numbers. The
goal can close while the sizes are rewritten, so `omega` runs only on what
is left (not with `<;>`, whose recovery would admit a failed goal). It
runs first on the facts near the goal (`omega_near`), then on them all. -/
macro "wr_arith" : tactic => `(tactic| ((try wr_sizes); (first
  | done
  | omega_near
  | (mem_facts; omega_near)
  | omega
  | (mem_facts; omega))))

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

/-- `UnchangedIn m m' rs` where `m'` is `m` and then writes, each inside one
of the regions `rs`. -/
macro "unchanged_wr" : tactic => `(tactic| (
  goal_is [Equiv.UnchangedIn]
  repeat (mem_form wr; refine Equiv.unchangedIn_wr_of ?_ (by covers_arith))
  exact Equiv.unchangedIn_refl _ _))

/-- A `bstr` member the port empties, where the C side sets `len` to 0 and
keeps `start`: `start` is where no bytes are, after the writes, as it was
where the member's bytes were before them. -/
macro "bstr_nil" : tactic => `(tactic| (
  goal_is [Equiv.BstrAt]
  repeat (mem_form wr; refine Equiv.bstrAt_nil_wr ?_)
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
  goal_is [Equiv.UnchangedIn]
  refine Equiv.unchangedIn_of_except ?_
  repeat (first
    | (mem_form kill; refine Equiv.except_kill ?_)
    | (mem_form wr; refine Equiv.except_wr_new ?_ (by omega_near))
    | (mem_form wr; refine Equiv.except_wr_in ?_ (by covers_arith))
    | (mem_form push; refine Equiv.except_push _ ?_))
  exact Equiv.except_refl _ _))

/-- A region of the caller's memory after blocks pushed, writes apart from
it and the pushed blocks ended. -/
macro "region_frame" : tactic => `(tactic| (
  goal_is [Equiv.Region]
  repeat (first
    | (mem_form kill; refine Equiv.region_kill ?_ (by wr_arith))
    | (mem_form wr; refine Equiv.region_wr_apart ?_ (by apart_arith))
    | (mem_form push; refine Equiv.region_push _ ?_))
  assumption))

/-- An optional C string of the caller's memory, likewise: its pointer is
apart from a pushed block (`optRegion_apart_new`) and, as `FieldApart`
gave it, from a buffer the function writes. -/
macro "optregion_frame" : tactic => `(tactic| (
  goal_is [Equiv.OptRegion]
  repeat (first
    | (mem_form kill; refine Equiv.optRegion_kill ?_ ‹_› (by wr_arith))
    | (mem_form wr; refine Equiv.optRegion_wr ?_ ?_; rotate_left; first
        | exact Equiv.optRegion_apart_new ‹_› (by omega_near) _ _
        | exact Equiv.apartAt_mono ‹_› (by apart_arith))
    | (mem_form push; refine Equiv.optRegion_push _ ?_))
  assumption))

/-- A `bstr`'s `start` of the caller's memory, likewise: NULL with no
bytes, or a region. -/
macro "bstr_frame" : tactic => `(tactic| (goal_is [Equiv.BstrAt, Or]; first
  | exact Or.inl ⟨rfl, by assumption⟩
  | (refine Or.inr ?_; region_frame)))

/-- A buffer that `memcpy`s wrote, against the slice the port's
`copy_from_slice`s into its subslices give back (`region_wr_copy`), from
the last copy back to the region the buffer was. The region the bytes
came from is a hypothesis, which also gives its offset. Where the copy
starts and how long it is are the port's `usize`s on one side, which
`bv_close` reads at each width, with the layout cleared. -/
syntax "region_copy" : tactic
macro_rules
  | `(tactic| region_copy) => `(tactic| (
  copied_region
  repeat (first
    | (mem_form kill; refine Equiv.region_kill ?_ (by wr_arith))
    | (mem_form push; refine Equiv.region_push _ ?_))
  -- Only a write of copied bytes: unifying another write's bytes with
  -- `bytesAt` unfolds both, for minutes (a pointer member's encoding).
  guard_target = Equiv.Region (Equiv.wr _ _ _ (Equiv.bytesAt _ _ _ _)) _ _
  refine Equiv.region_wr_copy ?_ (by assumption) ?_ ?_ ?_ ?_ ?_ ?_
  · first | region_copy | region_frame
  all_goals first | omega_near | (clear_layout; bv_close) | omega | bvk))

/-- A branch of a split whose condition contradicts the context, closed
by `simp_all` or by bit-vector arithmetic (`bv_close`), with the layout
and the member reads cleared. `bv_close` runs under a budget of its own,
150,000 heartbeats (`hb_guard`), so that on a branch it cannot refute it
fails there: without it, such a branch of `stream_resize_buffer` ran for
911,000. On `stream_drop_buffers` the branches it did refute under the
budget took at most 142,343. A later module may give it an alternative
(with `macro_rules`), which Lean tries first; one that ends in `skip`
where it closes nothing keeps this one from being tried. -/
macro "split_refute" : tactic => `(tactic|
  (exfalso; clear_layout; clear_reads;
   first | (rec_guard simp_all; done) | hb_guard 150000 bv_close))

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

Join points: the code after an `if` that assigns a variable is a local
definition, taken up in each branch that reaches it (`c_jp_hide`,
`c_jp_open`, `c_jp_close`), rather than copied into both branches before
the first one splits. Each step's `simp` and each split keep `simp`'s
cache across the binders of the C side (`cached_simp`, `cached_split`).
Loop-free functions only: the fuel bound is taken to be 0. -/
syntax "equiv_struct" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_struct [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp -zeta only [$xs,*, Equiv.CStrField, Equiv.optCStrField_iff, Equiv.BytesField,
        Equiv.WholeRegion, Equiv.BstrField, Int.reduceAdd, Aeneas.Std.massert,
        Aeneas.Std.UScalar.wrapping_add, Aeneas.Std.UScalar.wrapping_sub,
        Aeneas.Std.core.num.U32.wrapping_add, Aeneas.Std.core.num.U32.wrapping_sub,
        Aeneas.Std.core.num.Usize.wrapping_add, Aeneas.Std.core.num.Usize.wrapping_sub] at *
      try c_jp_hide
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
        | (fail_if_no_progress cached_simp (disch := wr_disch) only [equiv_unfold, $xs,*,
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
          Equiv.run_add_null, Aeneas.Std.uncurry_apply_pair, Equiv.decideEq, Equiv.ite_not_eq, BitVec.reduceSignExtend, BitVec.reduceSetWidth,
          BitVec.signExtend_eq, BitVec.zero_add, BitVec.add_zero,
          implies_true, Bool.false_eq_true, false_implies, or_true, true_or, *,
          Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq, exists_eq_left, exists_eq_left',
          and_true, true_and])
        | intro_cond
        | decode_facts
        | proj_mk
        | c_jp_open
        | c_jp_close
        | struct_case
        | (split_c <;> try split_refute)
        | mem_if
        | (bstr_case <;> repeat region_obj1)
        | write_bounds
        | (cached_split <;> try split_refute)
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
      all_goals try first | rfl | (rec_guard simp_all; done) | bvk))
