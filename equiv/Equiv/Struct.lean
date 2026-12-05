import Equiv.Tactic
import Equiv.Mem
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

/-- The `n` bytes at `p` and the `k` bytes at `q` share no byte: they are in
different blocks, or their ranges do not meet. A pointer to no object has
no bytes. -/
def ApartAt (p : Ptr) (n : Nat) (q : Ptr) (k : Nat) : Prop :=
  match p, q with
  | .obj b o, .obj b' o' => b ≠ b' ∨ o + n ≤ o' ∨ o' + k ≤ o
  | _, _ => True

/-- Whatever pointer the member at byte `o` of the struct at `p` holds, its
`n` bytes share none with the `k` bytes at `q`. -/
def FieldApart (m : Mem) (p : Ptr) (o : Int) (n : Nat) (q : Ptr) (k : Nat) : Prop :=
  ∀ r, FieldIs m p o Ptr r → ApartAt r n q k

/-- The bytes an optional C string takes: none for NULL, its bytes and the
NUL otherwise. -/
def optLen : Option (List Aeneas.Std.U8) → Nat
  | none => 0
  | some s => s.length + 1

/-- What `Unchanged` says, but for the bytes of the regions `rs`, each a
pointer and a length: a function given buffers or structs by pointer may
write them and nothing else. Every block of `m` is in `m'`, with the same
size, liveness and everything but its bytes, and each byte outside the
regions as it was; the blocks the run made are dead. -/
def UnchangedIn (m m' : Mem) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = false)

theorem unchangedIn_refl (m : Mem) (rs : List (Ptr × Nat)) : UnchangedIn m m rs :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩,
    fun i h h' => absurd h (by omega)⟩

end Equiv

/-- The struct tier: the relation of each struct argument (in the unfold
list) is taken apart into its members' reads, which then rewrite the C
side's own; the rest is tier 1. A read the relation gives is one fact
about the pointer and one about the value: the existential each member's
predicate states is solved as soon as the C side's read is rewritten, so
the relation at the end is closed member by member rather than split over
the variants of every enum it maps. Loop-free functions only: the fuel
bound is taken to be 0. -/
syntax "equiv_struct" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_struct [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp only [$xs,*, Equiv.CStrField, Equiv.OptCStrField, Equiv.BytesField,
        Equiv.WholeRegion] at *
      try simp only [Equiv.fieldIs_zero, Equiv.bitsAre_zero] at *
      try simp only [Equiv.FieldIs, Equiv.BitsAre] at *
      casesm* _ ∧ _, ∃ _, _
      simp only [equiv_unfold, $xs,*, *, Except.ok.injEq, Prod.mk.injEq, Achates.Ptr.obj.injEq,
          exists_eq_left, exists_eq_left', and_true, true_and]
      repeat' (first
        | (split <;> try (exfalso; first | (simp_all; done) | bvk))
        | (simp only [equiv_unfold, $xs,*, *, Except.ok.injEq, Prod.mk.injEq,
          Achates.Ptr.obj.injEq, exists_eq_left, exists_eq_left', and_true, true_and] at ⊢; done)
        | (fail_if_no_progress simp only [equiv_unfold, $xs,*, *, Except.ok.injEq,
          Prod.mk.injEq, Achates.Ptr.obj.injEq, exists_eq_left, exists_eq_left', and_true, true_and]))
      all_goals try simp only [equiv_unfold, Equiv.unchanged_refl, Equiv.unchangedIn_refl,
        and_true, true_and]
      all_goals try first | rfl | (simp_all; done) | bvk))
