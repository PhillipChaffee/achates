import Equiv.Tactic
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

/-- The `char *` member at byte `o` points to the bytes of `s` and then a
NUL, as `IsCStr` says of an argument. -/
def CStrField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ q, FieldIs m p o Ptr q ∧ Region m q (s ++ [⟨0⟩])

/-- The `char *` member at byte `o` is NULL for `none`, and for `some s`
points to the bytes of `s` and then a NUL. -/
def OptCStrField (m : Mem) (p : Ptr) (o : Int) : Option (List Aeneas.Std.U8) → Prop
  | none => FieldIs m p o Ptr .null
  | some s => CStrField m p o s

/-- The `unsigned char *` member at byte `o` points to the bytes of `s`,
each of them written: a buffer the port holds as a vector of its length. -/
def BytesField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) : Prop :=
  ∃ q, FieldIs m p o Ptr q ∧ Region m q s

/-- `blk'` is `blk` but for the bytes from `lo` up to `hi`: the same size
and the same everything else. -/
def BlockBut (blk blk' : Block) (lo hi : Int) : Prop :=
  { blk' with data := blk.data } = blk ∧ blk'.data.size = blk.data.size ∧
  ∀ j : Nat, ((j : Int) < lo ∨ hi ≤ j) → blk'.data[j]? = blk.data[j]?

/-- What `Unchanged` says, but for the `n` bytes at `p`: a function given
a struct by pointer may write the struct and nothing else. Every other
block, and the rest of the struct's block, is as it was; the blocks the
run made are dead. -/
def UnchangedBut (m m' : Mem) (p : Ptr) (n : Nat) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), match p with
    | .obj b off =>
      if i = b then ∃ blk', m'.blocks[i]? = some blk' ∧ BlockBut m.blocks[i] blk' off (off + n)
      else m'.blocks[i]? = some m.blocks[i]
    | _ => m'.blocks[i]? = some m.blocks[i]) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = false)

theorem unchangedBut_refl (m : Mem) (p : Ptr) (n : Nat) : UnchangedBut m m p n := by
  refine ⟨Nat.le_refl _, fun i h => ?_, fun i h h' => absurd h (by omega)⟩
  cases p with
  | obj b off =>
    by_cases hb : i = b
    · simp only [hb, ↓reduceIte]
      subst hb
      exact ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩
    · simp [hb, h]
  | _ => simp [h]

end Equiv

/-- The struct tier: the relation of each struct argument (in the unfold
list) is taken apart into its members' reads, which then rewrite the C
side's own; the rest is tier 1. Loop-free functions only: the fuel bound
is taken to be 0. -/
syntax "equiv_struct" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_struct [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp only [$xs,*, Equiv.FieldIs, Equiv.BitsAre, Equiv.CStrField, Equiv.OptCStrField,
        Equiv.BytesField] at *
      casesm* _ ∧ _, ∃ _, _
      simp only [equiv_unfold, $xs,*, *]
      repeat' (first
        | (split <;> try (exfalso; first | (simp_all; done) | bvk))
        | (simp only [equiv_unfold, $xs,*, *] at ⊢; done)
        | (fail_if_no_progress simp only [equiv_unfold, $xs,*, *]))
      all_goals try simp only [equiv_unfold, Equiv.unchanged_refl, Equiv.unchangedBut_refl,
        and_true, true_and]
      all_goals try first | rfl | (simp_all; done) | bvk))
