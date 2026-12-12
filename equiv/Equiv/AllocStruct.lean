import Equiv.Alloc
import Equiv.Struct
/-!
A struct the C side allocates under a talloc parent and returns by
pointer, where the port returns the struct by value: `mp_icy_new` is
`talloc_zero(ta_parent, struct mp_icy)`, the port's `mp_icy_new()` builds
an `MpIcy` of zeros and empty vectors.

* `run_ta_zalloc_size`: `talloc_zero`'s allocation, a block of zero bytes
  pushed on the memory under the parent.
* `fieldIs_push_new`: a member of the struct in the block just pushed,
  read where the relation reads it.
* `fieldApart_null`: a pointer member that holds NULL points to no bytes,
  so they are apart from any.
* `alloc_struct`: the result's relation, member by member, at a leaf of
  the allocation tier (`alloc_leaf`).

Only the theorems whose result is such a struct import this module, so
the alternatives it adds to the allocation tier's tactics are tried for
them alone.
-/
open Achates
namespace Equiv

theorem run_ta_zalloc_size {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (size : U64)
    (hs : size.toNat < Mem.allocLimit) :
    (Talloc.ta_zalloc_size ctx size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := Array.replicate size.toNat (.byte 0), align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  unfold Talloc.ta_zalloc_size
  simp only [StateT.run_bind, run_discard (run_block h _), except_bind_ok,
    run_alloc _ _ _ _ _ hs]
  rw [run_ta_set_parent_new h _ rfl rfl]
  rfl

/-- The member of type `α` at byte `o` of the struct at the start of the
block just pushed holds what its bytes decode to. -/
theorem fieldIs_push_new {α : Type} [CVal α] (m : Mem) (blk : Block) (o : Int) (x : α)
    (hl : blk.live = true) (h0 : 0 ≤ o) (hn : o + CVal.size α ≤ blk.data.size)
    (hal : CVal.align α ≤ 1 ∨ (o.toNat % CVal.align α = 0 ∧ blk.align % CVal.align α = 0))
    (hd : CVal.decode (α := α) (blk.data.extract o.toNat (o.toNat + CVal.size α)) = .ok x) :
    FieldIs { m with blocks := m.blocks.push blk } (.obj m.blocks.size 0) o α x := by
  have hadd := (addOk_push_new m blk 0 1 o).mpr ⟨hl, by omega, by omega⟩
  have hacc := (accessOk_push_new m blk o (CVal.size α) (CVal.align α) false).mpr
    ⟨hl, h0, hn, fun h => absurd h (by simp), hal⟩
  refine ⟨.obj m.blocks.size o, ?_, ?_⟩
  · rw [run_add_if]
    simp [hadd]
  · rw [run_load_if]
    simp only [hacc, ite_true, bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some, hd]

/-- A pointer member that holds NULL: the bytes it points to are none, and
so apart from any. -/
theorem fieldApart_null {m : Mem} {p q : Ptr} {o : Int} {n k : Nat}
    (h : FieldIs m p o Ptr .null) : FieldApart m p o n q k := by
  intro r hr
  obtain ⟨a, ha, hla⟩ := h
  obtain ⟨a', ha', hla'⟩ := hr
  rw [ha] at ha'
  cases ha'
  rw [hla] at hla'
  cases hla'
  simp [ApartAt]

end Equiv

/-! ## The tactic -/

/-- `talloc_zero`'s allocation under the parent the theorem takes, as a
step of the allocation tier. -/
macro_rules
  | `(tactic| sym_step_talloc) => `(tactic|
      (rw [Equiv.run_ta_zalloc_size (Equiv.tallocParent_frame ?hc ?fc) _ ?hs]
       case hc => assumption
       case fc => frame
       case hs => first | decide | alloc_omega))

/-- The side conditions of `fieldIs_push_new` on a block of zeros: its
bounds and alignment, and what the zero bytes decode to. -/
macro "zero_member" : tactic => `(tactic| (
    apply Equiv.fieldIs_push_new
    · rfl
    · decide
    · simp only [Array.size_replicate]; decide
    · first | (left; decide) | (right; exact ⟨by decide, by simp [Achates.CVal.align]⟩)
    · simp only [Array.extract_replicate, Array.size_replicate]
      rfl))

/-- The relation of a struct the C side allocated with `talloc_zero`, at
a leaf: each member's read of the zeros, a `bstr` member NULL and empty,
and the bytes a NULL member points to apart from any. -/
macro "alloc_struct" : tactic => `(tactic| (
    try simp only [Equiv.BstrField, Aeneas.Std.alloc.vec.Vec.new,
      Aeneas.Std.alloc.vec.Vec.from_val, List.length_nil]
    repeat' (first
      | (refine And.intro ?_ ?_)
      | (refine Equiv.fieldApart_null ?_; zero_member)
      | (refine ⟨.null, ?_, ?_, .inl ⟨rfl, rfl⟩⟩ <;> zero_member)
      | zero_member)))

/-- A leaf where the C side returned the struct it allocated: the memory
grew by talloc allocations under the parent, and the struct relates to
the port's. -/
macro_rules
  | `(tactic| alloc_leaf) => `(tactic| (
      simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
      refine ⟨?_, ?_⟩
      · grown_live
      · alloc_struct))

/-- Tier 2's first steps, where no argument is a slice: a function whose
only argument is the parent has no length to rewrite, which
`tier2_intro`'s `simp` takes as a failure. -/
macro_rules
  | `(tactic| tier2_intro [$xs,*]) => `(tactic| (
      cstr_intro
      try unfold Equiv.IsBstr at *
      try casesm* _ ∧ _, ∃ _, _
      add_len_bounds
      try simp only [Aeneas.Std.Slice.length, Nat.reducePow] at *
      refine ⟨0, fun _ _ => ?_⟩
      simp only [StateT.run_bind, Equiv.except_bind_ok, Achates.Mem.storeAgg, $xs,*]))
