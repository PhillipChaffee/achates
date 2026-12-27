import Equiv.SimMade
import Equiv.SimIcySteps

/-!
# The tags of a `struct mp_icy`

`mp_icy_get_metadata` clears a member of the struct and hands its two
buffers, each a `struct bstr` whose start may be NULL, to
`mp_parse_icy_metadata`, which makes a tag list and writes no other block.
-/
namespace Equiv
open Achates

variable {m m' : Mem}

/-- The value of a `struct bstr` over a talloc buffer. -/
theorem TaBstr.value {b : Nat} {o : Int} {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : TaBstr m (.obj b o) q s.val) :
    ∃ a, (Mem.loadAgg (.obj b o) 16 8).run m = .ok (a, m) ∧ BstrOrEmpty m a s := by
  obtain ⟨⟨b', o', he, ha⟩, h0, h8, hbuf, -⟩ := h
  cases he
  refine ⟨⟨bytesAt m b o 16⟩, s_loadAgg (accessOk_read ha), ?_⟩
  obtain ⟨blk, hb, -, k0, k1, -, k2⟩ := Tree.fieldIs_blk.mp h0
  obtain ⟨blk', hb', -, j0, j1, -, j2⟩ := Tree.fieldIs_blk.mp h8
  cases Option.some.inj (hb.symm.trans hb')
  rw [size_ptr] at k1 k2
  rw [size_uint] at j1 j2
  have hsz : (bytesAt m b o 16).size = 16 := by
    simp only [bytesAt, blockOf_eq hb, Array.size_extract]
    omega
  have hg : ∀ k n : Nat, k + n ≤ 16 → (bytesAt m b o 16).extract k (k + n) =
      blk.data.extract (o + k).toNat ((o + k).toNat + n) := fun k n hk => by
    simp only [bytesAt, blockOf_eq hb]
    rw [extract_extract16 _ _ _ _ hk]
    congr 1 <;> omega
  have hp : Agg.get Ptr ⟨bytesAt m b o 16⟩ 0 = .ok q := by
    unfold Agg.get
    rw [size_ptr]
    exact (congrArg CVal.decode (hg 0 8 (by omega))).trans k2
  have hl : Agg.get U64 ⟨bytesAt m b o 16⟩ 8 = .ok (UInt.ofNat 64 s.length) := by
    unfold Agg.get
    rw [size_uint]
    exact (congrArg CVal.decode (hg 8 8 (by omega))).trans j2
  refine ⟨hsz, hl, fun hne => ⟨hsz, q, hp, hl, ?_⟩⟩
  rcases hbuf with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd (congrArg List.length h) hne
  · exact h

/-- The struct after a function that made a tag list. -/
theorem IcyAt.new_tags {i : Nat} {qh qp r : Ptr} {v : Icy} {y : Option rmpv_stream.tags.MpTags}
    (h : IcyAt m i qh qp v) (hN : Tags.NewTags m r y m') : IcyAt m' i qh qp v := by
  refine h.same fun j hj => ?_
  cases y with
  | none =>
    obtain ⟨-, hU⟩ := hN
    rw [hU.2.1 j hj, Array.getElem?_eq_getElem hj]
  | some v' =>
    obtain ⟨t, -, ρ, -, h2, -⟩ := hN
    exact h2 j hj

/-! ## Past a store to a member -/

section
variable {i : Nat} {o : Int} {k : Nat}

/-- A block that a store to another one left. -/
theorem wrote_other (hU : UnchangedIn m m' [(.obj i o, k)]) {j : Nat} (hj : j < m.blocks.size)
    (hij : j ≠ i) : m'.blocks[j]? = m.blocks[j]? := by
  obtain ⟨blk, hb, he, hs, hd⟩ := hU.2.1 j hj
  have hdata : blk.data = m.blocks[j].data := by
    refine Array.ext_getElem? fun n => hd n fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact .inl hij
  rw [hb, Array.getElem?_eq_getElem hj, ← he, ← hdata]

theorem wrote_statics {init : Achates.M Unit} (hU : UnchangedIn m m' [(.obj i o, k)])
    (h : StaticsReady init m) (hi : NotStatic init (.obj i 0)) : StaticsReady init m' := by
  obtain ⟨m0, h0, hs, he⟩ := h
  refine ⟨m0, h0, Nat.le_trans hs hU.1, fun j hj => ?_⟩
  have := hi m0 h0 i 0 rfl
  rw [wrote_other hU (by omega) (by omega)]
  exact he j hj

theorem wrote_parents (hU : UnchangedIn m m' [(.obj i o, k)]) (h : ParentsIn m) : ParentsIn m' := by
  intro j hlt hl p hp
  by_cases hj : j < m.blocks.size
  · obtain ⟨blk, hb', he, -⟩ := hU.2.1 j hj
    rw [(Array.getElem?_eq_some_iff.mp hb').2] at hl hp
    refine Nat.lt_of_lt_of_le (h j hj ?_ p ?_) hU.1
    · rw [← he]
      exact hl
    · rw [← he]
      exact hp
  · have := hU.2.2 j hlt (by omega)
    rw [hl] at this
    cases this

theorem wrote_field {α : Type} [CVal α] {b : Nat} {n : Int} {x : α}
    (hU : UnchangedIn m m' [(.obj i o, k)]) (hb : b ≠ i) (h : FieldIs m (.obj b 0) n α x) :
    FieldIs m' (.obj b 0) n α x := by
  refine (PastIn.of_unchangedIn hU b).fieldIs (fun r hr => ?_) h
  rw [List.mem_singleton.mp hr]
  exact .inl hb

end

end Equiv
