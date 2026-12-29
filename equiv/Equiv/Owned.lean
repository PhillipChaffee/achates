import Equiv.Image
import Equiv.RingSteps
import Equiv.Host
import Equiv.Chain
import Equiv.Locals
/-!
# What a call does to the allocations a caller hands it

The reads and seeks of a stream write objects that are allocations of
their own: the `struct stream`, its `priv`, its ring, and the same of each
stream it wraps. So what a call may write is a list of blocks, and that
two objects share no byte is that their blocks differ.

`Moved m m' A A' W` is the frame: from `m` to `m'`, only the blocks of `A`
changed, and the bytes `W` (a caller's buffer). `A'` lists the blocks after
the call: those of `A` still in use and those the call made. A block that
left `A` is dead, as is any other block the call made. It composes
(`Moved.trans`), and what it says of a block outside `A` is that it is the
block it was (`Moved.same`).
-/

namespace Equiv
open Achates

/-- The bytes of a memory by block and offset: the `n` at `p`. -/
def Span (p : Ptr) (n : Nat) : Nat → Nat → Prop :=
  fun i j => match p with
    | .obj b o => i = b ∧ o ≤ j ∧ (j : Int) < o + n
    | _ => False

/-- No byte. -/
def Nowhere : Nat → Nat → Prop := fun _ _ => False

/-- From `m` to `m'` a call changed no block but those of `A`, and no byte
of another block but those of `W`:

* `old`: every block of `m` that is not one of `A` is in `m'` with the
  same size, liveness and everything but its bytes, and those outside `W`
  as they were;
* `own`: each block of `A'` is one of `A` or one the call made;
* `lost`: a block of `A` that is not one of `A'` is dead;
* `fresh`: a block the call made that is not one of `A'` is dead;
* `tall`: a live block of `m'` was one in `m`, of the same kind and with the
  same talloc parent and destructor, or the call made it, with no
  destructor, and with no parent, or under a block of `A` or one it made;
* `kin`: a talloc allocation that died took its children with it. -/
structure Moved (m m' : Mem) (A A' : List Nat) (W : Nat → Nat → Prop) : Prop where
  size : m.blocks.size ≤ m'.blocks.size
  old : ∀ i (h : i < m.blocks.size), i ∉ A → ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, ¬ W i j → blk'.data[j]? = m.blocks[i].data[j]?
  own : ∀ i ∈ A', i ∈ A ∨ m.blocks.size ≤ i
  lost : ∀ i ∈ A, i ∉ A' → ∀ h : i < m'.blocks.size, m'.blocks[i].live = false
  fresh : ∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → i ∉ A' → m'.blocks[i].live = false
  tall : ∀ i (h : i < m'.blocks.size), m'.blocks[i].live = true →
    (∃ h' : i < m.blocks.size, m.blocks[i].live = true ∧ m'.blocks[i].kind = m.blocks[i].kind ∧
      m'.blocks[i].parent = m.blocks[i].parent ∧ m'.blocks[i].dtor = m.blocks[i].dtor) ∨
    (m.blocks.size ≤ i ∧ m'.blocks[i].dtor = none ∧ ∀ q, m'.blocks[i].parent = some q → q < m'.blocks.size ∧
      (q ∈ A ∨ m.blocks.size ≤ q))
  kin : ∀ i q (h : i < m.blocks.size) (hq : q < m.blocks.size), m.blocks[i].parent = some q →
    m.blocks[i].kind = .talloc → m.blocks[q].live = true → m.blocks[q].kind = .talloc →
    ∀ (h' : i < m'.blocks.size) (hq' : q < m'.blocks.size), m'.blocks[q].live = false → m'.blocks[i].live = false

variable {m m1 m' : Mem} {A A1 A' B B' : List Nat} {W W' : Nat → Nat → Prop}

theorem Moved.refl (m : Mem) (A : List Nat) (W : Nat → Nat → Prop) : Moved m m A A W where
  size := Nat.le_refl _
  old i h _ := ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩
  own i h := .inl h
  lost i h h' := absurd h h'
  fresh i h h' := absurd h (by omega)
  tall i h hl := .inl ⟨h, hl, rfl, rfl, rfl⟩
  kin i q h hq _ _ hl _ h' hq' hd := absurd hl (by simp [hd])

theorem Moved.trans (h : Moved m m1 A A1 W) (h' : Moved m1 m' A1 A' W) : Moved m m' A A' W where
  size := Nat.le_trans h.size h'.size
  old i hi hA := by
    obtain ⟨b1, h1, h2, h3, h4⟩ := h.old i hi hA
    have hi1 : i < m1.blocks.size := Nat.lt_of_lt_of_le hi h.size
    have hA1 : i ∉ A1 := fun hc => by rcases h.own i hc with h | h
                                      · exact hA h
                                      · omega
    obtain ⟨b2, h5, h6, h7, h8⟩ := h'.old i hi1 hA1
    have he : m1.blocks[i] = b1 := by
      rw [Array.getElem?_eq_getElem hi1] at h1; exact Option.some.inj h1
    rw [he] at h6 h7 h8
    refine ⟨b2, h5, ?_, h7.trans h3, fun j hj => (h8 j hj).trans (h4 j hj)⟩
    rw [← h2, ← h6]
  own i hi := by
    rcases h'.own i hi with h1 | h1
    · exact h.own i h1
    · exact .inr (Nat.le_trans h.size h1)
  lost i hi hn hlt := by
    by_cases h1 : i ∈ A1
    · exact h'.lost i h1 hn hlt
    · by_cases h2 : i < m1.blocks.size
      · have hd := h.lost i hi h1 h2
        obtain ⟨b2, h5, h6, -⟩ := h'.old i h2 h1
        have he : m'.blocks[i] = b2 := by
          rw [Array.getElem?_eq_getElem hlt] at h5; exact Option.some.inj h5
        rw [he, (block_meta h6).1, hd]
      · exact h'.fresh i hlt (by omega) hn
  fresh i hlt hs hn := by
    by_cases h2 : i < m1.blocks.size
    · by_cases h1 : i ∈ A1
      · exact h'.lost i h1 hn hlt
      · have hd := h.fresh i h2 hs h1
        obtain ⟨b2, h5, h6, -⟩ := h'.old i h2 h1
        have he : m'.blocks[i] = b2 := by
          rw [Array.getElem?_eq_getElem hlt] at h5; exact Option.some.inj h5
        rw [he, (block_meta h6).1, hd]
    · exact h'.fresh i hlt (by omega) hn
  tall i hlt hl := by
    rcases h'.tall i hlt hl with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h5, h2⟩
    · rcases h.tall i h1 h2 with ⟨g1, g2, g3, g4, g5⟩ | ⟨g1, g5, g2⟩
      · exact .inl ⟨g1, g2, h3.trans g3, h4.trans g4, h5.trans g5⟩
      · exact .inr ⟨g1, h5.trans g5, fun q hq => (g2 q (h4 ▸ hq)).imp (fun h => Nat.lt_of_lt_of_le h h'.size) id⟩
    · refine .inr ⟨Nat.le_trans h.size h1, h5, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      refine ⟨h3, ?_⟩
      rcases h4 with h4 | h4
      · exact h.own q h4
      · exact .inr (Nat.le_trans h.size h4)
  kin i q hi hq hp hki hl hk hi' hq' hd := by
    have hi1 := Nat.lt_of_lt_of_le hi h.size
    have hq1 := Nat.lt_of_lt_of_le hq h.size
    by_contra hc
    have hc : m'.blocks[i].live = true := by simpa using hc
    rcases h'.tall i hi' hc with ⟨_, g2, _, g4, _⟩ | ⟨g1, _⟩
    swap
    · omega
    rcases h.tall i hi1 g2 with ⟨_, k2, k3, k4, _⟩ | ⟨k1, _⟩
    swap
    · omega
    by_cases hq2 : m1.blocks[q].live = true
    · rcases h.tall q hq1 hq2 with ⟨_, _, j3, _⟩ | ⟨j1, _⟩
      swap
      · omega
      have := h'.kin i q hi1 hq1 (k4.trans hp) (k3.trans hki) hq2 (j3.trans hk) hi' hq' hd
      rw [hc] at this
      cases this
    · have := h.kin i q hi hq hp hki hl hk hi1 hq1 (by simpa using hq2)
      rw [g2] at this
      cases this

/-- The same call seen by a caller that owns more, or whose own blocks hold
the bytes of `W`. -/
theorem Moved.widen (h : Moved m m' A A' W) (hA : ∀ i ∈ A, i ∈ B) (hA' : ∀ i ∈ A', i ∈ B')
    (hB : ∀ i ∈ B', i ∈ A' ∨ i ∈ B) (hl : ∀ i ∈ B, i ∉ B' → i ∈ A)
    (hW : ∀ i j, W i j → i ∈ B ∨ W' i j) : Moved m m' B B' W' where
  size := h.size
  old i hi hn := by
    obtain ⟨b, h1, h2, h3, h4⟩ := h.old i hi (fun hc => hn (hA i hc))
    exact ⟨b, h1, h2, h3, fun j hj => h4 j fun hw => (hW i j hw).elim hn hj⟩
  own i hi := by
    rcases hB i hi with h1 | h1
    · exact (h.own i h1).imp (hA i) id
    · exact .inl h1
  lost i hi hn := h.lost i (hl i hi hn) (fun hc => hn (hA' i hc))
  fresh i hi hs hn := h.fresh i hi hs (fun hc => hn (hA' i hc))
  tall i hi hv := by
    rcases h.tall i hi hv with h1 | ⟨h1, h3, h2⟩
    · exact .inl h1
    · exact .inr ⟨h1, h3, fun q hq => (h2 q hq).imp id fun h4 => h4.imp (hA q) id⟩
  kin := h.kin

/-- An object of a function is one until it dies. -/
theorem Moved.stack (h : Moved m m' A A' W) {i : Nat} (hi : i < m.blocks.size)
    (hk : m.blocks[i].live = true → m.blocks[i].kind = .stack) (hi' : i < m'.blocks.size)
    (hl : m'.blocks[i].live = true) : m'.blocks[i].kind = .stack := by
  rcases h.tall i hi' hl with ⟨_, g2, g3, _⟩ | ⟨g1, _⟩
  · exact g3.trans (hk g2)
  · omega

theorem Moved.lt (h : Moved m m' A A' W) {i : Nat} (hi : i < m.blocks.size) : i < m'.blocks.size :=
  Nat.lt_of_lt_of_le hi h.size

/-- A block the caller did not hand over, and that holds none of the bytes
`W`, is the block it was. -/
theorem Moved.same (h : Moved m m' A A' W) {i : Nat} (hi : i < m.blocks.size) (hA : i ∉ A)
    (hW : ∀ j, ¬ W i j) : m'.blocks[i]? = m.blocks[i]? := by
  obtain ⟨b, h1, h2, h3, h4⟩ := h.old i hi hA
  rw [h1, Array.getElem?_eq_getElem hi]
  congr 1
  rw [← h2]
  have : b.data = m.blocks[i].data := by
    apply Array.ext_getElem?
    intro j
    exact h4 j (hW j)
  rw [← this]

theorem moved_unchangedIn {b : Nat} {o : Int} {n : Nat} (h : UnchangedIn m m' [(.obj b o, n)])
    (A : List Nat) (hA : ∀ i ∈ A, i < m.blocks.size) (hb : b ∉ A) :
    Moved m m' A A (Span (.obj b o) n) := by
  have hold : ∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
      { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
      blk'.data.size = m.blocks[i].data.size ∧
      ∀ j : Nat, ¬ Span (.obj b o) n i j → blk'.data[j]? = m.blocks[i].data[j]? := by
    intro i hi
    obtain ⟨blk', h1, h2, h3, h4⟩ := h.2.1 i hi
    refine ⟨blk', h1, h2, h3, fun j hj => h4 j ?_⟩
    simp only [List.mem_singleton, forall_eq, ApartAt]
    by_cases hib : i = b
    · right
      by_cases ho : o ≤ j
      · right
        by_contra hc
        exact hj ⟨hib, ho, by omega⟩
      · left; push_cast; omega
    · exact .inl hib
  refine ⟨h.1, fun i hi _ => hold i hi, fun i hi => .inl hi, fun i hi hn => absurd hi hn,
    fun i hi hs _ => h.2.2 i hi hs, fun i hi hl => ?_, fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  swap
  · obtain ⟨blk', h1, h2, -⟩ := hold q hq
    rw [Array.getElem?_eq_getElem hq'] at h1
    have := (block_meta h2).1
    rw [← Option.some.inj h1, hd, hl] at this
    cases this
  by_cases hlt : i < m.blocks.size
  · obtain ⟨blk', h1, h2, -⟩ := hold i hlt
    have he : m'.blocks[i] = blk' := by
      rw [Array.getElem?_eq_getElem hi] at h1; exact Option.some.inj h1
    have hm := block_meta h2
    rw [he] at hl ⊢
    exact .inl ⟨hlt, hm.1 ▸ hl, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · rw [h.2.2 i hi (by omega)] at hl; cases hl

theorem moved_unchanged (h : Unchanged m m') (A : List Nat) (W : Nat → Nat → Prop) :
    Moved m m' A A W := by
  refine ⟨h.1, fun i hi _ => ⟨m.blocks[i], h.2.1 i hi, rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => .inl hi, fun i hi hn => absurd hi hn, fun i hi hs _ => h.2.2 i hi hs,
    fun i hi hl => ?_, fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  swap
  · have h1 := h.2.1 q hq
    rw [Array.getElem?_eq_getElem hq'] at h1
    rw [Option.some.inj h1, hl] at hd
    cases hd
  by_cases hlt : i < m.blocks.size
  · have h1 := h.2.1 i hlt
    rw [Array.getElem?_eq_getElem hi] at h1
    have h2 := Option.some.inj h1
    rw [h2] at hl ⊢
    exact .inl ⟨hlt, hl, rfl, rfl, rfl⟩
  · rw [h.2.2 i hi (by omega)] at hl; cases hl

/-- A write to a block of `A`. -/
theorem moved_wr {b : Nat} (hb : b ∈ A) (o : Int) (bs : Array MByte) (W : Nat → Nat → Prop) :
    Moved m (wr m b o bs) A A W := by
  have hget : ∀ i (h : i < m.blocks.size) (h' : i < (wr m b o bs).blocks.size),
      { (wr m b o bs).blocks[i] with data := m.blocks[i].data } = m.blocks[i] := by
    intro i h h'
    have h1 := wr_getElem? m b o bs i
    rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem h'] at h1
    split at h1
    · simp only [Option.map_some, Option.some.injEq] at h1; rw [h1]
    · rw [Option.some.inj h1]
  refine ⟨by rw [wr_size], fun i hi hn => ?_, fun i hi => .inl hi, fun i hi hn => absurd hi hn,
    fun i hi hs => absurd hi (by rw [wr_size]; omega), fun i hi hl => ?_, fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  · refine ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩
    rw [wr_getElem?, if_neg (by rintro ⟨-, rfl⟩; exact hn hb), Array.getElem?_eq_getElem hi]
  · have hi' : i < m.blocks.size := by rwa [wr_size] at hi
    have hm := block_meta (hget i hi' hi)
    exact .inl ⟨hi', hm.1 ▸ hl, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · have := (block_meta (hget q hq hq')).1
    rw [hd, hl] at this
    cases this

/-- A write of `bs` inside the bytes `W`. -/
theorem moved_wr_at {b : Nat} (A : List Nat) (o : Int) (bs : Array MByte) {W : Nat → Nat → Prop}
    (hW : ∀ j : Nat, o ≤ j → (j : Int) < o + bs.size → W b j) : Moved m (wr m b o bs) A A W := by
  by_cases h0 : 0 ≤ o
  swap
  · have : wr m b o bs = m := by simp [wr, h0]
    rw [this]; exact Moved.refl _ _ _
  refine ⟨by rw [wr_size], fun i hi hn => ?_, fun i hi => .inl hi, fun i hi hn => absurd hi hn,
    fun i hi hs => absurd hi (by rw [wr_size]; omega), ?_, (moved_wr (m := m) (A := [b]) (by simp) o bs W).kin⟩
  · rw [wr_getElem?, Array.getElem?_eq_getElem hi]
    split
    · rename_i h
      obtain ⟨-, rfl⟩ := h
      refine ⟨_, rfl, rfl, Loop.size_write _ _ _, fun j hj => ?_⟩
      have h1 : ¬ (o.toNat ≤ j ∧ j < o.toNat + bs.size) := fun h => hj (hW j (by omega) (by omega))
      rw [Loop.write_get, if_neg (by omega)]
    · exact ⟨_, rfl, rfl, rfl, fun _ _ => rfl⟩
  · intro i hi hl
    rcases (moved_wr (m := m) (A := [b]) (by simp) o bs W).tall i hi hl with h | ⟨g1, -⟩
    · exact .inl h
    · exact absurd hi (by rw [wr_size]; omega)

/-! ## What outlives a call -/

/-- `ta_free` of a block the caller did not hand over still frees it alone. -/
theorem Moved.taLeaf (h : Moved m m' A A' W) {b : Nat} (hb : b < m.blocks.size) (hA : b ∉ A)
    (ht : TaLeaf m b) : TaLeaf m' b := by
  obtain ⟨blk', h1, h2, -⟩ := h.old b hb hA
  have hm := block_meta h2
  refine ⟨?_, ?_, fun i hi hl hk q hq => ?_⟩
  · rw [blockOf_eq h1, hm.2.1, ← ht.1, blockOf_eq (Array.getElem?_eq_getElem hb)]
  · rw [blockOf_eq h1, hm.2.2.2, ← ht.2.1, blockOf_eq (Array.getElem?_eq_getElem hb)]
  · rcases h.tall i hi hl with ⟨g1, g2, g3, g4, -⟩ | ⟨g1, -, g2⟩
    · have := ht.2.2 i g1 g2 (g3 ▸ hk) q (g4 ▸ hq)
      exact ⟨h.lt this.1, this.2⟩
    · obtain ⟨g3, g4⟩ := g2 q hq
      refine ⟨g3, ?_⟩
      rintro rfl
      exact g4.elim hA (by omega)

/-- A ring the caller did not hand over is the ring it was. -/
theorem Moved.ringAt (h : Moved m m' A A' W) {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (hA : b ∉ A) (hW : ∀ j, ¬ W b j) (hr : RingAt m b s n k) : RingAt m' b s n k := by
  have hb := ringAt_lt hr
  have hs := h.same hb hA hW
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨?_, ?_, h3, h4, h.taLeaf hb hA h5⟩
  · obtain ⟨b', off, blk, he, hbk, hl, h0, hsz, hd⟩ := h1
    cases he
    exact ⟨_, _, blk, rfl, hs.trans hbk, hl, h0, hsz, hd⟩
  · unfold blockOf; rw [hs]; exact h2

theorem Moved.region (h : Moved m m' A A' W) {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (hA : b ∉ A) (hW : ∀ j, ¬ W b j) (hr : Region m (.obj b o) s) : Region m' (.obj b o) s := by
  obtain ⟨b', off, blk, he, hbk, hr⟩ := hr
  cases he
  exact ⟨_, _, blk, rfl, (h.same (Array.getElem?_eq_some_iff.mp hbk).1 hA hW).trans hbk, hr⟩

theorem Moved.region_at (h : Moved m m' A A' W) {p : Ptr} {s : List Aeneas.Std.U8}
    (hA : ∀ b o, p = .obj b o → b ∉ A ∧ ∀ j, ¬ W b j) (hr : Region m p s) : Region m' p s := by
  obtain ⟨b, o, blk, rfl, h2⟩ := id hr
  exact h.region (hA b o rfl).1 (hA b o rfl).2 hr

end Equiv

/-! ## Members of a struct through a write -/

namespace Equiv
open Achates

/-- The block `b` is a struct of `n` bytes in a talloc allocation of its
own: live, writable, and aligned as talloc aligns. -/
def StructAt (m : Mem) (b n : Nat) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.data.size = n ∧ blk.align = 16 ∧
    blk.readonly = false ∧ blk.kind = .talloc

theorem StructAt.lt {m : Mem} {b n : Nat} (h : StructAt m b n) : b < m.blocks.size := by
  obtain ⟨blk, h, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem StructAt.same {m m' : Mem} {b n : Nat} (hs : m'.blocks[b]? = m.blocks[b]?)
    (h : StructAt m b n) : StructAt m' b n := by
  obtain ⟨blk, h, h'⟩ := h
  exact ⟨blk, hs.trans h, h'⟩

theorem StructAt.wr {m : Mem} {b n : Nat} (h : StructAt m b n) (o : Int) (bs : Array MByte) :
    StructAt (wr m b o bs) b n := by
  obtain ⟨blk, h, h1, h2, h3⟩ := h
  by_cases h0 : 0 ≤ o
  · refine ⟨{ blk with data := write blk.data o.toNat bs }, ?_, h1, ?_, h3⟩
    · rw [wr_getElem?, if_pos ⟨h0, rfl⟩, h]; rfl
    · simp only [Loop.size_write]; exact h2
  · exact ⟨blk, by rw [wr_getElem?, if_neg (fun h => h0 h.1), h], h1, h2, h3⟩

theorem StructAt.parent {m : Mem} {b n : Nat} (h : StructAt m b n) : TallocParent m (.obj b 0) := by
  obtain ⟨blk, h, h1, -, -, -, h2⟩ := h
  exact .inr ⟨b, blk, rfl, h, h1, h2⟩

/-- The address of a member. -/
theorem StructAt.add {m : Mem} {b n : Nat} (h : StructAt m b n) (k : Int)
    (hk : 0 ≤ k ∧ k ≤ n) : (Ptr.add (.obj b 0) 1 k).run m = .ok (.obj b k, m) := by
  obtain ⟨blk, h, h1, h2, -⟩ := h
  have := run_add (off := 0) (es := 1) (i := k) h h1 (by omega) (by omega)
  simpa using this

/-- An access to a member, for a value of `k` bytes. -/
theorem StructAt.access {m : Mem} {b n : Nat} (h : StructAt m b n) {o : Int} {k al : Nat} {w : Bool}
    (hk : 0 ≤ o ∧ o + k ≤ n) (ha : o.toNat % al = 0 ∧ 16 % al = 0) : AccessOk m b o k al w := by
  obtain ⟨blk, h, h1, h2, h3, h4, -⟩ := h
  unfold AccessOk
  simp only [h]
  exact ⟨h1, hk.1, by omega, fun _ => h4, .inr ⟨ha.1, by rw [h3]; exact ha.2⟩⟩

theorem FieldIs.load {α : Type} [CVal α] {m : Mem} {b : Nat} {k : Int} {x : α}
    (h : FieldIs m (.obj b 0) k α x) : (Mem.load α (.obj b k)).run m = .ok (x, m) := by
  have := ((Equiv.fieldIs_obj_iff m b 0 k x).mp h).2
  simpa using this

theorem FieldIs.wr_apart {α : Type} [CVal α] {m : Mem} {b : Nat} {k o : Int} {x : α}
    {bs : Array MByte} (h : FieldIs m (.obj b 0) k α x)
    (ha : k + CVal.size α ≤ o ∨ o + bs.size ≤ k) : FieldIs (wr m b o bs) (.obj b 0) k α x := by
  obtain ⟨h1, h2⟩ := (Equiv.fieldIs_obj_iff m b 0 k x).mp h
  refine (Equiv.fieldIs_obj_iff _ b 0 k x).mpr ⟨(addOk_wr ..).mpr h1, ?_⟩
  rw [run_load_wr_apart _ _ _ _ _ _ (.inr (by simpa using ha)), h2]
  rfl

theorem BitsAre.wr_apart {m : Mem} {b : Nat} {k o : Int} {sh w n : Nat}
    {bs : Array MByte} (h : BitsAre m (.obj b 0) k sh w n)
    (ha : k + Mem.bitBytes sh w ≤ o ∨ o + bs.size ≤ k) :
    BitsAre (wr m b o bs) (.obj b 0) k sh w n := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, -⟩ := run_add_ok_obj hq
  cases he
  refine ⟨_, by rw [run_add_wr, hq]; rfl, ?_⟩
  rw [run_loadBits_wr_apart _ _ _ _ _ _ _ _ (.inr (by simpa using ha)), hl]
  rfl

/-- A store of a member's value, and what the member holds after it. -/
theorem StructAt.store {α : Type} [CVal α] {m : Mem} {b n : Nat} (h : StructAt m b n) {k : Int}
    (x : α) (hn : CVal.noBytes x = none) (hsz : (CVal.encode x).size = CVal.size α)
    (hdec : CVal.decode (α := α) (CVal.encode x) = .ok x)
    (hk : 0 ≤ k ∧ k + CVal.size α ≤ n) (ha : k.toNat % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    (Mem.store (.obj b k) x).run m = .ok ((), Equiv.wr m b k (CVal.encode x)) ∧
      FieldIs (Equiv.wr m b k (CVal.encode x)) (.obj b 0) k α x := by
  have hacc : AccessOk m b k (CVal.encode x).size (CVal.align α) true := h.access (by rw [hsz]; exact hk) ha
  refine ⟨by rw [run_store_if _ _ _ _ hn, if_pos hacc], ?_⟩
  refine ⟨.obj b k, (h.wr _ _).add k ⟨hk.1, by omega⟩, run_load_wr_encode m b k x hacc hsz hdec⟩

end Equiv
