import Equiv.Chain
import Equiv.Spell
import Equiv.TaLoop
import Equiv.SimFrame
/-!
# A function that writes a caller's struct and grows buffers it holds

`TaGrown` (`Equiv/TaBuf.lean`) says what a call leaves that appends to one
`struct bstr`. A function that also stores other members of the struct, or
appends to more than one buffer of it, or does so from its locals, leaves
more: `HeldAt m n rs qs M` is the memory `M` inside such a function called at
`m`, with `n` locals, where `rs` are the regions of the caller's blocks it
may write and `qs` the buffers it may grow. With `n = 0` it is what the
function leaves.

* `PastIn rs b M M'`: a step from `M` to `M'` kept the block `b` but for the
  bytes of `rs` (and who its parent is). Each fact about bytes of the block
  apart from `rs` holds after it (`PastIn.region`, `PastIn.fieldIs`).
* `HeldAt.write`, `HeldAt.grow`, `HeldAt.pop`: a step that stores or calls a
  function that does, an append, the end of the locals.
-/
namespace Equiv
open Achates

/-- `b'` is the block `b` at index `i`, but for the bytes of `rs`, and for
its parent. -/
structure BlockIn (rs : List (Ptr × Nat)) (i : Nat) (b b' : Block) : Prop where
  live : b'.live = b.live
  readonly : b'.readonly = b.readonly
  align : b'.align = b.align
  kind : b'.kind = b.kind
  dtor : b'.dtor = b.dtor
  size : b'.data.size = b.data.size
  data : ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → b'.data[j]? = b.data[j]?

/-- A step from `M` to `M'` kept the block `i`, but for the bytes of `rs`. -/
def PastIn (rs : List (Ptr × Nat)) (i : Nat) (M M' : Mem) : Prop :=
  ∀ b, M.blocks[i]? = some b → ∃ b', M'.blocks[i]? = some b' ∧ BlockIn rs i b b'

theorem BlockIn.refl (rs : List (Ptr × Nat)) (i : Nat) (b : Block) : BlockIn rs i b b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- Regions `rs'` that touch no byte of the block `i` that `rs` does not. -/
def Within (i : Nat) (rs' rs : List (Ptr × Nat)) : Prop :=
  ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → ∀ r ∈ rs', ApartAt (.obj i j) 1 r.1 r.2

theorem Within.refl (i : Nat) (rs : List (Ptr × Nat)) : Within i rs rs := fun _ h => h

theorem BlockIn.trans {rs rs' : List (Ptr × Nat)} {i : Nat} {b b1 b2 : Block}
    (h : BlockIn rs i b b1) (h' : BlockIn rs' i b1 b2) (hw : Within i rs' rs) : BlockIn rs i b b2 :=
  ⟨h'.live.trans h.live, h'.readonly.trans h.readonly, h'.align.trans h.align,
    h'.kind.trans h.kind, h'.dtor.trans h.dtor, h'.size.trans h.size,
    fun j hj => (h'.data j (hw j hj)).trans (h.data j hj)⟩

theorem PastIn.trans {rs : List (Ptr × Nat)} {i : Nat} {M M1 M2 : Mem} (h : PastIn rs i M M1)
    (h' : PastIn rs i M1 M2) : PastIn rs i M M2 := by
  intro b hb
  obtain ⟨b1, hb1, h1⟩ := h b hb
  obtain ⟨b2, hb2, h2⟩ := h' b1 hb1
  exact ⟨b2, hb2, h1.trans h2 (Within.refl i rs)⟩

theorem PastIn.of_eq {rs : List (Ptr × Nat)} {i : Nat} {M M' : Mem}
    (h : M'.blocks[i]? = M.blocks[i]?) : PastIn rs i M M' :=
  fun b hb => ⟨b, h.trans hb, .refl ..⟩

theorem PastIn.of_unchangedIn {rs : List (Ptr × Nat)} {M M' : Mem} (h : UnchangedIn M M' rs)
    (i : Nat) : PastIn rs i M M' := by
  intro b hb
  obtain ⟨b', hb', he, hs, hd⟩ := unchangedIn_some h hb
  refine ⟨b', hb', ?_, ?_, ?_, ?_, ?_, hs, hd⟩ <;> · rw [← he]

theorem PastIn.of_taGrown {M M' : Mem} {p q : Ptr} (h : TaGrown M M' p q) {i : Nat}
    (hq : parentOf q ≠ some i) : PastIn [(p, 16)] i M M' := by
  intro b hb
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, -⟩ := h.2.1 i hlt hq
  exact ⟨b', hb', h1, h2, h3, h4, h5, h6, fun j hj => h7 j (hj _ (.head _))⟩

section
variable {rs : List (Ptr × Nat)} {M M' M0 : Mem} {b : Nat}

theorem PastIn.accessOk (hu : PastIn rs b M M') {off : Int} {n al : Nat} {w : Bool}
    (h : AccessOk M b off n al w) : AccessOk M' b off n al w := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', hin⟩ := hu blk hb
    simp only [hb', hin.live, hin.readonly, hin.align, hin.size]; exact h
  · exact h.elim

theorem PastIn.addOk (hu : PastIn rs b M M') {off : Int} {es : Nat} {i : Int}
    (h : AddOk M b off es i) : AddOk M' b off es i := by
  unfold AddOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', hin⟩ := hu blk hb
    simp only [hb', hin.live, hin.size]; exact h
  · exact h.elim

theorem PastIn.loadBytes (hu : PastIn rs b M M') {off : Int} {n al : Nat}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) n r.1 r.2) {bs : Array MByte}
    (h : (Mem.loadBytes (.obj b off) n al).run M = .ok (bs, M0)) :
    (Mem.loadBytes (.obj b off) n al).run M' = .ok (bs, M') := by
  rw [run_loadBytes_if] at h
  split at h
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [run_loadBytes_if, hu.accessOk hok, ↓reduceIte]
    unfold bytesAt
    unfold AccessOk at hok
    split at hok
    · rename_i blk hb
      obtain ⟨-, h0, -⟩ := hok
      obtain ⟨blk', hb', hin⟩ := hu blk hb
      rw [blockOf_eq hb, blockOf_eq hb', extract_same hin.size fun j h1 h2 =>
        hin.data j fun r hr => apartAt_byte (ha r hr) h0 h1 h2]
    · exact hok.elim
  · cases h

theorem PastIn.load {α : Type} [CVal α] (hu : PastIn rs b M M') {off : Int} {x : α}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) (CVal.size α) r.1 r.2)
    (h : (Mem.load α (.obj b off)).run M = .ok (x, M0)) :
    (Mem.load α (.obj b off)).run M' = .ok (x, M') := by
  unfold Mem.load at h ⊢
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) M with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    have hc := hu.loadBytes ha (show (Mem.loadBytes _ _ _).run M = _ from hb)
    simp only [StateT.run] at hc
    rw [hb] at h
    rw [hc]
    simp only [Except.bind, MonadLift.monadLift, liftM, monadLift] at h ⊢
    revert h
    cases CVal.decode (α := α) bs <;>
      simp (config := { contextual := true }) [StateT.lift, bind, Except.bind, pure, Except.pure]

theorem PastIn.region (hu : PastIn rs b M M') {off : Int} {bs : List Aeneas.Std.U8}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) bs.length r.1 r.2) (h : Region M (.obj b off) bs) :
    Region M' (.obj b off) bs := by
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  obtain ⟨blk', hb', hin⟩ := hu blk hb
  have he' : (off.toNat : Int) = off := Int.toNat_of_nonneg h0
  refine ⟨b, off, blk', rfl, hb', hin.live.trans hl, h0, by rw [hin.size]; exact hsz, fun i hi => ?_⟩
  rw [hin.data _ (fun r hr => apartAt_byte (ha r hr) h0 (by omega) (by omega))]
  exact hd i hi

/-- A member of the struct at the start of the block. -/
theorem PastIn.fieldIs {α : Type} [CVal α] (hu : PastIn rs b M M') {off o : Int} {x : α}
    (ha : ∀ r ∈ rs, ApartAt (.obj b (off + o)) (CVal.size α) r.1 r.2)
    (h : FieldIs M (.obj b off) o α x) : FieldIs M' (.obj b off) o α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, hok⟩ := run_add_ok_obj hq
  cases he
  refine ⟨_, s_add (hu.addOk hok), hu.load (fun r hr => ?_) hl⟩
  simpa only [Nat.cast_one, Int.mul_one] using ha r hr

/-- A talloc buffer apart from what the step wrote. -/
theorem PastIn.taBuf {q : Ptr} (hu : ∀ i, parentOf q = some i → PastIn rs i M M')
    (ha : ∀ r ∈ rs, OtherBlock q r.1) {v : List Aeneas.Std.U8} (h : TaBuf M q v) :
    TaBuf M' q v := by
  rcases h with h | ⟨⟨i, blk, rfl, hb, hl, hk, hr⟩, hv⟩
  · exact .inl h
  · have hp := hu i rfl
    obtain ⟨blk', hb', hin⟩ := hp blk hb
    refine .inr ⟨⟨i, blk', rfl, hb', hin.live.trans hl, hin.kind.trans hk, hin.readonly.trans hr⟩,
      hp.region (fun r hr => ?_) hv⟩
    have := ha r hr
    revert this
    cases r.1 with
    | obj b o =>
      intro h
      have := h _ _ _ _ rfl rfl
      simp only [ApartAt]
      exact .inl this
    | _ => simp [ApartAt]

theorem PastIn.taFits {q : Ptr} (hu : ∀ i, parentOf q = some i → PastIn rs i M M') {n : Nat}
    (hq : ∀ i, parentOf q = some i → i < M.blocks.size) (h : TaFits M q n) : TaFits M' q n := by
  rintro i blk rfl hb
  obtain ⟨blk', hb', hin⟩ := hu i rfl _ (Array.getElem?_eq_getElem (hq i rfl))
  rw [hb] at hb'
  cases hb'
  rw [hin.size]
  exact h i _ rfl (Array.getElem?_eq_getElem (hq i rfl))

end

/-! ## The memory inside such a function -/

/-- The memory `M` inside a function called at `m`, with `n` locals, that
may write the regions `rs` of its caller's blocks and grow the talloc
buffers `qs`: every block of `m` but the buffers' is in `M` as it was but
for the bytes of `rs`, and for its parent where that was one of the buffers
or no block of `m` (talloc's children follow an allocation that moves);
every live block past the locals, and the buffers', is a talloc
allocation. -/
structure HeldAt (m : Mem) (n : Nat) (rs : List (Ptr × Nat)) (qs : List Ptr) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i b, m.blocks[i]? = some b → (∀ q ∈ qs, parentOf q ≠ some i) →
    ∃ b', M.blocks[i]? = some b' ∧ BlockIn rs i b b' ∧ (b'.parent = b.parent ∨
      (b.live = true ∧ ∃ j, b.parent = some j ∧ (m.blocks.size ≤ j ∨ ∃ q ∈ qs, parentOf q = some j)))
  new : ∀ i b, M.blocks[i]? = some b →
    (m.blocks.size + n ≤ i ∨ ∃ q ∈ qs, parentOf q = some i) → b.live = true → b.kind = .talloc

section
variable {m M M' : Mem} {n : Nat} {rs rs' : List (Ptr × Nat)} {qs : List Ptr}

theorem HeldAt.past (h : HeldAt m n rs qs M) {i : Nat} (hi : ∀ q ∈ qs, parentOf q ≠ some i) :
    PastIn rs i m M := fun b hb =>
  have ⟨b', hb', hin, _⟩ := h.old i b hb hi
  ⟨b', hb', hin⟩

/-- The start: nothing written, `n` locals made. -/
theorem HeldAt.start (hs : m.blocks.size + n ≤ M.blocks.size)
    (hold : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?)
    (hnew : ∀ i b, M.blocks[i]? = some b → m.blocks.size + n ≤ i → b.live = false)
    (hq : ∀ q ∈ qs, ∀ i b, parentOf q = some i → m.blocks[i]? = some b → b.kind = .talloc)
    (hqm : ∀ q ∈ qs, ∀ i, parentOf q = some i → i < m.blocks.size) :
    HeldAt m n rs qs M := by
  refine ⟨hs, fun i b hb _ => ?_, fun i b hb hc hl => ?_⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨b, (hold i this).trans hb, .refl .., .inl rfl⟩
  · rcases hc with hc | ⟨q, hq', hi⟩
    · rw [hnew i b hb hc] at hl
      cases hl
    · exact hq q hq' i b hi ((hold i (hqm q hq' i hi)).symm.trans hb)

/-- A store, or a call that leaves its caller's memory as it is but for
regions. -/
theorem HeldAt.write (h : HeldAt m n rs qs M) (hu : UnchangedIn M M' rs')
    (hw : ∀ i, i < m.blocks.size → Within i rs' rs) : HeldAt m n rs qs M' := by
  refine ⟨Nat.le_trans h.size hu.1, fun i b hb hq => ?_, fun i b hb hc hl => ?_⟩
  · obtain ⟨b1, hb1, hin, hp⟩ := h.old i b hb hq
    obtain ⟨b2, hb2, he, hs, hd⟩ := unchangedIn_some hu hb1
    have h12 : BlockIn rs' i b1 b2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hs, hd⟩ <;> · rw [← he]
    have hpar : b2.parent = b1.parent := by rw [← he]
    rw [← hpar] at hp
    exact ⟨b2, hb2, hin.trans h12 (hw i (Array.getElem?_eq_some_iff.mp hb).1), hp⟩
  · by_cases hlt : i < M.blocks.size
    · obtain ⟨b1, hb1, he, -, -⟩ := unchangedIn_some hu (Array.getElem?_eq_getElem hlt)
      rw [hb] at hb1
      cases hb1
      have hk : b.kind = M.blocks[i].kind := by rw [← he]
      have hl' : b.live = M.blocks[i].live := by rw [← he]
      rw [hk]
      exact h.new i _ (Array.getElem?_eq_getElem hlt) hc (hl'.symm.trans hl)
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hu.2.2 i hlt' (by omega)] at hl
      cases hl

/-- An append to one of the buffers, or to one the function made since. -/
theorem HeldAt.grow (h : HeldAt m n rs qs M) {p q : Ptr} (hg : TaGrown M M' p q)
    (hq : q ∈ qs ∨ ∀ i, parentOf q = some i → m.blocks.size + n ≤ i)
    (hw : ∀ i, i < m.blocks.size → Within i [(p, 16)] rs) : HeldAt m n rs qs M' := by
  refine ⟨Nat.le_trans h.size hg.1, fun i b hb hqi => ?_, fun i b hb hc hl => ?_⟩
  · have him := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨b1, hb1, hin, hp⟩ := h.old i b hb hqi
    have hne : parentOf q ≠ some i := by
      rcases hq with hq | hq
      · exact hqi q hq
      · intro he; have := hq i he; omega
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
    obtain ⟨b2, hb2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg.2.1 i hlt hne
    refine ⟨b2, hb2, hin.trans ⟨h1, h2, h3, h4, h5, h6, fun j hj => h7 j (hj _ (.head _))⟩
      (hw i him), ?_⟩
    rcases hp with hp | hp
    · rcases h8 with h8 | ⟨hs, h8, h9⟩ | ⟨j, h8, h9, h10⟩
      · exact .inl (h8.trans hp)
      · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
        refine .inr ⟨hin.live ▸ h9, j, by rw [← hp, h8, hj], ?_⟩
        rcases hq with hq | hq
        · exact .inr ⟨q, hq, hj⟩
        · exact .inl (by have := hq j hj; omega)
      · refine .inr ⟨hin.live ▸ h10, j, hp ▸ h8, .inl ?_⟩
        have := h.size
        omega
    · exact .inr hp
  · by_cases hlt : i < M.blocks.size
    · by_cases hqi : parentOf q = some i
      · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        exact hg.2.2 i hlt' (.inr hqi) hl
      · obtain ⟨b2, hb2, h1, -, -, h4, -⟩ := hg.2.1 i hlt hqi
        rw [hb] at hb2
        cases hb2
        rw [h4]
        exact h.new i _ (Array.getElem?_eq_getElem hlt) hc (h1.symm.trans hl)
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact hg.2.2 i hlt' (.inl (by omega)) hl

/-- The end of the locals. -/
theorem HeldAt.pop (h : HeldAt m n rs qs M) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ HeldAt m 0 rs qs M' ∧
      ∀ i, (i < m.blocks.size ∨ m.blocks.size + n ≤ i) → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hsame : ∀ i, (i < m.blocks.size ∨ m.blocks.size + n ≤ i) →
      M'.blocks[i]? = M.blocks[i]? := fun i hi => by rw [hget, if_neg (by omega)]
  refine ⟨M', hrun, ⟨?_, fun i b hb hq => ?_, fun i b hb hc hl => ?_⟩, hsame⟩
  · have := h.size
    omega
  · rw [hsame i (.inl (Array.getElem?_eq_some_iff.mp hb).1)]
    exact h.old i b hb hq
  · by_cases hi : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [hget, if_pos hi] at hb
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hb; cases hb
      | some blk =>
        rw [hM] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        cases hl
    · rw [hsame i (by omega)] at hb
      refine h.new i b hb ?_ hl
      rcases hc with hc | hc
      · exact .inl (by omega)
      · exact .inr hc

end

end Equiv
