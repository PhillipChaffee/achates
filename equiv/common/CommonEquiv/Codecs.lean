import CommonEquiv.TagsReplace
import Equiv.TreeGrow
import Equiv.Fill
import Equiv.SimListed

/-!
# A list of decoders

`struct mp_decoder_list` is an array of entries and a count. An entry is
three strings, the last of which may be NULL.

* `Reads`: what a function that only reads a list may rely on. Its strings
  are in the blocks `S`.
* `ListAt`: a list that a function may add to. The struct and the array are
  talloc allocations, the array is under the struct, and no string is in
  either.
* `Added`: the list after entries were added (`MP_TARRAY_APPEND`): the
  strings that were there stay where they are, the array may have moved, and
  every allocation made since is under the struct.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonCodecs

abbrev Text := Aeneas.Std.Slice Aeneas.Std.U8
abbrev Entry := rmpv_common.codecs.MpDecoderEntry
abbrev Decoders := rmpv_common.codecs.MpDecoderList

/-- The string `x` is at `p`, in one of the blocks `S`. -/
def TextIn (S : Nat → Prop) (M : Mem) (p : Ptr) (x : Text) : Prop :=
  ∃ c o, p = .obj c o ∧ S c ∧ IsCStr M p x

/-- A string or NULL. -/
def MaybeIn (S : Nat → Prop) (M : Mem) (p : Ptr) : Option Text → Prop
  | none => p = .null
  | some x => TextIn S M p x

/-- The port's strings as it hands them on. -/
abbrev view (x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Text := Aeneas.Std.alloc.vec.Vec.deref x

/-- The `struct mp_decoder_entry` at `p` is the port's `e`. -/
def EntryAt (S : Nat → Prop) (M : Mem) (p : Ptr) (e : Entry) : Prop :=
  ∃ p1 p2 p3, FieldIs M p 0 Ptr p1 ∧ FieldIs M p 8 Ptr p2 ∧ FieldIs M p 16 Ptr p3 ∧
    TextIn S M p1 (view e.codec) ∧ TextIn S M p2 (view e.decoder) ∧ MaybeIn S M p3 (e.desc.map view)

/-- A string of the caller's or NULL. -/
def MaybeStr (m : Mem) (p : Ptr) (x : Option Text) : Prop := (x = none ∧ p = .null) ∨ ∃ y, x = some y ∧ IsCStr m p y

/-- An entry of the caller's or NULL. Its strings may lie anywhere. -/
def MaybeEntry (m : Mem) (p : Ptr) (x : Option Entry) : Prop :=
  (x = none ∧ p = .null) ∨ ∃ e, x = some e ∧ EntryAt (fun _ => True) m p e

/-- Each string of the entry is shorter than 1 MiB. -/
def Short (e : Entry) : Prop :=
  (view e.codec).length < allocBound ∧ (view e.decoder).length < allocBound ∧ ∀ y, e.desc.map view = some y → y.length < allocBound

/-- The list in block `t`, whose array is at `q`, as a function reads it. -/
structure Reads (S : Nat → Prop) (M : Mem) (t : Nat) (q : Ptr) (n : I32) (v : Decoders) : Prop where
  items : FieldIs M (.obj t 0) 0 Ptr q
  num : FieldIs M (.obj t 0) 8 I32 n
  count : SInt.toInt n = (v.entries.val.length : Int)
  entry : ∀ i (h : i < v.entries.val.length), ∃ a, q = .obj a 0 ∧
    EntryAt S M (.obj a ((24 * i : Nat) : Int)) v.entries.val[i]

/-- The array of a list: none, or a block of its own with room for every
entry. -/
def ArrayAt (S : Nat → Prop) (M : Mem) (t : Nat) (q : Ptr) (k : Nat) : Prop :=
  (q = .null ∧ k = 0) ∨ ∃ a, q = .obj a 0 ∧ a ≠ t ∧ ¬ S a ∧ Own M a ∧ 24 * k ≤ (blockOf M a).data.size ∧
    (blockOf M a).parent = some t ∧
    ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true → blk.parent ≠ some a

/-- The list in block `t` as a function that adds to it needs it. -/
structure ListAt (S : Nat → Prop) (M : Mem) (t : Nat) (q : Ptr) (n : I32) (v : Decoders) : Prop where
  reads : Reads S M t q n v
  own : Own M t
  room : 16 ≤ (blockOf M t).data.size
  apart : ¬ S t
  inside : ∀ i, S i → i < M.blocks.size
  arr : ArrayAt S M t q v.entries.val.length

/-- A list that is read, in block `t2` with its array at `q2` and its strings
in the blocks `S2`, shares no block with the struct `t` and the array `q` of
the one that grows. -/
structure Apart (m : Mem) (t : Nat) (q : Ptr) (S2 : Nat → Prop) (t2 : Nat) (q2 : Ptr) : Prop where
  struct : t2 ≠ t ∧ q ≠ .obj t2 0
  array : ∀ a, q2 = .obj a 0 → a < m.blocks.size ∧ a ≠ t ∧ q ≠ .obj a 0
  strings : ∀ i, S2 i → i < m.blocks.size ∧ i ≠ t ∧ q ≠ .obj i 0

/-- What a function that adds to the list may have done since `m`, in
the block `t` and the array `q`. -/
structure Since (m : Mem) (t : Nat) (q : Ptr) (M : Mem) : Prop where
  size : m.blocks.size ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → i ≠ t → q ≠ .obj i 0 → M.blocks[i]? = m.blocks[i]?
  under : (blockOf M t).parent = (blockOf m t).parent
  kids : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.live = true →
    blk.parent = some t
  moved : ∀ (a : Nat) (blk : Block), q = .obj a 0 → M.blocks[a]? = some blk → blk.live = true → blk.parent = some t
  parents : ParentsIn M

/-- The array `q'` is a block made since `m`, and the block of `q` has ended. -/
def New (m : Mem) (q : Ptr) (M : Mem) (q' : Ptr) : Prop :=
  (∀ a, q' = .obj a 0 → m.blocks.size ≤ a) ∧ ∀ a, q = .obj a 0 → (blockOf M a).live = false

/-- `M` is `m` with the list in block `t` being `v` now. The array is where
it was, or it is a new block and the old one has ended. -/
def Added (m : Mem) (t : Nat) (q : Ptr) (S : Nat → Prop) (v : Decoders) (M : Mem) : Prop :=
  ∃ S' q' n', ListAt S' M t q' n' v ∧ Since m t q M ∧
    (∀ i, S' i → S i ∨ m.blocks.size ≤ i) ∧ (q' = q ∨ New m q M q')

section
variable {S S' : Nat → Prop} {m M M' : Mem} {t : Nat} {q p : Ptr} {n : I32} {v : Decoders} {e : Entry}

theorem TextIn.keep {x : Text} (h : TextIn S M p x) (hM : ∀ i, S i → M'.blocks[i]? = M.blocks[i]?)
    (hS : ∀ i, S i → S' i) : TextIn S' M' p x := by
  obtain ⟨c, o, rfl, h1, h2⟩ := h
  exact ⟨c, o, rfl, hS c h1, region_frame_at h2 fun _ => hM c h1⟩

theorem MaybeIn.keep {x : Option Text} (h : MaybeIn S M p x) (hM : ∀ i, S i → M'.blocks[i]? = M.blocks[i]?)
    (hS : ∀ i, S i → S' i) : MaybeIn S' M' p x := by
  cases x with
  | none => exact h
  | some x => exact TextIn.keep h hM hS

/-- An entry whose strings stay, with its fields where they are now. -/
theorem EntryAt.keep {p' : Ptr} (h : EntryAt S M p e) (hM : ∀ i, S i → M'.blocks[i]? = M.blocks[i]?)
    (hS : ∀ i, S i → S' i) (hf : ∀ k, k ≤ 16 → k % 8 = 0 → ∀ x, FieldIs M p ((k : Nat) : Int) Ptr x → FieldIs M' p' ((k : Nat) : Int) Ptr x) :
    EntryAt S' M' p' e := by
  obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨p1, p2, p3, hf 0 (by omega) rfl _ h1, hf 8 (by omega) rfl _ h2, hf 16 (by omega) rfl _ h3, h4.keep hM hS,
    h5.keep hM hS, h6.keep hM hS⟩

/-- A list that is read through steps that keep every block of it. -/
theorem Reads.keep (h : Reads S M t q n v) (ht : M'.blocks[t]? = M.blocks[t]?)
    (hq : ∀ a, q = .obj a 0 → M'.blocks[a]? = M.blocks[a]?) (hM : ∀ i, S i → M'.blocks[i]? = M.blocks[i]?) :
    Reads S M' t q n v := by
  refine ⟨Tree.fieldIs_local ht h.items, Tree.fieldIs_local ht h.num, h.count, fun i hi => ?_⟩
  obtain ⟨a, ha, he⟩ := h.entry i hi
  exact ⟨a, ha, he.keep hM (fun _ h => h) fun k _ _ x hx => Tree.fieldIs_local (hq a ha) hx⟩

theorem ListAt.ne (h : ListAt S M t q n v) {a : Nat} (ha : q = .obj a 0) : a ≠ t ∧ ¬ S a ∧ Own M a := by
  rcases h.arr with ⟨h1, -⟩ | ⟨b, h1, h2, h3, h4, -⟩
  · rw [h1] at ha; cases ha
  · rw [h1] at ha; cases ha; exact ⟨h2, h3, h4⟩

/-- A list through the allocations of a function that are under the struct. -/
theorem ListAt.keep (h : ListAt S M t q n v) (hM : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?)
    (hs : M.blocks.size ≤ M'.blocks.size) (hS : ∀ i, S i → S' i) (hS' : ∀ i, S' i → S i ∨ M.blocks.size ≤ i)
    (hin : ∀ i, S' i → i < M'.blocks.size)
    (hk : ∀ (i : Nat) (blk : Block) (a : Nat), M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      blk.parent = some a → a = t ∨ M.blocks.size ≤ a) :
    ListAt S' M' t q n v := by
  have ht := hM t h.own.lt
  have hq : ∀ a, q = .obj a 0 → M'.blocks[a]? = M.blocks[a]? := fun a ha => hM a (h.ne ha).2.2.lt
  have hr := h.reads.keep ht hq fun i hi => hM i (h.inside i hi)
  refine ⟨⟨hr.items, hr.num, hr.count, fun i hi => ?_⟩, h.own.same ht, by rw [blockOf_local ht]; exact h.room,
    fun e => (hS' t e).elim h.apart (Nat.not_le.mpr h.own.lt), hin, ?_⟩
  · obtain ⟨a, ha, he⟩ := hr.entry i hi
    exact ⟨a, ha, he.keep (fun _ _ => rfl) hS fun k _ _ x hx => hx⟩
  · rcases h.arr with h1 | ⟨a, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl h1
    · refine .inr ⟨a, h1, h2, fun e => (hS' a e).elim h3 (Nat.not_le.mpr h4.lt), h4.same (hq a h1),
        by rw [blockOf_local (hq a h1)]; exact h5, by rw [blockOf_local (hq a h1)]; exact h6, fun i blk g1 g2 g3 => ?_⟩
      by_cases hi : i < M.blocks.size
      · exact h7 i blk ((hM i hi).symm.trans g1) g2 g3
      · rcases hk i blk a (by omega) g1 g2 g3 with e | e
        · exact h2 e
        · exact absurd h4.lt (by omega)

theorem ListAt.array (h : ListAt S M t q n v) {a : Nat} {blk : Block} (ha : q = .obj a 0) (hb : M.blocks[a]? = some blk) :
    blk.parent = some t := by
  rcases h.arr with ⟨h1, -⟩ | ⟨b, h1, -, -, -, -, h2, -⟩
  · rw [h1] at ha; cases ha
  · rw [h1] at ha; cases ha; rwa [blockOf_eq hb] at h2

/-- A list that nothing changed. -/
theorem Since.same (h : ListAt S m t q n v) (hp : ParentsIn m) : Since m t q m :=
  ⟨Nat.le_refl _, fun _ _ _ _ => rfl, rfl, fun i blk hi hb _ => by
    have := (Array.getElem?_eq_some_iff.mp hb).1; omega, fun _ _ h1 h2 _ => h.array h1 h2, hp⟩

theorem Added.none (h : ListAt S m t q n v) (hp : ParentsIn m) : Added m t q S v m :=
  ⟨S, q, n, h, Since.same h hp, fun _ h => .inl h, .inl rfl⟩

/-- Two calls in turn. -/
theorem Added.trans {v' : Decoders} (h0 : ListAt S m t q n v) {S1 : Nat → Prop} {q1 : Ptr}
    (a1 : Since m t q M) (hs : ∀ i, S1 i → S i ∨ m.blocks.size ≤ i) (hq : q1 = q ∨ New m q M q1)
    (h' : Added M t q1 S1 v' M') : Added m t q S v' M' := by
  obtain ⟨S', q', n', b0, b1, b2, b3⟩ := h'
  have ht := h0.own.lt
  have hdead : New m q M q1 → ∀ a, q = .obj a 0 → (blockOf M' a).live = false := fun hq a ha => by
    have h1 := h0.ne ha
    have h2 := h1.2.2.lt
    rw [blockOf_local (b1.old a (Nat.lt_of_lt_of_le h2 a1.size) h1.1 fun e => absurd (hq.1 a e) (by omega))]
    exact hq.2 a ha
  refine ⟨S', q', n', b0, ⟨Nat.le_trans a1.size b1.size, fun i h1 h2 h3 => ?_, b1.under.trans a1.under,
    fun i blk h1 h3 h4 => ?_, fun a blk h1 h2 h3 => ?_, b1.parents⟩, fun i hi => ?_, ?_⟩
  · refine (b1.old i (Nat.lt_of_lt_of_le h1 a1.size) h2 fun e => ?_).trans (a1.old i h1 h2 h3)
    rcases hq with hq | hq
    · exact h3 (hq ▸ e)
    · exact absurd (hq.1 i e) (by omega)
  · by_cases hi : M.blocks.size ≤ i
    · exact b1.kids i blk hi h3 h4
    · by_cases e : q1 = .obj i 0
      · exact b1.moved i blk e h3 h4
      · exact a1.kids i blk h1 ((b1.old i (by omega) (by omega) e).symm.trans h3) h4
  · rcases hq with hq | hq
    · exact b1.moved a blk (hq.trans h1) h2 h3
    · have := hdead hq a h1
      rw [blockOf_eq h2, h3] at this
      cases this
  · rcases b2 i hi with e | e
    · exact hs i e
    · exact .inr (Nat.le_trans a1.size e)
  · rcases b3 with e | e
    · rw [e]
      exact hq.imp_right fun hq => ⟨hq.1, hdead hq⟩
    · refine .inr ⟨fun a ha => Nat.le_trans a1.size (e.1 a ha), fun a ha => ?_⟩
      rcases hq with hq | hq
      · exact e.2 a (hq.trans ha)
      · exact hdead hq a ha

/-- The address of an entry, as the loop over the list takes it. -/
theorem entry_add {a : Nat} (h : Reads S M t (.obj a 0) n v) {i : Nat} (hi : i < v.entries.val.length) :
    (Ptr.add (.obj a 0) 24 (i : Int)).run M = .ok (.obj a ((24 * i : Nat) : Int), M) := by
  obtain ⟨b, hb, p1, p2, p3, h1, -⟩ := h.entry i hi
  cases hb
  obtain ⟨blk, g1, g2, g3, g4, -⟩ := Tree.fieldIs_blk.mp h1
  simp only [CVal.size] at g4
  rw [run_add g1 g2 (by omega) (by push_cast at g4 ⊢; omega)]
  congr 3
  push_cast
  omega

/-- The other list while this one grows. -/
theorem Since.reads {S2 : Nat → Prop} {t2 : Nat} {q2 : Ptr} {n2 : I32} {v2 : Decoders} (h : Since m t q M)
    (hr : Reads S2 m t2 q2 n2 v2) (ha : Apart m t q S2 t2 q2) : Reads S2 M t2 q2 n2 v2 := by
  obtain ⟨blk, hb, -⟩ := Tree.fieldIs_blk.mp hr.num
  exact hr.keep (h.old t2 (Array.getElem?_eq_some_iff.mp hb).1 ha.struct.1 ha.struct.2)
    (fun a e => h.old a (ha.array a e).1 (ha.array a e).2.1 (ha.array a e).2.2)
    fun i hi => h.old i (ha.strings i hi).1 (ha.strings i hi).2.1 (ha.strings i hi).2.2
end

end Equiv.CommonCodecs
