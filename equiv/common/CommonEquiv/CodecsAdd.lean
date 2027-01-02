import CommonEquiv.CodecsRoom

/-!
# An entry put into a list of decoders

`mp_add_decoder` builds the entry in a local: a copy of each string and its
pointer (`copied`). It then makes room (`CommonEquiv/CodecsRoom`, `grown`),
copies the local into the array and counts it (`entered`). `Filling` is the
state between, `filled` is what the caller gets.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonCodecs

/-- The local `struct mp_decoder_entry` in block `b`. -/
def Local (M : Mem) (b : Nat) : Prop := ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
  blk.align = 8 ∧ blk.data.size = 24 ∧ blk.parent = none

/-- The strings made so far. -/
def Made (m M : Mem) : Nat → Prop := fun i => m.blocks.size < i ∧ i < M.blocks.size

/-- The function has copied strings, and nothing else of its caller's has
changed. -/
structure Filling (m : Mem) (t : Nat) (M : Mem) : Prop where
  size : m.blocks.size < M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  entry : Local M m.blocks.size
  kids : ∀ (i : Nat) (blk : Block), m.blocks.size < i → M.blocks[i]? = some blk → blk.live = true → blk.parent = some t

section
variable {S : Nat → Prop} {m M M1 : Mem} {t k : Nat} {p q : Ptr} {n : I32} {v : Decoders} {x y : Text}

theorem Local.access {b : Nat} (h : Local M b) (hk : k ≤ 16) (h8 : k % 8 = 0) (w : Bool) : AccessOk M b (k : Int) 8 8 w := by
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h
  unfold AccessOk
  rw [hb]
  exact ⟨h1, by omega, by omega, fun _ => h2, .inr ⟨by omega, by rw [h3]⟩⟩

theorem Local.whole {b : Nat} (h : Local M b) (al : Nat) (ha : al = 1 ∨ al = 8) (w : Bool) : AccessOk M b 0 24 al w := by
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h
  unfold AccessOk
  rw [hb]
  refine ⟨h1, by omega, by omega, fun _ => h2, ?_⟩
  rw [h3]
  rcases ha with rfl | rfl <;> simp

theorem Local.same {b : Nat} (h : Local M b) (he : M1.blocks[b]? = M.blocks[b]?) : Local M1 b := by
  obtain ⟨blk, hb, rest⟩ := h
  exact ⟨blk, he.trans hb, rest⟩

/-- A pointer stored in the local. -/
theorem Local.store {b : Nat} (h : Local M b) (hk : k ≤ 16) (h8 : k % 8 = 0) (hp : p = .null ∨ ∃ c, p = .obj c 0) :
    (Ptr.add (.obj b 0) 1 (k : Int)).run M = .ok (.obj b (k : Int), M) ∧
    (Mem.store (.obj b (k : Int)) p).run M = .ok ((), wr M b (k : Int) (CVal.encode p)) ∧
    Local (wr M b (k : Int) (CVal.encode p)) b ∧ FieldIs (wr M b (k : Int) (CVal.encode p)) (.obj b 0) (k : Int) Ptr p := by
  have hsz : (CVal.encode p).size = 8 := CStr.size_encode_ptr p
  obtain ⟨blk, hb, h1, h2, h3, h4, h5⟩ := id h
  refine ⟨?_, ?_, ⟨{ blk with data := write blk.data k (CVal.encode p) }, ?_, h1, h2, h3, ?_, h5⟩, ?_⟩
  · rw [run_add hb h1 (by omega) (by omega)]
    simp
  · rw [CStr.s_store_ptr, s_storeBytes (by rw [hsz]; exact h.access hk h8 true)]
    unfold wr
    rw [ite_eq_left (by omega)]
  · rw [wr_getElem?, ite_eq_left ⟨by omega, rfl⟩, hb]
    rfl
  · show (write _ _ _).size = 24
    rw [Loop.size_write]
    exact h4
  · refine Tree.fieldIs_wr_encode (h.whole 8 (.inr rfl) true) rfl (Int.zero_add _).symm (by omega)
      (by simp only [CVal.size]; omega) (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; omega⟩) hsz ?_
    rcases hp with rfl | ⟨c, rfl⟩
    · rfl
    · exact Loop.decode_encode_obj _ _

/-- The entry allocated. -/
theorem started (m : Mem) (t : Nat) : ∃ M, (Mem.alloca 24 8).run m = .ok (.obj m.blocks.size 0, M) ∧ Filling m t M := by
  refine ⟨_, s_alloca_lt 24 8 m (by decide), by simp, fun i hi => ?_, ⟨_, Array.getElem?_push_size, rfl, rfl, rfl, by simp, rfl⟩,
    fun i blk h1 h2 _ => ?_⟩
  · show (m.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · have := (Array.getElem?_eq_some_iff.mp h2).1
    rw [Array.size_push] at this
    omega

/-- What a copied string leaves of the state: the fields and the strings
that were there. -/
def Kept (m M M' : Mem) (k : Nat) : Prop :=
  M.blocks.size ≤ M'.blocks.size ∧ (∀ i, i < M.blocks.size → i ≠ m.blocks.size → M'.blocks[i]? = M.blocks[i]?) ∧
    ∀ k', k' ≠ k → k' % 8 = 0 → ∀ x, FieldIs M (.obj m.blocks.size 0) (k' : Int) Ptr x →
      FieldIs M' (.obj m.blocks.size 0) (k' : Int) Ptr x

theorem Kept.text {M' : Mem} (h : Kept m M M' k) (hx : TextIn (Made m M) M p y) : TextIn (Made m M') M' p y :=
  hx.keep (fun i hi => h.2.1 i hi.2 (Nat.ne_of_gt hi.1)) fun i hi => ⟨hi.1, Nat.lt_of_lt_of_le hi.2 h.1⟩

/-- `talloc_strdup` of a string and the pointer to the copy stored. -/
theorem copied (h : Filling m t M) (ht : Own m t) (hk : k ≤ 16) (h8 : k % 8 = 0) (hx : IsCStr m p x)
    (hl : x.length < allocBound) : ∃ r M1 M2 w y,
      (Talloc.ta_xstrdup (.obj t 0) p).run M = .ok (r, M1) ∧ rmpv_common.rmpv_misc.bstr.bstr0 x = .ok w ∧
      rmpv_common.rmpv_misc.bstr.bstrdup0 w = .ok y ∧
      (Ptr.add (.obj m.blocks.size 0) 1 (k : Int)).run M1 = .ok (.obj m.blocks.size (k : Int), M1) ∧
      (Mem.store (.obj m.blocks.size (k : Int)) r).run M1 = .ok ((), M2) ∧ Filling m t M2 ∧
      FieldIs M2 (.obj m.blocks.size 0) (k : Int) Ptr r ∧ TextIn (Made m M2) M2 r (view y) ∧ Kept m M M2 k := by
  have hx' : IsCStr M p x := region_frame hx h.old
  obtain ⟨r, M1, w, y, h1, ⟨c, blk, rfl, hc, hb, hb1, hpar, hdata, hold, hdead⟩, h3, h4⟩ :=
    Equiv.CommonTags.new_str (ht.same (h.old t ht.lt)).parent hx' hl
  have hsz := (Array.getElem?_eq_some_iff.mp hb).1
  have hloc := h.entry.same (hold _ h.size)
  obtain ⟨g1, g2, g3, g4⟩ := hloc.store hk h8 (.inr ⟨c, rfl⟩)
  have hs := h.size
  have hother : ∀ i, i ≠ m.blocks.size → (wr M1 m.blocks.size (k : Int) (CVal.encode (Ptr.obj c 0))).blocks[i]? = M1.blocks[i]? :=
    fun i hi => Tree.wr_other M1 _ _ hi
  have hne : c ≠ m.blocks.size := by omega
  refine ⟨_, M1, _, w, y, h1, h3, h4, g1, g2, ⟨by rw [wr_size]; omega, fun i hi => ?_, g3, fun i b' hi hb' hl' => ?_⟩, g4,
    ⟨c, 0, rfl, ⟨by omega, by rw [wr_size]; exact hsz⟩, ?_⟩, ⟨by rw [wr_size]; omega, fun i hi hne => ?_, fun k' h1 h2 x hx => ?_⟩⟩
  · rw [hother i (by omega), hold i (by omega)]
    exact h.old i hi
  · rw [hother i (by omega)] at hb'
    by_cases e : i < M.blocks.size
    · exact h.kids i b' hi ((hold i e).symm.trans hb') hl'
    · by_cases e' : i = c
      · subst e'
        rw [hb] at hb'
        cases hb'
        exact hpar
      · rw [hdead i b' (by omega) e' hb'] at hl'
        cases hl'
  · unfold IsCStr
    rw [PrintPort.deref_val]
    refine region_frame_at (m := M1) ?_ fun _ => hother c hne
    refine ⟨c, 0, blk, rfl, hb, hb1.1, le_refl _, ?_, fun i hi => ?_⟩
    · rw [hdata]; simp
    · rw [hdata]
      simp only [Int.toNat_zero, Nat.zero_add, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
  · rw [hother i hne]; exact hold i hi
  · refine Tree.fieldIs_wr_apart (Tree.fieldIs_local (hold _ h.size) hx) (.inr ?_)
    rw [CStr.size_encode_ptr]
    simp only [CVal.size]
    omega

/-- The same for the description, which may be NULL. -/
theorem copied_maybe (h : Filling m t M) (ht : Own m t) (hk : k ≤ 16) (h8 : k % 8 = 0) {x : Option Text}
    (hx : MaybeStr m p x) (hl : ∀ y, x = some y → y.length < allocBound) :
    ∃ r M1 M2, ∃ y : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
      (Talloc.ta_xstrdup (.obj t 0) p).run M = .ok (r, M1) ∧
      (match x with
        | none => Aeneas.Std.Result.ok none
        | some d => do
          let s2 ← rmpv_common.rmpv_misc.bstr.bstr0 d
          let v2 ← rmpv_common.rmpv_misc.bstr.bstrdup0 s2
          Aeneas.Std.Result.ok (some v2)) = .ok y ∧
      (Ptr.add (.obj m.blocks.size 0) 1 (k : Int)).run M1 = .ok (.obj m.blocks.size (k : Int), M1) ∧
      (Mem.store (.obj m.blocks.size (k : Int)) r).run M1 = .ok ((), M2) ∧ Filling m t M2 ∧
      FieldIs M2 (.obj m.blocks.size 0) (k : Int) Ptr r ∧ MaybeIn (Made m M2) M2 r (y.map view) ∧ Kept m M M2 k := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨d, rfl, hx⟩
  · obtain ⟨g1, g2, g3, g4⟩ := h.entry.store hk h8 (.inl rfl)
    have hs := h.size
    have hother : ∀ i, i ≠ m.blocks.size → (wr M m.blocks.size (k : Int) (CVal.encode Ptr.null)).blocks[i]? = M.blocks[i]? :=
      fun i hi => Tree.wr_other M _ _ hi
    refine ⟨_, M, _, none, rfl, rfl, g1, g2, ⟨by rw [wr_size]; exact hs, fun i hi => ?_, g3, fun i b' hi hb' hl' => ?_⟩, g4, rfl,
      ⟨by rw [wr_size], fun i _ hi => hother i hi, fun k' h1 h2 x hx => ?_⟩⟩
    · exact (hother i (by omega)).trans (h.old i hi)
    · exact h.kids i b' hi ((hother i (by omega)).symm.trans hb') hl'
    · refine Tree.fieldIs_wr_apart hx (.inr ?_)
      rw [CStr.size_encode_ptr]
      simp only [CVal.size]
      omega
  · obtain ⟨r, M1, M2, w, y, h1, h2, h3, h4⟩ := copied h ht hk h8 hx (hl d rfl)
    exact ⟨r, M1, M2, some y, h1, (CommonTags.port_step h2).trans ((CommonTags.port_step h3).trans rfl), h4⟩

/-- The list in the state once the strings are copied. -/
theorem Filling.list (h : Filling m t M) (hL : ListAt S m t q n v) :
    ListAt (fun i => S i ∨ Made m M i) M t q n v :=
  hL.keep h.old (Nat.le_of_lt h.size) (fun _ h => .inl h) (fun i hi => hi.imp_right fun h => Nat.le_of_lt h.1)
    (fun i hi => hi.elim (fun h1 => Nat.lt_of_lt_of_le (hL.inside i h1) (Nat.le_of_lt h.size)) fun h => h.2)
    fun i blk a h1 h2 h3 h4 => by
      by_cases e : i = m.blocks.size
      · subst e
        obtain ⟨b', k1, -, -, -, -, k2⟩ := h.entry
        rw [h2] at k1
        cases k1
        rw [k2] at h4
        cases h4
      · rw [h.kids i blk (by omega) h2 h3] at h4
        cases h4
        exact .inl rfl

theorem Filling.parents (h : Filling m t M) (ht : t < m.blocks.size) (hp : ParentsIn m) : ParentsIn M := by
  have hs := h.size
  refine parentsIn_iff.mpr fun i blk a h2 h3 h4 => ?_
  rcases Nat.lt_trichotomy i m.blocks.size with e | e | e
  · have := parentsIn_iff.mp hp i blk a ((h.old i e).symm.trans h2) h3 h4
    omega
  · subst e
    obtain ⟨b', k1, -, -, -, -, k2⟩ := h.entry
    rw [h2] at k1
    cases k1
    rw [k2] at h4
    cases h4
  · rw [h.kids i blk e h2 h3] at h4
    cases h4
    omega

/-- The entry copied from the local to the end of the array, and counted. -/
theorem entered {L : Nat} {e : Entry} (h : ListAt S M t q n v) (hR : Roomy M v q) (hp : ParentsIn M)
    (hl : v.entries.val.length < allocBound) (hloc : Local M L) (hLt : L ≠ t) (hLq : q ≠ .obj L 0) (hLS : ¬ S L)
    (he : EntryAt S M (.obj L 0) e) : ∃ p ag M1 n' M2,
      (Mem.load Ptr (.obj t 0)).run M = .ok (q, M) ∧ (Ptr.add (.obj t 0) 1 8).run M = .ok (.obj t 8, M) ∧
      (Mem.load I32 (.obj t 8)).run M = .ok (n, M) ∧ (Ptr.add q 24 (SInt.toInt n)).run M = .ok (p, M) ∧
      (Mem.loadAgg (.obj L 0) 24 8).run M = .ok (ag, M) ∧ (Mem.storeAgg p ag 8).run M = .ok ((), M1) ∧
      (Ptr.add (.obj t 0) 1 8).run M1 = .ok (.obj t 8, M1) ∧ (Mem.load I32 (.obj t 8)).run M1 = .ok (n, M1) ∧
      SInt.add n 1 = .ok n' ∧ (Mem.store (.obj t 8) n').run M1 = .ok ((), M2) ∧
      ∀ v' : Decoders, v'.entries.val = v.entries.val ++ [e] → Added M t q S v' M2 := by
  unfold allocBound at hl
  obtain ⟨a, rfl, hroom⟩ := hR
  obtain ⟨hat, hSa, hown⟩ := h.ne rfl
  obtain ⟨n', hn1, hn2⟩ := i32_next h.reads.count (by omega)
  have hacc : AccessOk M a ((24 * v.entries.val.length : Nat) : Int) 24 8 true :=
    hown.access (by omega) (.inr ⟨by omega, by decide⟩) true
  have hsrc := hloc.whole 8 (.inr rfl) false
  have hsize : (bytesAt M L 0 24).size = 24 := size_bytesAt (hloc.whole 1 (.inl rfl) false)
  have hLa : L ≠ a := fun e => hLq (by rw [e])
  let M1 := wr M a ((24 * v.entries.val.length : Nat) : Int) (bytesAt M L 0 24)
  have ho1 : ∀ i, i ≠ a → M1.blocks[i]? = M.blocks[i]? := fun i hi => Tree.wr_other M _ _ hi
  have ht1 : M1.blocks[t]? = M.blocks[t]? := ho1 t (Ne.symm hat)
  have hto : Own M1 t := h.own.same ht1
  have hroomt : 16 ≤ (blockOf M1 t).data.size := by rw [blockOf_local ht1]; exact h.room
  let M2 := wr M1 t ((8 : Nat) : Int) (CVal.encode n')
  have ho2 : ∀ i, i ≠ t → M2.blocks[i]? = M1.blocks[i]? := fun i hi => Tree.wr_other M1 _ _ hi
  have hnum1 := Tree.fieldIs_local ht1 h.reads.num
  have hadd : (Ptr.add (.obj a 0) 24 (SInt.toInt n)).run M = .ok (.obj a ((24 * v.entries.val.length : Nat) : Int), M) := by
    obtain ⟨blk, hb, hl1, -⟩ := id hown
    rw [blockOf_eq hb] at hroom
    rw [h.reads.count, run_add hb hl1 (by omega) (by push_cast; omega)]
    congr 3
    push_cast
    omega
  have hitems := (Tree.FieldIs.runs h.reads.items).2
  have hnum := Tree.FieldIs.runs h.reads.num
  have hnum' := Tree.FieldIs.runs hnum1
  rw [Int.zero_add] at hitems hnum hnum'
  have hlive : ∀ (i : Nat) (b' : Block), M2.blocks[i]? = some b' → ∃ b0 : Block, M.blocks[i]? = some b0 ∧ b'.live = b0.live ∧ b'.parent = b0.parent :=
    fun i b' hb' => by
      obtain ⟨b1, g1, g2, g3⟩ := wr_inv hb'
      obtain ⟨b0, k1, k2, k3⟩ := wr_inv g1
      exact ⟨b0, k1, g2.trans k2, g3.trans k3⟩
  have hsz2 : M2.blocks.size = M.blocks.size := (wr_size ..).trans (wr_size ..)
  have hpar : ∀ i, i < M.blocks.size → (blockOf M2 i).parent = (blockOf M i).parent := fun i hi => by
    have hb' : M2.blocks[i]? = some M2.blocks[i] := Array.getElem?_eq_getElem (by omega)
    obtain ⟨b0, k1, -, k3⟩ := hlive i _ hb'
    rw [blockOf_eq hb', blockOf_eq k1, k3]
  have hsizes : ∀ (N : Mem) (b i : Nat) (o : Int) (bs : Array MByte), (blockOf (wr N b o bs) i).data.size = (blockOf N i).data.size := by
    intro N b i o bs
    unfold blockOf
    rw [wr_getElem?]
    split
    · cases N.blocks[i]? with
      | none => rfl
      | some b0 => exact Loop.size_write ..
    · rfl
  have hown2 : Own M2 a := (hown.wr _ _ _).wr _ _ _
  have hS2 : ∀ i, S i → M2.blocks[i]? = M.blocks[i]? := fun i hi =>
    (ho2 i fun e => h.apart (e ▸ hi)).trans (ho1 i fun e => hSa (e ▸ hi))
  refine ⟨_, ⟨bytesAt M L 0 24⟩, M1, n', M2, hitems, hnum.1, hnum.2, hadd, s_loadAgg hsrc, ?_, hnum'.1, hnum'.2, hn1,
    run_store_i32 hto (k := 8) (by omega) rfl n', fun v' hv' => ?_⟩
  · unfold Mem.storeAgg
    rw [s_storeBytes (by rw [hsize]; exact hacc)]
    show _ = Except.ok ((), wr M a _ _)
    unfold wr
    rw [ite_eq_left (by omega)]
  have hlen : v'.entries.val.length = v.entries.val.length + 1 := by rw [hv', List.length_append, List.length_singleton]
  refine ⟨S, _, n', ⟨⟨?_, fieldIs_wr_i32 hto (k := 8) (by omega) rfl n', by rw [hlen]; exact hn2, fun i hi => ⟨a, rfl, ?_⟩⟩,
    hto.wr _ _ _, by rw [hsizes]; exact hroomt, h.apart, by rw [hsz2]; exact h.inside, .inr ⟨a, rfl, hat, hSa, hown2,
      by rw [hsizes, hsizes, hlen]; exact hroom, ?_, fun i blk h1 h2 h3 => ?_⟩⟩,
    ⟨by rw [hsz2], fun i _ h1 h2 => (ho2 i h1).trans (ho1 i fun e => h2 (by rw [e])), hpar t h.own.lt,
      fun i blk h1 h2 _ => ?_, fun a' blk h1 h2 _ => ?_, parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩, fun _ h => .inl h, .inl rfl⟩
  · exact Tree.fieldIs_wr_apart (Tree.fieldIs_local ht1 h.reads.items) (.inr (.inl (by decide)))
  · by_cases hlt : i < v.entries.val.length
    · obtain ⟨a', ha', hent⟩ := h.reads.entry i hlt
      cases ha'
      have : v'.entries.val[i] = v.entries.val[i] := by simp only [hv', List.getElem_append_left hlt]
      rw [this]
      refine hent.keep hS2 (fun _ h => h) fun k h1 h2 x hx => ?_
      refine Tree.fieldIs_wr_apart (Tree.fieldIs_wr_apart hx (.inr (.inl ?_))) (.inl (Ne.symm hat))
      simp only [CVal.size]
      omega
    · obtain rfl : i = v.entries.val.length := by omega
      have : v'.entries.val[v.entries.val.length] = e := by simp only [hv', List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      rw [this]
      refine he.keep hS2 (fun _ h => h) fun k h1 h2 x hx => ?_
      refine Tree.fieldIs_wr_apart (Tree.fieldIs_wr_copy hx hacc (hloc.whole 1 (.inl rfl) false) (by omega)
        (by simp only [CVal.size]; omega) (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; omega⟩))
        (.inl (Ne.symm hat))
  · rw [hpar a hown.lt]
    obtain ⟨blk, hb, -⟩ := id hown
    rw [blockOf_eq hb]
    exact h.array rfl hb
  · obtain ⟨b0, k1, k2, k3⟩ := hlive i blk h1
    rcases h.arr with ⟨e, -⟩ | ⟨a', e, -, -, -, -, -, hk⟩
    · cases e
    · cases e
      exact hk i b0 k1 (k2 ▸ h2) (k3 ▸ h3)
  · have := (Array.getElem?_eq_some_iff.mp h2).1
    omega
  · obtain ⟨b0, k1, k2, k3⟩ := hlive a' blk h2
    exact k3.trans (h.array h1 k1)
  · obtain ⟨b0, k1, k2, k3⟩ := hlive i blk h1
    rw [hsz2]
    exact parentsIn_iff.mp hp i b0 p k1 (k2 ▸ h2) (k3 ▸ h3)

/-- What the function's caller gets once the local has ended. -/
theorem finished {v' : Decoders} (h : Filling m t M) (h0 : ListAt S m t q n v) (hA : Added M t q (fun i => S i ∨ Made m M i) v' M1) :
    ∃ M2, (Mem.popFrame [Ptr.obj m.blocks.size 0]).run M1 = .ok ((), M2) ∧ Added m t q S v' M2 := by
  obtain ⟨S', q', n', hL, hW, hS, hq⟩ := hA
  obtain ⟨M2, hrun, hsz, hget⟩ := run_popFrame M1 m.blocks.size 1
  have hs := h.size
  have hs1 := hW.size
  have ht := h0.own.lt
  have hqlt : ∀ a, q = .obj a 0 → a < m.blocks.size := fun a ha => (h0.ne ha).2.2.lt
  have hkeep : ∀ i, i ≠ m.blocks.size → M2.blocks[i]? = M1.blocks[i]? := fun i hi => by
    rw [hget, ite_eq_right (by omega)]
  have hend : ∀ blk, M2.blocks[m.blocks.size]? = some blk → blk.live = false := fun blk hb => by
    rw [hget, ite_eq_left (by omega)] at hb
    cases h1 : M1.blocks[m.blocks.size]? with
    | none => rw [h1] at hb; cases hb
    | some b0 => rw [h1] at hb; cases hb; rfl
  have hlive : ∀ (i : Nat) (blk : Block), M2.blocks[i]? = some blk → blk.live = true → i ≠ m.blocks.size ∧ M1.blocks[i]? = some blk :=
    fun i blk h1 h2 => by
      have hi : i ≠ m.blocks.size := fun e => by rw [hend blk (e ▸ h1)] at h2; cases h2
      exact ⟨hi, (hkeep i hi).symm.trans h1⟩
  have hS2 : ∀ i, S' i → S i ∨ m.blocks.size < i := fun i hi => by
    rcases hS i hi with (e | e) | e
    · exact .inl e
    · exact .inr e.1
    · exact .inr (by omega)
  have hS' : ∀ i, S' i → i ≠ m.blocks.size := fun i hi => by
    rcases hS2 i hi with e | e
    · exact Nat.ne_of_lt (h0.inside i e)
    · omega
  have hq' : ∀ a, q' = .obj a 0 → a ≠ m.blocks.size := fun a ha => by
    rcases hq with e | e
    · exact Nat.ne_of_lt (hqlt a (e ▸ ha))
    · have := e.1 a ha
      omega
  have ht2 := hkeep t (by omega)
  refine ⟨M2, hrun, S', q', n', ⟨hL.reads.keep ht2 (fun a ha => hkeep a (hq' a ha)) fun i hi => hkeep i (hS' i hi),
    hL.own.same ht2, by rw [blockOf_local ht2]; exact hL.room, hL.apart, by rw [hsz]; exact hL.inside, ?_⟩,
    ⟨by omega, fun i h1 h2 h3 => ?_, ?_, fun i blk h1 h2 h3 => ?_, fun a blk h1 h2 h3 => ?_,
      parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩, fun i hi => (hS2 i hi).imp_right Nat.le_of_lt, ?_⟩
  · rcases hL.arr with e | ⟨a, e1, e2, e3, e4, e5, e6, e7⟩
    · exact .inl e
    · have ha := hkeep a (hq' a e1)
      exact .inr ⟨a, e1, e2, e3, e4.same ha, by rw [blockOf_local ha]; exact e5, by rw [blockOf_local ha]; exact e6,
        fun i blk h1 h2 h3 => e7 i blk (hlive i blk h1 h2).2 h2 h3⟩
  · exact (hkeep i (by omega)).trans ((hW.old i (by omega) h2 h3).trans (h.old i h1))
  · rw [blockOf_local ht2, hW.under, blockOf_local (h.old t ht)]
  · obtain ⟨g1, g2⟩ := hlive i blk h2 h3
    by_cases e : M.blocks.size ≤ i
    · exact hW.kids i blk e g2 h3
    · exact h.kids i blk (by omega) ((hW.old i (by omega) (by omega) fun e => absurd (hqlt i e) (by omega)).symm.trans g2) h3
  · exact hW.moved a blk h1 (hlive a blk h2 h3).2 h3
  · rw [hsz]
    exact parentsIn_iff.mp hW.parents i blk p (hlive i blk h1 h2).2 h2 h3
  · refine hq.imp_right fun e => ⟨fun a ha => Nat.le_trans (Nat.le_of_lt hs) (e.1 a ha), fun a ha => ?_⟩
    rw [blockOf_local (hkeep a (Nat.ne_of_lt (hqlt a ha)))]
    exact e.2 a ha
end
end Equiv.CommonCodecs
