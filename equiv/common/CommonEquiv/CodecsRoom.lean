import CommonEquiv.Codecs

/-!
# The array of a list of decoders gets room for one more entry

`MP_TARRAY_GROW` with entries of 24 bytes. `talloc_get_size` says how many
entries the block holds (`held`). Where there is no place left, the entries
move to a new block for `2 * (n + 1)` of them, and the old block ends
(`grown`).
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonCodecs

section
variable {S : Nat → Prop} {m M M1 : Mem} {t : Nat} {q : Ptr} {n : I32} {v : Decoders}

theorem udiv24 (sz : U64) : UInt.div sz (24 : U64) = .ok (UInt.ofNat 64 (sz.toNat / 24)) := by
  unfold UInt.div
  have : (24 : U64).toNat = 24 := rfl
  rw [this]
  rfl

theorem run_array_size24 (k : Nat) (h : k < 2 ^ 21) (M : Mem) : ∃ size : U64, size.toNat = 48 * (k + 1) ∧
    (Talloc.ta_calc_array_size 24 ((UInt.ofNat 64 k + 1) * 2)).run M = .ok (size, M) := by
  refine ⟨(24 : U64) * ((UInt.ofNat 64 k + 1) * 2), ?_, ?_⟩
  · show (BitVec.ofNat 64 24 * ((BitVec.ofNat 64 k + BitVec.ofNat 64 1) * BitVec.ofNat 64 2)).toNat = _
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · unfold Talloc.ta_calc_array_size
    have h24 : (24 : U64).toNat = 24 := rfl
    simp only [h24, Equiv.Tree.prealloc_size k h]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/-- The list's array in the block `a`, which has room for one more. -/
def Roomy (M : Mem) (v : Decoders) (q : Ptr) : Prop :=
  ∃ a, q = .obj a 0 ∧ 24 * (v.entries.val.length + 1) ≤ (blockOf M a).data.size

/-- How many entries the array's block holds, as the function asks. -/
theorem held (h : ListAt S M t q n v) (hl : v.entries.val.length < allocBound) : ∃ sz d : U64,
    (Talloc.ta_get_size q).run M = .ok (sz, M) ∧ UInt.div sz (24 : U64) = .ok d ∧
      (¬ SInt.toU 64 n ≥ d → Roomy M v q) ∧
      (SInt.toU 64 n ≥ d → ∀ a, q = .obj a 0 → (blockOf M a).data.size ≠ 48 * (v.entries.val.length + 1)) := by
  unfold allocBound at hl
  have hn : SInt.toU 64 n = UInt.ofNat 64 v.entries.val.length := by
    unfold SInt.toU
    rw [h.reads.count]
    simp [UInt.ofInt, UInt.ofNat, BitVec.ofInt_natCast]
  have hlt : (UInt.ofNat 64 v.entries.val.length : U64).toNat = v.entries.val.length := by
    rw [Equiv.Tree.toNat_ofNat64]; omega
  rcases h.arr with ⟨rfl, h0⟩ | ⟨a, rfl, -, -, hown, hsz, -, -⟩
  · refine ⟨0, _, rfl, udiv24 _, fun hc => absurd ?_ hc, fun _ a ha => by cases ha⟩
    rw [hn, h0]
    decide
  · obtain ⟨blk, hb, hl', hk, -⟩ := id hown
    have hsize : (UInt.ofNat 64 ((UInt.ofNat 64 blk.data.size : U64).toNat / 24) : U64).toNat =
        blk.data.size % 2 ^ 64 / 24 := by
      rw [Equiv.Tree.toNat_ofNat64, Equiv.Tree.toNat_ofNat64]
      omega
    have hroom : SInt.toU 64 n ≥ UInt.ofNat 64 ((UInt.ofNat 64 blk.data.size : U64).toNat / 24) ↔
        blk.data.size % 2 ^ 64 / 24 ≤ v.entries.val.length := by
      rw [hn]
      show UInt.toNat _ ≤ UInt.toNat _ ↔ _
      rw [hsize, hlt]
    refine ⟨_, _, run_ta_get_size_obj hb hl' hk, udiv24 _, fun hc => ⟨a, rfl, ?_⟩, fun hc a' ha => ?_⟩
    · rw [hroom] at hc
      rw [blockOf_eq hb]
      omega
    · cases ha
      rw [hroom] at hc
      rw [blockOf_eq hb]
      intro e
      rw [e, Nat.mod_eq_of_lt (by omega)] at hc
      omega

/-- A field of the array's block that the move keeps. -/
theorem moved_field {a : Nat} {blk nb : Block} {size : Nat} {o : Int} {k : Nat} {x : Ptr} {N : Nat}
    (hb : M.blocks[a]? = some blk) (hnb : M1.blocks[N]? = some nb) (he : nb = moved blk size)
    (ho : 0 ≤ o) (hs : o + k + 8 ≤ size) (hk : (o + k).toNat % 8 = 0) (hf : FieldIs M (.obj a o) (k : Int) Ptr x) :
    FieldIs M1 (.obj N o) (k : Int) Ptr x := by
  subst he
  obtain ⟨blk', h1, h2, h3, h4, h5, h6⟩ := Tree.fieldIs_blk.mp hf
  rw [hb] at h1
  cases h1
  have h8 : CVal.size Ptr = 8 := rfl
  rw [h8] at h4 h6
  refine Tree.fieldIs_blk.mpr ⟨_, hnb, rfl, h3, by rw [moved_size, h8]; omega, .inr ⟨hk, by rw [moved_align]; rfl⟩, ?_⟩
  rw [← h6, h8]
  congr 1
  show (write _ 0 _).extract _ _ = _
  have hsz : (blk.data.extract 0 (min blk.data.size size)).size = min blk.data.size size := by
    rw [Array.size_extract]; omega
  rw [extract_write_in _ _ _ _ _ (by omega) (by rw [hsz]; omega) (by rw [Array.size_replicate]; omega), Nat.sub_zero, Nat.sub_zero,
    Array.extract_extract]
  congr 1 <;> omega

/-- The array in a new block `N` of which the function knows no more than
that the entries are in it. -/
theorem replaced (h : ListAt S M t q n v) (hp : ParentsIn M) {nb : Block} (hN : M1.blocks[M.blocks.size]? = some nb)
    (hs1 : M1.blocks.size = M.blocks.size + 1)
    (hnb : nb.live = true ∧ nb.kind = .talloc ∧ nb.readonly = false ∧ nb.align = 16 ∧ nb.dtor = none)
    (hnp : nb.parent = some t) (hroom : 24 * (v.entries.val.length + 1) ≤ nb.data.size)
    (hold : ∀ i, i < M.blocks.size → q ≠ .obj i 0 → M1.blocks[i]? = M.blocks[i]?)
    (hdead : ∀ a, q = .obj a 0 → (blockOf M1 a).live = false ∧ (blockOf M1 a).parent = (blockOf M a).parent)
    (hent : ∀ i (hi : i < v.entries.val.length), ∀ a, q = .obj a 0 → ∀ k : Nat, k ≤ 16 → k % 8 = 0 → ∀ x,
      FieldIs M (.obj a ((24 * i : Nat) : Int)) (k : Int) Ptr x →
      FieldIs M1 (.obj M.blocks.size ((24 * i : Nat) : Int)) (k : Int) Ptr x) :
    ∃ M2, (Mem.store (.obj t 0) (Ptr.obj M.blocks.size 0)).run M1 = .ok ((), M2) ∧
      ListAt S M2 t (.obj M.blocks.size 0) n v ∧ Roomy M2 v (.obj M.blocks.size 0) ∧ New M q M2 (.obj M.blocks.size 0) ∧
      Since M t q M2 := by
  have ht := h.own.lt
  have htq : q ≠ .obj t 0 := fun e => (h.ne e).1 rfl
  have ht1 := hold t ht htq
  have hto := h.own.same ht1
  have hroom1 : 16 ≤ (blockOf M1 t).data.size := by rw [blockOf_local ht1]; exact h.room
  have hstore := run_store_ptr hto (k := 0) (by omega) rfl M.blocks.size
  let M2 := wr M1 t ((0 : Nat) : Int) (CVal.encode (Ptr.obj M.blocks.size 0))
  have hother : ∀ i, i ≠ t → M2.blocks[i]? = M1.blocks[i]? := fun i hi => Tree.wr_other M1 _ _ hi
  have hNt : M.blocks.size ≠ t := by omega
  have hN2 : M2.blocks[M.blocks.size]? = some nb := (hother _ hNt).trans hN
  have hown : Own M2 M.blocks.size := ⟨nb, hN2, hnb⟩
  have hsame : ∀ i, i < M.blocks.size → i ≠ t → q ≠ .obj i 0 → M2.blocks[i]? = M.blocks[i]? := fun i h1 h2 h3 =>
    (hother i h2).trans (hold i h1 h3)
  have hparent : (blockOf M2 t).parent = (blockOf M t).parent := by
    obtain ⟨blk, hb, -⟩ := hto
    obtain ⟨blk', hb', -, e⟩ := wr_block' M1 t ((0 : Nat) : Int) (CVal.encode (Ptr.obj M.blocks.size 0)) hb
    rw [blockOf_eq hb', e, ← blockOf_eq hb, blockOf_local ht1]
  have hpar : ∀ (i : Nat) (blk : Block) (p : Nat), M2.blocks[i]? = some blk → blk.live = true → blk.parent = some p →
      p < M.blocks.size := fun i blk p h1 h2 h3 => by
    by_cases e : i = M.blocks.size
    · subst e
      rw [hN2] at h1
      cases h1
      rw [hnp] at h3
      cases h3
      exact ht
    · have hi : i < M.blocks.size := by
        have := (Array.getElem?_eq_some_iff.mp h1).1
        rw [show M2.blocks.size = M1.blocks.size from wr_size ..] at this
        omega
      obtain ⟨blk1, g1, g2, g3⟩ := wr_inv h1
      by_cases eq : q = .obj i 0
      · have := (hdead i eq).1
        rw [blockOf_eq g1, ← g2, h2] at this
        cases this
      · exact parentsIn_iff.mp hp i blk1 p ((hold i hi eq).symm.trans g1) (g2 ▸ h2) (g3 ▸ h3)
  have hS : ∀ i, S i → M2.blocks[i]? = M.blocks[i]? := fun i hi =>
    hsame i (h.inside i hi) (fun e => h.apart (e ▸ hi)) fun e => (h.ne e).2.1 hi
  refine ⟨M2, hstore, ⟨⟨fieldIs_wr_ptr hto (by omega) rfl _, ?_, h.reads.count, fun i hi => ⟨_, rfl, ?_⟩⟩, hto.wr _ _ _, ?_, h.apart,
    fun i hi => ?_, .inr ⟨_, rfl, hNt, fun e => absurd (h.inside _ e) (Nat.lt_irrefl _), hown, ?_, ?_,
      fun i blk h1 h2 h3 => absurd (hpar i blk _ h1 h2 h3) (Nat.lt_irrefl _)⟩⟩, ⟨_, rfl, ?_⟩, ⟨fun a ha => ?_, fun a ha => ?_⟩,
    ⟨?_, hsame, hparent, fun i blk h1 h2 h3 => ?_, fun a blk h1 h2 h3 => ?_, parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩⟩
  · exact Tree.fieldIs_wr_apart (Tree.fieldIs_local ht1 h.reads.num) (.inr (.inr (by rw [CStr.size_encode_ptr]; decide)))
  · obtain ⟨a, ha, he⟩ := h.reads.entry i hi
    exact he.keep hS (fun _ h => h) fun k h1 h2 x hx => Tree.fieldIs_wr_apart (hent i hi a ha k h1 h2 x hx) (.inl (Ne.symm hNt))
  · obtain ⟨blk, hb, -⟩ := hto
    rw [blockOf_eq hb] at hroom1
    rw [show blockOf M2 t = _ from blockOf_eq ((wr_getElem? M1 t _ _ t).trans (by rw [ite_eq_left ⟨by omega, rfl⟩, hb]; rfl))]
    rw [Loop.size_write]
    exact hroom1
  · have := h.inside i hi
    rw [show M2.blocks.size = M1.blocks.size from wr_size .., hs1]
    omega
  · rw [blockOf_eq hN2]; omega
  · rw [blockOf_eq hN2]; exact hnp
  · rw [blockOf_eq hN2]; exact hroom
  · cases ha; exact Nat.le_refl _
  · rw [blockOf_local (hother a (h.ne ha).1)]
    exact (hdead a ha).1
  · rw [show M2.blocks.size = M1.blocks.size from wr_size .., hs1]; omega
  · have := (Array.getElem?_eq_some_iff.mp h2).1
    rw [show M2.blocks.size = M1.blocks.size from wr_size .., hs1] at this
    rw [show i = M.blocks.size by omega, hN2] at h2
    cases h2
    exact hnp
  · have := (hdead a h1).1
    rw [← blockOf_local (hother a (h.ne h1).1), blockOf_eq h2, h3] at this
    cases this
  · rw [show M2.blocks.size = M1.blocks.size from wr_size .., hs1]
    exact Nat.lt_succ_of_lt (hpar i blk p h1 h2 h3)

/-- The calls of `MP_TARRAY_GROW`. -/
theorem grown (h : ListAt S M t q n v) (hp : ParentsIn M) (hl : v.entries.val.length < allocBound)
    (hne : ∀ a, q = .obj a 0 → (blockOf M a).data.size ≠ 48 * (v.entries.val.length + 1)) : ∃ k size : U64, ∃ M1 M2,
      (Talloc.ta_calc_prealloc_elems (SInt.toU 64 n)).run M = .ok (k, M) ∧
      (Talloc.ta_calc_array_size (24 : U64) k).run M = .ok (size, M) ∧
      (Talloc.ta_xrealloc_size (.obj t 0) q size).run M = .ok (.obj M.blocks.size 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
      (Mem.store (.obj t 0) (Ptr.obj M.blocks.size 0)).run M1 = .ok ((), M2) ∧
      ListAt S M2 t (.obj M.blocks.size 0) n v ∧ Roomy M2 v (.obj M.blocks.size 0) ∧ New M q M2 (.obj M.blocks.size 0) ∧
      Since M t q M2 := by
  unfold allocBound at hl
  have hn : SInt.toU 64 n = UInt.ofNat 64 v.entries.val.length := by
    unfold SInt.toU
    rw [h.reads.count]
    simp [UInt.ofInt, UInt.ofNat, BitVec.ofInt_natCast]
  obtain ⟨size, hsz, h2⟩ := run_array_size24 v.entries.val.length (by omega) M
  have hlim : size.toNat < Mem.allocLimit := by unfold Mem.allocLimit; omega
  refine ⟨(UInt.ofNat 64 v.entries.val.length + 1) * 2, size, ?_⟩
  rcases h.arr with ⟨rfl, h0⟩ | ⟨a, rfl, hat, hSa, hown, hroom, hpar, hkids⟩
  · have hpush : ∀ blk : Block, ({ M with blocks := M.blocks.push blk } : Mem).blocks[M.blocks.size]? = some blk :=
      fun blk => Array.getElem?_push_size
    obtain ⟨M2, g1, g2⟩ := replaced h hp (M1 := { M with blocks := M.blocks.push (
        { data := Array.replicate size.toNat .undef, align := 16, kind := .talloc, parent := parentOf (.obj t 0) } : Block) })
      (hpush _) (Array.size_push _) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      (by simp only [Array.size_replicate]; omega)
      (fun i hi _ => by
        show (M.blocks.push _)[i]? = _
        rw [Array.getElem?_push, ite_eq_right (by omega)])
      (fun a ha => by cases ha) (fun i hi => by omega)
    exact ⟨_, M2, by rw [hn]; exact Equiv.Tree.run_prealloc _ (by omega) M, h2,
      run_ta_realloc_null h.own.parent size (by omega) hlim,
      fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hpush _, rfl, rfl⟩) loc, g1, g2⟩
  · obtain ⟨blk, hb, hl1, hk, hro, hal, hdt⟩ := id hown
    have halt := hown.lt
    rw [blockOf_eq hb] at hroom hpar
    have hnew : ({ M with blocks := regrown M.blocks a blk size.toNat } : Mem).blocks[M.blocks.size]? =
        some (moved blk size.toNat) := by
      rw [regrown_getElem?, ite_eq_left rfl, reparent_ne]
      intro _ e
      rw [show (moved blk size.toNat).parent = blk.parent from rfl, hpar] at e
      cases e
      exact hat rfl
    have hkeep : ∀ i b', M.blocks[i]? = some b' → reparent a M.blocks.size b' = b' := fun i b' hb' =>
      reparent_ne fun hl' => hkids i b' hb' hl'
    obtain ⟨M2, g1, g2⟩ := replaced h hp (M1 := { M with blocks := regrown M.blocks a blk size.toNat }) hnew
      (regrown_size ..) ⟨rfl, rfl, rfl, rfl, hdt⟩ hpar (by rw [moved_size]; omega)
      (fun i hi e => by
        rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_right fun e' => e (by rw [e']), Array.getElem?_eq_getElem hi]
        exact congrArg some (hkeep i _ (Array.getElem?_eq_getElem hi)))
      (fun a' ha => by
        cases ha
        have : ({ M with blocks := regrown M.blocks a blk size.toNat } : Mem).blocks[a]? = some (kill blk) := by
          rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_left rfl, hb]
          exact congrArg (fun x => some (kill x)) (hkeep a blk hb)
        rw [blockOf_eq this, blockOf_eq hb]
        exact ⟨rfl, rfl⟩)
      (fun i hi a' ha k h1 h2 x hx => by
        cases ha
        exact moved_field hb hnew rfl (by omega) (by omega) (by omega) hx)
    refine ⟨_, M2, by rw [hn]; exact Equiv.Tree.run_prealloc _ (by omega) M, h2,
      run_ta_realloc_obj hb hl1 hk size (by omega) hlim ?_,
      fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc, g1, g2⟩
    have := hne a rfl
    rw [blockOf_eq hb] at this
    omega
end

end Equiv.CommonCodecs
