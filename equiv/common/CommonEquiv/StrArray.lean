import CommonEquiv.CodecsRoom
import Equiv.HeldNames
import Equiv.SimTextCopy

/-!
# A list of strings copied into a new talloc array

`mp_dup_str_array (tctx, s)` appends a copy of each string of `s` to an
array, and then NULL. The array and the copies are allocations under `tctx`.

* `Filled m ctx r xs M`: the memory `M` of such a function, called at `m`.
  The array `r` holds the strings `xs`, and it is NULL before the first one.
  Nothing else live was made.
* `Filled.held`, `Filled.grown`: `MP_TARRAY_GROW`.
* `Filled.put`: a copy of a string and its pointer stored.
* `Copied`: what the function leaves. An empty list is NULL.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonStrs

abbrev Str := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- The array in the block `a` of a function called at `m`. It holds the
strings `xs`, each in another block. -/
structure Arr (m : Mem) (ctx : Ptr) (a : Nat) (xs : List Str) (M : Mem) : Prop where
  new : m.blocks.size ≤ a
  own : Own M a
  parent : (blockOf M a).parent = parentOf ctx
  room : 8 * xs.length ≤ (blockOf M a).data.size
  strs : ∀ i (h : i < xs.length), ∃ c, FieldIs M (.obj a 0) ((8 * i : Nat) : Int) Ptr (.obj c 0) ∧
    c ≠ a ∧ IsCStr M (.obj c 0) xs[i].slice

def Filled (m : Mem) (ctx r : Ptr) (xs : List Str) (M : Mem) : Prop :=
  Grown m M ctx ∧ ((r = .null ∧ xs = []) ∨ ∃ a, r = .obj a 0 ∧ Arr m ctx a xs M)

/-- The array `r` has room for one more pointer than `n`. -/
def Roomy (M : Mem) (r : Ptr) (n : Nat) : Prop := ∃ a, r = .obj a 0 ∧ 8 * (n + 1) ≤ (blockOf M a).data.size

/-- What `mp_dup_str_array` returns: NULL for no strings, and else a new
array of them that ends with NULL. All that the memory grew by is under
`ctx`. -/
def Copied (m M : Mem) (ctx r : Ptr) (xs : List Str) : Prop :=
  Grown m M ctx ∧ ((r = .null ∧ xs = []) ∨ (xs ≠ [] ∧ ∃ a, r = .obj a 0 ∧ m.blocks.size ≤ a ∧ StrList M r xs))

section
variable {m M M1 : Mem} {ctx r : Ptr} {a : Nat} {xs : List Str}

theorem Filled.start (m : Mem) (ctx : Ptr) : Filled m ctx .null [] m :=
  ⟨grown_of_fra (k := 0) (fra_refl _ _) rfl, .inl ⟨rfl, rfl⟩⟩

theorem Filled.old (h : Filled m ctx r xs M) (i : Nat) (hi : i < m.blocks.size) : M.blocks[i]? = m.blocks[i]? := by
  rw [h.1.2.1 i hi, Array.getElem?_eq_getElem hi]

theorem Filled.parent (h : Filled m ctx r xs M) (hc : TallocParent m ctx) : TallocParent M ctx :=
  tallocParent_frame hc h.old

theorem parent_lt (hc : TallocParent m ctx) {p : Nat} (h : parentOf ctx = some p) : p < m.blocks.size := by
  rcases hc with rfl | ⟨b, blk, rfl, hb, -⟩
  · cases h
  · cases h
    exact (Array.getElem?_eq_some_iff.mp hb).1

/-- No live block is under the array. -/
theorem no_kids (hG : Grown m M ctx) (hp : ParentsIn m) (hc : TallocParent m ctx) (ha : m.blocks.size ≤ a) {i : Nat}
    {blk : Block} (hb : M.blocks[i]? = some blk) (hl : blk.live = true) : blk.parent ≠ some a := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  intro e
  by_cases hm : i < m.blocks.size
  · have h1 := hG.2.1 i hm
    rw [hb] at h1
    have h2 := Option.some.inj h1
    rw [h2] at hl e
    have := hp i hm hl a e
    omega
  · have h1 := (hG.2.2 i hi (by omega) hl).2
    rw [h1] at e
    have := parent_lt hc e
    omega

theorem count_u64 {n : I32} {k : Nat} (hn : n.toInt = (k : Int)) : SInt.toU 64 n = UInt.ofNat 64 k := by
  unfold SInt.toU
  rw [hn]
  simp [UInt.ofInt, UInt.ofNat, BitVec.ofInt_natCast]

/-- How many pointers the array's block holds, as the function asks. -/
theorem Filled.held (h : Filled m ctx r xs M) {n : I32} (hn : n.toInt = (xs.length : Int)) (hl : xs.length ≤ allocBound) :
    ∃ sz d : U64, (Talloc.ta_get_size r).run M = .ok (sz, M) ∧ UInt.div sz (8 : U64) = .ok d ∧
      (¬ SInt.toU 64 n ≥ d → Roomy M r xs.length) ∧
      (SInt.toU 64 n ≥ d → ∀ a, r = .obj a 0 → (blockOf M a).data.size ≠ 16 * (xs.length + 1)) := by
  unfold allocBound at hl
  rw [count_u64 hn]
  have hlt : (UInt.ofNat 64 xs.length : U64).toNat = xs.length := by
    rw [Equiv.Tree.toNat_ofNat64]; omega
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨a, rfl, hA⟩
  · exact ⟨0, _, rfl, udiv8 _, fun hc => absurd (by decide) hc, fun _ a ha => by cases ha⟩
  · obtain ⟨blk, hb, hl', hk, -⟩ := id hA.own
    have hsize : (UInt.ofNat 64 ((UInt.ofNat 64 blk.data.size : U64).toNat / 8) : U64).toNat =
        blk.data.size % 2 ^ 64 / 8 := by
      rw [Equiv.Tree.toNat_ofNat64, Equiv.Tree.toNat_ofNat64]
      omega
    have hroom : UInt.ofNat 64 xs.length ≥ UInt.ofNat 64 ((UInt.ofNat 64 blk.data.size : U64).toNat / 8) ↔
        blk.data.size % 2 ^ 64 / 8 ≤ xs.length := by
      show UInt.toNat _ ≤ UInt.toNat _ ↔ _
      rw [hsize, hlt]
    refine ⟨_, _, run_ta_get_size_obj hb hl' hk, udiv8 _, fun hc => ⟨a, rfl, ?_⟩, fun hc a' ha => ?_⟩
    · rw [hroom] at hc
      rw [blockOf_eq hb]
      omega
    · cases ha
      rw [hroom] at hc
      rw [blockOf_eq hb]
      intro e
      rw [e, Nat.mod_eq_of_lt (by omega)] at hc
      omega

/-- The calls of `MP_TARRAY_GROW`: the pointers move to a new array. -/
theorem Filled.grown (h : Filled m ctx r xs M) (hp : ParentsIn m) (hc : TallocParent m ctx) {n : I32}
    (hn : n.toInt = (xs.length : Int)) (hl : xs.length ≤ allocBound)
    (hne : ∀ a, r = .obj a 0 → (blockOf M a).data.size ≠ 16 * (xs.length + 1)) : ∃ k size : U64, ∃ M1,
      (Talloc.ta_calc_prealloc_elems (SInt.toU 64 n)).run M = .ok (k, M) ∧
      (Talloc.ta_calc_array_size (8 : U64) k).run M = .ok (size, M) ∧
      (Talloc.ta_xrealloc_size ctx r size).run M = .ok (.obj M.blocks.size 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
      Filled m ctx (.obj M.blocks.size 0) xs M1 ∧ Roomy M1 (.obj M.blocks.size 0) xs.length := by
  unfold allocBound at hl
  rw [count_u64 hn]
  have hS : ((8 : U64) * ((UInt.ofNat 64 xs.length + 1) * 2)).toNat = 16 * (xs.length + 1) := grow_size8 _ (by omega)
  have hlim : ((8 : U64) * ((UInt.ofNat 64 xs.length + 1) * 2)).toNat < Mem.allocLimit := by
    rw [hS]; unfold Mem.allocLimit; omega
  refine ⟨(UInt.ofNat 64 xs.length + 1) * 2, (8 : U64) * ((UInt.ofNat 64 xs.length + 1) * 2), ?_⟩
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨a, rfl, hA⟩
  · have r8 := run_ta_realloc_null (h.parent hc) _ (by rw [hS]; omega) hlim
    rw [hS] at r8
    have hnew : ∀ blk : Block, ({ M with blocks := M.blocks.push blk } : Mem).blocks[M.blocks.size]? = some blk :=
      fun blk => Array.getElem?_push_size
    refine ⟨_, Equiv.Tree.run_prealloc _ (by omega) M, run_array_size8 _ (by omega) M, r8,
      fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew _, rfl, rfl⟩) loc,
      ⟨⟨?_, fun i hi => ?_, fun i hi hm hb => ?_⟩, .inr ⟨_, rfl, h.1.1, ⟨_, hnew _, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩, ⟨_, rfl, ?_⟩⟩
    · have := h.1.1
      simp only [Array.size_push]; omega
    · have := h.1.1
      show (M.blocks.push _)[i]? = _
      rw [Array.getElem?_push, ite_eq_right (by omega)]
      exact h.1.2.1 i hi
    · simp only [Array.size_push] at hi
      by_cases e : i < M.blocks.size
      · simp only [Array.getElem_push_lt e] at hb ⊢
        exact h.1.2.2 i e hm hb
      · obtain rfl : i = M.blocks.size := by omega
        simp only [Array.getElem_push_eq]
        exact ⟨trivial, trivial⟩
    · rw [blockOf_eq (hnew _)]
    · exact Nat.zero_le _
    · rw [blockOf_eq (hnew _)]
      simp
  · obtain ⟨blk, hb, hl1, hk, hro, hal, hdt⟩ := id hA.own
    have hpar := hA.parent
    have hroom := hA.room
    have hne := hne a rfl
    rw [blockOf_eq hb] at hpar hroom hne
    have hkids : ∀ i b', M.blocks[i]? = some b' → reparent a M.blocks.size b' = b' := fun i b' hb' =>
      reparent_ne fun hl' => no_kids h.1 hp hc hA.new hb' hl'
    have halt := hA.own.lt
    have r8 := run_ta_realloc_obj (ctx := ctx) hb hl1 hk _ (by rw [hS]; omega) hlim (by rw [hS]; exact hne)
    rw [hS] at r8
    obtain ⟨s, hs⟩ : ∃ s, s = 16 * (xs.length + 1) := ⟨_, rfl⟩
    rw [← hs] at r8
    have hnew : (regrown M.blocks a blk s)[M.blocks.size]? = some (moved blk s) := by
      rw [regrown_getElem?, ite_eq_left rfl, reparent_ne]
      intro _ e
      exact no_kids h.1 hp hc hA.new hb hl1 e
    have hkeep : ∀ i, i < M.blocks.size → i ≠ a → (regrown M.blocks a blk s)[i]? = M.blocks[i]? := fun i hi e => by
      rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_right (Ne.symm e), Array.getElem?_eq_getElem hi]
      exact congrArg some (hkids i _ (Array.getElem?_eq_getElem hi))
    have hdead : (regrown M.blocks a blk s)[a]? = some (kill blk) := by
      rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_left rfl, hb]
      exact congrArg (fun x => some (kill x)) (hkids a blk hb)
    refine ⟨_, Equiv.Tree.run_prealloc _ (by omega) M, run_array_size8 _ (by omega) M, r8,
      fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc,
      ⟨⟨?_, fun i hi => ?_, fun i hi hm hb' => ?_⟩, .inr ⟨_, rfl, h.1.1, ⟨_, hnew, rfl, rfl, rfl, rfl, hdt⟩, ?_, ?_,
        fun i hi => ?_⟩⟩, ⟨_, rfl, ?_⟩⟩
    · have := h.1.1
      show _ ≤ (regrown M.blocks a blk s).size
      rw [regrown_size]; omega
    · have := h.1.1
      have := hA.new
      exact (hkeep i (by omega) (by omega)).trans (h.1.2.1 i hi)
    · have hx : (regrown M.blocks a blk s)[i]? = some (regrown M.blocks a blk s)[i] := Array.getElem?_eq_getElem hi
      have hi' : i < M.blocks.size + 1 := by rw [← regrown_size M.blocks a blk s]; exact hi
      by_cases e : i = M.blocks.size
      · subst e
        rw [hnew] at hx
        have hx := Option.some.inj hx
        show (regrown M.blocks a blk s)[M.blocks.size].kind = _ ∧ _
        rw [← hx]
        exact ⟨rfl, hpar⟩
      · by_cases e2 : i = a
        · subst e2
          rw [hdead] at hx
          have hx := Option.some.inj hx
          have hb' : (regrown M.blocks i blk s)[i].live = true := hb'
          rw [← hx] at hb'
          cases hb'
        · have hlt : i < M.blocks.size := by omega
          rw [hkeep i hlt e2, Array.getElem?_eq_getElem hlt] at hx
          have hx := Option.some.inj hx
          have hb' : (regrown M.blocks a blk s)[i].live = true := hb'
          show (regrown M.blocks a blk s)[i].kind = _ ∧ _
          rw [← hx] at hb' ⊢
          exact h.1.2.2 i hlt hm hb'
    · rw [blockOf_eq hnew]; exact hpar
    · rw [blockOf_eq hnew, moved_size]; omega
    · obtain ⟨c, h1, h2, h3⟩ := hA.strs i hi
      have hclt : c < M.blocks.size := by
        obtain ⟨b', o', b1, he, hb1, -⟩ := id h3
        cases he
        exact (Array.getElem?_eq_some_iff.mp hb1).1
      refine ⟨c, ?_, by omega, region_frame_at h3 fun _ => hkeep c hclt h2⟩
      have := CommonCodecs.moved_field (M1 := { M with blocks := regrown M.blocks a blk s }) hb hnew rfl (Int.le_refl 0) (by omega) (by omega) h1
      exact this
    · rw [blockOf_eq hnew, moved_size]; omega

/-- The array with room for its next pointer. -/
def Ready (m : Mem) (ctx : Ptr) (xs : List Str) (r : Ptr) (M : Mem) : Prop :=
  Filled m ctx r xs M ∧ Roomy M r xs.length

/-- The place for the next pointer. -/
theorem Filled.place (h : Filled m ctx r xs M) (hR : Roomy M r xs.length) {n : I32} (hn : n.toInt = (xs.length : Int)) :
    ∃ a, r = .obj a 0 ∧ (Ptr.add r 8 (SInt.toInt n)).run M = .ok (.obj a ((8 * xs.length : Nat) : Int), M) := by
  obtain ⟨a, rfl, hroom⟩ := hR
  refine ⟨a, rfl, ?_⟩
  rcases h.2 with ⟨h0, -⟩ | ⟨a', h0, hA⟩
  · cases h0
  cases h0
  obtain ⟨blk, hb, hl, -⟩ := id hA.own
  rw [blockOf_eq hb] at hroom
  rw [hn, run_add hb hl (by omega) (by push_cast; omega)]
  congr 3
  push_cast
  omega

/-- After a call that only made a block: the array, and the store of a
pointer after its last one. -/
theorem Filled.store (h : Filled m ctx (.obj a 0) xs M) (hR : Roomy M (.obj a 0) xs.length) (hG : Grown M M1 ctx)
    {p : Ptr} (hp : p = .null ∨ ∃ c, p = .obj c 0) : ∃ M2,
      (Mem.store (.obj a ((8 * xs.length : Nat) : Int)) p).run M1 = .ok ((), M2) ∧
      Filled m ctx (.obj a 0) xs M2 ∧ FieldIs M2 (.obj a 0) ((8 * xs.length : Nat) : Int) Ptr p ∧
      (blockOf M2 a).data.size = (blockOf M a).data.size ∧ ∀ i, i ≠ a → M2.blocks[i]? = M1.blocks[i]? := by
  obtain ⟨_, he, hroom⟩ := hR
  cases he
  rcases h.2 with ⟨h0, -⟩ | ⟨a', h0, hA⟩
  · cases h0
  cases h0
  have halt := hA.own.lt
  have hold : ∀ i, i < M.blocks.size → M1.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hG.2.1 i hi, Array.getElem?_eq_getElem hi]
  have hown := hA.own.same (hold a halt)
  have hroom1 : 8 * xs.length + 8 ≤ (blockOf M1 a).data.size := by rw [blockOf_local (hold a halt)]; omega
  have hsz : (CVal.encode p).size = 8 := CStr.size_encode_ptr p
  have hacc : AccessOk M1 a ((8 * xs.length : Nat) : Int) 8 8 true :=
    hown.access (k := 8 * xs.length) (n := 8) (al := 8) (by omega) (.inr ⟨by omega, by decide⟩) true
  have hother : ∀ i, i ≠ a → (wr M1 a ((8 * xs.length : Nat) : Int) (CVal.encode p)).blocks[i]? = M1.blocks[i]? :=
    fun i hi => Tree.wr_other M1 _ _ hi
  obtain ⟨blk, hb, -⟩ := id hown
  obtain ⟨blk', hb', hsame, hpar⟩ := wr_block' M1 a ((8 * xs.length : Nat) : Int) (CVal.encode p) hb
  have hdata : blk'.data.size = blk.data.size := by
    have := wr_getElem? M1 a ((8 * xs.length : Nat) : Int) (CVal.encode p) a
    rw [ite_eq_left ⟨by omega, rfl⟩, hb, hb'] at this
    cases Option.some.inj this
    exact Loop.size_write ..
  refine ⟨wr M1 a ((8 * xs.length : Nat) : Int) (CVal.encode p), ?_, ⟨⟨?_, fun i hi => ?_, fun i hi hm hl => ?_⟩,
    .inr ⟨a, rfl, hA.new, hown.wr _ _ _, ?_, ?_, fun i hi => ?_⟩⟩, ?_, ?_, hother⟩
  · rw [CStr.s_store_ptr, s_storeBytes (by rw [hsz]; exact hacc)]
    unfold wr
    rw [ite_eq_left (by omega)]
  · rw [show (wr M1 a _ _).blocks.size = M1.blocks.size from wr_size ..]
    exact Nat.le_trans h.1.1 hG.1
  · have := hA.new
    have := h.1.1
    rw [hother i (by omega), hold i (by omega)]
    exact h.1.2.1 i hi
  · obtain ⟨b1, g1, g2, g3⟩ := wr_inv (Array.getElem?_eq_getElem hi)
    obtain ⟨b2, g4, g5, g6⟩ := wr_block' M1 a ((8 * xs.length : Nat) : Int) (CVal.encode p) g1
    rw [Array.getElem?_eq_getElem hi] at g4
    have g4 := Option.some.inj g4
    rw [g4, g5.1] at hl
    rw [g4, g5.2.1, g6]
    obtain ⟨hi1, he⟩ := Array.getElem?_eq_some_iff.mp g1
    by_cases hlt : i < M.blocks.size
    · have h5 := hold i hlt
      rw [g1, Array.getElem?_eq_getElem hlt] at h5
      rw [Option.some.inj h5] at hl ⊢
      exact h.1.2.2 i hlt hm hl
    · rw [← he] at hl ⊢
      exact hG.2.2 i hi1 (by omega) hl
  · rw [blockOf_eq hb', hpar, ← blockOf_eq hb, blockOf_local (hold a halt)]
    exact hA.parent
  · rw [blockOf_eq hb', hdata, ← blockOf_eq hb]
    omega
  · obtain ⟨c, h1, h2, h3⟩ := hA.strs i hi
    have hclt : c < M.blocks.size := by
      obtain ⟨b', o', b1, he, hb1, -⟩ := id h3
      cases he
      exact (Array.getElem?_eq_some_iff.mp hb1).1
    refine ⟨c, Tree.fieldIs_wr_apart (Tree.fieldIs_local (hold a halt) h1) (.inr (.inl ?_)), h2,
      region_frame_at h3 fun _ => (hother c h2).trans (hold c hclt)⟩
    rw [show CVal.size Ptr = 8 from rfl]
    omega
  · refine Tree.fieldIs_wr_encode (hown.access (k := 0) (n := (blockOf M1 a).data.size) (al := 8) (by omega)
      (.inr ⟨rfl, by decide⟩) true) rfl (Int.zero_add _).symm (by omega) (by simp only [CVal.size]; omega)
      (.inr ⟨by decide, by decide, by simp only [CVal.align]; omega⟩) hsz ?_
    rcases hp with rfl | ⟨c, rfl⟩
    · decide
    · exact Loop.decode_encode_obj _ _
  · rw [blockOf_eq hb', hdata, ← blockOf_eq hb, blockOf_local (hold a halt)]

/-- The next string copied and stored. -/
theorem Filled.put (h : Filled m ctx (.obj a 0) xs M) (hR : Roomy M (.obj a 0) xs.length) (hG : Grown M M1 ctx) {y : Str}
    (hs : IsCStr M1 (.obj M.blocks.size 0) y.slice) : ∃ M2,
      (Mem.store (.obj a ((8 * xs.length : Nat) : Int)) (Ptr.obj M.blocks.size 0)).run M1 = .ok ((), M2) ∧
      Filled m ctx (.obj a 0) (xs ++ [y]) M2 := by
  obtain ⟨M2, h1, h2, h3, h4, h5⟩ := h.store hR hG (.inr ⟨_, rfl⟩)
  obtain ⟨_, he, hroom⟩ := hR
  cases he
  refine ⟨M2, h1, h2.1, .inr ⟨a, rfl, ?_⟩⟩
  rcases h2.2 with ⟨h0, -⟩ | ⟨a', h0, hA⟩
  · cases h0
  cases h0
  have hlt : a < M.blocks.size := by
    rcases h.2 with ⟨h0, -⟩ | ⟨a', h0, hA⟩
    · cases h0
    · cases h0; exact hA.own.lt
  refine ⟨hA.new, hA.own, hA.parent, by rw [h4, List.length_append, List.length_singleton]; exact hroom, fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  by_cases e : i < xs.length
  · obtain ⟨c, g1, g2, g3⟩ := hA.strs i e
    exact ⟨c, g1, g2, by rw [List.getElem_append_left e]; exact g3⟩
  · obtain rfl : i = xs.length := by omega
    refine ⟨_, h3, by omega, ?_⟩
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact region_frame_at hs fun _ => h5 _ (by omega)

/-- NULL stored at the end. -/
theorem Filled.close (h : Filled m ctx (.obj a 0) xs M) (hR : Roomy M (.obj a 0) xs.length) (hx : xs ≠ []) : ∃ M2,
      (Mem.store (.obj a ((8 * xs.length : Nat) : Int)) Ptr.null).run M = .ok ((), M2) ∧ Copied m M2 ctx (.obj a 0) xs := by
  obtain ⟨M2, h1, h2, h3, -⟩ := h.store hR (grown_of_fra (k := 0) (fra_refl _ _) rfl) (.inl rfl)
  refine ⟨M2, h1, h2.1, .inr ⟨hx, a, rfl, ?_⟩⟩
  rcases h2.2 with ⟨h0, -⟩ | ⟨a', h0, hA⟩
  · cases h0
  cases h0
  exact ⟨hA.new, fun i hi => (hA.strs i hi).elim fun c h => ⟨_, h.1, h.2.2⟩, h3⟩
end

/-! ## The port -/

open Aeneas.Std in
/-- One round of the port's loop copies a string up to its first NUL. -/
theorem dup_round {s : Slice Str} {r : alloc.vec.Vec Str} {n : Usize} (hn : n.val < s.val.length)
    (hs : s.val.length < allocBound) (hr : r.val.length < allocBound) : ∃ (y : Str) (r1 : alloc.vec.Vec Str) (n1 : Usize),
      y.slice.val = Loop.cnt (s.val[n.val]'hn).slice.val ∧ r1.val = r.val ++ [y] ∧ n1.val = n.val + 1 ∧
      rmpv_common.common.mp_dup_str_array_loop s r n = rmpv_common.common.mp_dup_str_array_loop s r1 n1 := by
  obtain ⟨y, hy, hyv⟩ := Equiv.bstr0_ok (s.val[n.val]'hn).slice
  obtain ⟨r1, hr1, hrv⟩ := push_eq r (⟨y⟩ : Str) hr
  have hb : n.val + (1#usize : Usize).val ≤ Usize.max := by
    unfold allocBound at hs
    scalar_tac
  obtain ⟨n1, h1, h2⟩ := IcyPort.usize_add hb
  refine ⟨⟨y⟩, r1, n1, hyv, hrv, h2, ?_⟩
  rw [rmpv_common.common.mp_dup_str_array_loop.eq_def s r n]
  have hlt : n < Slice.len s := by scalar_tac
  obtain ⟨z, hz, hzv⟩ := spec_exists (Slice.index_usize_spec s n hn)
  have hy' : rmpv_common.rmpv_misc.bstr.bstr0 (alloc.vec.Vec.deref (s.val[n.val]'hn)) = .ok y := by
    rw [vec_deref, show @rmpv_common.rmpv_misc.bstr.bstr0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
    exact hy
  simp only [hlt, ite_true, hz, hzv, Aeneas.Std.bind_ok, hy', to_vec_u8, hr1, h1]

open Aeneas.Std in
theorem dup_last {s : Slice Str} {r : alloc.vec.Vec Str} {n : Usize} (hn : n.val = s.val.length) :
    rmpv_common.common.mp_dup_str_array_loop s r n = .ok r := by
  rw [rmpv_common.common.mp_dup_str_array_loop.eq_def, ite_eq_right (by scalar_tac)]
end Equiv.CommonStrs

open Lean in
set_option hygiene false in
/-- `MP_TARRAY_GROW` in the run, at the array's state `hF`, whose count `hn`
gives. `hl` says that the strings are few. Leaves the state and its room,
`hR`, under the same names of the memory and the array. -/
macro "strs_grow " hF:ident hn:ident hl:ident " under " ctx:term:max xs:term:max hp:ident hc:ident " of " r:ident : tactic => `(tactic| (
  obtain ⟨sz, d, h1, h2, h3, h4⟩ := ($hF).held $hn $hl
  refine Equiv.Sim.do_once (Equiv.CommonStrs.Ready m $ctx $xs) ?_ ?_
  · refine Equiv.Sim.once ?_
    sim_head
    sim_by h1
    sim_by Equiv.run_lifted h2 _
    refine Equiv.Sim.ite_bind (fun hc' => ?_) (fun hc' => ?_)
    · obtain ⟨k, size, M1, g1, g2, g3, g4, g5, g6⟩ := ($hF).grown $hp $hc $hn $hl (h4 (of_decide_eq_true hc'))
      sim_head
      refine Equiv.Sim.do_once (Equiv.CommonStrs.Ready m $ctx $xs) ?_ ?_
      · refine Equiv.Sim.once ?_
        sim_head
        sim_by g1
        sim_by g2
        sim_by g3
        sim_by g4 _
        exact Equiv.Sim.leaf ⟨_, rfl, g5, g6⟩
      · rintro b M' h
        sim_head
        exact Equiv.Sim.leaf ⟨_, rfl, h⟩
    · sim_head
      exact Equiv.Sim.leaf ⟨_, rfl, $hF, h3 fun h => hc' (decide_eq_true h)⟩
  clear h1 h2 h3 h4 $hF
  rintro $r:ident M ⟨$hF, hR⟩))
