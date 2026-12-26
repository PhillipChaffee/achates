import Equiv.SimRead
import Equiv.TaLoop
import Equiv.Outs

/-!
# A reader that has locals and calls other functions

`json.c`'s `read_str`, `read_sub` and `json_parse` hold structs of their
own while they read, and call functions that write them: what
`Equiv.Read.At` (`Equiv/Read.lean`) says of the place in the text, through
a local made and ended, through a callee whose theorem frames the memory
one way or another, and the static objects past all of these.
-/

namespace Equiv.Read
open Achates Equiv.Tree

section
variable {m M M' : Mem} {rs rs' : List (Ptr × Nat)} {ks : List Nat}

/-! ## The frame -/

theorem apart_byte {b : Nat} {o j : Int} {n k : Nat} {q : Ptr} (h : ApartAt (.obj b o) n q k)
    (h0 : o ≤ j) (h1 : j < o + n) : ApartAt (.obj b j) 1 q k := by
  cases q with
  | obj b' o' =>
    simp only [ApartAt] at h ⊢
    omega
  | _ => trivial

/-- Bytes apart from what the call wrote. -/
theorem GrownBy.region (h : GrownBy M M' rs) {b : Nat} {o : Int} {x : List Aeneas.Std.U8}
    (hr : Region M (.obj b o) x) (ha : ∀ r ∈ rs, ApartAt (.obj b o) x.length r.1 r.2) :
    Region M' (.obj b o) x := by
  obtain ⟨b1, o1, blk, he, hb, hl, h0, hsz, hd⟩ := hr
  cases he
  obtain ⟨blk', hb', e, hs, hj, -⟩ := h.2.1 b blk hb
  refine ⟨b, o, blk', rfl, hb', (block_but e).1.trans hl, h0, by rw [hs]; exact hsz, fun i hi => ?_⟩
  rw [hj _ fun r hr => apart_byte (ha r hr) (by omega) (by omega)]
  exact hd i hi

/-- A member apart from what the call wrote. -/
theorem GrownBy.field (h : GrownBy M M' rs) {α : Type} [CVal α] {b : Nat} {o k : Int} {v : α}
    (hf : FieldIs M (.obj b o) k α v)
    (ha : ∀ r ∈ rs, ApartAt (.obj b (o + k)) (CVal.size α) r.1 r.2) :
    FieldIs M' (.obj b o) k α v := by
  obtain ⟨blk, hb, hl, h0, hn, hal, hd⟩ := fieldIs_blk.mp hf
  obtain ⟨blk', hb', e, hs, hj, -⟩ := h.2.1 b blk hb
  obtain ⟨e1, -, e3, -⟩ := block_but e
  refine fieldIs_blk.mpr ⟨blk', hb', e1.trans hl, h0, by rw [hs]; exact hn, by rw [e3]; exact hal,
    ?_⟩
  rw [← hd]
  congr 1
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract, hs]
  split
  · exact hj _ fun r hr => apart_byte (ha r hr) (by omega) (by omega)
  · rfl

/-- The static objects, where none of the regions is in one. -/
theorem GrownBy.statics {init : Achates.M Unit} (h : GrownBy m M rs ks) (hs : StaticsReady init m)
    (hk : Keeps init) (hr : ∀ r ∈ rs, NotStatic init r.1) : StaticsReady init M := by
  obtain ⟨m0, h0, hx⟩ := hs
  have hpl := plain_init hk h0
  refine ⟨m0, h0, Nat.le_trans hx.1 h.1, fun i hi => ?_⟩
  obtain ⟨blk', hb', e, hsz, hj, hp⟩ := h.2.1 i _ (hx.2 i hi)
  rw [hb']
  congr 1
  have hdata : blk'.data = m0.blocks[i].data := by
    apply Array.ext_getElem?
    intro j
    refine hj j fun r hr' => ?_
    have := hr r hr' m0 h0
    cases hq : r.1 with
    | obj pb po =>
      have := this pb po hq
      simp only [ApartAt]
      omega
    | _ => trivial
  have hpar : blk'.parent = m0.blocks[i].parent := by
    rcases hp with hp | ⟨j, hp, -⟩
    · exact hp
    · rw [(hpl i hi).2] at hp
      cases hp
  rw [← e, ← hdata, ← hpar]

/-- A local made. -/
theorem GrownBy.local (h : GrownBy m M rs ks) (x : Block) :
    GrownBy m { M with blocks := M.blocks.push x } rs (M.blocks.size :: ks) := by
  have hs := h.1
  have h' : GrownBy m M rs (M.blocks.size :: ks) :=
    ⟨h.1, h.2.1, fun i blk hi hni hb hl =>
      h.2.2 i blk hi (fun hc => hni (List.mem_cons_of_mem _ hc)) hb hl⟩
  refine h'.new (by simp) (fun i hi => ?_) fun i blk hi hni hb hl => ?_
  · simp only [Array.getElem?_push, show ¬ i = M.blocks.size by omega, ite_false]
  · simp only [Array.getElem?_push] at hb
    rw [ite_eq_right (fun he => hni (by rw [he]; exact List.mem_cons_self))] at hb
    exact h'.2.2 i blk hi hni hb hl

/-- A local ended. -/
theorem GrownBy.ends {k : Nat} (h : GrownBy m M rs (k :: ks)) (hk : m.blocks.size ≤ k) :
    GrownBy m { M with blocks := M.blocks.modify k kill } rs ks := by
  refine ⟨by simpa using h.1, fun i blk hb => ?_, fun i blk hi hni hb hl => ?_⟩
  · have hi := (Array.getElem?_eq_some_iff.mp hb).1
    rw [kill_get_ne M (by omega)]
    exact h.2.1 i blk hb
  · by_cases hik : k = i
    · subst hik
      simp only [Array.getElem?_modify, ite_true] at hb
      cases hx : M.blocks[k]? with
      | none => rw [hx] at hb; cases hb
      | some b0 => rw [hx] at hb; cases hb; cases hl
    · rw [kill_get_ne M hik] at hb
      refine h.2.2 i blk hi (fun hc => ?_) hb hl
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hik rfl
      · exact hni hc

/-- A callee that allocates nothing. -/
theorem grownBy_of_unchangedIn (h : UnchangedIn M M' rs) : GrownBy M M' rs := by
  refine ⟨h.1, fun i blk hb => ?_, fun i blk hi _ hb hl => ?_⟩
  · obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', e, hsz, hj⟩ := h.2.1 i hi
    have hp : blk'.parent = M.blocks[i].parent := by rw [← e]
    refine ⟨blk', hb', ?_, hsz, hj, .inl hp⟩
    rw [← hp]
    exact e
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [h.2.2 i hlt hi] at hl
    cases hl

/-- A callee that filled an empty talloc buffer. -/
theorem grownBy_of_taGrownIn {p : Ptr} (h : TaGrownIn M M' p .null rs) :
    GrownBy M M' ((p, 16) :: rs) := by
  refine ⟨h.1, fun i blk hb => ?_, fun i blk hi _ hb hl => ?_⟩
  · obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', e1, e2, e3, e4, e5, hsz, hj, hp⟩ := h.2.1 i hi (by simp [parentOf])
    refine ⟨blk', hb', ?_, hsz, fun j hj' =>
      hj j (hj' _ List.mem_cons_self) fun r hr => hj' r (List.mem_cons_of_mem _ hr), ?_⟩
    · generalize M.blocks[i] = B at *
      cases B
      cases blk'
      simp only at e1 e2 e3 e4 e5
      simp only [e1, e2, e3, e4, e5]
    · rcases hp with hp | ⟨hp, -⟩ | ⟨j, hp, hj, -⟩
      · exact .inl hp
      · simp [parentOf] at hp
      · exact .inr ⟨j, hp, hj⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact h.2.2 i hlt (.inl hi) hl

end

/-! ## The place in the text -/

section
variable {m M M' : Mem} {rs rs' : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int}
  {b : Nat} {o : Int} {s : List Aeneas.Std.U8} {pos : Nat}

/-- Through a callee that may write what the caller may: where the cursor
and the text are after it is the callee's to say. -/
theorem At.call (h : At m M rs ks bs os b o s pos) (hg : GrownBy M M' rs')
    (hr : ∀ i j : Nat, i < m.blocks.size → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
      ∀ r ∈ rs', ApartAt (.obj i j) 1 r.1 r.2) {s' : List Aeneas.Std.U8} {pos' : Nat}
    (hsrc : FieldIs M' (.obj bs os) 0 Ptr (.obj b (o + (pos' : Int))))
    (htext : Region M' (.obj b o) (s' ++ [⟨0⟩])) (hlen : s'.length = s.length)
    (hle : pos' ≤ s'.length) : At m M' rs ks bs os b o s' pos' :=
  ⟨h.grown.trans hg hr, ⟨hg.access h.room.src, by rw [hlen]; exact hg.access h.room.text,
    by rw [hlen]; exact h.room.apart⟩, hsrc, htext, hle, h.srcIn, by rw [hlen]; exact h.textIn⟩

/-- Through a callee that moves the cursor alone. -/
theorem At.eaten (h : At m M rs ks bs os b o s pos)
    (hU : UnchangedIn M M' [(.obj bs os, 8)]) {pos' : Nat}
    (hF : FieldIs M' (.obj bs os) 0 Ptr (.obj b (o + (pos' : Int)))) (hle : pos' ≤ s.length) :
    At m M' rs ks bs os b o s pos' := by
  have hg := grownBy_of_unchangedIn hU
  refine h.call hg (fun i j _ ha r hr => ?_) hF (hg.region h.text fun r hr => ?_) rfl hle
  · rw [List.mem_singleton.mp hr]
    exact ha _ h.srcIn
  · rw [List.mem_singleton.mp hr]
    have := h.room.apart
    simp only [ApartAt, List.length_append, List.length_singleton] at this ⊢
    omega

/-- A local made: its block is the next, `n` bytes, and it can be written. -/
theorem At.alloca (h : At m M rs ks bs os b o s pos) {n al : Nat} (hn : n < Mem.allocLimit) :
    ∃ M', (Mem.alloca n al).run M = .ok (.obj M.blocks.size 0, M') ∧
      At m M' rs (M.blocks.size :: ks) bs os b o s pos ∧ AccessOk M' M.blocks.size 0 n al true ∧
      M'.blocks.size = M.blocks.size + 1 ∧
      ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  have hf : ∀ x : Block, ∀ i, i < M.blocks.size →
      ({ M with blocks := M.blocks.push x } : Mem).blocks[i]? = M.blocks[i]? := fun x i hi => by
    simp only [Array.getElem?_push, show ¬ i = M.blocks.size by omega, ite_false]
  refine ⟨_, s_alloca _ _ _ hn, ⟨h.grown.local _, ⟨?_, ?_, h.room.apart⟩, fieldIs_push _ h.src,
    region_frame h.text (hf _), h.le, h.srcIn, h.textIn⟩, ?_, by simp, hf _⟩
  · exact (accessOk_push M _ (accessOk_lt h.room.src) _ _ _ _).mpr h.room.src
  · exact (accessOk_push M _ (accessOk_lt h.room.text) _ _ _ _).mpr h.room.text
  · refine (accessOk_push_new _ _ _ _ _ _).mpr ⟨rfl, Int.le_refl _, by simp, fun _ => rfl, ?_⟩
    exact .inr ⟨Nat.zero_mod _, Nat.mod_self _⟩

/-- A local ended, which is neither the cursor's block nor the text's. -/
theorem At.ends {k : Nat} (h : At m M rs (k :: ks) bs os b o s pos) (hk : m.blocks.size ≤ k)
    (hs : k ≠ bs) (hb : k ≠ b) :
    At m { M with blocks := M.blocks.modify k kill } rs ks bs os b o s pos := by
  refine ⟨h.grown.ends hk, ⟨?_, ?_, h.room.apart⟩, fieldIs_kill h.src hs,
    region_frame_at h.text fun _ => kill_get_ne M hb, h.le, h.srcIn, h.textIn⟩
  · exact (accessOk_local (kill_get_ne M hs) _ _ _ _).mpr h.room.src
  · exact (accessOk_local (kill_get_ne M hb) _ _ _ _).mpr h.room.text

/-- `At.ends`, for two locals made one after the other. -/
theorem At.ends_two {k l : Nat} (h : At m M rs [l, k] bs os b o s pos) (hk : m.blocks.size ≤ k)
    (hl : m.blocks.size ≤ l) (hs : k ≠ bs ∧ l ≠ bs) (hb : k ≠ b ∧ l ≠ b) :
    ∃ M', (Mem.popFrame [.obj k 0, .obj l 0]).run M = .ok ((), M') ∧ At m M' rs [] bs os b o s pos ∧
      ∀ i, i ≠ k → i ≠ l → M'.blocks[i]? = M.blocks[i]? := by
  have h' : At m M rs [k, l] bs os b o s pos :=
    ⟨⟨h.grown.1, h.grown.2.1, fun i blk hi hni hb hl =>
      h.grown.2.2 i blk hi (fun hc => hni (by simp only [List.mem_cons] at hc ⊢; tauto)) hb hl⟩,
      h.room, h.src, h.text, h.le, h.srcIn, h.textIn⟩
  refine ⟨_, rfl, (h'.ends hk hs.1 hb.1).ends hl hs.2 hb.2, fun i h1 h2 => ?_⟩
  exact (kill_get_ne _ (Ne.symm h2)).trans (kill_get_ne _ (Ne.symm h1))

/-- A local `struct bstr` made empty. -/
theorem At.empty (h : At m M rs ks bs os b o s pos) {k : Nat} (hk : m.blocks.size ≤ k)
    (hs : k ≠ bs) (hb : k ≠ b) (ha : AccessOk M k 0 16 8 true) :
    ∃ M1, (Mem.store (.obj k 0) Ptr.null).run M = .ok ((), M1) ∧
      (Ptr.add (.obj k 0) 1 8).run M1 = .ok (.obj k 8, M1) ∧
      ∃ M2, (Mem.zero (.obj k 8) 8).run M1 = .ok ((), M2) ∧ At m M2 rs ks bs os b o s pos ∧
        TaBstr M2 (.obj k 0) .null [] ∧ M2.blocks.size = M.blocks.size ∧
        ∀ i, i ≠ k → M2.blocks[i]? = M.blocks[i]? := by
  have h8 : (CVal.encode Ptr.null).size = 8 := CStr.size_encode_ptr _
  have hz : (Array.replicate 8 (MByte.byte 0)) = CVal.encode (UInt.ofNat 64 0) := by decide
  have hz8 : (CVal.encode (UInt.ofNat 64 0)).size = 8 := CStr.size_encode_uint _
  have ha' := (accessOk_wr M k 0 (CVal.encode Ptr.null) k 0 16 8 true).mpr ha
  have hap : ApartAt (.obj k 0) 16 (.obj bs os) 8 := .inl hs
  have hat : ApartAt (.obj k 0) 16 (.obj b o) (s.length + 1) := .inl hb
  have hacc : AccessOk M k 0 8 8 true := by
    unfold AccessOk at ha ⊢
    split at ha
    · exact ⟨ha.1, ha.2.1, by omega, ha.2.2.2⟩
    · exact ha.elim
  have hacc1 : AccessOk (wr M k 0 (CVal.encode Ptr.null)) k 8 8 1 true := by
    unfold AccessOk at ha' ⊢
    split at ha'
    · exact ⟨ha'.1, by omega, by omega, ha'.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact ha'.elim
  refine ⟨wr M k 0 (CVal.encode Ptr.null), ?_, ?_,
    wr (wr M k 0 (CVal.encode Ptr.null)) k 8 (CVal.encode (UInt.ofNat 64 0)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h8]
    exact hacc
  · rw [s_add (addOk_slot ha' (by decide) (by decide))]
    rfl
  · show (Mem.storeBytes (.obj k 8) (Array.replicate 8 (MByte.byte 0)) 1).run _ = _
    rw [hz, run_storeBytes_if, ite_eq_left]
    rw [hz8]
    exact hacc1
  · exact (h.wr_slot (.inr hk) hap hat (Int.le_refl _) (by rw [h8]; omega)).wr_slot (.inr hk) hap
      hat
      (by omega) (by rw [hz8]; omega)
  · refine ⟨⟨k, 0, rfl, (accessOk_wr _ _ _ _ _ _ _ _ _).mpr ha'⟩, ?_, ?_, .inl ⟨rfl, rfl⟩,
      fun _ _ _ _ _ h => by cases h⟩
    · exact fieldIs_wr_apart (fieldIs_wr_encode ha rfl rfl (Int.le_refl _) (by decide)
        (by decide) h8 decode_encode_null) (.inr (.inl (by decide)))
    · exact fieldIs_wr_encode ha' rfl rfl (by decide) (by decide) (by decide) hz8
        (Loop.decode_encode_uint (by decide) _)
  · simp
  · intro i hi
    rw [wr_getElem?, ite_eq_right (fun h => hi h.2.symm), wr_getElem?,
      ite_eq_right (fun h => hi h.2.symm)]

/-- A `struct bstr` stored whole in a local. -/
theorem At.put_bstr (h : At m M rs ks bs os b o s pos) {k : Nat} (hk : m.blocks.size ≤ k)
    (hs : k ≠ bs) (hb : k ≠ b) (ha : AccessOk M k 0 16 8 true) {a : Agg}
    {x : Aeneas.Std.Slice Aeneas.Std.U8} (hv : IsBstr M a x) (hv' : OtherView (.obj k 0) a) :
    ∃ M', (Mem.storeAgg (.obj k 0) a 8).run M = .ok ((), M') ∧ At m M' rs ks bs os b o s pos ∧
      BstrIn M' (.obj k 0) x ∧ bytesAt M' k 0 16 = a.bytes ∧ M'.blocks.size = M.blocks.size ∧
      ∀ i, i ≠ k → M'.blocks[i]? = M.blocks[i]? := by
  have h16 : a.bytes.size = 16 := hv.1
  have hf : ∀ i, i ≠ k → (wr M k 0 a.bytes).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [wr_getElem?, ite_eq_right (fun h => hi h.2.symm)]
  have hby : bytesAt (wr M k 0 a.bytes) k 0 16 = a.bytes := by
    have ha0 := ha
    unfold AccessOk at ha0
    split at ha0
    · rename_i blk hb
      rw [bytesAt_wr_in M k 0 0 a.bytes 16 hb (Int.le_refl _) (Int.le_refl _) (by rw [h16])
        ha0.2.2.1]
      exact extract_all _ _ h16
    · exact ha0.elim
  refine ⟨wr M k 0 a.bytes, ?_, h.wr_slot (.inr hk) (.inl hs) (.inl hb) (Int.le_refl _)
    (by rw [h16]), ?_, hby, by simp, hf⟩
  · show (Mem.storeBytes (.obj k 0) a.bytes 8).run M = _
    rw [run_storeBytes_if, ite_eq_left]
    rw [h16]
    exact ha
  · refine ⟨k, 0, a, rfl, (accessOk_wr _ _ _ _ _ _ _ _ _).mpr ha, hby, ?_, hv'⟩
    obtain ⟨h1, p, h2, h3, h4⟩ := hv
    obtain ⟨b1, o1, blk, rfl, hb1, rest⟩ := h4
    refine ⟨h1, _, h2, h3, b1, o1, blk, rfl, ?_, rest⟩
    rw [hf b1 (fun he => hv' k 0 b1 o1 rfl h2 he.symm)]
    exact hb1

end

end Equiv.Read
