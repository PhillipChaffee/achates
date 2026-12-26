import Equiv.IntOut
import Equiv.SimWidth
import Equiv.TaBuf

/-!
# Integers stored through pointers of the caller's that may be NULL

`mp_guess_lang_from_filename(bstr name, int *lang_start, enum track_flags
*flags)` stores an integer through each pointer that is not NULL, and does
so more than once: it adds flags as it finds them. Where `flags` is NULL it
points at a local of its own instead (`f = flags ? flags : &(..){0}`).

So the caller's memory changes more than once here. `St.wrote_again` is the
store after the first, in the world `Wrote` (`Equiv/SimSplit.lean`), whose
base `mb` is the caller's memory as it is by then, and says what of `mb`
the next base keeps (`Past`). `CellIs` is the integer such a pointer points
to, and `Kept` what a store leaves of everything else the function holds.
`cellS` is the local that stands in for a NULL pointer: it holds the
integer where the pointer is NULL, and anything where it is not. A load or
a store through `f` is one rule for both (`St.load_cell`, `St.store_cell`).
-/

namespace Equiv
open Achates

section
variable {m mb M : Mem} {n k j : Nat} {rs : List (Ptr × Nat)} {fr : List Slot}

/-- The function has written nothing of its caller's so far, and may write
`rs`. -/
theorem St.may_write (hS : St (Still m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (rs : List (Ptr × Nat)) : St (Wrote m n rs m) k fr M := by
  subst hk
  have hW := hS.world
  refine ⟨⟨rfl, unchangedIn_refl _ _, hW.size, hW.old, fun i blk hi hb => ?_⟩, hS.slots,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩
  exact hW.past i blk hi hb

/-- What a store of `sz` bytes at `p` leaves of the caller's memory `mb`:
`mb'` has its blocks, and they differ in those bytes alone. -/
structure Past (mb mb' : Mem) (p : Ptr) (sz : Nat) : Prop where
  size : mb'.blocks.size = mb.blocks.size
  frame : UnchangedIn mb mb' [(p, sz)]
  other : ∀ b o, p = .obj b o → ∀ i, i ≠ b → mb'.blocks[i]? = mb.blocks[i]?

/-- One store more in the regions a function may write. -/
theorem unchangedIn_then {m0 m1 m2 : Mem} {qs : List (Ptr × Nat)} (h1 : UnchangedIn m0 m1 rs)
    (h2 : UnchangedIn m1 m2 qs) (hsz : m2.blocks.size = m1.blocks.size) (hq : ∀ r ∈ qs, r ∈ rs) :
    UnchangedIn m0 m2 rs := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨-, b2, -⟩ := h2
  refine ⟨by omega, fun i hi => ?_, fun i hi hk => ?_⟩
  · obtain ⟨blk1, e1, f1, g1, h1⟩ := b1 i hi
    obtain ⟨hlt1, he1⟩ := Array.getElem?_eq_some_iff.mp e1
    obtain ⟨blk2, e2, f2, g2, h2⟩ := b2 i hlt1
    rw [he1] at f2 g2 h2
    refine ⟨blk2, e2, ?_, g2.trans g1, fun t ht => ?_⟩
    · rw [← f1]
      have := congrArg (fun b : Block => { b with data := m0.blocks[i].data }) f2
      exact this
    · exact (h2 t fun r hr => ht r (hq r hr)).trans (h1 t ht)
  · obtain ⟨blk2, e2, f2, -⟩ := b2 i (by omega)
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp e2
    rw [he]
    have hd := c1 i (by omega) hk
    have := congrArg Block.live f2
    exact this.trans hd

/-- A store in a block of the caller's, after others. -/
theorem St.wrote_again {b : Nat} {o : Int} {sz al : Nat} {bs : Array MByte}
    (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (hacc : AccessOk mb b o sz al true) (hsz : bs.size = sz) (hr : (.obj b o, sz) ∈ rs) :
    ∃ M' mb', (Mem.storeBytes (.obj b o) bs al).run M = .ok ((), M') ∧
      St (Wrote m n rs mb') k fr M' ∧ AccessOk mb' b o sz al true ∧ bytesAt mb' b o sz = bs ∧
      Past mb mb' (.obj b o) sz := by
  subst hk
  have hW := hS.world
  have hb : b < mb.blocks.size := accessOk_lt hacc
  have hbm : b < m.blocks.size := by rw [← hW.bsize]; exact hb
  have hmb : mb.blocks[b]? = some mb.blocks[b] := Array.getElem?_eq_getElem hb
  have hMb : M.blocks[b]? = some mb.blocks[b] := (hW.old b hbm).trans hmb
  have haccM : AccessOk M b o bs.size al true := by
    rw [hsz]
    unfold AccessOk at hacc ⊢
    rw [hmb] at hacc
    rw [hMb]
    exact hacc
  unfold AccessOk at hacc
  rw [hmb] at hacc
  obtain ⟨hl, h0, hn', hro, hal⟩ := hacc
  let g : Block → Block := fun blk => { blk with data := write blk.data o.toNat bs }
  have hget : ∀ (X : Mem) i, ({ X with blocks := X.blocks.modify b g } : Mem).blocks[i]? =
      if b = i then (X.blocks[i]?).map g else X.blocks[i]? := fun X i => by
    simp only [Array.getElem?_modify]
  have hcb : ({ mb with blocks := mb.blocks.modify b g } : Mem).blocks[b]? =
      some (g mb.blocks[b]) := by
    rw [hget, ite_eq_left rfl, hmb]
    rfl
  have hsizeb : ({ mb with blocks := mb.blocks.modify b g } : Mem).blocks.size =
      mb.blocks.size := by simp only [Array.size_modify]
  have hF : UnchangedIn mb { mb with blocks := mb.blocks.modify b g } [(.obj b o, sz)] := by
    refine ⟨Nat.le_of_eq hsizeb.symm, fun i hi => ?_, fun i hi hk => absurd hi (by omega)⟩
    by_cases hib : i = b
    · subst hib
      refine ⟨_, hcb, rfl, size_write _ _ _, fun t ht => ?_⟩
      have h1 := ht _ (List.mem_singleton_self _)
      simp only [ApartAt] at h1
      show (write _ _ _)[t]? = _
      rw [getElem?_write, ite_eq_right (by rw [hsz]; omega)]
    · exact ⟨mb.blocks[i], by
        rw [hget, ite_eq_right (Ne.symm hib)]
        exact Array.getElem?_eq_getElem hi,
        rfl, rfl, fun _ _ => rfl⟩
  refine ⟨_, { mb with blocks := mb.blocks.modify b g }, s_storeBytes haccM,
    ⟨⟨hsizeb.trans hW.bsize, ?_, ?_, fun i hi => ?_, fun i blk hi hblk => ?_⟩, fun i t hi => ?_,
      fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, ?_, ?_, ⟨hsizeb, hF, ?_⟩⟩
  · exact unchangedIn_then hW.frame hF hsizeb fun r h => by
      obtain rfl := List.mem_singleton.mp h
      exact hr
  · show _ ≤ (M.blocks.modify b _).size
    rw [Array.size_modify]
    exact hW.size
  · show (M.blocks.modify b g)[i]? = (mb.blocks.modify b g)[i]?
    simp only [Array.getElem?_modify, hW.old i hi]
  · replace hblk : (M.blocks.modify b g)[i]? = some blk := hblk
    rw [Array.getElem?_modify, ite_eq_right (by omega)] at hblk
    exact hW.past i blk hi hblk
  · obtain ⟨blk, hbk, hs⟩ := hS.slots i t hi
    refine ⟨blk, ?_, hs⟩
    show (M.blocks.modify b g)[_]? = some blk
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
    exact hbk
  · unfold AccessOk
    rw [hcb]
    exact ⟨hl, h0, by rw [size_write]; exact hn', hro, hal⟩
  · simp only [bytesAt, blockOf_eq hcb]
    exact extract_write_same _ _ _ sz hsz (by omega)
  · intro b' o' he i hi
    cases he
    rw [hget, ite_eq_right (Ne.symm hi)]

/-! ## The integer behind a pointer -/

/-- `p` points to the integer `x`, in bytes the C side may write. -/
def CellIs {α : Type} [CVal α] (mb : Mem) (p : Ptr) (x : α) : Prop :=
  ∃ b o, p = .obj b o ∧ AccessOk mb b o (CVal.size α) (CVal.align α) true ∧
    bytesAt mb b o (CVal.size α) = CVal.encode x

/-- Bytes that may be read or written are so past a store. -/
theorem Past.access {mb' : Mem} {q : Ptr} {sz b n' al : Nat} {o : Int} {w : Bool}
    (hP : Past mb mb' q sz) (h : AccessOk mb b o n' al w) : AccessOk mb' b o n' al w := by
  have hlt := accessOk_lt h
  obtain ⟨blk, he, hd, hs, -⟩ := hP.frame.2.1 b hlt
  unfold AccessOk at h ⊢
  rw [Array.getElem?_eq_getElem hlt] at h
  rw [he]
  have hl : blk.live = mb.blocks[b].live := (congrArg Block.live hd :)
  have hr : blk.readonly = mb.blocks[b].readonly := (congrArg Block.readonly hd :)
  have ha : blk.align = mb.blocks[b].align := (congrArg Block.align hd :)
  show blk.live = true ∧ 0 ≤ o ∧ o + n' ≤ blk.data.size ∧ (w = true → blk.readonly = false) ∧
    (al ≤ 1 ∨ (o.toNat % al = 0 ∧ blk.align % al = 0))
  rw [hl, hr, ha, hs]
  exact h

/-- Bytes apart from the ones a store wrote. -/
theorem Past.bytes {mb' : Mem} {q : Ptr} {sz b len al : Nat} {o : Int} {w : Bool}
    (hP : Past mb mb' q sz) (h : AccessOk mb b o len al w) (ha : ApartAt (.obj b o) len q sz) :
    bytesAt mb' b o len = bytesAt mb b o len := by
  have hlt := accessOk_lt h
  unfold AccessOk at h
  rw [Array.getElem?_eq_getElem hlt] at h
  obtain ⟨-, h0, hsz, -⟩ := h
  obtain ⟨blk, he, -, hs, hd⟩ := hP.frame.2.1 b hlt
  simp only [bytesAt, blockOf_eq he, blockOf_eq (Array.getElem?_eq_getElem hlt)]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract, hs]
  split
  · refine hd _ fun r hr => ?_
    obtain rfl := List.mem_singleton.mp hr
    cases q with
    | obj qb qo => simp only [ApartAt] at ha ⊢; omega
    | _ => trivial
  · rfl

/-- A `CellIs` of another pointer, past a store. -/
theorem CellIs.past {α : Type} [CVal α] {mb' : Mem} {p q : Ptr} {x : α} {sz : Nat}
    (h : CellIs mb p x) (hP : Past mb mb' q sz) (ha : ApartAt p (CVal.size α) q sz) :
    CellIs mb' p x := by
  obtain ⟨b, o, rfl, hacc, hby⟩ := h
  exact ⟨b, o, rfl, hP.access hacc, (hP.bytes hacc ha).trans hby⟩

/-- Bytes an integer may be stored into, past a store. -/
theorem IntSlot.past {mb' : Mem} {p q : Ptr} {c sz : Nat} (h : IntSlot mb p c)
    (hP : Past mb mb' q sz) : IntSlot mb' p c := by
  rcases h with rfl | ⟨b, o, rfl, hacc⟩
  · exact .inl rfl
  · exact .inr ⟨b, o, rfl, hP.access hacc⟩

/-- A view in the block of another. -/
theorem OtherView.same_one {p : Ptr} {a r : Agg} (h : OtherView p a) (hr : SameBlock [a] r) :
    OtherView p r :=
  OtherView.same (fun x hx => by
    obtain rfl : x = a := by simpa using hx
    exact h) hr

/-- A view in another block, past a store. -/
theorem IsBstr.past_store {mb' : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {q : Ptr}
    {sz : Nat}
    (h : IsBstr mb v s) (hP : Past mb mb' q sz) (hv : OtherView q v) (hq : ∃ b o, q = .obj b o) :
    IsBstr mb' v s := by
  obtain ⟨hsz, p, hp, hl, hr⟩ := h
  obtain ⟨vb, vo, rfl⟩ := region_obj hr
  refine ⟨hsz, _, hp, hl, region_frame_at hr fun hlt => ?_⟩
  obtain ⟨qb, qo, rfl⟩ := hq
  exact hP.other qb qo rfl vb fun he => hv qb qo vb vo rfl hp he.symm

/-- The integer in the memory after the function, as its theorem says it. -/
theorem CellIs.out {α : Type} [CVal α] {M' : Mem} {p : Ptr} {x : α} (h : CellIs mb p x)
    (hU : Unchanged mb M') (hx : CVal.decode (CVal.encode x) = .ok x) (hsz : 0 < CVal.size α) :
    FieldIs M' p 0 α x := by
  obtain ⟨b, o, rfl, hacc, hby⟩ := h
  refine fieldIs_of_block (sameOld_of_unchanged hU b (accessOk_lt hacc)) ⟨.obj b o, ?_, ?_⟩
  all_goals
    have hb := Array.getElem?_eq_getElem (accessOk_lt hacc)
    unfold AccessOk at hacc
    rw [hb] at hacc
    obtain ⟨hl, h0, hsz, -, hal⟩ := hacc
  · have := run_add (es := 1) (i := 0) (off := o) hb hl (by omega) (by omega)
    rwa [Int.zero_mul, Int.add_zero] at this
  · refine run_load hb hl h0 hsz hal ?_
    simp only [bytesAt, blockOf_eq hb] at hby
    exact (congrArg CVal.decode hby).trans hx

/-- A store through a pointer that is not NULL. -/
theorem St.store_out {α : Type} [CVal α] {p : Ptr} (x : α)
    (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (hp : IntSlot mb p (CVal.size α)) (hal : CVal.align α = CVal.size α) (h0 : p ≠ .null)
    (hnb : CVal.noBytes x = none)
    (hsz : (CVal.encode x).size = CVal.size α) (hr : (p, CVal.size α) ∈ rs) :
    ∃ M' mb', (Mem.store p x).run M = .ok ((), M') ∧ St (Wrote m n rs mb') k fr M' ∧
      CellIs mb' p x ∧ Past mb mb' p (CVal.size α) := by
  rcases hp with rfl | ⟨b, o, rfl, hacc⟩
  · exact absurd rfl h0
  · replace hacc : AccessOk mb b o (CVal.size α) (CVal.align α) true := by
      rw [hal]
      exact hacc
    obtain ⟨M', mb', h1, h2, h3, h4, h5⟩ := hS.wrote_again hk hn hacc hsz hr
    refine ⟨M', mb', ?_, h2, ⟨b, o, rfl, h3, h4⟩, h5⟩
    unfold Mem.store
    rw [hnb]
    exact h1

/-! ## The local that stands in for a NULL pointer -/

open Classical in
/-- A local that holds the integer `x` where `c` holds, and anything where
it does not. -/
noncomputable def cellS (c : Prop) (α : Type) [CVal α] (x : α) : Slot :=
  slotS (CVal.size α) (CVal.align α) fun d => c → CVal.decode d = .ok x

/-- The cell of a function that was given a place for the integer. -/
theorem St.cell_unused {W : Mem → Prop} {α : Type} [CVal α] (x : α) {c : Prop}
    {Q : Array MByte → Prop}
    (hS : St W k fr M) (hc : ¬ c)
    (hj : fr[j]? = some (slotS (CVal.size α) (CVal.align α) Q)) :
    St W k (fr.set j (cellS c α x)) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz, fun h => absurd h hc⟩

/-- The cell once its first value is stored. -/
theorem St.cell_val {W : Mem → Prop} {α : Type} [CVal α] {x : α} (c : Prop) (hS : St W k fr M)
    (hj : fr[j]? = some (valS α (some x))) : St W k (fr.set j (cellS c α x)) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, hx⟩ => ⟨hl, hro, hal, hsz, fun _ => hx x rfl⟩

/-- The load of the integer. -/
theorem St.load_cell {α : Type} [CVal α] {p f : Ptr} {x : α} (hS : St (Wrote m n rs mb) k fr M)
    (hk : k = m.blocks.size) (hj : fr[j]? = some (cellS (p = .null) α x))
    (hf : f = if p = .null then .obj (k + j) 0 else p) (hc : p ≠ .null → CellIs mb p x)
    (hx : CVal.decode (CVal.encode x) = .ok x) : (Mem.load α f).run M = .ok (x, M) := by
  subst hf
  by_cases h0 : p = .null
  · rw [ite_eq_left h0]
    refine hS.load hj (le_refl _) (by omega) (.inr ⟨Nat.zero_mod _, Nat.mod_self _⟩)
      fun d hd hQ => ?_
    have e : d.extract (0 : Int).toNat ((0 : Int).toNat + CVal.size α) = d := by
      rw [← hd, Int.toNat_zero, Nat.zero_add]
      exact Array.extract_size
    rw [e]
    exact hQ h0
  · rw [ite_eq_right h0]
    obtain ⟨b, o, rfl, hacc, hby⟩ := hc h0
    have hlt := accessOk_lt hacc
    have hb := Array.getElem?_eq_getElem hlt
    have hM : M.blocks[b]? = some mb.blocks[b] :=
      (hS.world.old b (by rw [← hS.world.bsize]; exact hlt)).trans hb
    unfold AccessOk at hacc
    rw [hb] at hacc
    obtain ⟨hl, h1, hsz, -, hal⟩ := hacc
    refine run_load hM hl h1 hsz hal ?_
    simp only [bytesAt, blockOf_eq hb] at hby
    exact (congrArg CVal.decode hby).trans hx

/-- The store of another. -/
theorem St.store_cell {α : Type} [CVal α] {p f : Ptr} {x : α} (y : α)
    (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (hj : fr[j]? = some (cellS (p = .null) α x))
    (hf : f = if p = .null then .obj (k + j) 0 else p) (hc : p ≠ .null → CellIs mb p x)
    (hsz : ∀ z : α, (CVal.encode z).size = CVal.size α) (hr : (p, CVal.size α) ∈ rs)
    (hy : CVal.decode (CVal.encode y) = .ok y) (hnb : CVal.noBytes y = none) :
    ∃ M' mb', (Mem.store f y).run M = .ok ((), M') ∧
      St (Wrote m n rs mb') k (fr.set j (cellS (p = .null) α y)) M' ∧
      (p ≠ .null → CellIs mb' p y) ∧
      (mb' = mb ∨ p ≠ .null ∧ Past mb mb' p (CVal.size α)) := by
  subst hf
  have he : ∀ q, Mem.store q y = Mem.storeBytes q (CVal.encode y) (CVal.align α) := fun q => by
    unfold Mem.store
    rw [hnb]
  rw [he]
  by_cases h0 : p = .null
  · rw [ite_eq_left h0]
    obtain ⟨M', h1, h2⟩ := hS.store (Q' := fun d => p = .null → CVal.decode d = .ok y)
      (bs := CVal.encode y) (a := CVal.align α) hj (le_refl _) (by rw [hsz]; omega)
      (.inr ⟨Nat.zero_mod _, Nat.mod_self _⟩) fun d hd _ _ => by
        rw [Int.toNat_zero, Loop.write_all _ _ (by rw [hsz, hd]), hy]
    exact ⟨M', mb, h1, h2, fun h => absurd h0 h, .inl rfl⟩
  · rw [ite_eq_right h0]
    obtain ⟨b, o, rfl, hacc, hby⟩ := hc h0
    obtain ⟨M', mb', h1, h2, h3, h4, h5⟩ := hS.wrote_again hk hn hacc (hsz y) hr
    refine ⟨M', mb', h1, ⟨h2.world, fun i s hi => ?_, fun M1 i f hi hd hW => ?_⟩,
      fun _ => ⟨b, o, rfl, h3, h4⟩, .inr ⟨h0, h5⟩⟩
    · by_cases hij : i = j
      · subst hij
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1] at hi
        cases hi
        obtain ⟨blk, hb, hl, hro, ha, hz, -⟩ := h2.slots _ _ hj
        exact ⟨blk, hb, hl, hro, ha, hz, fun h => absurd h h0⟩
      · rw [List.getElem?_set_ne (Ne.symm hij)] at hi
        exact h2.slots i s hi
    · exact h2.keep M1 i f (by simpa only [List.length_set] using hi) hd hW

end
end Equiv
