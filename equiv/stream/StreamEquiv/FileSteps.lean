import StreamEquiv.FileUrl
import StreamEquiv.FilePort
import Equiv.FileHost
import Equiv.SimKnown
import Equiv.StaticWalk
import Equiv.CStrMoved
import Equiv.ReadValue
import StreamEquiv.CbSteps
import StreamEquiv.TreeSteps
import StreamEquiv.OpenSteps
import StreamEquiv.StrtolLen

/-!
# The steps of the open of a file

`stream_file.c`'s `open_f` fills its `priv` from a compound literal, finds a
number behind the scheme of the URL (`strstr`, `strtol`), asks for the `errno`
of an `open` that failed, asks its own `get_size`, and may keep a path it made
(`Newborn.opened_file`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-! ## The `priv` -/

/-- The bytes of `(struct priv) {.fd = -1}`. -/
def privInit : Array MByte := CVal.encode (SInt.ofInt 32 (-1) : I32) ++ Array.replicate 20 (.byte 0)

/-- `d` starts with the first `k` bytes of `D`. -/
def Upto (D : Array MByte) (k : Nat) (d : Array MByte) : Prop := ∀ i, i < k → d[i]? = D[i]?

theorem Upto.write {D d bs : Array MByte} {k : Nat} (h : Upto D k d) (hd : k + bs.size ≤ d.size)
    (hb : D.extract k (k + bs.size) = bs) (hD : k + bs.size ≤ D.size) : Upto D (k + bs.size) (write d k bs) := by
  intro i hi
  rw [getElem?_write]
  by_cases hk : k ≤ i
  · rw [ite_eq_left ⟨hk, by omega, by omega⟩]
    have h1 : (D.extract k (k + bs.size))[i - k]? = bs[i - k]? := by rw [hb]
    rw [Array.getElem?_extract, ite_eq_left (by omega)] at h1
    rw [← h1, show k + (i - k) = i by omega, Array.getElem?_eq_getElem (by omega)]
    rfl
  · rw [ite_eq_right (by omega)]
    exact h i (by omega)

/-- The members of `struct priv`. -/
def fileCells (fd : I32) (cl poll reg app : Bool) (sz : I64) (k : Ptr) : List Cell :=
  [valC 0 fd, valC 4 cl, valC 5 poll, valC 6 reg, valC 7 app, valC 8 sz, valC 16 k]

theorem upto_cells {d : Array MByte} (hd : d.size = 24) (h : Upto privInit 24 d) :
    CellsS (fileCells (SInt.ofInt 32 (-1)) false false false false 0 .null) d := by
  have he : d = privInit := Array.ext_getElem? fun i => by
    by_cases hi : i < 24
    · exact h i hi
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by
        have : privInit.size = 24 := by decide
        omega)]
  subst he
  simp only [CellsS, fileCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [valC]; decide)

section
variable {W : Mem → Prop} {k j : Nat} {fr : List Slot} {M : Mem}

theorem _root_.Equiv.St.upto_store {D : Array MByte} {z al e : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z al (Upto D e))) (o : Nat) {bs : Array MByte} {a : Nat} (ho : o = e)
    (hz : o + bs.size ≤ z) (ha : a ≤ 1 ∨ (o % a = 0 ∧ al % a = 0))
    (hb : D.extract o (o + bs.size) = bs) (hD : o + bs.size ≤ D.size) :
    ∃ M', (Mem.storeBytes (.obj (k + j) o) bs a).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS z al (Upto D (o + bs.size)))) M' := by
  subst ho
  exact hS.store hj (by omega) (by omega) (by simpa using ha) fun d hd h => by
    rw [Int.toNat_natCast]
    exact h.write (by omega) hb hD

theorem _root_.Equiv.St.raw_upto {D : Array MByte} {z al : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (rawS z al)) : St W k (fr.set j (slotS z al (Upto D 0))) M :=
  hS.retype hj fun _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

end

section
variable {W : Mem → Prop} {k j : Nat} {fr : List Slot} {M : Mem}

/-- `.fd = -1`, stored in the literal. -/
theorem _root_.Equiv.St.literal_fd (hS : St W k fr M) (hj : fr[j]? = some (rawS 24 8)) :
    ∃ M', (Mem.store (.obj (k + j) 0) (SInt.ofInt 32 (-1) : I32)).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS 24 8 (Upto privInit 4))) M' := by
  obtain ⟨M', hrun, h⟩ := (hS.raw_upto (D := privInit) hj).upto_store (j := j)
    (by rw [List.getElem?_set, if_pos rfl, if_pos (List.getElem?_eq_some_iff.mp hj).1]) 0
    (bs := CVal.encode (SInt.ofInt 32 (-1) : I32)) (a := 4) rfl (by decide) (.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  rw [List.set_set] at h
  exact ⟨M', hrun, h⟩

/-- A member of the literal without an initialiser. -/
theorem _root_.Equiv.St.literal_zero (hS : St W k fr M) {o n : Nat}
    (hj : fr[j]? = some (slotS 24 8 (Upto privInit o))) (hz : o + n ≤ 24)
    (hb : privInit.extract o (o + n) = Array.replicate n (.byte 0)) :
    ∃ M', (Mem.zero (.obj (k + j) o) n).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS 24 8 (Upto privInit (o + n)))) M' := by
  have hs : privInit.size = 24 := by decide
  have := hS.upto_store (j := j) hj o (bs := Array.replicate n (.byte 0)) (a := 1) rfl (by simpa using hz)
    (.inl (Nat.le_refl _)) (by simpa using hb) (by simpa [hs] using hz)
  rw [Array.size_replicate] at this
  exact this

end

/-! ## Where the number starts -/

section
open Equiv.Loop Equiv.Moved

/-- The bytes that two strings with a `strncmp` of 0 share. -/
theorem ncmp_same (s t : List Aeneas.Std.U8) :
    ∀ k i, ncmp s t k i = 0 → (∀ j, i ≤ j → j < i + k → cat t j ≠ 0#u8) →
      ∀ j, i ≤ j → j < i + k → cat s j = cat t j := by
  intro k
  induction k with
  | zero => intro i _ _ j h1 h2; omega
  | succ k ih =>
    intro i h hs j h1 h2
    simp only [ncmp] at h
    by_cases hd : cat s i = cat t i
    · rw [if_pos hd, if_neg (hd ▸ hs i (Nat.le_refl _) (by omega))] at h
      by_cases hj : j = i
      · exact hj ▸ hd
      · exact ih (i + 1) h (fun j' h3 h4 => hs j' (by omega) (by omega)) j (by omega) (by omega)
    · rw [if_neg hd] at h
      exact absurd (Aeneas.Std.UScalar.eq_of_val_eq (by omega)) hd

/-- A string that starts with the literal `t`, up to its NUL. -/
theorem starts_with {s t : List Aeneas.Std.U8} (ht : ∀ x ∈ t, x ≠ 0#u8)
    (h : ncmpI s t t.length = 0#i32) : t <+: cnt s ∧ t.length ≤ s.length := by
  have hv := congrArg Aeneas.Std.IScalar.val h
  rw [ncmpI_val] at hv
  have hcat : ∀ j (hj : j < t.length), cat t j = t[j] := fun j hj => by
    simp [cat, List.getD, List.getElem?_eq_getElem hj]
  have hne : ∀ j, 0 ≤ j → j < 0 + t.length → cat t j ≠ 0#u8 := fun j _ hj => by
    rw [hcat j (by omega)]
    exact ht _ (List.getElem_mem _)
  have hs := ncmp_same s t t.length 0 hv hne
  have hl : t.length ≤ (cnt s).length := cnt_ge fun j hj => by
    rw [hs j (Nat.zero_le _) (by omega)]
    exact hne j (Nat.zero_le _) (by omega)
  refine ⟨?_, Nat.le_trans hl (cnt_length_le s)⟩
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  rw [List.getElem_take, ← cnt_get s j (by omega), ← hcat j h1, ← hs j (Nat.zero_le _) (by omega)]
  have := cnt_length_le s
  simp [cat, List.getD, List.getElem?_eq_getElem (show j < s.length by omega)]

/-- `strstr` finds the scheme's `://` where it is. -/
theorem scheme_end {s t u : List Aeneas.Std.U8} {p r : Ptr} {k : Nat} (h : StrstrIs s u p r) (ht : t <+: s)
    (hk : k + u.length ≤ t.length) (hu : u <+: t.drop k) (h0 : ∀ j < k, ¬ u <+: t.drop j) :
    ∃ b o, p = .obj b o ∧ r = .obj b (o + (k : Nat)) := by
  obtain ⟨w, rfl⟩ := ht
  have hdrop : ∀ j ≤ k, (t ++ w).drop j = t.drop j ++ w := fun j hj => by
    rw [List.drop_append_of_le_length (by omega)]
  have hat : FoundAt (t ++ w) u k := by
    unfold FoundAt
    rw [hdrop k (Nat.le_refl _)]
    exact hu.trans (List.prefix_append _ _)
  rcases h with ⟨-, h⟩ | ⟨b, o, i, rfl, rfl, h1, -, h2⟩
  · exact absurd hat (h k)
  · refine ⟨b, o, rfl, ?_⟩
    have h3 : ¬ i < k := fun hlt => h0 i hlt <| by
      unfold FoundAt at h1
      rw [hdrop i (by omega)] at h1
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) (by simp; omega)
    have h4 : ¬ k < i := fun hlt => h2 k hlt hat
    obtain rfl : i = k := by omega
    rfl

/-- A string from a place inside it. -/
theorem cstr_from {M : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M (.obj b o) s)
    {i : Aeneas.Std.Usize} (hi : i.val ≤ s.val.length) :
    IsCStr M (.obj b (o + (i.val : Nat))) (s.drop i) ∧
      ∀ k : Nat, k ≤ i.val → (Ptr.add (.obj b (o + (k : Nat))) 1 ((i.val - k : Nat) : Int)).run M =
        .ok (.obj b (o + (i.val : Nat)), M) := by
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, hget⟩ := h
  cases he
  simp only [List.length_append, List.length_cons, List.length_nil] at hsz
  refine ⟨⟨_, _, blk, rfl, hb, hl, by omega, ?_, fun j hj => ?_⟩, fun k hk => ?_⟩
  · simp only [slice_drop_val, List.length_append, List.length_drop, List.length_cons, List.length_nil]
    omega
  · simp only [slice_drop_val, List.length_append, List.length_drop, List.length_cons, List.length_nil] at hj
    have h1 := hget (i.val + j) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have h2 : (s.val ++ [(⟨0⟩ : Aeneas.Std.U8)])[i.val + j]'(by simp; omega) =
        ((s.drop i).val ++ [⟨0⟩])[j]'(by simp [slice_drop_val]; omega) := by
      simp only [slice_drop_val]
      by_cases hc : j < s.val.length - i.val
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega), List.getElem_drop]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
        simp
    rw [← h2, ← h1]
    congr 1
    omega
  · have := run_add (off := o + (k : Nat)) (es := 1) (i := ((i.val - k : Nat) : Int)) hb hl (by omega) (by omega)
    rw [this]
    congr 3
    omega

end

/-- `strstr`'s result in a URL that starts with the scheme `t`, 3 past its
start: the end of the scheme. -/
theorem scheme_number {M : Mem} {b : Nat} {o : Int} {r : Ptr} {u : Aeneas.Std.Slice Aeneas.Std.U8}
    {t : List Aeneas.Std.U8} {n : Aeneas.Std.Usize} (hu : IsCStr M (.obj b o) u) (ht : ∀ x ∈ t, x ≠ 0#u8)
    (h : Moved.ncmpI u.val t t.length = 0#i32)
    (hr : StrstrIs (u.val.takeWhile fun x => x != 0#u8) [58#u8, 47#u8, 47#u8] (.obj b o) r)
    (hn : n.val = t.length) (h3 : 3 ≤ t.length) (hat : [58#u8, 47#u8, 47#u8] <+: t.drop (t.length - 3))
    (h0 : ∀ j < t.length - 3, ¬ [58#u8, 47#u8, 47#u8] <+: t.drop j) :
    (Ptr.add r 1 3).run M = .ok (.obj b (o + (n.val : Nat)), M) ∧ n.val ≤ u.val.length := by
  obtain ⟨h1, h2⟩ := starts_with ht h
  obtain ⟨b, o, he, rfl⟩ := scheme_end hr h1 (by simp; omega) hat h0
  cases he
  obtain ⟨h4, h5⟩ := cstr_from hu (i := n) (by omega)
  refine ⟨?_, by omega⟩
  have := h5 (t.length - 3) (by omega)
  rw [show ((n.val - (t.length - 3) : Nat) : Int) = 3 by omega] at this
  exact this

/-- C's test whether the number took any byte. -/
theorem eq_found [Adjacency] {M : Mem} {b : Nat} {o : Int} {u : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr M (.obj b o) u) (x : Aeneas.Std.Usize) :
    (Ptr.eq (Contract.found (.obj b o) (some x)) (.obj b o)).run M = .ok (decide (x = 0#usize), M) := by
  obtain ⟨b', o', blk, he, hb, hl, -⟩ := h
  cases he
  rw [Contract.found, run_eq hb hl hb hl, if_pos rfl]
  congr 2
  by_cases hx : x = 0#usize
  · subst hx
    simp
  · have : x.val ≠ 0 := fun h0 => hx (Aeneas.Std.UScalar.eq_of_val_eq h0)
    rw [decide_eq_false hx, beq_eq_false_iff_ne]
    omega

/-- The byte behind the number. -/
theorem char_found {M : Mem} {b : Nat} {o : Int} {u : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr M (.obj b o) u) {x : Aeneas.Std.Usize} (hx : x.val ≤ u.val.length) :
    (Ptr.add (Contract.found (.obj b o) (some x)) 1 0).run M = .ok (.obj b (o + (x.val : Nat)), M) ∧
      (Mem.load I8 (.obj b (o + (x.val : Nat)))).run M = .ok (Loop.cI8 (Loop.cat u.val x.val), M) := by
  refine ⟨?_, Loop.walk_load h (fun _ _ => rfl) _ hx⟩
  have := (cstr_from h (i := x) hx).2 x.val (Nat.le_refl _)
  simpa [Contract.found] using this

/-! ## Memory only the world wrote -/

/-- Each block that cannot be written is as it was, and none is new. -/
def KeepsWorld (M M' : Mem) : Prop :=
  M'.blocks.size = M.blocks.size ∧
    ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.readonly = true → M'.blocks[i]? = some blk

theorem KeepsWorld.trans {M M1 M2 : Mem} (h : KeepsWorld M M1) (h' : KeepsWorld M1 M2) : KeepsWorld M M2 :=
  ⟨h'.1.trans h.1, fun i blk hb hr => h'.2 i blk (h.2 i blk hb hr) hr⟩

theorem keeps_bytes {M M' : Mem} {b : Nat} {o : Int} {bs : Array MByte} {al : Nat}
    (h : (Mem.storeBytes (.obj b o) bs al).run M = .ok ((), M')) : KeepsWorld M M' := by
  rw [run_storeBytes_if] at h
  split at h
  · rename_i hacc
    cases h
    unfold AccessOk at hacc
    split at hacc
    · rename_i blk0 hb0
      obtain ⟨-, h0, -, hro, -⟩ := hacc
      rw [wr, if_pos h0]
      refine ⟨by simp, fun i blk hb hr => ?_⟩
      simp only [Array.getElem?_modify]
      by_cases hi : b = i
      · subst hi
        rw [hb0] at hb
        cases hb
        rw [hro rfl] at hr
        cases hr
      · rw [if_neg hi]
        exact hb
    · exact hacc.elim
  · cases h

theorem keeps_store {α : Type} [CVal α] {M M' : Mem} {b : Nat} {o : Int} {v : α}
    (hn : CVal.noBytes v = none) (h : (Mem.store (.obj b o) v).run M = .ok ((), M')) : KeepsWorld M M' := by
  unfold Mem.store at h
  simp only [hn] at h
  exact keeps_bytes h

theorem errno_kept {loc : M Ptr} {m' M : Mem} {e : I32} (h : Host.ErrnoAfter loc m' e) (hk : KeepsWorld m' M) :
    ∃ p, loc.run M = .ok (p, M) ∧ (Mem.load I32 p).run M = .ok (e, M) := by
  obtain ⟨q, blk, hb, -, hw, h⟩ := h
  exact ⟨_, h M hk.1 (hk.2 q blk hb hw.2.1)⟩

/-- A store in a local that says nothing of its bytes. -/
theorem _root_.Equiv.St.raw_store {W : Mem → Prop} {k j n al : Nat} {fr : List Slot} {M : Mem}
    {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS n al Q)) (o : Nat) (bs : Array MByte)
    (hz : o + bs.size ≤ n) :
    ∃ M', (Mem.storeBytes (.obj (k + j) o) bs 1).run M = .ok ((), M') ∧ St W k (fr.set j (rawS n al)) M' ∧
      KeepsWorld M M' := by
  obtain ⟨M', h1, h2⟩ := hS.store (Q' := fun _ => True) hj (off := o) (bs := bs) (a := 1) (by omega) (by omega)
    (.inl (Nat.le_refl _)) fun _ _ _ => trivial
  exact ⟨M', h1, h2, keeps_bytes h1⟩

/-! ## The size of the file -/

theorem fieldIs_lt {α : Type} [CVal α] {m : Mem} {b : Nat} {o : Int} {x : α} (h : FieldIs m (.obj b 0) o α x) :
    b < m.blocks.size := by
  obtain ⟨i, o', he, hok⟩ := fieldIs_block h
  cases he
  exact addOk_lt hok

set_option maxRecDepth 8192 in
/-- C's test of the file type bits, and the port's. -/
theorem mode_test (md : Aeneas.Std.U32) {k : I32} {k' : Aeneas.Std.U32} (hk : SInt.toU 32 k = ⟨k'.bv⟩) :
    (UInt.band ⟨md.bv⟩ (SInt.toU 32 (61440 : I32)) == SInt.toU 32 k) = decide (md &&& 61440#u32 = k') := by
  rw [hk]
  by_cases h : md &&& 61440#u32 = k'
  · subst h
    rw [decide_eq_true rfl]
    exact beq_iff_eq.mpr rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    refine h ?_
    cases k'
    cases he
    rfl

/-- `get_size` of `stream_file.c`, for a stream of which only its `priv`'s
descriptor and whether it can seek are known. -/
theorem file_size_made {H : Type} (inst : host.Host H) (h : H) [Stream.Ext.fstat]
    (contract_fstat : Host.fstat Stream.Ext.fstat.call inst.fstat) {m : Mem} {b q : Nat} {fd : I32} {s : Bool}
    (h1 : FieldIs m (.obj b 0) 80 Ptr (.obj q 0)) (h2 : FieldIs m (.obj q 0) 0 I32 fd)
    (h3 : BitsAre m (.obj b 0) 144 1 1 s.toNat) :
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i64 r)
      (fun fuel => Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)) m (fileSize inst h (i32 fd) s) := by
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  obtain ⟨q', e1, e2⟩ := fieldIs_of_block (hS.world.old b (fieldIs_lt h1)) h1
  refine Sim.step e1 ?_
  sim_norm
  refine Sim.step e2 ?_
  sim_norm
  refine Sim.step_ex (hS.undefine (j := 0) rfl) fun M1 hS => ?_
  sim_norm
  refine Sim.step ((fieldIs_of_block (hS.world.old q (fieldIs_lt h2)) h2).load0) ?_
  sim_norm
  unfold fileSize
  replace hS : St (Still m 1) m.blocks.size [rawS 144 8] M1 := hS
  refine Sim.call (contract_fstat M1 h fd _ (hS.writable (j := 0) rfl)) (by sim_fuel_mono) ?_
  rintro r M2 ⟨⟨ok, md, sz⟩, h4⟩ - ⟨hU, ho, hf⟩
  replace hS := hS.call_filled (j := 0) rfl hU
  replace hS : St (Still m 1) m.blocks.size [rawS 144 8] M2 := hS
  dsimp only at ho hf ⊢
  have hend : ∀ (x : I64) (y : Aeneas.Std.I64), y = i64 x → Sim (Left [Ptr.obj (m.blocks.size + 0) 0] fun r m' (y : Aeneas.Std.I64 × H) => Unchanged m m' ∧ y.1 = i64 r)
      (fun _ => (pure x : Achates.M I64)) M2 (.ok (y, h4)) := fun x y he =>
    Sim.leaf (hS.left rfl rfl fun _ hU => ⟨hU, he⟩)
  sim_norm
  refine Sim.ite (fun hr => ?_) (fun hr => ?_)
  rotate_left
  · rw [if_neg fun h => hr ((found_test ho).mpr h.1)]
    exact hend _ _ rfl
  have hok : ok = true := (found_test ho).mp hr
  obtain ⟨⟨t1, f1, f2⟩, t2, f3, f4⟩ := hf hok
  sim_norm
  refine Sim.step f1 ?_
  sim_norm
  refine Sim.step f2 ?_
  sim_norm
  rw [mode_test md (k' := 32768#u32) rfl]
  have hread : ((md &&& 61440#u32) = 32768#u32 ∨ s = true) →
      Sim (Left [Ptr.obj (m.blocks.size + 0) 0] fun r m' (y : Aeneas.Std.I64 × H) => Unchanged m m' ∧ y.1 = i64 r)
        (fun _ => do
          let t10 ← (Ptr.obj (m.blocks.size + 0) 0).add 1 48
          let t11 ← Mem.load I64 t10
          if decide (t11 ≥ SInt.toS 64 (0 : I32)) = true then do
              let t12 ← (Ptr.obj (m.blocks.size + 0) 0).add 1 48
              Mem.load I64 t12
            else pure (SInt.toS 64 (SInt.ofInt 32 (-1)))) M2
        (.ok (if ok = true ∧ ((md &&& 61440#u32) = 32768#u32 ∨ s = true) ∧ sz ≥ 0#i64 then sz else (-1)#i64, h4)) := by
    intro hc
    refine Sim.step f3 (Sim.step f4 ?_)
    refine Sim.ite (fun hz => ?_) (fun hz => ?_)
    · rw [if_pos ⟨hok, hc, of_decide_eq_true hz⟩]
      refine Sim.step f3 (Sim.tail (Sim.step f4 (hend _ _ rfl)))
    · rw [if_neg fun h => hz (decide_eq_true h.2.2)]
      exact hend _ _ rfl
  by_cases hm : md &&& 61440#u32 = 32768#u32
  · refine Sim.if_false (by simp [hm]) ?_
    exact Sim.if_false (by decide) (hread (.inl hm))
  · refine Sim.if_true (by simp [hm]) ?_
    obtain ⟨t7, g1, g2⟩ := bitsAre_same (hS.world.old b (fieldIs_lt h1)) h3
    refine Sim.step g1 (Sim.step g2 ?_)
    cases s
    · refine Sim.if_true (by decide) ?_
      rw [if_neg fun h => h.2.1.elim hm (by decide)]
      exact hend _ _ rfl
    · exact Sim.if_false (by decide) (hread (.inr rfl))

open Lean Elab Tactic Meta Equiv.SimTactic in
/-- The C side with its next operation at its head, up to a join point. -/
elab "join_head" : tactic => do
  evalTactic (← `(tactic| tree_norm))
  for _ in [0:8] do
    let some x ← nextOp | return
    match x.getAppFn.constName? with
    | some ``Bind.bind => evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
    | some ``Pure.pure => evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
    | _ => return
    evalTactic (← `(tactic| tree_norm))

/-- The C side's next operation, by what its run gives, up to a join point. -/
macro "join_by " h:term : tactic => `(tactic| (refine Equiv.Sim.step $h ?_; join_head))

/-! ## The arguments read -/

/-- The flag the caller sets where the path is not to be read as a URL. -/
theorem flag_test (a b : Aeneas.Std.I32) :
    (SInt.band (⟨a.bv⟩ : I32) ⟨b.bv⟩ != (0 : I32)) = (a &&& b != 0#i32) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg SInt.bv h
    exact (congrArg (fun x : BitVec 32 => (⟨x⟩ : Aeneas.Std.I32)) this)
  · exact congrArg (fun x : Aeneas.Std.I32 => (⟨x.bv⟩ : I32)) h

/-- Whether the stream writes. -/
theorem write_test (a : Aeneas.Std.I32) :
    (SInt.ofBool 32 ((⟨a.bv⟩ : I32) == (1 : I32)) != (0 : I32)) = decide (a = 1#i32) := by
  by_cases h : a = 1#i32
  · subst h
    decide
  · rw [decide_eq_false h, beq_eq_false_iff_ne.mpr fun hc => h ?_]
    · decide
    · exact congrArg (fun x : I32 => (⟨x.bv⟩ : Aeneas.Std.I32)) hc

/-- A test of the port's in a step whose rest is `k`. -/
theorem port_ite {α β : Type} {p : Prop} [Decidable p] (a b : Aeneas.Std.Result α) (k : α → Aeneas.Std.Result β) :
    Aeneas.Std.bind (if p then a else b) k = if p then Aeneas.Std.bind a k else Aeneas.Std.bind b k := by
  split <;> rfl

theorem index_vec {v : FText} {i : Aeneas.Std.Usize} (h : i.val ≤ (Aeneas.Std.alloc.vec.Vec.deref v).val.length) :
    Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) v
      { start := i } = .ok ((Aeneas.Std.alloc.vec.Vec.deref v).drop i) := by
  have hv : v.slice = Aeneas.Std.alloc.vec.Vec.deref v :=
    Aeneas.Std.Slice.ext _ _ (Tree.deref_val v).symm
  rw [← hv]
  exact Equiv.index_from_ok v.slice i (hv ▸ h)

theorem bool_test (f : Bool) : (SInt.ofBool 32 f != (0 : I32)) = f := by cases f <;> rfl

theorem port_ncmp (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    rmpv_stream.rmpv_misc.clib.strncmp s t n = .ok (Moved.ncmpI s.val t.val n.val) := by
  with_unfolding_all exact Equiv.Read.port_strncmp s t n

theorem zero_test (x : Aeneas.Std.I32) : (Loop.cI32 x == (0 : I32)) = decide (x = 0#i32) :=
  Moved.cI32_beq_zero x

/-! ## The state of the open -/

/-- The members of the `priv` that holds the port's `p` and the cancel object
`k`. -/
abbrev privCells (p : stream_file.Priv) (k : Ptr) : List Cell :=
  fileCells ⟨p.fd.bv⟩ p.close p.use_poll p.regular_file p.appending ⟨p.orig_size.bv⟩ k ++ [anyC 24 0]

/-- The C struct before the callbacks are set. -/
abbrev fileC (c : CStream) (q : Nat) (pp : Ptr) (y : UInt8) (s : Bool) : CStream :=
  { c with
    priv := .obj q 0, path := pp, bits0 := y, seek := if s then fn_backend_SeekFn .FileSeek else c.seek }

/-- The C struct as `open_f` leaves it. -/
abbrev fileD (c : CStream) (q : Nat) (pp : Ptr) (y : UInt8) (s : Bool) : CStream :=
  { fileC c q pp y s with
    fill := fn_backend_FillBufferFn .FileFillBuffer, write := fn_backend_WriteBufferFn .FileWriteBuffer
    size := fn_backend_GetSizeFn .FileGetSize, close := fn_backend_CloseFn .FileClose }

/-- The path: the caller's, or the one `mp_file_url_to_filename` made, in the
one more allocation `E`. -/
def PathAt (b : Nat) (c : CStream) (v : stream_h.Stream) (E : List (Nat × Slot)) (pp : Ptr) (w : FText) : Prop :=
  (E = [] ∧ pp = c.path ∧ w = v.path) ∨
    ∃ nb, E = [(nb, txtS (some b) (w.val ++ [⟨0⟩]))] ∧ pp = .obj nb 0

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {n b q : Nat} {c c' : CStream}
  {ip gp pp k : Ptr} {v : stream_h.Stream} {fr : List Slot} {R : Rim} {E0 : List (Nat × Slot)} {w : FText}
  {y : UInt8} {s0 s1 : Slot}

theorem Newborn.path_text (h : Newborn init wd K m b c ip gp v) (hp : PathAt b c v E0 pp w)
    (hW : Heap m n b R ((b, s0) :: (q, s1) :: E0) M) (hR : R.own = [b]) :
    IsCStr M pp (Aeneas.Std.alloc.vec.Vec.deref w) := by
  rcases hp with ⟨-, rfl, rfl⟩ | ⟨nb, rfl, rfl⟩
  · obtain ⟨i, o, h1, h2, h3⟩ := h.fits.path
    rw [h1, IsCStr, Tree.deref_val]
    exact region_eq (h.same hW hR h3) h2
  · obtain ⟨blk, hb, h1⟩ := hW.ent (j := 2) rfl
    rw [IsCStr, Tree.deref_val]
    exact h1.region hb

/-- `open_f`'s stream, opened. -/
theorem Newborn.opened_file (h : Newborn init wd K m b c ip gp v) (hp : PathAt b c v E0 pp w) {l dir reg s g : Bool}
    {p : stream_file.Priv} (hW : Heap m 0 b R ((b, streamS (fileD c q pp y s) (headCells ip gp)) ::
      (q, objS (some b) 24 (privCells p k)) :: E0) M')
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i)
    (hy : FlagsAre y (flags0 (fileV (fileKind (fileA v w l) dir reg) s g p)))
    (hk : Host.Named wd.names k p.cancel.ptr) :
    OpenLeft init wd K G m b c ip gp v 1 M' (fileV (fileKind (fileA v w l) dir reg) s g p) := by
  have hall := hW.ents
  simp only [List.forall_mem_cons] at hall
  obtain ⟨-, ⟨⟨h1, -⟩, blk1, hb1, hs1⟩, -⟩ := hall
  have hnd := hW.apart
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [hR] at h1
  replace h1 := h1.resolve_left fun h => hnd.1.1 (List.mem_singleton.mp h).symm
  have hl1 := (Array.getElem?_eq_some_iff.mp hb1).1
  have hsame : ∀ i, K i → M'.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW hR hi
  have hseek : (fileD c q pp y s).seek = fn_backend_SeekFn (if s then .FileSeek else v.seek) := by
    cases s
    · exact h.fits.seek
    · rfl
  obtain ⟨-, -, hv3, -⟩ := h.plain
  -- The blocks of the path, if the open made it.
  obtain ⟨K', hK1, hK2, hK3, hK4, hK5, hK6⟩ : ∃ K' : Nat → Prop, (∀ i, K i → K' i) ∧
      (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧ (∀ i, K' i → i < M'.blocks.size) ∧ ¬ K' q ∧ StrAt K' M' pp w.val ∧
      ∀ i o, pp = .obj i o → HeldBy M' (.obj b 0) i := by
    have hq : ¬ K q := fun hc => by
      have := h.kept.1 _ hc
      omega
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨nb, rfl, rfl⟩
    · refine ⟨K, fun _ h => h, fun _ h => .inl h, fun i hi => ?_, hq, h.fits.path.mono (fun _ h => h) hsame,
        (h.fits.mono (fun _ h => h) hsame).held _ (by simp [CStream.texts])⟩
      have := h.kept.1 i hi
      have := hW.size
      omega
    · obtain ⟨blk2, hb2, hs2⟩ := hW.ent (j := 2) rfl
      have h2 := (hW.ent_at (j := 2) rfl).1
      rw [hR] at h2
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hnd
      replace h2 := h2.resolve_left fun h => hnd.1.2 (List.mem_singleton.mp h).symm
      have hl2 := (Array.getElem?_eq_some_iff.mp hb2).1
      refine ⟨fun i => K i ∨ i = nb, fun _ h => .inl h, fun i hi => hi.imp_right (by omega), fun i hi => ?_,
        fun hc => hc.elim hq hnd.2.1, ⟨nb, 0, rfl, hs2.region hb2, .inr rfl⟩,
        fun _ _ he => by cases he; exact heldBy_of_txtS ⟨blk2, hb2, hs2⟩⟩
      rcases hi with hi | rfl
      · have := h.kept.1 i hi
        have := hW.size
        omega
      · exact hl2
  have hfits : StreamFits wd.names K' M' b (fileD c q pp y s) (fileV (fileKind (fileA v w l) dir reg) s g p) :=
    { h.fits.mono hK1 hsame with
      fill := rfl, write := rfl, seek := hseek, size := rfl, close := rfl, path := hK5, bits0 := hy
      held := held_set (j := 1) (h.fits.mono hK1 hsame).held rfl hK6 }
  refine ⟨R, fileD c q pp y s, hR, ?_, ⟨fun i _ hi => absurd hi (hd i), hd b,
    fun i _ _ hi => absurd hi (hd i)⟩, fun _ => hf, fun _ => ⟨h.no_ring, rfl, rfl,
    K', 0, [q], ?_, hK1, hK2, hfits, ?_, by simp, fun i hi => ?_,
    ⟨trivial, trivial, fun i o he => by cases he; exact .inl (kid_of_objS ⟨blk1, hb1, hs1⟩), fun i hi => absurd hi (hd i)⟩,
    fun i hi => absurd hi (hf i)⟩⟩
  · exact { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }
  · obtain ⟨-, m0, h0, h3, h4⟩ := h.kept
    refine ⟨hK3, m0, h0, ?_, fun i hi => hK1 i (h4 i hi)⟩
    obtain ⟨m1, h0', h5⟩ := h.statics hW hR
    obtain rfl : m1 = m0 := by
      rw [h0] at h0'
      cases h0'
      rfl
    exact h5
  · refine .inr (.inr (.inl ⟨q, k, p, rfl, rfl, rfl, .inr rfl, ?_, .inr rfl,
      StructAt.of_objS ⟨blk1, hb1, hs1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hk⟩))
    · cases s
      · exact .inl hv3
      · exact .inr rfl
    · exact hs1.field hb1 (j := 0) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 1) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 2) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 3) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 4) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 5) rfl (by decide) (by decide)
    · exact hs1.field hb1 (j := 6) rfl (by decide) (by decide)
  · obtain rfl := List.mem_singleton.mp hi
    exact ⟨.inl (by omega), hl1, hK4⟩

/-! ### The steps -/

/-- The stream at `b`, its `priv` at `q`, and the path. -/
abbrev FileSt (m : Mem) (b : Nat) (c : CStream) (ip gp : Ptr) (q : Nat) (E : List (Nat × Slot)) (pp : Ptr)
    (y : UInt8) (s : Bool) (p : stream_file.Priv) (k : Ptr) (fr : List Slot) (M : Mem) : Prop :=
  St (Heap m 4 b (openRim b) ((b, streamS (fileC c q pp y s) (headCells ip gp)) ::
    (q, objS (some b) 24 (privCells p k)) :: E)) m.blocks.size fr M

variable {p : stream_file.Priv} {s : Bool}

theorem FileSt.flag (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) {fs : List Bool}
    (hy : FlagsAre y fs) (hl : fs.length ≤ 8) (i : Nat) (hi : i < 8) {t : Nat} (f : Bool) (hv : t % 2 = f.toNat) :
    ∃ a M', (Mem.storeBits (.obj b 144) i 1 t).run M = .ok (a, M') ∧
      ∃ y', FlagsAre y' (fs.set i f) ∧ FileSt m b c ip gp q E0 pp y' s p k fr M' := by
  obtain ⟨M', hrun, h⟩ := hS.stream_bit hn (j := 0) (j' := 18) (y := y) (s := i) (v := t)
    (c' := fileC c q pp (UInt8.ofNat (setBitsNat y.toNat i 1 t)) s) rfl 144 rfl hi rfl rfl (by decide)
  exact ⟨_, M', hrun, _, flagsAre_set hy hi hl hv, h⟩

theorem FileSt.put_fd (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : I32) :
    ∃ M', (Mem.store (.obj q 0) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with fd := i32 x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 0) rfl (c := valC 0 (⟨p.fd.bv⟩ : I32)) (o := 0) (x := x) rfl rfl rfl rfl
    (decode_encode_i32 x) rfl (by decide) (.inr ⟨rfl, rfl⟩)

theorem FileSt.put_close (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : Bool) :
    ∃ M', (Mem.store (.obj q 4) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with close := x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 1) rfl (c := valC 4 p.close) (o := 4) (x := x) rfl rfl rfl
    (by cases x <;> rfl) (decode_encode_bool x) rfl (by decide) (.inl (Nat.le_refl _))

theorem FileSt.put_poll (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : Bool) :
    ∃ M', (Mem.store (.obj q 5) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with use_poll := x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 2) rfl (c := valC 5 p.use_poll) (o := 5) (x := x) rfl rfl rfl
    (by cases x <;> rfl) (decode_encode_bool x) rfl (by decide) (.inl (Nat.le_refl _))

theorem FileSt.put_regular (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : Bool) :
    ∃ M', (Mem.store (.obj q 6) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with regular_file := x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 3) rfl (c := valC 6 p.regular_file) (o := 6) (x := x) rfl rfl rfl
    (by cases x <;> rfl) (decode_encode_bool x) rfl (by decide) (.inl (Nat.le_refl _))

theorem FileSt.put_append (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : Bool) :
    ∃ M', (Mem.store (.obj q 7) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with appending := x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 4) rfl (c := valC 7 p.appending) (o := 7) (x := x) rfl rfl rfl
    (by cases x <;> rfl) (decode_encode_bool x) rfl (by decide) (.inl (Nat.le_refl _))

theorem FileSt.put_size (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : I64) :
    ∃ M', (Mem.store (.obj q 8) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s { p with orig_size := i64 x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 5) rfl (c := valC 8 (⟨p.orig_size.bv⟩ : I64)) (o := 8) (x := x) rfl rfl rfl rfl
    (Loop.decode_encode_sint rfl x) rfl (by decide) (.inr ⟨rfl, rfl⟩)

theorem FileSt.put_cancel (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) {x : Ptr}
    (hx : KeptPtr x) :
    ∃ M', (Mem.store (.obj q 16) x).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s p x fr M' :=
  hS.obj_store hn (j := 1) (j' := 6) rfl (c := valC 16 k) (o := 16) (x := x) rfl rfl rfl (CStr.size_encode_ptr x)
    hx rfl (by decide) (.inr ⟨rfl, rfl⟩)

/-- The `int` read from the `priv`. -/
theorem FileSt.fd (hS : FileSt m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load I32 (.obj q 0)).run M = .ok (⟨p.fd.bv⟩, M) :=
  hS.obj_load (j := 1) (j' := 0) (o := 0) rfl rfl (by decide) (by decide)

theorem FileSt.add (hS : FileSt m b c ip gp q E0 pp y s p k fr M) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ 224) :
    (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) := hS.obj_add (j := 0) rfl h0 h1

theorem FileSt.add_priv (hS : FileSt m b c ip gp q E0 pp y s p k fr M) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ 24) :
    (Ptr.add (.obj q 0) 1 o).run M = .ok (.obj q o, M) := hS.obj_add (j := 1) rfl h0 h1

theorem FileSt.log (hS : FileSt m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load Ptr (.obj b 152)).run M = .ok (c.log, M) :=
  hS.obj_load (j := 0) (j' := 20) (o := 152) rfl rfl (by decide) (by decide)

theorem FileSt.url (hS : FileSt m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load Ptr (.obj b 88)).run M = .ok (c.url, M) :=
  hS.obj_load (j := 0) (j' := 11) (o := 88) rfl rfl (by decide) (by decide)

theorem FileSt.keep (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (hU : Unchanged M M') :
    FileSt m b c ip gp q E0 pp y s p k fr M' := hS.heap_grew hn (.unchanged hU)

theorem one_arg {M : Mem} {a : VArg} {c : rmpv_stream.rmpv_misc.cprintf.CArg} (h : Host.ArgIs M a c) :
    Host.ArgsAre M [a] (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [c])).val := by
  rw [show (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [c])).val = [c] by simp]
  exact ⟨h, trivial⟩

theorem two_args {M : Mem} {a a' : VArg} {c c' : rmpv_stream.rmpv_misc.cprintf.CArg} (h : Host.ArgIs M a c)
    (h' : Host.ArgIs M a' c') :
    Host.ArgsAre M [a, a'] (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [c, c'])).val := by
  rw [show (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [c, c'])).val = [c, c'] by simp]
  exact ⟨h, h', trivial⟩

theorem arg_str {M : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M p s) (ty : String) :
    Host.ArgIs M (.ptr ty p) (.Str (some s)) := h

theorem arg_int {M : Mem} (x : I32) (ty : String) : Host.ArgIs M (.sint ty x) (.Int (i32 x)) := ⟨rfl, rfl⟩

theorem lev_err : rmpv_stream.msg.MSGL_ERR = i32 1 := by
  unfold rmpv_stream.msg.MSGL_ERR
  rfl

theorem lev_info : rmpv_stream.msg.MSGL_INFO = i32 3 := by
  unfold rmpv_stream.msg.MSGL_INFO
  rfl

theorem minus_one_test (x : I32) : (x == SInt.ofInt 32 (-1)) = true ↔ i32 x = (-1)#i32 := by
  rw [beq_iff_eq]
  refine ⟨fun h => h ▸ by decide, fun h => ?_⟩
  exact congrArg (fun y : Aeneas.Std.I32 => (⟨y.bv⟩ : I32)) h |>.trans (by decide)

/-- The number `strtol` read, as the port's `fd`. -/
theorem fd_cast (x : I64) : (Aeneas.Std.IScalar.cast .I32 (i64 x) : Aeneas.Std.I32) = i32 (SInt.toS 32 x) := rfl

theorem neg_test (x : I32) : decide ((⟨(i32 x).bv⟩ : I32) < (0 : I32)) = decide (i32 x < 0#i32) := by
  have h := Equiv.i32_neg_test x
  simp only [decide_eq_true_eq] at h
  exact decide_eq_decide.mpr h

theorem bad_test (x : Aeneas.Std.U8) (p : Prop) [Decidable p] : decide (x ≠ 0#u8 ∨ p) = ((x != 0#u8) || decide p) := by
  by_cases h : x = 0#u8 <;> by_cases h' : p <;> simp [h, h']

/-- The flags a second `fcntl` sets. -/
theorem blocking (x : I32) : (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.IScalar.hcast .U32 (i32 x) &&&
    ~~~ (Aeneas.Std.IScalar.hcast .U32 2048#i32)) : Aeneas.Std.I32) =
      i32 (UInt.toS 32 ((SInt.toU 32 x).band (SInt.toU 32 (2048 : I32)).bnot)) := rfl

/-- The `struct stat` that `fstat` wrote. -/
theorem FileSt.stat {s0 s1 s2 : Slot} {Q : Array MByte → Prop}
    (hS : FileSt m b c ip gp q E0 pp y s p k [s0, slotS 144 8 Q, s1, s2] M)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + 1) 0, 144)]) :
    FileSt m b c ip gp q E0 pp y s p k [s0, rawS 144 8, s1, s2] M' := by
  have h0 := unchangedIn_slot hU (hS.slots 1 _ rfl)
  refine hS.heap_many (fr' := [s0, rawS 144 8, s1, s2]) hU [1] (by decide) (fun r hr => ?_) rfl ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨1, by simp, 0, rfl⟩
  · rintro (_ | _ | _ | _ | j) s' hs' <;> cases hs'
    exacts [.inl ⟨by simp, rfl⟩, .inr h0, .inl ⟨by simp, rfl⟩, .inl ⟨by simp, rfl⟩]

theorem run_strcmp {M : Mem} {p q : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8} (hp : IsCStr M p s)
    (hq : IsCStr M q t) : ∃ y, rmpv_stream.rmpv_misc.clib.strcmp s t = .ok y ∧
      (Libc.strcmp p q).run M = .ok (Loop.cI32 y, M) := by
  with_unfolding_all exact Tree.strcmp_eq hp hq

/-- `char buf[80] = {0}`. -/
theorem FileSt.buf_new {s0 s1 s2 : Slot} (hS : FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M) :
    ∃ M', (Mem.undefine (.obj (m.blocks.size + 3) 0) 80).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M' ∧ KeepsWorld M M' :=
  hS.raw_store (j := 3) rfl 0 (Array.replicate 80 .undef) (by simp)

theorem FileSt.buf_first {s0 s1 s2 : Slot} (hS : FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M) :
    ∃ M', (Mem.storeList (.obj (m.blocks.size + 3) 0) [SInt.toS 8 (0 : I32)]).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M' ∧ KeepsWorld M M' :=
  hS.raw_store (j := 3) rfl 0 (CVal.encode (SInt.toS 8 (0 : I32))) (by decide)

theorem FileSt.buf_rest {s0 s1 s2 : Slot} (hS : FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M) :
    ∃ M', (Mem.zero (.obj (m.blocks.size + 3) 1) 79).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M' ∧ KeepsWorld M M' :=
  hS.raw_store (j := 3) rfl 1 (Array.replicate 79 (.byte 0)) (by simp)

/-- The buffer that `mp_strerror_buf` wrote. -/
theorem FileSt.told {s0 s1 s2 : Slot} {Q : Array MByte → Prop}
    (hS : FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, slotS 80 1 Q] M)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + 3) 0, 80)]) :
    FileSt m b c ip gp q E0 pp y s p k [s0, s1, s2, rawS 80 1] M' := by
  have h0 := unchangedIn_slot hU (hS.slots 3 _ rfl)
  refine hS.heap_many (fr' := [s0, s1, s2, rawS 80 1]) hU [3] (by decide) (fun r hr => ?_) rfl ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨3, by simp, 0, rfl⟩
  · rintro (_ | _ | _ | _ | j) s' hs' <;> cases hs'
    exacts [.inl ⟨by simp, rfl⟩, .inl ⟨by simp, rfl⟩, .inl ⟨by simp, rfl⟩, .inr h0]

/-- The `v_end` that `strtol` wrote. -/
theorem FileSt.ended {s1 s2 s3 : Slot} {x : Ptr} {Q : Array MByte → Prop}
    (hS : FileSt m b c ip gp q E0 pp y s p k [slotS 8 8 Q, s1, s2, s3] M)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + 0) 0, 8)])
    (hx : FieldIs M' (.obj (m.blocks.size + 0) 0) 0 Ptr x) :
    FileSt m b c ip gp q E0 pp y s p k [slotS 8 8 (CellsS [valC 0 x]), s1, s2, s3] M' := by
  have h0 := unchangedIn_slot hU (hS.slots 0 _ rfl)
  refine hS.heap_many (fr' := [slotS 8 8 (CellsS [valC 0 x]), s1, s2, s3]) hU [0] (by decide) (fun r hr => ?_) rfl ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨0, by simp, 0, rfl⟩
  · rintro (_ | _ | _ | _ | j) s' hs' <;> cases hs'
    exacts [.inr (ptr_slot h0 hx), .inl ⟨by simp, rfl⟩, .inl ⟨by simp, rfl⟩, .inl ⟨by simp, rfl⟩]

theorem seek_test (x : I64) :
    (x != SInt.toS 64 (SInt.ofInt 32 (-1))) = decide (i64 x ≠ (-1)#i64) := by
  rw [show SInt.toS 64 (SInt.ofInt 32 (-1)) = (⟨((-1)#i64 : Aeneas.Std.I64).bv⟩ : I64) by decide]
  by_cases h : i64 x = (-1)#i64
  · rw [decide_eq_false (not_not.mpr h), bne_eq_false_iff_eq]
    exact congrArg (fun y : Aeneas.Std.I64 => (⟨y.bv⟩ : I64)) h
  · rw [decide_eq_true h, bne_iff_ne]
    exact fun hc => h (congrArg i64 hc)

theorem FileSt.put_seek (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) :
    ∃ M', (Mem.store (.obj b 24) (Ptr.fn "Stream.Stream_file_c.seek")).run M = .ok ((), M') ∧
      FileSt m b c ip gp q E0 pp y true p k fr M' :=
  hS.stream_ptr hn (j := 0) (j' := 2) (c' := fileC c q pp y true) rfl 24 (decode_encode_fn _) rfl rfl rfl (by decide)

/-- The state once the callbacks are set. -/
abbrev FileEnd (m : Mem) (b : Nat) (c : CStream) (ip gp : Ptr) (q : Nat) (E : List (Nat × Slot)) (pp : Ptr)
    (y : UInt8) (s : Bool) (p : stream_file.Priv) (k : Ptr) (fr : List Slot) (M : Mem) : Prop :=
  St (Heap m 4 b (openRim b) ((b, streamS (fileD c q pp y s) (headCells ip gp)) ::
    (q, objS (some b) 24 (privCells p k)) :: E)) m.blocks.size fr M

/-- The four callbacks, stored one by one. -/
theorem FileSt.put_calls (hS : FileSt m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) :
    ∃ M1, (Mem.store (.obj b 8) (Ptr.fn "Stream.Stream_file_c.fill_buffer")).run M = .ok ((), M1) ∧
      (Ptr.add (.obj b 0) 1 16).run M1 = .ok (.obj b 16, M1) ∧
      ∃ M2, (Mem.store (.obj b 16) (Ptr.fn "Stream.Stream_file_c.write_buffer")).run M1 = .ok ((), M2) ∧
        (Ptr.add (.obj b 0) 1 32).run M2 = .ok (.obj b 32, M2) ∧
        ∃ M3, (Mem.store (.obj b 32) (Ptr.fn "Stream.Stream_file_c.get_size")).run M2 = .ok ((), M3) ∧
          (Ptr.add (.obj b 0) 1 48).run M3 = .ok (.obj b 48, M3) ∧
          ∃ M4, (Mem.store (.obj b 48) (Ptr.fn "Stream.Stream_file_c.s_close")).run M3 = .ok ((), M4) ∧
            FileEnd m b c ip gp q E0 pp y s p k fr M4 := by
  obtain ⟨M1, h1, hS1⟩ := hS.stream_ptr hn (j := 0) (j' := 0)
    (c' := { fileC c q pp y s with fill := fn_backend_FillBufferFn .FileFillBuffer }) rfl 8 (decode_encode_fn _) rfl
    rfl rfl (by decide)
  obtain ⟨M2, h2, hS2⟩ := hS1.stream_ptr hn (j := 0) (j' := 1)
    (c' := { fileC c q pp y s with
      fill := fn_backend_FillBufferFn .FileFillBuffer, write := fn_backend_WriteBufferFn .FileWriteBuffer }) rfl 16
    (decode_encode_fn _) rfl rfl rfl (by decide)
  obtain ⟨M3, h3, hS3⟩ := hS2.stream_ptr hn (j := 0) (j' := 3)
    (c' := { fileC c q pp y s with
      fill := fn_backend_FillBufferFn .FileFillBuffer, write := fn_backend_WriteBufferFn .FileWriteBuffer
      size := fn_backend_GetSizeFn .FileGetSize }) rfl 32 (decode_encode_fn _) rfl rfl rfl (by decide)
  obtain ⟨M4, h4, hS4⟩ := hS3.stream_ptr hn (j := 0) (j' := 5) (c' := fileD c q pp y s) rfl 48 (decode_encode_fn _)
    rfl rfl rfl (by decide)
  exact ⟨M1, h1, hS1.obj_add (j := 0) rfl (by decide) (by decide), M2, h2,
    hS2.obj_add (j := 0) rfl (by decide) (by decide), M3, h3, hS3.obj_add (j := 0) rfl (by decide) (by decide),
    M4, h4, hS4⟩

theorem FileEnd.keep (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (hU : Unchanged M M') :
    FileEnd m b c ip gp q E0 pp y s p k fr M' := hS.heap_grew hn (.unchanged hU)

theorem FileEnd.add (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ 224) :
    (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) := hS.obj_add (j := 0) rfl h0 h1

theorem FileEnd.add_priv (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ 24) :
    (Ptr.add (.obj q 0) 1 o).run M = .ok (.obj q o, M) := hS.obj_add (j := 1) rfl h0 h1

theorem FileEnd.fd (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load I32 (.obj q 0)).run M = .ok (⟨p.fd.bv⟩, M) :=
  hS.obj_load (j := 1) (j' := 0) (o := 0) rfl rfl (by decide) (by decide)

theorem FileEnd.own_cancel (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load Ptr (.obj q 16)).run M = .ok (k, M) :=
  hS.obj_load (j := 1) (j' := 6) (o := 16) rfl rfl (by decide) (by decide)

theorem FileEnd.cancel (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) :
    (Mem.load Ptr (.obj b 168)).run M = .ok (c.cancel, M) :=
  hS.obj_load (j := 0) (j' := 21) (o := 168) rfl rfl (by decide) (by decide)

theorem FileEnd.flag (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) {fs : List Bool}
    (hy : FlagsAre y fs) (hl : fs.length ≤ 8) (i : Nat) (hi : i < 8) {t : Nat} (f : Bool) (hv : t % 2 = f.toNat) :
    ∃ a M', (Mem.storeBits (.obj b 144) i 1 t).run M = .ok (a, M') ∧
      ∃ y', FlagsAre y' (fs.set i f) ∧ FileEnd m b c ip gp q E0 pp y' s p k fr M' := by
  obtain ⟨M', hrun, h⟩ := hS.stream_bit hn (j := 0) (j' := 18) (y := y) (s := i) (v := t)
    (c' := fileD c q pp (UInt8.ofNat (setBitsNat y.toNat i 1 t)) s) rfl 144 rfl hi rfl rfl (by decide)
  exact ⟨_, M', hrun, _, flagsAre_set hy hi hl hv, h⟩

theorem FileEnd.put_size (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) (x : I64) :
    ∃ M', (Mem.store (.obj q 8) x).run M = .ok ((), M') ∧
      FileEnd m b c ip gp q E0 pp y s { p with orig_size := i64 x } k fr M' :=
  hS.obj_store hn (j := 1) (j' := 5) rfl (c := valC 8 (⟨p.orig_size.bv⟩ : I64)) (o := 8) (x := x) rfl rfl rfl rfl
    (Loop.decode_encode_sint rfl x) rfl (by decide) (.inr ⟨rfl, rfl⟩)

theorem FileEnd.put_cancel (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) (hn : fr.length = 4) {x : Ptr}
    (hx : KeptPtr x) (cp : rmpv_stream.cancel.Cancel) :
    ∃ M', (Mem.store (.obj q 16) x).run M = .ok ((), M') ∧
      FileEnd m b c ip gp q E0 pp y s { p with cancel := cp } x fr M' :=
  hS.obj_store hn (j := 1) (j' := 6) rfl (c := valC 16 k) (o := 16) (x := x) rfl rfl rfl (CStr.size_encode_ptr x)
    hx rfl (by decide) (.inr ⟨rfl, rfl⟩)

/-- `get_size`'s facts of the stream and its `priv`. -/
theorem FileEnd.for_size (hS : FileEnd m b c ip gp q E0 pp y s p k fr M) {v : stream_h.Stream}
    (hy : FlagsAre y (flags0 v)) :
    FieldIs M (.obj b 0) 80 Ptr (.obj q 0) ∧ FieldIs M (.obj q 0) 0 I32 ⟨p.fd.bv⟩ ∧
      BitsAre M (.obj b 0) 144 1 1 v.seekable.toNat := by
  obtain ⟨blk, hb, h1⟩ := hS.world.ent (j := 0) rfl
  obtain ⟨blk', hb', h2⟩ := hS.world.ent (j := 1) rfl
  exact ⟨h1.field hb (j := 10) rfl (by decide) (by decide), h2.field hb' (j := 0) rfl (by decide) (by decide),
    (h1.bits_iff hb (j := 18) rfl (by decide) (by decide)).mpr (hy 1 _ rfl)⟩

end

end Equiv.StreamGen
