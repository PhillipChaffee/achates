import StreamEquiv.FileUrl
import StreamEquiv.FilePort
import Equiv.FileHost
import Equiv.SimKnown
import Equiv.StaticWalk
import Equiv.CStrMoved
import Equiv.ReadValue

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

end Equiv.StreamGen
