import Equiv.Libc
import Equiv.Port
import Equiv.LoopRegion
/-!
The loop tier, C strings: `strchr` of the C model over a region that ends
in a NUL, and the port's `strchr` loop over the slice that region holds.
Both are told by `cIn`: whether the byte is in the string's content or is
its terminator.
-/
open Achates
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv.Loop

/-- The content of the C string a slice holds: its bytes before the first NUL. -/
def cnt (s : List Aeneas.Std.U8) : List Aeneas.Std.U8 := s.takeWhile (fun x => x != 0#u8)

theorem toU8_zero : toU8 0#u8 = 0 := rfl

theorem mem_takeWhile_imp {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · assumption
      · exact ih h'
    · simp at h

theorem cnt_nz (s : List Aeneas.Std.U8) : ∀ x ∈ cnt s, toU8 x ≠ 0 := by
  intro x hx h
  have h1 := mem_takeWhile_imp hx
  have : x = 0#u8 := toU8_inj (h.trans toU8_zero.symm)
  simp [this] at h1

theorem cnt_length_le (s : List Aeneas.Std.U8) : (cnt s).length ≤ s.length :=
  (List.takeWhile_sublist _).length_le

theorem cnt_split (s : List Aeneas.Std.U8) : s = cnt s ++ s.dropWhile (fun x => x != 0#u8) :=
  (List.takeWhile_append_dropWhile).symm

theorem cnt_get (s : List Aeneas.Std.U8) (j : Nat) (h : j < (cnt s).length) :
    s[j]'(Nat.lt_of_lt_of_le h (cnt_length_le s)) = (cnt s)[j] := by
  have := cnt_split s
  conv => lhs; arg 1; rw [this]
  rw [List.getElem_append_left h]

theorem cnt_end (s : List Aeneas.Std.U8) (h : (cnt s).length < s.length) :
    s[(cnt s).length] = 0#u8 := by
  have hs := cnt_split s
  have hne : s.dropWhile (fun x => x != 0#u8) ≠ [] := by
    intro he; rw [he] at hs; rw [List.append_nil] at hs
    have := congrArg List.length hs; omega
  have hh := List.head_dropWhile_not (fun x => x != 0#u8) hne
  have : s[(cnt s).length] = (s.dropWhile (fun x => x != 0#u8)).head hne := by
    conv => lhs; arg 1; rw [hs]
    rw [List.getElem_append_right (Nat.le_refl _), List.head_eq_getElem]
    simp
  rw [this]
  simpa using hh

theorem take_cnt (s : List Aeneas.Std.U8) :
    (s ++ [(⟨0⟩ : Aeneas.Std.U8)]).take ((cnt s).length + 1) = cnt s ++ [⟨0⟩] := by
  induction s with
  | nil => simp [cnt]
  | cons a t ih =>
    unfold cnt at ih ⊢
    rw [List.takeWhile_cons]
    split
    · simp only [List.length_cons, List.cons_append, List.take_succ_cons, ih]
    · rename_i h
      have : a = 0#u8 := by
        simp only [bne_iff_ne, ne_eq, not_not] at h
        exact h
      subst this
      simp
      rfl

/-- `Libc.cstr.go` over a block that holds `c`, none of it NUL, and a NUL. -/
theorem cstr_go {m : Mem} {b : Nat} {off : Int} {blk : Block} {c : List Aeneas.Std.U8}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ off)
    (hsz : off + (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length ≤ blk.data.size)
    (hd : ∀ i (h : i < (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length),
      blk.data[off.toNat + i]? = some (byte (c ++ [⟨0⟩])[i]))
    (hz : ∀ x ∈ c, toU8 x ≠ 0) :
    ∀ k i acc, i ≤ c.length → c.length - i < k →
      (Libc.cstr.go (.obj b off) k i acc).run m =
        .ok (acc.reverse ++ (c.drop i).map toU8, m) := by
  simp only [List.length_append, List.length_singleton] at hsz hd
  intro k
  induction k with
  | zero => intro i acc _ h; omega
  | succ k ih =>
    intro i acc hi hk
    rw [Libc.cstr.go]
    simp only [StateT.run_bind]
    have hadd := run_add (off := off) (es := 1) (i := (i : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega)
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    have hx := hd i (by omega)
    have hlt' : i < (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length := by simp; omega
    have ht : (off + (i : Int) * ((1 : Nat) : Int)).toNat = off.toNat + i := by push_cast; omega
    rw [run_loadByte (off := off + (i : Int) * ((1 : Nat) : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega) (by rw [ht]; exact hx)]
    simp only [Equiv.except_bind_ok]
    by_cases hlt : i < c.length
    · have hne : toU8 ((c ++ [(⟨0⟩ : Aeneas.Std.U8)])[i]'hlt') ≠ 0 := by
        rw [List.getElem_append_left hlt]; exact hz _ (List.getElem_mem hlt)
      rw [if_neg hne, ih (i + 1) _ (by omega) (by omega)]
      rw [List.drop_eq_getElem_cons hlt]
      simp only [List.getElem_append_left hlt, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · have hi' : i = c.length := by omega
      subst hi'
      have he : toU8 ((c ++ [(⟨0⟩ : Aeneas.Std.U8)])[c.length]'hlt') = 0 := by
        simp; rfl
      rw [if_pos he]
      simp
      rfl

/-- The C model's reading of the string a region with a NUL after it holds. -/
theorem run_cstr {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Libc.cstr (.obj b o)).run m' = .ok ((cnt s).map toU8, m') := by
  have h1 := region_frame (region_take h ((cnt s).length + 1)) hf
  rw [take_cnt] at h1
  obtain ⟨b', off, blk, hp, hb, hl, h0, hsz, hd⟩ := h1
  cases hp
  unfold Libc.cstr
  simp only [StateT.run_bind]
  rw [run_live (off := o) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [cstr_go hb hl h0 hsz hd (cnt_nz s) _ 0 [] (by omega)
    (by simp only [List.length_append, List.length_singleton] at hsz; omega)]
  simp

/-- Whether `c` is in the content of the C string `s` holds, or is its terminator. -/
def cIn (s : List Aeneas.Std.U8) (c : UInt8) : Bool :=
  ((cnt s).map toU8 ++ [0]).any (· = c)

/-- What `strchr` returns at the C string `s` holds at block `b`, offset `o`. -/
def cstrchr (b : Nat) (o : Int) (s : List Aeneas.Std.U8) (c : UInt8) : Ptr :=
  match ((cnt s).map toU8 ++ [0]).findIdx? (· = c) with
  | some i => .obj b (o + i)
  | none => .null

theorem cstrchr_bne (b : Nat) (o : Int) (s : List Aeneas.Std.U8) (c : UInt8) :
    (cstrchr b o s c != Ptr.null) = cIn s c := by
  unfold cstrchr cIn
  rw [← List.findIdx?_isSome]
  cases List.findIdx? (· = c) ((cnt s).map toU8 ++ [0]) <;> rfl

/-- The C model's `strchr` at a region with a NUL after it. -/
theorem run_strchr {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (c : Achates.I32) :
    (Libc.strchr (.obj b o) c).run m' =
      .ok (cstrchr b o s (UInt8.ofNat (SInt.toU 8 c).toNat), m') := by
  unfold Libc.strchr
  simp only [StateT.run_bind]
  rw [run_cstr h hf]
  simp only [Equiv.except_bind_ok]
  unfold cstrchr
  cases hfi : List.findIdx? (· = UInt8.ofNat (SInt.toU 8 c).toNat) ((cnt s).map toU8 ++ [0]) with
  | none => rfl
  | some i =>
    obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk h hf
    have hi : i < ((cnt s).map toU8 ++ [0]).length := by
      have := List.findIdx?_eq_some_iff_findIdx_eq.mp hfi
      exact this.1
    have := cnt_length_le s
    simp only [List.length_append, List.length_map, List.length_singleton] at hi hsz
    show (Ptr.add (.obj b o) 1 (i : Int)).run m' = _
    rw [run_add hb hl (by push_cast; omega) (by push_cast; omega)]
    simp

/-- The port's `strchr` loop from index `i` in the content. -/
theorem strchr_loop_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    ∀ k (i : Aeneas.Std.Usize), i.val + k = (cnt s.val).length →
      ∃ o, rmpv_misc.clib.strchr_loop s c i = .ok o ∧
        o.isSome = (((cnt s.val).drop i.val).map toU8 ++ [0]).any (· = toU8 c) := by
  have hle := cnt_length_le s.val
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [rmpv_misc.clib.strchr_loop.eq_1]
    unfold rmpv_misc.clib.cstr_at
    have hdrop : (cnt s.val).drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    have hcur : (if i < Aeneas.Std.Slice.len s then s.index_usize i else Aeneas.Std.Result.ok 0#u8) = Aeneas.Std.Result.ok 0#u8 := by
      split
      · rename_i hlt
        have hlt' : i.val < s.val.length := by simpa [r_ult, BitVec.lt_def] using hlt
        rw [index_ok s i hlt']
        congr 1
        have := cnt_end s.val (by omega)
        simpa [← hi] using this
      · rfl
    rw [hcur]
    simp only [Aeneas.Std.bind_ok, result_bind_ok]
    by_cases hc : (0#u8 : Aeneas.Std.U8) = c
    · subst hc
      exact ⟨some i, by simp, by simp [toU8_zero]⟩
    · refine ⟨none, by simp [hc], ?_⟩
      have : ¬ (0 : UInt8) = toU8 c := fun h => hc (toU8_inj (toU8_zero.trans h))
      simp [this]
  | succ k ih =>
    intro i hi
    have hlt : i.val < (cnt s.val).length := by omega
    have hlt' : i.val < s.val.length := by omega
    rw [rmpv_misc.clib.strchr_loop.eq_1]
    unfold rmpv_misc.clib.cstr_at
    rw [if_pos (by simpa [r_ult, BitVec.lt_def] using hlt'), index_ok s i hlt']
    simp only [Aeneas.Std.bind_ok, result_bind_ok]
    rw [List.drop_eq_getElem_cons hlt, ← cnt_get s.val i.val hlt]
    have hnz : s.val[i.val] ≠ 0#u8 := by
      intro h
      have := cnt_nz s.val _ (List.getElem_mem hlt)
      rw [← cnt_get s.val i.val hlt, h] at this
      exact this toU8_zero
    by_cases hc : s.val[i.val] = c
    · exact ⟨some i, by simp [hc], by simp [hc]⟩
    · have hc' : ¬ toU8 s.val[i.val] = toU8 c := fun h => hc (toU8_inj h)
      obtain ⟨j, hj, hjv⟩ := succ_ok i (by
        have := s.property; have := Aeneas.Std.Usize.max_def; scalar_tac)
      obtain ⟨o, ho, hos⟩ := ih j (by omega)
      refine ⟨o, ?_, ?_⟩
      · simp only [hc, hnz, ↓reduceIte, hj, Aeneas.Std.bind_ok, result_bind_ok, ho]
      · rw [hos, hjv]
        simp [hc']

/-- What the port's `strchr` returns. -/
noncomputable def rstrchr (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) : Option Aeneas.Std.Usize :=
  Classical.choose (strchr_loop_ok s c _ 0#usize (Nat.zero_add _))

theorem strchr_loop_zero (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    rmpv_misc.clib.strchr_loop s c 0#usize = .ok (rstrchr s c) :=
  (Classical.choose_spec (strchr_loop_ok s c _ 0#usize (Nat.zero_add _))).1

theorem rstrchr_isSome (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) : (rstrchr s c).isSome = cIn s.val (toU8 c) := by
  have := (Classical.choose_spec (strchr_loop_ok s c _ 0#usize (Nat.zero_add _))).2
  unfold rstrchr cIn
  simpa using this

theorem rstrchr_isNone (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) : (rstrchr s c).isNone = !cIn s.val (toU8 c) := by
  rw [← rstrchr_isSome]
  cases rstrchr s c <;> rfl

/-- The byte C's `strchr` looks for, when it was read from a byte of a slice. -/
theorem c8_cU8 (x : Aeneas.Std.U8) :
    UInt8.ofNat (SInt.toU 8 (UInt.toS 32 (cU8 x))).toNat = toU8 x := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [cU8, toU8, UInt.toS, SInt.toU, UInt.toNat]
  have h1 : (BitVec.setWidth 32 x.bv).toInt = (x.bv.toNat : Int) := by
    have := x.bv.isLt
    have hx' : x.val < 256 := this
    rw [BitVec.toInt_eq_toNat_of_msb]
    · simp [BitVec.toNat_setWidth]; omega
    · simp [BitVec.msb_eq_decide, BitVec.toNat_setWidth]; omega
  simp only [SInt.toInt, UInt.ofInt, h1]
  apply BitVec.eq_of_toNat_eq
  have := x.bv.isLt
  have hx' : x.val < 256 := this
  simp
  try omega

end Equiv.Loop
