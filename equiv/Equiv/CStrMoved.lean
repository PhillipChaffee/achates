import Equiv.LoopTactic
import Equiv.OffsetsCalls
import Equiv.Contracts
import Equiv.OrNull
import Equiv.MiscCopy
import Equiv.Tree
/-!
A `const char *` result that is NULL or a C string argument moved by an
offset, against the port's `Option<usize>` of the offset (`stream.c`'s
`match_proto`: `url + l + 3`, `url` or NULL, against `Some(l + 3)`,
`Some(0)` or `None`). The statement's relation is
`Equiv.OrNull Equiv.IsNull (Equiv.MovedBy p)`.

Only the theorems of that shape import this module
(`src/equiv/sides/modules.rs`), so its rules enter only their cache keys.
It adds:

* `strlen` on both sides at a C string argument (`run_strlen_at`,
  `strlen_cnt`): the length of `cnt s`, the bytes before the first NUL;
  and C's `int` of it, `cI32` of the port's `i32` (`toS32_ofNat`);
* `strncmp` on both sides: the C model's `strncmp` at two C strings and
  the port's loop on their slices both give `ncmpI`, the difference of
  the first bytes that differ within the count (`run_strncmp`,
  `strncmp_loop_val`);
* what a result of 0 says of the bytes compared: for the port's
  `strncasecmp` loop and for `ncmp`, the bytes of the first string are
  not NUL where those of the second are not (`strncasecmp_zero`,
  `ncmp_zero`), so a pointer moved past them stays in its string;
* the fuel bound kept across the function's first tests (`ev_run` with
  `ev_split`), so that a callee with a loop in one branch (`mp_is_url`)
  takes the bound there;
* the leaves: NULL against `None`, and the argument moved `k` bytes
  against `Some k` (`moved_leaf`).
-/
open Achates
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv.Moved
open Equiv.Loop

/-! ## `strlen` -/

/-- The C model's `strlen` at a region with a NUL after it: the length of
the content, the bytes before the first NUL. -/
theorem run_strlen_at {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Libc.strlen (.obj b o)).run m' = .ok (UInt.ofNat 64 (cnt s).length, m') := by
  unfold Libc.strlen
  simp only [StateT.run_bind]
  rw [run_cstr h hf]
  simp only [Equiv.except_bind_ok, List.length_map]
  rfl

theorem cnt_lt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    (cnt s.val).length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
  Nat.lt_of_le_of_lt (cnt_length_le s.val) (length_lt_usize s)

/-- The port's `strlen`: the length of the content. -/
theorem strlen_cnt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_misc.clib.strlen s =
      .ok (Aeneas.Std.UScalar.ofNatCore (cnt s.val).length (cnt_lt s)) := by
  unfold rmpv_misc.clib.strlen
  refine Equiv.strlen_loop_ok s (cnt s.val) (s.val.dropWhile (fun x => x != 0#u8)) (cnt_split s.val)
    ?hc ?hr _ (Aeneas.Std.UScalar.ofNatCore_val_eq _) (cnt s.val).length 0#usize (by simp)
  case hc =>
    intro x hx h0
    exact cnt_nz s.val x hx (by rw [h0]; exact toU8_zero)
  case hr =>
    intro hne
    have := List.head_dropWhile_not (fun x => x != 0#u8) hne
    simpa using this

/-! ## C's `int`s as the port's `i32`s -/

/-- C's `int` of a `size_t`, as `cI32` of the port's `as i32`. -/
theorem toS32_ofNat (n : Nat) (h : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits) :
    UInt.toS 32 (UInt.ofNat 64 n) =
      cI32 (Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize)) := by
  have hv : (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize).bv.toNat = n :=
    Aeneas.Std.UScalar.ofNatCore_val_eq h
  show (⟨(BitVec.ofNat 64 n).setWidth 32⟩ : SInt 32) =
    ⟨(Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize).bv.setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv]
  have : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by norm_num⟩
  exact Nat.mod_mod_of_dvd n this

/-- C's `int` of the length of a C string's content, as `cI32` of the
port's `as i32` of its `strlen`. -/
theorem toS32_cnt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    UInt.toS 32 (UInt.ofNat 64 (cnt s.val).length) =
      cI32 (Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.UScalar.ofNatCore (cnt s.val).length (cnt_lt s) : Aeneas.Std.Usize)) :=
  toS32_ofNat _ (cnt_lt s)

/-- A positive `i32` the port casts from a `usize` is at most that
`usize`. -/
theorem hcast_i32_le (n : Nat) (h : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits)
    (hpos : 0 < (Aeneas.Std.UScalar.hcast .I32
      (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize)).val) :
    (Aeneas.Std.UScalar.hcast .I32
      (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize)).val ≤ n := by
  rw [Aeneas.Std.UScalar.hcast_val_eq, Aeneas.Std.UScalar.ofNatCore_val_eq] at *
  simp only [Aeneas.Std.IScalarTy.numBits] at *
  rw [Int.bmod_def] at *
  split at * <;> omega

theorem cI32_pos (x : Aeneas.Std.I32) : ((0 : Achates.I32) < cI32 x) ↔ 0 < x.val := by
  rw [← cI32_zero, cI32_lt]
  rfl

theorem cI32_beq_zero (y : Aeneas.Std.I32) : (cI32 y == 0) = decide (y = 0#i32) := by
  have := Equiv.Tree.cI32_beq_zero y
  exact this

/-- A positive `int` passed as `size_t`, as the port's `usize` of the same
`i32`. -/
theorem hcast_toU64 (l : Aeneas.Std.I32) (h : 0 ≤ l.val) :
    (Aeneas.Std.IScalar.hcast .Usize l).val = (SInt.toU 64 (cI32 l)).toNat := by
  rw [hcast_usize l h, toU64_cI32 l h, Aeneas.Std.UScalar.ofNatCore_val_eq]
  have hl := l.hmax
  simp only [Aeneas.Std.IScalarTy.numBits] at hl
  simp only [UInt.toNat, UInt.ofNat, BitVec.toNat_ofNat]
  omega

/-- A small literal `int` passed as `size_t`. -/
theorem toU64_lit (n : Nat) (h : n < 2 ^ 31) :
    (SInt.toU 64 (no_index (OfNat.ofNat n : SInt 32))).toNat = n := by
  show (BitVec.ofInt 64 (BitVec.ofInt 32 (n : Int)).toInt).toNat = n
  rw [BitVec.toInt_ofInt]
  simp only [BitVec.toNat_ofInt]
  rw [Int.bmod_def]
  split <;> omega

/-! ## `strncmp` -/

/-- What `strncmp` gives on the C strings that hold `s` and `t`, comparing
at most `k` bytes from the index `i`: the difference of the first bytes
that differ, or 0 where a NUL or the count comes first. -/
def ncmp (s t : List Aeneas.Std.U8) : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, i =>
    if cat s i = cat t i then (if cat s i = 0#u8 then 0 else ncmp s t k (i + 1))
    else (cat s i).val - (cat t i).val

theorem ncmp_succ (s t : List Aeneas.Std.U8) (k i : Nat) :
    ncmp s t (k + 1) i =
      if cat s i = cat t i then (if cat s i = 0#u8 then 0 else ncmp s t k (i + 1))
      else (cat s i).val - (cat t i).val := rfl

theorem ncmp_bound (s t : List Aeneas.Std.U8) :
    ∀ k i, -256 < ncmp s t k i ∧ ncmp s t k i < 256 := by
  intro k
  induction k with
  | zero => intro i; simp [ncmp]
  | succ k ih =>
    intro i
    simp only [ncmp]
    split
    · split
      · omega
      · exact ih _
    · have ha := (cat s i).hBounds
      have hb := (cat t i).hBounds
      simp only [Aeneas.Std.UScalarTy.numBits] at ha hb
      constructor <;> omega

/-- `ncmp` as the port's `i32`. -/
def ncmpI (s t : List Aeneas.Std.U8) (k : Nat) : Aeneas.Std.I32 := ⟨BitVec.ofInt 32 (ncmp s t k 0)⟩

theorem ncmpI_val (s t : List Aeneas.Std.U8) (k : Nat) : (ncmpI s t k).val = ncmp s t k 0 := by
  have := ncmp_bound s t k 0
  show (BitVec.ofInt 32 (ncmp s t k 0)).toInt = _
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

/-- The port's `strncmp` loop from the index `i`. -/
theorem strncmp_loop_ncmp (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∀ k (i : Aeneas.Std.Usize), n.val - i.val ≤ k → i.val ≤ n.val →
      ∃ y, rmpv_misc.clib.strncmp_loop s t n i = .ok y ∧
        y.val = ncmp s.val t.val (n.val - i.val) i.val := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hin : i.val = n.val := by omega
    rw [rmpv_misc.clib.strncmp_loop]
    have hlt : ¬ i < n := by scalar_tac
    simp only [hlt, ↓reduceIte]
    refine ⟨0#i32, rfl, ?_⟩
    rw [show n.val - i.val = 0 by omega]
    rfl
  | succ k ih =>
    intro i hk hi
    rw [rmpv_misc.clib.strncmp_loop]
    by_cases hlt : i < n
    · have hlt' : i.val < n.val := by scalar_tac
      obtain ⟨kk, hkk⟩ : ∃ kk, n.val - i.val = kk + 1 := ⟨n.val - i.val - 1, by omega⟩
      simp only [hlt, ↓reduceIte, cstr_at_eq, Aeneas.Std.bind_ok, result_bind_ok]
      rw [hkk]
      by_cases hd : cat s.val i.val = cat t.val i.val
      · have hd' : (cat s.val i.val != cat t.val i.val) = false := by simp [hd]
        rw [ite_eq_right (by rw [hd']; exact Bool.false_ne_true)]
        by_cases h0 : cat s.val i.val = 0#u8
        · refine ⟨0#i32, by rw [ite_eq_left h0], ?_⟩
          rw [ncmp_succ, ite_eq_left hd, ite_eq_left h0]
          rfl
        · rw [ite_eq_right h0]
          have h1v : (1#usize).val = 1 := rfl
          obtain ⟨j, hj, hjv⟩ := spec_exists (Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by
            rw [h1v]; have := n.hBounds; simp only [Aeneas.Std.Usize.max] at *; scalar_tac))
          rw [hj]
          simp only [Aeneas.Std.bind_ok, result_bind_ok]
          obtain ⟨y, hy, hyv⟩ := ih j (by rw [hjv, h1v]; omega) (by rw [hjv, h1v]; omega)
          refine ⟨y, hy, ?_⟩
          rw [hyv, ncmp_succ, ite_eq_left hd, ite_eq_right h0, hjv, h1v,
            show n.val - (i.val + 1) = kk by omega]
      · have hd' : (cat s.val i.val != cat t.val i.val) = true := by simp [hd]
        rw [ite_eq_left hd']
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok]
        have b1 := (cat s.val i.val).hBounds
        have b2 := (cat t.val i.val).hBounds
        obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.IScalar.sub_spec
          (x := Aeneas.Std.UScalar.hcast .I32 (cat s.val i.val))
          (y := Aeneas.Std.UScalar.hcast .I32 (cat t.val i.val))
          (by rw [Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val]
              simp [Aeneas.Std.IScalar.min, Aeneas.Std.I32.min_def, Aeneas.Std.I32.numBits] at *; omega)
          (by rw [Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val]
              simp [Aeneas.Std.IScalar.max, Aeneas.Std.I32.max_def, Aeneas.Std.I32.numBits] at *; omega))
        refine ⟨z, hz, ?_⟩
        rw [hzv, Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val, ncmp_succ, ite_eq_right hd]
    · have hin : i.val = n.val := by
        have : ¬ i.val < n.val := hlt
        omega
      simp only [hlt, ↓reduceIte]
      refine ⟨0#i32, rfl, ?_⟩
      rw [show n.val - i.val = 0 by omega]
      rfl

/-- The port's `strncmp`, as `ncmpI`. It always returns. -/
theorem strncmp_loop_val (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    rmpv_misc.clib.strncmp_loop s t n 0#usize = .ok (ncmpI s.val t.val n.val) := by
  obtain ⟨y, hy, hyv⟩ := strncmp_loop_ncmp s t n n.val 0#usize (by simp) (by simp)
  rw [hy]
  congr 1
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [ncmpI_val, hyv]
  rfl

/-- The C model's `strncmp` loop from the index `i`, where both strings
reach it. -/
theorem strncmp_go {m : Mem} {b1 b2 : Nat} {o1 o2 : Int} {s t : List Aeneas.Std.U8}
    (hp : Region m (.obj b1 o1) (s ++ [⟨0⟩])) (hq : Region m (.obj b2 o2) (t ++ [⟨0⟩])) :
    ∀ k i, i ≤ s.length → i ≤ t.length →
      (Libc.strncmp.go (.obj b1 o1) (.obj b2 o2) k i).run m =
        .ok (SInt.ofInt 32 (ncmp s t k i), m) := by
  obtain ⟨blk1, hb1, hl1, h01, hsz1, hd1⟩ := region_blk hp (fun _ _ => rfl)
  obtain ⟨blk2, hb2, hl2, h02, hsz2, hd2⟩ := region_blk hq (fun _ _ => rfl)
  simp only [List.length_append, List.length_singleton] at hsz1 hsz2
  intro k
  induction k with
  | zero => intro i _ _; rfl
  | succ k ih =>
    intro i hi1 hi2
    rw [Libc.strncmp.go]
    simp only [StateT.run_bind]
    rw [run_add (off := o1) (es := 1) (i := (i : Int)) hb1 hl1 (by push_cast; omega)
      (by push_cast; omega)]
    simp only [Equiv.except_bind_ok]
    have hx1 := hd1 i (by simp; omega)
    have ht1 : (o1 + (i : Int) * ((1 : Nat) : Int)).toNat = o1.toNat + i := by push_cast; omega
    rw [run_loadByte (off := o1 + (i : Int) * ((1 : Nat) : Int)) hb1 hl1 (by push_cast; omega)
      (by push_cast; omega) (by rw [ht1]; exact hx1)]
    simp only [Equiv.except_bind_ok]
    rw [run_add (off := o2) (es := 1) (i := (i : Int)) hb2 hl2 (by push_cast; omega)
      (by push_cast; omega)]
    simp only [Equiv.except_bind_ok]
    have hx2 := hd2 i (by simp; omega)
    have ht2 : (o2 + (i : Int) * ((1 : Nat) : Int)).toNat = o2.toNat + i := by push_cast; omega
    rw [run_loadByte (off := o2 + (i : Int) * ((1 : Nat) : Int)) hb2 hl2 (by push_cast; omega)
      (by push_cast; omega) (by rw [ht2]; exact hx2)]
    simp only [Equiv.except_bind_ok]
    rw [cat_get (by simp; omega), cat_get (by simp; omega)]
    by_cases hd : cat s i = cat t i
    · have hd' : (toU8 (cat s i) != toU8 (cat t i)) = false := by simp [hd]
      rw [ite_eq_right (by rw [hd']; exact Bool.false_ne_true)]
      by_cases h0 : cat s i = 0#u8
      · rw [ite_eq_left (by rw [h0]; rfl), ncmp_succ, ite_eq_left hd, ite_eq_left h0]
        rfl
      · rw [ite_eq_right (fun e => h0 (toU8_inj (e.trans toU8_zero.symm)))]
        have hs : i < s.length := cat_lt_of_ne h0
        have ht : i < t.length := cat_lt_of_ne (hd ▸ h0)
        rw [ih (i + 1) (by omega) (by omega), ncmp_succ, ite_eq_left hd, ite_eq_right h0]
    · have hd' : (toU8 (cat s i) != toU8 (cat t i)) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact fun e => hd (toU8_inj e)
      rw [ite_eq_left hd', ncmp_succ, ite_eq_right hd]
      simp only [StateT.run_pure]
      rw [Equiv.Tree.toU8_toNat, Equiv.Tree.toU8_toNat]
      rfl

/-- The C model's `strncmp` at two C strings, as `cI32` of the port's
`ncmpI`. -/
theorem run_strncmp {m m' : Mem} {p q : Ptr} {s t : List Aeneas.Std.U8} {n : U64}
    (hp : Region m p (s ++ [⟨0⟩])) (hq : Region m q (t ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Libc.strncmp p q n).run m' = .ok (cI32 (ncmpI s t n.toNat), m') := by
  have hp' := region_frame hp hf
  have hq' := region_frame hq hf
  obtain ⟨b1, o1, -, rfl, -⟩ := id hp'
  obtain ⟨b2, o2, -, rfl, -⟩ := id hq'
  unfold Libc.strncmp
  have hnn : ¬ (n.toNat > 0 ∧ ((Ptr.obj b1 o1 == .null) = true ∨ (Ptr.obj b2 o2 == .null) = true)) := by
    simp
  simp only [hnn, ↓reduceIte]
  rw [strncmp_go hp' hq' n.toNat 0 (by omega) (by omega)]
  rfl

/-! ## What a result of 0 says -/

theorem cnt_ge {s : List Aeneas.Std.U8} {n : Nat} (h : ∀ j < n, cat s j ≠ 0#u8) :
    n ≤ (cnt s).length := by
  by_contra hc
  have hlt : (cnt s).length < n := by omega
  apply h _ hlt
  by_cases hs : (cnt s).length < s.length
  · simp [cat, List.getD, List.getElem?_eq_getElem hs, cnt_end s hs]
  · exact cat_ge (by have := cnt_length_le s; omega)

theorem ncmp_zero (s t : List Aeneas.Std.U8) :
    ∀ k i, ncmp s t k i = 0 → (∀ j, i ≤ j → j < i + k → cat s j ≠ 0#u8) →
      ∀ j, i ≤ j → j < i + k → cat t j ≠ 0#u8 := by
  intro k
  induction k with
  | zero => intro i _ _ j h1 h2; omega
  | succ k ih =>
    intro i h hs j h1 h2
    simp only [ncmp] at h
    by_cases hd : cat s i = cat t i
    · rw [ite_eq_left hd] at h
      by_cases h0 : cat s i = 0#u8
      · exact absurd h0 (hs i (Nat.le_refl _) (by omega))
      · rw [ite_eq_right h0] at h
        by_cases hj : j = i
        · subst hj; rw [← hd]; exact h0
        · exact ih (i + 1) h (fun j' a b => hs j' (by omega) (by omega)) j (by omega) (by omega)
    · rw [ite_eq_right hd] at h
      exfalso; apply hd
      apply Aeneas.Std.UScalar.eq_of_val_eq
      omega

/-- The port's `tolower` returns 0 only for 0. -/
theorem tolower_ok (c : Aeneas.Std.U8) :
    ∃ r, rmpv_misc.clib.tolower c = .ok r ∧ (r = 0#u8 → c = 0#u8) := by
  unfold rmpv_misc.clib.tolower
  by_cases h1 : c ≥ 65#u8
  · by_cases h2 : c ≤ 90#u8
    · simp only [h1, h2, ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.U8.add_spec (x := c) (y := 32#u8) (by scalar_tac))
      refine ⟨z, hz, fun e => ?_⟩
      subst e
      exfalso
      have : (0#u8 : Aeneas.Std.U8).val = 0 := rfl
      scalar_tac
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨c, rfl, id⟩
  · simp only [h1, ↓reduceIte]
    exact ⟨c, rfl, id⟩

/-- The port's `strncasecmp` loop that returned 0 from the index `i`,
where the second string has no NUL before the count: neither has the
first. -/
theorem strncasecmp_loop_zero (a b : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∀ k (i : Aeneas.Std.Usize), n.val - i.val ≤ k →
      rmpv_misc.clib.strncasecmp_loop a b n i = .ok 0#i32 →
      (∀ j, i.val ≤ j → j < n.val → cat b.val j ≠ 0#u8) →
      ∀ j, i.val ≤ j → j < n.val → cat a.val j ≠ 0#u8 := by
  intro k
  induction k with
  | zero => intro i hk _ _ j h1 h2; omega
  | succ k ih =>
    intro i hk h hb j h1 h2
    rw [rmpv_misc.clib.strncasecmp_loop] at h
    have hlt : i < n := by scalar_tac
    simp only [hlt, ↓reduceIte, cstr_at_eq, Aeneas.Std.bind_ok, result_bind_ok] at h
    obtain ⟨ra, hra, hra0⟩ := tolower_ok (cat a.val i.val)
    obtain ⟨rb, hrb, hrb0⟩ := tolower_ok (cat b.val i.val)
    rw [hra, hrb] at h
    simp only [Aeneas.Std.bind_ok, result_bind_ok] at h
    by_cases hd : ra = rb
    · have hd' : (ra != rb) = false := by simp [hd]
      rw [ite_eq_right (by rw [hd']; exact Bool.false_ne_true)] at h
      have hrb_nz : rb ≠ 0#u8 := fun e => hb i.val (Nat.le_refl _) (by scalar_tac) (hrb0 e)
      rw [ite_eq_right (by rw [hd]; exact hrb_nz)] at h
      by_cases hj : j = i.val
      · subst hj
        exact fun e => hrb_nz (hd ▸ (by
          obtain ⟨r', hr', -⟩ := tolower_ok (cat a.val i.val)
          rw [e] at hra
          have : ra = 0#u8 := by
            unfold rmpv_misc.clib.tolower at hra
            simp at hra
            exact hra.symm
          exact this))
      · have h1v : (1#usize).val = 1 := rfl
        obtain ⟨i', hi', hi'v⟩ := spec_exists (Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by
          rw [h1v]; have := n.hBounds; simp only [Aeneas.Std.Usize.max] at *; scalar_tac))
        rw [hi'] at h
        simp only [Aeneas.Std.bind_ok, result_bind_ok] at h
        exact ih i' (by rw [hi'v, h1v]; omega) h
          (fun j' a' b' => hb j' (by rw [hi'v, h1v] at a'; omega) b') j
          (by rw [hi'v, h1v]; omega) h2
    · have hd' : (ra != rb) = true := by simp [hd]
      rw [ite_eq_left hd'] at h
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok] at h
      exfalso
      have b1 := ra.hBounds
      have b2 := rb.hBounds
      obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.IScalar.sub_spec
        (x := Aeneas.Std.UScalar.hcast .I32 ra) (y := Aeneas.Std.UScalar.hcast .I32 rb)
        (by rw [Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val]
            simp [Aeneas.Std.IScalar.min, Aeneas.Std.I32.min_def, Aeneas.Std.I32.numBits] at *; omega)
        (by rw [Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val]
            simp [Aeneas.Std.IScalar.max, Aeneas.Std.I32.max_def, Aeneas.Std.I32.numBits] at *; omega))
      rw [hz] at h
      simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      rw [Equiv.Tree.hcast_u8_val, Equiv.Tree.hcast_u8_val] at hzv
      have : (0#i32 : Aeneas.Std.I32).val = 0 := rfl
      apply hd
      apply Aeneas.Std.UScalar.eq_of_val_eq
      omega

/-- The port's `strncasecmp` that returned 0, where the second string's
content is at least the count: so is the first's. -/
theorem strncasecmp_zero {a b : Aeneas.Std.Slice Aeneas.Std.U8} {n : Aeneas.Std.Usize}
    (h : rmpv_misc.clib.strncasecmp a b n = .ok 0#i32) (hb : n.val ≤ (cnt b.val).length) :
    n.val ≤ (cnt a.val).length := by
  apply cnt_ge
  intro j hj
  exact strncasecmp_loop_zero a b n n.val 0#usize (by simp) h
    (fun j' _ h2 => Equiv.Tree.cat_ne_zero b.val j' (by omega)) j (by simp) hj

/-- The bytes of a C string from `k` on. -/
theorem cat_drop (s : List Aeneas.Std.U8) (k j : Nat) : cat (s.drop k) j = cat s (k + j) := by
  simp [cat, List.getD, List.getElem?_drop]

/-- `ncmp` of 0 over `n` bytes against a string whose content is at least
`n` bytes, at the tail of `s` from `k`, where `s`'s content reaches `k`:
`s`'s content reaches `k + n`. -/
theorem ncmp_zero_drop {u s : List Aeneas.Std.U8} {n k : Nat} (h : ncmp u (s.drop k) n 0 = 0)
    (hu : n ≤ (cnt u).length) (hk : k ≤ (cnt s).length) : k + n ≤ (cnt s).length := by
  apply cnt_ge
  intro j hj
  by_cases hjk : j < k
  · exact Equiv.Tree.cat_ne_zero s j (by omega)
  · have := ncmp_zero u (s.drop k) n 0 h
      (fun j' _ h2 => Equiv.Tree.cat_ne_zero u j' (by omega)) (j - k) (by omega) (by omega)
    rw [cat_drop, show k + (j - k) = j by omega] at this
    exact this

/-! ## Regions and leaves -/

/-- The C string from `k` bytes into a C string, where its content
reaches `k`. -/
theorem region_tail {m : Mem} {b : Nat} {o k : Int} {u t : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (u ++ [⟨0⟩])) (hk0 : 0 ≤ k) (hk : k.toNat ≤ u.length)
    (ht : t = u.drop k.toNat) : Region m (.obj b (o + k)) (t ++ [⟨0⟩]) := by
  have := region_drop h k.toNat (by simp; omega)
  rw [List.drop_append_of_le_length hk, ← ht] at this
  rwa [show (k.toNat : Int) = k by omega] at this

/-- The argument moved `k` bytes on, against `Some` of the port's `k`. -/
theorem moved_obj (b : Nat) (o k : Int) (n : Aeneas.Std.Usize) (h : (n.val : Int) = k) :
    MovedBy (.obj b o) (.obj b (o + k)) n :=
  ⟨b, o, rfl, by rw [h]⟩

theorem moved_self (b : Nat) (o : Int) : MovedBy (.obj b o) (.obj b o) 0#usize :=
  ⟨b, o, rfl, by simp⟩

theorem isNull_null : IsNull .null := rfl

/-- C's `int` compared with 0, as the port's `i32` of it. -/
theorem beq_zero_i32 (x : Achates.I32) :
    (x == (0 : Achates.I32)) = decide (Equiv.i32 x = 0#i32) :=
  Equiv.Tree.cI32_beq_zero (Equiv.i32 x)

/-- The port's `i32` test `x > 0`, as a test of its value. -/
theorem i32_gt (x : Aeneas.Std.I32) : (x > 0#i32) ↔ 0 < x.val := Iff.rfl

theorem i32_pos (x : Aeneas.Std.I32) : (0#i32 < x) ↔ 0 < x.val := Iff.rfl

/-- A positive `i32` as a `usize`: its value. -/
theorem hcast_val (l : Aeneas.Std.I32) (h : 0 < l.val) :
    (Aeneas.Std.IScalar.hcast .Usize l).val = l.val.toNat := by
  rw [hcast_usize l (by omega), Aeneas.Std.UScalar.ofNatCore_val_eq]

/-- A small `int` literal. -/
theorem toInt_lit (n : Nat) (h : n < 2 ^ 31) :
    SInt.toInt (no_index (OfNat.ofNat n : SInt 32)) = n := by
  show (BitVec.ofInt 32 (n : Int)).toInt = n
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

/-- The port's `i32` addition where it does not overflow. -/
theorem iadd_some (x y : Aeneas.Std.I32) (h1 : -2 ^ 31 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2 ^ 31) :
    (x + y : Aeneas.Std.Result Aeneas.Std.I32) =
      .ok (Aeneas.Std.IScalar.ofIntCore (x.val + y.val)
        ⟨by simp only [Aeneas.Std.IScalarTy.numBits]; omega,
         by simp only [Aeneas.Std.IScalarTy.numBits]; omega⟩) := by
  rw [Equiv.r_iadd, ite_eq_right]
  · congr 1
    apply Aeneas.Std.IScalar.eq_of_val_eq
    rw [Aeneas.Std.IScalar.ofInt_val_eq]
    show (x.bv + y.bv).toInt = _
    rw [BitVec.toInt_add]
    have hx : x.bv.toInt = x.val := rfl
    have hy : y.bv.toInt = y.val := rfl
    rw [hx, hy, Int.bmod_def]
    split <;> omega
  · simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt,
      Aeneas.Std.IScalarTy.numBits]
    have hx : x.bv.toInt = x.val := rfl
    have hy : y.bv.toInt = y.val := rfl
    rw [hx, hy]
    constructor <;> omega

/-! ## The facts of a path -/

/-- After `strncasecmp` returned 0 on the length of `b`'s content as an
`i32` `l`: `a`'s content is at least `l` long. -/
theorem strncasecmp_facts {a b : Aeneas.Std.Slice Aeneas.Std.U8} {n : Nat}
    {h : n < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits} {y : Aeneas.Std.I32}
    (hr : rmpv_misc.clib.strncasecmp a b (Aeneas.Std.IScalar.hcast .Usize
      (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize))) = .ok y)
    (hy : y = 0#i32) (hn : n = (cnt b.val).length)
    (hpos : 0 < (Aeneas.Std.UScalar.hcast .I32
      (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize)).val) :
    (Aeneas.Std.UScalar.hcast .I32
      (Aeneas.Std.UScalar.ofNatCore n h : Aeneas.Std.Usize)).val ≤ (cnt a.val).length := by
  subst hy
  have hle := hcast_i32_le n h hpos
  have hz := strncasecmp_zero hr (by rw [hcast_val _ hpos]; omega)
  rw [hcast_val _ hpos] at hz
  omega

/-- After `strncmp` returned 0 on `k` bytes of `u` and of `s` from `i`,
where `u`'s content is at least `k` long and `s`'s reaches `i`: `s`'s
content reaches `i + k`. -/
theorem strncmp_facts {u s : Aeneas.Std.Slice Aeneas.Std.U8} {i k : Aeneas.Std.Usize}
    (h : ncmpI u.val (s.drop i).val k.val = 0#i32)
    (hu : k.val ≤ (cnt u.val).length) (hi : i.val ≤ (cnt s.val).length) :
    i.val + k.val ≤ (cnt s.val).length := by
  have hv := congrArg Aeneas.Std.IScalar.val h
  rw [ncmpI_val] at hv
  have h0 : ncmp u.val (s.val.drop i.val) k.val 0 = 0 := by
    rw [← Equiv.Loop.slice_drop_val]; exact hv
  exact ncmp_zero_drop h0 hu hi

/-- A string literal's content, all of it. -/
theorem cnt_lit (l : List Aeneas.Std.U8) (h : ∀ x ∈ l, x ≠ 0#u8) : (cnt l).length = l.length := by
  unfold cnt
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : (x != 0#u8) = true := by simpa using h x (by simp)
    rw [List.takeWhile_cons_of_pos (p := fun x => x != 0#u8) hx, List.length_cons,
      List.length_cons,
      ih (fun y hy => h y (by simp [hy]))]

/-- The C model's `strncmp` at two C strings that hold the port's slices
`u` and `t`, as `cI32` of what the port's loop on them gives. -/
theorem run_strncmp_at {m m' : Mem} {p q : Ptr} {u t : Aeneas.Std.Slice Aeneas.Std.U8} {n : U64}
    {k : Aeneas.Std.Usize}
    (hp : Region m p (u.val ++ [⟨0⟩])) (hq : Region m q (t.val ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (hk : n.toNat = k.val) :
    (Libc.strncmp p q n).run m' = .ok (cI32 (ncmpI u.val t.val k.val), m') := by
  rw [run_strncmp hp hq hf, hk]

end Equiv.Moved

open Lean Elab Tactic Meta in
/-- `cnt_length_le` for each slice of bytes in the context. -/
elab "cnt_bounds" : tactic => withMainContext do
  let mut ss : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty == mkApp (mkConst ``Aeneas.Std.Slice [0]) (mkConst ``Aeneas.Std.U8) do continue
    ss := ss.push d.toExpr
  for s in ss do
    let x ← Term.exprToSyntax s
    evalTactic (← `(tactic| have h_cnt := Equiv.Loop.cnt_length_le ($x).val))

/-- The facts a test's outcome gives (`Equiv.Moved`): a positive length
as the port's `usize`, and at most the content it is the length of; what
`strncasecmp` and `strncmp` returning 0 say of the content of the string
they read past. -/
macro "moved_facts" : tactic => `(tactic| (
    try (have h_len := Equiv.Moved.hcast_i32_le _ _ (by assumption)
         have h_usz := Equiv.Moved.hcast_val _ (by assumption))
    try (have h_f1 := Equiv.Moved.strncasecmp_facts (by assumption) (by assumption) rfl
           (by assumption))
    try (have h_f2 := Equiv.Moved.strncmp_facts (by assumption)
           (by rw [Equiv.Moved.cnt_lit _ (by decide)]; decide)
           (by first
             | omega
             | ((try simp only [Equiv.Loop.slice_len_val, Aeneas.Std.Slice.length,
                  Aeneas.Std.UScalar.ofNatCore_val_eq] at *)
                omega))
         try simp only [Aeneas.Std.UScalar.ofNatCore_val_eq, Equiv.Loop.slice_len_val] at h_f2)))

open Lean Elab Tactic Meta in
/-- Splits on the test the C side starts with, where it does not depend on
a variable the goal binds, under the fuel bound or at a fuel; the value of
the test takes its place on both sides, where the Rust side tests the same
(`beq_zero_i32`: C's `x == 0` as the port's `i32` of `x`). In each branch,
the facts of the outcome (`moved_facts`); a branch whose tests contradict
each other is closed. -/
elab "moved_split" : tactic => withMainContext do
  evalTactic (← `(tactic| try simp only [Equiv.Moved.beq_zero_i32, Equiv.Loop.i32_cI32,
    decide_eq_true_eq]))
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let mut body := goal
  if goal.isAppOfArity ``Exists 2 then
    body := goal.getArg! 1
    for _ in [0:3] do
      if body.isLambda || body.isForall then body := body.bindingBody!
    body := body.consumeMData
  unless body.isAppOfArity ``Equiv.Agree 5 do throwError "moved_split: not an Agree goal"
  let mut c := body.getArg! 3
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
    else if c.isAppOfArity ``StateT.run 5 then c := c.getArg! 3
    else break
  unless c.isAppOfArity ``ite 5 && !(c.getArg! 1).hasLooseBVars do
    throwError "moved_split: no test"
  let cond ← Term.exprToSyntax (c.getArg! 1)
  evalTactic (← `(tactic| (
    by_cases hsplit : $cond
    all_goals (
      simp only [hsplit, Equiv.run_ite, ↓reduceIte, ite_true, ite_false, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, decide_true, decide_false, not_true_eq_false,
        not_false_eq_true, Equiv.except_ite_bind, Equiv.result_ite_bind]
      try moved_facts)
    all_goals try (exfalso; first | split_contra | omega))))

/-- `Ptr.add` on a C string argument, to a place within its content or at
its NUL: the arithmetic of the content's length (`Ptr.add` from the start,
or from a place already moved to). -/
macro "moved_add" : tactic => `(tactic| first
  | (rw [Equiv.Loop.rg_add0 ?r ?f _ _ ?h0 ?h1]
     case r => assumption
     case f => loop_frame
     case h0 => (try simp only [Equiv.Moved.toInt_lit 3 (by decide)]); omega
     case h1 =>
       simp only [List.length_append, List.length_cons, List.length_nil,
         Equiv.Moved.toInt_lit 3 (by decide)]
       omega
     try simp only [Equiv.except_bind_ok])
  | (rw [Equiv.Loop.rg_add ?r ?f _ _ _ ?h0 ?h1]
     case r => assumption
     case f => loop_frame
     case h0 => (try simp only [Equiv.Moved.toInt_lit 3 (by decide)]); omega
     case h1 =>
       simp only [List.length_append, List.length_cons, List.length_nil,
         Equiv.Moved.toInt_lit 3 (by decide)]
       omega
     try simp only [Equiv.except_bind_ok]))

/-- `strlen` on both sides at a C string argument, and C's `int` of it as
the port's `i32`. -/
macro "moved_strlen" : tactic => `(tactic| (
    rw [Equiv.Moved.run_strlen_at ?r ?f, Equiv.Moved.strlen_cnt]
    case r => assumption
    case f => loop_frame
    simp only [Equiv.except_bind_ok, Aeneas.Std.bind_ok, Equiv.result_bind_ok, Aeneas.Std.lift,
      Equiv.Moved.toS32_cnt, decide_eq_true_eq, gt_iff_lt, Equiv.Moved.cI32_pos,
      Equiv.Moved.i32_gt, Equiv.Moved.i32_pos, Equiv.Loop.toInt_cI32]))

open Lean Meta in
/-- The call the Rust side of an `Agree` goal starts with, through the
binds. -/
def Equiv.Moved.rustHead (goal : Expr) : Option Expr := Id.run do
  let goal := goal.consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do return none
  let mut r := goal.getArg! 4
  for _ in [0:64] do
    if r.isAppOfArity ``Bind.bind 6 then r := r.getArg! 4
    else if r.isAppOfArity ``Aeneas.Std.bind 4 then r := r.getArg! 2
    else break
  return some r

open Lean Elab Tactic Meta in
/-- `strncmp` on both sides, where the Rust side starts with the port's
loop on two slices: the C model's at the two C strings that hold them, a
C string of the caller's memory and a C string argument from a place
within its content. -/
elab "moved_strncmp" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some e := Equiv.Moved.rustHead goal | throwError "moved_strncmp: not an Agree goal"
  unless e.isAppOfArity ``rmpv_misc.clib.strncmp_loop 4 && !e.hasLooseBVars do
    throwError "moved_strncmp: the Rust side does not start with strncmp"
  let u ← Term.exprToSyntax (e.getArg! 0)
  let t ← Term.exprToSyntax (e.getArg! 1)
  let k ← Term.exprToSyntax (e.getArg! 2)
  evalTactic (← `(tactic| (
    rw [Equiv.Moved.run_strncmp_at (u := $u) (t := $t) (k := $k) ?hp ?hq ?hf ?hk,
      Equiv.Moved.strncmp_loop_val]
    case hp => assumption
    case hq =>
      refine Equiv.Moved.region_tail (by assumption) ?_ ?_ ?_
      · omega
      · (try simp only [Aeneas.Std.Slice.length] at *)
        omega
      · rw [Equiv.Loop.slice_drop_val]
        congr 1
        (try simp only [Equiv.Loop.slice_len_val, Aeneas.Std.Slice.length,
          Aeneas.Std.UScalar.ofNatCore_val_eq] at *)
        try omega
    case hf => loop_frame
    case hk =>
      rw [Equiv.Moved.toU64_lit 3 (by decide), Aeneas.Std.UScalar.ofNatCore_val_eq]
    simp only [Equiv.except_bind_ok, Aeneas.Std.bind_ok, Equiv.result_bind_ok])))

open Lean Elab Tactic Meta in
/-- Succeeds where the Rust side starts with a call of `c`. -/
elab "rust_head_is" c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverload c
  let some e := Equiv.Moved.rustHead (← instantiateMVars (← getMainTarget))
    | throwError "rust_head_is: not an Agree goal"
  unless e.isAppOf n do throwError "rust_head_is: no"

/-- The port's `l + 3` on an `i32` that does not overflow. -/
macro "moved_iadd" : tactic => `(tactic| (
    rust_head_is HAdd.hAdd
    rw [Equiv.Moved.iadd_some _ _ ?h1 ?h2]
    case h1 => (try simp only [Aeneas.Std.IScalar.ofInt_val_eq] at *); omega
    case h2 =>
      (try simp only [Aeneas.Std.IScalar.ofInt_val_eq, Aeneas.Std.Slice.length] at *)
      omega
    simp only [Aeneas.Std.bind_ok, Equiv.result_bind_ok, Aeneas.Std.lift]))

/-- A function that calls a callee with a loop in one branch of its first
tests: the fuel bound is kept across `strlen` and the tests, so that the
callee fixes it in its branch. Only where the result is a C string argument
moved, or NULL (`Equiv.MovedBy`). -/
macro_rules
  | `(tactic| ev_run [$xs,*] $n) => `(tactic| (
      goal_has Equiv.MovedBy
      ev_intro [$xs,*]
      try simp only [Equiv.miscCopy] at *
      cnt_bounds
      repeat' (first
        | (ev_steps; ev_call $n; try call_facts)
        | (ev_steps; moved_strlen)
        | (ev_steps; moved_split))
      all_goals try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))

/-- The count a contract takes: the port's `usize` of a positive `i32`,
C's `size_t` of the same `int`. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (exact Equiv.Moved.hcast_toU64 _ (by omega)))

/-- The steps of the shape at a fuel: the tests with their facts,
`Ptr.add` on the argument, `strncmp`, and the port's `l + 3`. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (
      goal_has Equiv.MovedBy
      first
        | moved_split
        | moved_add
        | moved_strncmp
        | moved_iadd))

/-- A leaf: NULL against `None`, the argument against `Some 0`, or the
argument moved `k` bytes against `Some k`. -/
macro_rules
  | `(tactic| loop_leaf) => `(tactic| (
      goal_has Equiv.MovedBy
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
      refine ⟨?_, ?_⟩
      · first
        | assumption
        | exact Equiv.unchanged_refl _
        | unchanged_loop
      · simp only [Equiv.orNull_none, Equiv.orNull_some]
        first
          | exact Equiv.Moved.isNull_null
          | exact Equiv.Moved.moved_self _ _
          | (refine Equiv.Moved.moved_obj _ _ _ _ ?_
             (try simp only [Aeneas.Std.UScalar.ofNatCore_val_eq, Aeneas.Std.IScalar.ofInt_val_eq,
               Equiv.Moved.toInt_lit 3 (by decide)] at *)
             omega)))
