import Equiv.PrintfConv
import Equiv.SimPort
import Equiv.SimCStr
import Equiv.LoopFrame

/-!
# What the port's `write_json_str` appends

`strText s` is a string literal of JSON for the bytes `s`: the quotes, and
each byte as it is or as its escape (`charText`). The port's
`write_json_str` appends it (`write_str_inv`), if it returns.
-/

namespace Equiv.Json
open Aeneas Aeneas.Std Result rmpv_misc
open Equiv.Loop (cnt cat)

/-! ## The port's calls, from their results -/

theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := Equiv.bind_eq_ok h

theorem xappend_inv {v y : alloc.vec.Vec U8} {s : Slice U8}
    (h : bstr.bstr_xappend v s = .ok y) : y.val = v.val ++ s.val := by
  unfold bstr.bstr_xappend at h
  obtain ⟨b, hb, h⟩ := bind_inv h
  simp only [core.slice.Slice.is_empty, Result.ok.injEq] at hb
  subst hb
  split at h
  · rename_i he
    simp only [Result.ok.injEq] at h
    have : s.val = [] := List.length_eq_zero_iff.mp (by simpa using he)
    rw [← h, this, List.append_nil]
  · obtain ⟨i, -, h⟩ := bind_inv h
    obtain ⟨_, -, h⟩ := bind_inv h
    exact Equiv.PrintfRun.extend_u8_inv h

/-! ## The text of a byte -/

/-- The letter that stands for the control byte `x` after a backslash, or
0 where none does. -/
def letter (x : U8) : U8 :=
  if x = 8#u8 then 98#u8 else if x = 12#u8 then 102#u8 else if x = 10#u8 then 110#u8
  else if x = 13#u8 then 114#u8 else if x = 9#u8 then 116#u8 else 0#u8

theorem special_ok (x : U8) : json.special_escape x = .ok (letter x) := by
  unfold json.special_escape letter
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i h1 h2 h3 h4 h5
    rw [ite_eq_right (fun h => h1 (by rw [h]; rfl)), ite_eq_right (fun h => h2 (by rw [h]; rfl)),
      ite_eq_right (fun h => h3 (by rw [h]; rfl)), ite_eq_right (fun h => h4 (by rw [h]; rfl)),
      ite_eq_right (fun h => h5 (by rw [h]; rfl))]

/-- Whether a byte stands for itself in a string literal. -/
def plain (x : U8) : Prop := 32 ≤ x.val ∧ x ≠ 34#u8 ∧ x ≠ 92#u8

instance (x : U8) : Decidable (plain x) := by unfold plain; infer_instance

/-- The escape of a byte. -/
def escText (x : U8) : List U8 :=
  if x = 34#u8 then [92#u8, 34#u8] else if x = 92#u8 then [92#u8, 92#u8]
  else if letter x ≠ 0#u8 then [92#u8, letter x]
  else [92#u8, 117#u8, 48#u8, 48#u8, PrintfRun.digit (x.val / 16), PrintfRun.digit (x.val % 16)]

/-- A byte in a string literal. -/
def charText (x : U8) : List U8 := if plain x then [x] else escText x

/-- The bytes `s` as a string literal. -/
def strText (s : List U8) : List U8 := 34#u8 :: s.flatMap charText ++ [34#u8]

theorem flatMap_plain {l : List U8} (h : ∀ x ∈ l, plain x) : l.flatMap charText = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), charText,
      ite_eq_left (h x List.mem_cons_self)]
    rfl

theorem hex_ok (v : U8) (h : v.val < 16) : json.hex_digit v = .ok (PrintfRun.digit v.val) := by
  unfold json.hex_digit
  have h0 : ∀ n, n < 16 → (PrintfRun.digit n).val = if n < 10 then 48 + n else 87 + n := by decide
  have h1 := h0 v.val h
  by_cases h10 : v < 10#u8
  · have h10' : v.val < 10 := h10
    rw [ite_eq_left h10]
    obtain ⟨y, hy, hv⟩ := spec_exists (UScalar.add_spec (x := 48#u8) (y := v) (by scalar_tac))
    rw [hy]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [h1, ite_eq_left h10']
    exact hv
  · have h10' : ¬ v.val < 10 := h10
    rw [ite_eq_right h10]
    obtain ⟨i, hi, hiv⟩ := spec_exists (U8.sub_spec (x := v) (y := 10#u8) (by scalar_tac))
    rw [hi, bind_ok]
    have h10v : (10#u8 : U8).val = 10 := rfl
    obtain ⟨y, hy, hv⟩ := spec_exists (UScalar.add_spec (x := 97#u8) (y := i) (by scalar_tac))
    rw [hy]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [h1, ite_eq_right h10']
    have h97 : (97#u8 : U8).val = 97 := rfl
    have : y.val = 97 + i.val := hv
    omega

theorem shr4 (x : U8) : ∃ y : U8, (x >>> 4#i32 : Result U8) = .ok y ∧ y.val = x.val / 16 := by
  obtain ⟨y, h1, h2, -⟩ := spec_exists (U8.ShiftRight_IScalar_spec x 4#i32 (by decide) (by decide))
  refine ⟨y, h1, h2.trans ?_⟩
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem and15 (x : U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 4

/-! ## The port's scan -/

/-- What the port's scan of `s` from `i` finds: the end of the plain bytes
at `i`. -/
structure ScanEnd (s : List U8) (i j : Nat) : Prop where
  le : i ≤ j
  mid : ∀ k, i ≤ k → k < j → plain (cat s k)
  stop : ¬ plain (cat s j)

theorem not_plain_zero : ¬ plain 0#u8 := by decide

theorem scan_inv {s : Slice U8} : ∀ (n : Nat) (cur r : Usize), s.val.length - cur.val < n →
    json.scan_plain_loop s cur = .ok r → ScanEnd s.val cur.val r.val := by
  intro n
  induction n with
  | zero => intro cur r h; omega
  | succ n ih =>
    intro cur r hn h
    rw [json.scan_plain_loop.eq_1, Equiv.Loop.cstr_at_eq] at h
    simp only [bind_ok] at h
    have done : ∀ (_ : ¬ plain (cat s.val cur.val)) (_ : (ok cur : Result Usize) = ok r),
        ScanEnd s.val cur.val r.val := by
      intro hp hr
      simp only [Result.ok.injEq] at hr
      subst hr
      exact ⟨Nat.le_refl _, fun k h1 h2 => by omega, hp⟩
    by_cases h1 : cat s.val cur.val ≥ 32#u8
    · rw [ite_eq_left h1] at h
      by_cases h2 : cat s.val cur.val = 34#u8
      · rw [ite_eq_right (by simp [h2])] at h
        exact done (fun hp => hp.2.1 h2) h
      · rw [ite_eq_left (by simpa using h2)] at h
        by_cases h3 : cat s.val cur.val = 92#u8
        · rw [ite_eq_right (by simp [h3])] at h
          exact done (fun hp => hp.2.2 h3) h
        · rw [ite_eq_left (by simpa using h3)] at h
          have hp : plain (cat s.val cur.val) := ⟨h1, h2, h3⟩
          have hlt : cur.val < s.val.length :=
            Equiv.Loop.cat_lt_of_prop (P := plain) hp not_plain_zero
          obtain ⟨c, hc, h⟩ := bind_inv h
          have hcv : c.val = cur.val + 1 := UScalar.add_equiv cur 1#usize |> fun e => by
            rw [hc] at e; exact e.2.1
          have := ih c r (by omega) h
          refine ⟨by have := this.le; omega, fun k h4 h5 => ?_, this.stop⟩
          by_cases hk : k = cur.val
          · rw [hk]; exact hp
          · exact this.mid k (by omega) h5
    · rw [ite_eq_right h1] at h
      exact done (fun hp => h1 hp.1) h

theorem ScanEnd.end_le {s : List U8} {i j : Nat} (h : ScanEnd s i j) (hi : i ≤ (cnt s).length) :
    j ≤ (cnt s).length := by
  refine Nat.le_of_not_lt fun hj => not_plain_zero ?_
  have h1 := h.mid _ hi hj
  by_cases hs : (cnt s).length < s.length
  · have h2 := Equiv.Loop.cnt_end s hs
    rwa [cat, List.getD_eq_getElem _ _ hs, h2] at h1
  · rwa [Equiv.Loop.cat_ge (by omega)] at h1

/-- The text of what is left of `s` from byte `i` on. -/
def restText (s : List U8) (i : Nat) : List U8 := ((cnt s).drop i).flatMap charText

theorem cat_cnt {s : List U8} {i : Nat} (h : i < (cnt s).length) : (cnt s)[i] = cat s i := by
  have h2 := Nat.lt_of_lt_of_le h (Equiv.Loop.cnt_length_le s)
  rw [cat, List.getD_eq_getElem _ _ h2, Equiv.Loop.cnt_get s i h]

/-- The bytes of `s` from `i` to `j`. -/
def part (s : List U8) (i j : Nat) : List U8 := (s.drop i).take (j - i)

theorem part_length {s : List U8} {i j : Nat} (h : j ≤ s.length) : (part s i j).length = j - i := by
  unfold part
  rw [List.length_take, List.length_drop]
  omega

theorem restText_step {s : List U8} {j : Nat} (h : j < (cnt s).length) :
    restText s j = charText (cat s j) ++ restText s (j + 1) := by
  unfold restText
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons, cat_cnt h]

theorem restText_end (s : List U8) : restText s (cnt s).length = [] := by
  unfold restText
  rw [List.drop_length]
  rfl

theorem restText_scan {s : List U8} {i j : Nat} (h : ScanEnd s i j) (hi : i ≤ (cnt s).length) :
    restText s i = part s i j ++ restText s j := by
  have hj := h.end_le hi
  have key : ∀ k, i + k ≤ j → restText s i = part s i (i + k) ++ restText s (i + k) := by
    intro k
    induction k with
    | zero => intro _; simp [part]
    | succ k ih =>
      intro hk
      have hlt : i + k < (cnt s).length := by omega
      have hls : i + k < s.length := Nat.lt_of_lt_of_le hlt (Equiv.Loop.cnt_length_le s)
      rw [ih (by omega), restText_step hlt, charText,
        ite_eq_left (h.mid (i + k) (by omega) (by omega)), ← List.append_assoc]
      congr 1
      unfold part
      rw [show i + (k + 1) - i = k + 1 by omega, show i + k - i = k by omega,
        List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hls, cat,
        List.getD_eq_getElem _ _ hls]
      rfl
  have := key (j - i) (by have := h.le; omega)
  rwa [show i + (j - i) = j by have := h.le; omega] at this

/-- A byte that is not the NUL is one of the string's. -/
theorem lt_of_byte {s : List U8} {j : Nat} (hj : j ≤ (cnt s).length) (h : cat s j ≠ 0#u8) :
    j < (cnt s).length := by
  refine Nat.lt_of_le_of_ne hj fun he => h ?_
  by_cases hs : (cnt s).length < s.length
  · rw [he, cat, List.getD_eq_getElem _ _ hs, Equiv.Loop.cnt_end s hs]
  · exact Equiv.Loop.cat_ge (by omega)

theorem plain_next {s : List U8} {j : Nat} (hj : j ≤ (cnt s).length) (h : plain (cat s j)) :
    j + 1 ≤ (cnt s).length :=
  lt_of_byte hj fun h0 => not_plain_zero (h0 ▸ h)

/-- The NUL ends the string. -/
theorem end_of_nul {s : List U8} {j : Nat} (hj : j ≤ (cnt s).length) (h : cat s j = 0#u8) :
    j = (cnt s).length := by
  refine Nat.le_antisymm hj (Nat.le_of_not_lt fun hlt => ?_)
  rw [← cat_cnt hlt] at h
  exact Equiv.Loop.cnt_nz s _ (List.getElem_mem hlt) (by rw [h]; rfl)

/-- The text of a rest that is all plain bytes. -/
theorem restText_plain {s : List U8} {i j : Nat} (h : ScanEnd s i j) (hi : i ≤ (cnt s).length)
    (h0 : cat s j = 0#u8) : restText s i = (cnt s).drop i := by
  have hj := end_of_nul (h.end_le hi) h0
  have hcl := Equiv.Loop.cnt_length_le s
  refine flatMap_plain fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_drop] at hk
  rw [List.getElem_drop, cat_cnt (by omega)]
  exact h.mid _ (by omega) (by omega)

/-! ## The port's writer -/

theorem index_inv {s y : Slice U8} {i j : Usize} (hi : i.val ≤ j.val) (hj : j.val ≤ s.val.length)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := i, «end» := j } = .ok y) : y.val = part s.val i.val j.val := by
  rw [Equiv.index_range_ok s i j hi hj] at h
  simp only [Result.ok.injEq] at h
  rw [← h]
  exact Equiv.subslice_val s i j

theorem write_loop_inv {s : Slice U8} : ∀ (n : Nat) (b : alloc.vec.Vec U8) (start cur : Usize)
    (r : alloc.vec.Vec U8 × Usize × Usize), (cnt s.val).length - cur.val < n →
    start.val ≤ (cnt s.val).length → ScanEnd s.val start.val cur.val →
    json.write_json_str_loop b s start cur = .ok r →
    r.2.1.val ≤ r.2.2.val ∧ r.2.2.val = (cnt s.val).length ∧
      r.1.val ++ part s.val r.2.1.val r.2.2.val = b.val ++ restText s.val start.val := by
  intro n
  induction n with
  | zero => intro b start cur r h; omega
  | succ n ih =>
    intro b start cur r hn hs hE h
    have hce := hE.end_le hs
    have hcl := Equiv.Loop.cnt_length_le s.val
    rw [json.write_json_str_loop.eq_1, Equiv.Loop.cstr_at_eq] at h
    simp only [bind_ok] at h
    rw [restText_scan hE hs]
    by_cases h0 : cat s.val cur.val = 0#u8
    · rw [ite_eq_right (by simp [h0])] at h
      simp only [Result.ok.injEq] at h
      subst h
      have : cur.val = (cnt s.val).length := by
        refine Nat.le_antisymm hce (Nat.le_of_not_lt fun hlt => ?_)
        rw [← cat_cnt hlt] at h0
        exact Equiv.Loop.cnt_nz s.val _ (List.getElem_mem hlt) (by rw [h0]; rfl)
      refine ⟨hE.le, this, ?_⟩
      rw [this, restText_end, List.append_nil]
    · rw [ite_eq_left (by simpa using h0)] at h
      have hlt : cur.val < (cnt s.val).length := by
        refine Nat.lt_of_le_of_ne hce fun he => h0 ?_
        by_cases hs' : (cnt s.val).length < s.val.length
        · rw [he, cat, List.getD_eq_getElem _ _ hs', Equiv.Loop.cnt_end s.val hs']
        · exact Equiv.Loop.cat_ge (by omega)
      obtain ⟨s1, hs1, h⟩ := bind_inv h
      replace hs1 := index_inv hE.le (by omega) hs1
      obtain ⟨b1, hb1, h⟩ := bind_inv h
      replace hb1 := xappend_inv hb1
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      have hb2' : b2.val = b1.val ++ escText (cat s.val cur.val) := by
        unfold escText
        by_cases h34 : cat s.val cur.val = 34#u8
        · rw [ite_eq_left h34] at hb2 ⊢
          simp only [lift, bind_ok] at hb2
          exact xappend_inv hb2
        rw [ite_eq_right h34] at hb2 ⊢
        by_cases h92 : cat s.val cur.val = 92#u8
        · rw [ite_eq_left h92] at hb2 ⊢
          simp only [lift, bind_ok] at hb2
          exact xappend_inv hb2
        rw [ite_eq_right h92, special_ok] at hb2
        rw [ite_eq_right h92]
        simp only [lift, bind_ok] at hb2
        by_cases hl : letter (cat s.val cur.val) = 0#u8
        · rw [ite_eq_right (by simp [hl])] at hb2
          rw [ite_eq_right (by simp [hl])]
          obtain ⟨i2, hi2, hv2⟩ := shr4 (cat s.val cur.val)
          have hx : (cat s.val cur.val).val < 256 := by
            have := (cat s.val cur.val).hBounds; scalar_tac
          rw [hi2] at hb2
          simp only [bind_ok] at hb2
          rw [hex_ok i2 (by omega), hex_ok _ (by rw [and15]; omega), and15, hv2] at hb2
          simp only [bind_ok] at hb2
          exact xappend_inv hb2
        · rw [ite_eq_left (by simpa using hl)] at hb2
          rw [ite_eq_left hl]
          exact xappend_inv hb2
      obtain ⟨st1, hst1, h⟩ := bind_inv h
      have hsv : st1.val = cur.val + 1 := UScalar.add_equiv cur 1#usize |> fun e => by
        rw [hst1] at e; exact e.2.1
      obtain ⟨c1, hc1, h⟩ := bind_inv h
      replace hc1 := scan_inv _ _ _ (Nat.lt_succ_self _) hc1
      obtain ⟨h1, h2, h3⟩ := ih b2 st1 c1 r (by have := hc1.le; omega) (by omega) hc1 h
      refine ⟨h1, h2, h3.trans ?_⟩
      rw [hb2', hb1, hs1, restText_step hlt, charText, ite_eq_right hE.stop, hsv]
      simp only [List.append_assoc]

/-- What the port's `write_json_str` returns, if it does. -/
theorem write_str_inv {b y : alloc.vec.Vec U8} {s : Slice U8}
    (h : json.write_json_str b s = .ok y) : y.val = b.val ++ strText (cnt s.val) := by
  unfold json.write_json_str at h
  simp only [lift, bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := bind_inv h
  replace hb1 := xappend_inv hb1
  obtain ⟨cur, hcur, h⟩ := bind_inv h
  replace hcur := scan_inv _ _ _ (Nat.lt_succ_self _) hcur
  obtain ⟨⟨b2, st, cur1⟩, hl, h⟩ := bind_inv h
  obtain ⟨h1, h2, h3⟩ := write_loop_inv _ _ _ _ _ (Nat.lt_succ_self _) (Nat.zero_le _) hcur hl
  dsimp only at h h1 h2 h3
  obtain ⟨s2, hs2, h⟩ := bind_inv h
  replace hs2 := index_inv h1 (by rw [h2]; exact Equiv.Loop.cnt_length_le _) hs2
  obtain ⟨b3, hb3, h⟩ := bind_inv h
  rw [xappend_inv h, xappend_inv hb3, hs2, h3, hb1]
  show b.val ++ [34#u8] ++ restText s.val 0 ++ [34#u8] = _
  unfold strText restText
  simp only [List.drop_zero, List.append_assoc, List.cons_append, List.nil_append]

end Equiv.Json
