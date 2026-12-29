import Equiv.SimParts

/-!
# The port of a match of languages, a step at a time

The loops of `mp_match_lang` in the port, each as what one round gives from
the facts the C side's memory has: the parts of the string, kept as pairs
of a start and a length (`mp_match_lang_loop0`), the walk of the list
(`mp_match_lang_loop1`), and the walk of one string's parts, whose flag for
the end the C side has no variable for (`match_one_loop`). The arithmetic
is `int` on both sides, and where C's is defined the port's has its value.
-/

namespace Equiv
open Aeneas.Std

/-- The bytes of `"-"`. -/
abbrev dash : Slice U8 := (Array.make 1#usize [45#u8]).to_slice

/-! ## The `int`s -/

theorem smul_undef {w : Nat} {a b : Achates.SInt w} (e : Achates.Err)
    (h : Achates.SInt.mul a b = .error e) : Undefined e := checked_undef h

theorem i32_sub {a b c : Achates.I32} (h : Achates.SInt.sub a b = .ok c) :
    (i32 a - i32 b : Result I32) = .ok (i32 c) := by
  rw [c_ssub] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_isub]
    exact ite_eq_right hn

theorem i32_mul {a b c : Achates.I32} (h : Achates.SInt.mul a b = .ok c) :
    (i32 a * i32 b : Result I32) = .ok (i32 c) := by
  rw [c_smul] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_imul]
    exact ite_eq_right hn

theorem i32_eq_iff (a b : Achates.I32) : i32 a = i32 b ↔ a = b :=
  ⟨fun h => by cases a; cases b; exact congrArg _ (congrArg IScalar.bv h), fun h => h ▸ rfl⟩

theorem ofInt_val (n : Nat) (h : n < 2 ^ 31) :
    Achates.SInt.toInt (Achates.SInt.ofInt 32 (n : Int)) = n := by
  simp only [Achates.SInt.ofInt, Achates.SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
  omega

/-- The count of the parts, once more. -/
theorem count_next {n : Nat} (h : n + 1 < 2 ^ 31) {x : Achates.I32}
    (hx : Achates.SInt.add (Achates.SInt.ofInt 32 (n : Int)) 1 = .ok x) :
    x = Achates.SInt.ofInt 32 ((n + 1 : Nat) : Int) := by
  have h1 := (sadd_int hx).1
  rw [ofInt_val n (by omega)] at h1
  have h2 := ofInt_val (n + 1) h
  have h3 : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl
  have h4 : x.bv.toInt = (Achates.SInt.ofInt 32 ((n + 1 : Nat) : Int)).bv.toInt := by
    show Achates.SInt.toInt x = Achates.SInt.toInt _
    omega
  have h5 := BitVec.eq_of_toInt_eq h4
  cases x
  exact congrArg Achates.SInt.mk h5

/-- A length that an `int` holds, as the port's `as i32`. -/
theorem i32_len (n : Usize) (h : n.val < 2 ^ 31) :
    UScalar.hcast .I32 n = i32 (Achates.SInt.ofInt 32 (n.val : Int)) := by
  refine IScalar.eq_of_val_eq ?_
  rw [UScalar.hcast_val_eq]
  have := ofInt_val n.val h
  show _ = Achates.SInt.toInt (Achates.SInt.ofInt 32 (n.val : Int))
  rw [this]
  simp only [Int.bmod, IScalarTy.numBits]
  omega

/-- An `int` that is no less than 0, as the port's `as usize`. -/
theorem index_i32 {a : Achates.I32} (h : 0 ≤ Achates.SInt.toInt a) :
    (IScalar.hcast .Usize (i32 a)).val = (Achates.SInt.toInt a).toNat :=
  (hcast_usize_val (i32 a) (by decide)).1 h

/-- C's `!x` of an `int`. -/
theorem i32_zero_test (a : Achates.I32) : (!(a != 0)) = true ↔ i32 a = 0#i32 := by
  have h0 : i32 (0 : Achates.I32) = 0#i32 := rfl
  rw [← h0, i32_eq_iff]
  simp

theorem i32_ne_test (a : Achates.I32) : (a != 0) = true ↔ ¬ i32 a = 0#i32 := by
  rw [← i32_zero_test]
  simp

/-- One more, in the port: its `1` is C's. -/
theorem i32_succ_ok {a b : Achates.I32} (h : Achates.SInt.add a 1 = .ok b) :
    (i32 a + 1#i32 : Result I32) = .ok (i32 b) := i32_add h

theorem succ_int {a b : Achates.I32} (h : Achates.SInt.add a 1 = .ok b) :
    Achates.SInt.toInt b = Achates.SInt.toInt a + 1 := (sadd_int h).1

/-- What is left of a walk falls with the index. -/
theorem walk_lt {l : Nat} {a b : Achates.I32} (h : Achates.SInt.add a 1 = .ok b)
    (h0 : 0 ≤ Achates.SInt.toInt a) (hl : (Achates.SInt.toInt a).toNat < l) :
    l - (i32 b).val.toNat < l - (i32 a).val.toNat := by
  have h1 := succ_int h
  have h2 : (i32 a).val = Achates.SInt.toInt a := rfl
  have h3 : (i32 b).val = Achates.SInt.toInt b := rfl
  omega

/-- C's `!x` of a count, as an `int`. -/
theorem count_zero_test {n : Nat} (h : n < 2 ^ 31) :
    (!(Achates.SInt.ofInt 32 (n : Int) != 0)) = true ↔ n = 0 := by
  constructor
  · intro h2
    have h3 : Achates.SInt.ofInt 32 (n : Int) = 0 := by simpa using h2
    have h1 := ofInt_val n h
    rw [h3] at h1
    exact (Int.natCast_eq_zero.mp h1.symm)
  · rintro rfl
    rfl

theorem parts_slice {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem vec_empty {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = .ok (decide (v.val.length = 0)) := rfl

/-! ## The parts of the string -/

section
variable {s r : Slice U8} {ps : alloc.vec.Vec (Usize × Usize)}

theorem empty_iff (r : Slice U8) :
    core.slice.Slice.is_empty r = .ok (decide (r.val.length = 0)) := rfl

theorem parts_end (h : r.val.length = 0) :
    rmpv_misc.language.mp_match_lang_loop0 s ps r = .ok ps := by
  rw [rmpv_misc.language.mp_match_lang_loop0, empty_iff, h]
  simp only [Aeneas.Std.bind_ok, decide_true, if_true, Bool.false_eq_true, if_false]

/-- What the port does once it has cut a part off. -/
def partsNext (s : Slice U8) (ps : alloc.vec.Vec (Usize × Usize)) (y : Slice U8 × Slice U8) :
    Result (alloc.vec.Vec (Usize × Usize)) := do
  let i2 ← Slice.len s - Slice.len y.2
  let i4 ← i2 - Slice.len y.1
  let ps' ← alloc.vec.Vec.push ps (i4, Slice.len y.1)
  rmpv_misc.language.mp_match_lang_loop0 s ps' y.2

theorem parts_round (h : r.val.length ≠ 0) :
    rmpv_misc.language.mp_match_lang_loop0 s ps r =
      Aeneas.Std.bind (rmpv_misc.bstr.bstr_split r dash) (partsNext s ps) := by
  rw [rmpv_misc.language.mp_match_lang_loop0, empty_iff]
  simp only [decide_eq_false h, Aeneas.Std.bind_ok, lift]
  rfl

/-- One part: `r` is the string from `j` on, and `y` what the cut left. -/
theorem parts_next {j : Nat} (hj : j ≤ s.val.length) (hr : r.val = s.val.drop j)
    {y : Slice U8 × Slice U8} (hy : rmpv_misc.bstr.bstr_split r dash = .ok y)
    (hn : r.val.length ≠ 0) (hc : ps.val.length + 1 ≤ 4294967295) :
    ∃ (ps' : alloc.vec.Vec (Usize × Usize)) (i : Usize),
      partsNext s ps y = rmpv_misc.language.mp_match_lang_loop0 s ps' y.2 ∧
      ps'.val = ps.val ++ [(i, Slice.len y.1)] ∧ i.val + (Slice.len y.1).val ≤ s.val.length ∧
      y.1.val = (s.val.drop i.val).take (Slice.len y.1).val ∧
      (∃ j', j' ≤ s.val.length ∧ y.2.val = s.val.drop j') ∧
      y.2.val.length < r.val.length := by
  obtain ⟨a, b⟩ := y
  obtain ⟨k, hk, ha, hb, hl⟩ := split_read hy
  dsimp only at ha hb ⊢
  have hrl : r.val.length = s.val.length - j := by rw [hr, List.length_drop]
  have la : (Slice.len a).val = a.val.length := Loop.slice_len_val a
  have lb : (Slice.len b).val = b.val.length := Loop.slice_len_val b
  have ls : (Slice.len s).val = s.val.length := Loop.slice_len_val s
  obtain ⟨i2, h2, h2v⟩ := spec_exists (UScalar.sub_spec (x := Slice.len s) (y := Slice.len b) (by omega))
  obtain ⟨i4, h4, h4v⟩ := spec_exists (UScalar.sub_spec (x := i2) (y := Slice.len a) (by omega))
  have hi : i4.val = j + k := by omega
  obtain ⟨ps', hp, hpv⟩ := fill_push ps (i4, Slice.len a) hc
  refine ⟨ps', i4, ?_, hpv, by omega, ?_, ⟨j + (k + a.val.length), by omega, ?_⟩,
    hl (by omega)⟩
  · unfold partsNext
    dsimp only
    rw [h2, Aeneas.Std.bind_ok, h4, Aeneas.Std.bind_ok, hp, Aeneas.Std.bind_ok]
  · rw [hi, la, ← List.drop_drop, ← hr]
    exact ha
  · rw [← List.drop_drop, ← hr]
    exact hb

end

/-! ## One string of the list -/

section
variable {s r : Slice U8} {ps : Slice (Usize × Usize)} {i n p c : I32}

theorem match_done : rmpv_misc.language.match_one_loop s ps i n r p c true = .ok (p, c) := by
  rw [rmpv_misc.language.match_one_loop]
  rfl

theorem match_end (h : r.val.length = 0) :
    rmpv_misc.language.match_one_loop s ps i n r p c false = .ok (p, c) := by
  rw [rmpv_misc.language.match_one_loop, empty_iff, h]
  simp only [Aeneas.Std.bind_ok, decide_true, if_true, Bool.false_eq_true, if_false]

/-- What the port does with the string's first part, `y.1`. -/
def matchFirst (s : Slice U8) (ps : Slice (Usize × Usize)) (i n c : I32) (y : Slice U8 × Slice U8) :
    Result (I32 × I32) := do
  let a ← rmpv_misc.language.lang_part s ps 0#usize
  let a' ← rmpv_misc.language.canonicalize a
  let b' ← rmpv_misc.language.canonicalize y.1
  let d ← rmpv_misc.bstr.bstrcasecmp a' b'
  if d = 0#i32 then do
    let c' ← core.num.I32.MAX - i
    let p' ← 0#i32 + 1#i32
    rmpv_misc.language.match_one_loop s ps i n y.2 p' c' false
  else .ok (0#i32, c)

theorem match_first (h : r.val.length ≠ 0) :
    rmpv_misc.language.match_one_loop s ps i n r 0#i32 c false =
      Aeneas.Std.bind (rmpv_misc.bstr.bstr_split r dash) (matchFirst s ps i n c) := by
  rw [rmpv_misc.language.match_one_loop, empty_iff]
  simp only [decide_eq_false h, Aeneas.Std.bind_ok, lift, Bool.false_eq_true, if_false, if_true,
    rmpv_misc.language.first_part_matches, Aeneas.Std.bind_assoc, match_done, decide_eq_true_eq]
  rfl

/-- What the port does with a later part. -/
def matchNext (s : Slice U8) (ps : Slice (Usize × Usize)) (i n p c : I32) (y : Slice U8 × Slice U8) :
    Result (I32 × I32) :=
  if p >= n then .ok (p, c)
  else do
    let a ← rmpv_misc.language.lang_part s ps (IScalar.hcast .Usize p)
    let d ← rmpv_misc.bstr.bstrcasecmp a y.1
    let c' ← if d ≠ 0#i32 then c - 1000#i32 else .ok c
    let p' ← p + 1#i32
    rmpv_misc.language.match_one_loop s ps i n y.2 p' c' false

theorem i32_sub_zero (c : I32) : (c - 0#i32 : Result I32) = .ok c := by
  have h0 : (0#i32 : I32).bv = 0#32 := rfl
  have h1 : ¬ c.bv.ssubOverflow 0#32 = true := by
    have h2 : c.bv.toInt < 2 ^ 31 := BitVec.toInt_lt (x := c.bv)
    have h3 : -2 ^ 31 ≤ c.bv.toInt := BitVec.le_toInt (x := c.bv)
    simp only [BitVec.ssubOverflow, BitVec.toInt_zero, Int.sub_zero, Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [r_isub, h0, ite_eq_right h1]
  exact congrArg _ (IScalar.eq_of_val_eq (congrArg BitVec.toInt (BitVec.sub_zero c.bv)))

theorem match_next (h : r.val.length ≠ 0) (hp : p ≠ 0#i32) :
    rmpv_misc.language.match_one_loop s ps i n r p c false =
      Aeneas.Std.bind (rmpv_misc.bstr.bstr_split r dash) (matchNext s ps i n p c) := by
  rw [rmpv_misc.language.match_one_loop, empty_iff]
  simp only [decide_eq_false h, Aeneas.Std.bind_ok, lift, Bool.false_eq_true, if_false, if_neg hp,
    rmpv_misc.language.part_penalty, Aeneas.Std.bind_assoc, match_done]
  congr 1
  funext ⟨y1, y2⟩
  unfold matchNext
  simp only [Aeneas.Std.uncurry_apply_pair]
  split
  · rfl
  congr 1
  funext a
  congr 1
  funext d
  by_cases hd : d = 0#i32
  · simp only [hd, ne_eq, not_true_eq_false, if_false, bne_self_eq_false, Bool.false_eq_true,
      Aeneas.Std.bind_ok, i32_sub_zero]
  · simp only [ne_eq, hd, not_false_eq_true, if_true, bne_iff_ne, Aeneas.Std.bind_ok]

end

/-! ## The list -/

section
variable {l : Slice (alloc.vec.Vec U8)} {s : Slice U8} {ps : alloc.vec.Vec (Usize × Usize)}
  {b : I32} {c : Achates.I32}

theorem list_end (h0 : 0 ≤ Achates.SInt.toInt c) (h : l.val.length ≤ (Achates.SInt.toInt c).toNat) :
    rmpv_misc.language.mp_match_lang_loop1 l s ps b (i32 c) = .ok b := by
  rw [rmpv_misc.language.mp_match_lang_loop1]
  have : ¬ IScalar.hcast .Usize (i32 c) < Slice.len l := by
    show ¬ (IScalar.hcast .Usize (i32 c)).val < (Slice.len l).val
    rw [index_i32 h0, Loop.slice_len_val]
    omega
  simp only [lift, Aeneas.Std.bind_ok, this, if_false]

/-- What the port does with a string `t` of the list. -/
def listNext (l : Slice (alloc.vec.Vec U8)) (s : Slice U8) (ps : alloc.vec.Vec (Usize × Usize))
    (b i : I32) (t : Slice U8) : Result I32 := do
  let y ← rmpv_misc.language.match_one_loop s (alloc.vec.Vec.deref ps) i
    (UScalar.hcast .I32 (Slice.len (alloc.vec.Vec.deref ps))) t 0#i32 0#i32 false
  let i1 ← UScalar.hcast .I32 (Slice.len (alloc.vec.Vec.deref ps)) - y.1
  let i2 ← i1 * 1000#i32
  let e ← y.2 - i2
  let i' ← i + 1#i32
  rmpv_misc.language.mp_match_lang_loop1 l s ps (if b > e then b else e) i'

theorem list_round (h0 : 0 ≤ Achates.SInt.toInt c) (h : (Achates.SInt.toInt c).toNat < l.val.length) :
    rmpv_misc.language.mp_match_lang_loop1 l s ps b (i32 c) =
      Aeneas.Std.bind (rmpv_misc.bstr.bstr0
        (alloc.vec.Vec.deref l.val[(Achates.SInt.toInt c).toNat])) (listNext l s ps b (i32 c)) := by
  rw [rmpv_misc.language.mp_match_lang_loop1]
  have : IScalar.hcast .Usize (i32 c) < Slice.len l := by
    show (IScalar.hcast .Usize (i32 c)).val < (Slice.len l).val
    rw [index_i32 h0, Loop.slice_len_val]
    omega
  have hget : Slice.index_usize l (IScalar.hcast .Usize (i32 c)) =
      .ok l.val[(Achates.SInt.toInt c).toNat] := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq, index_i32 h0, List.getElem?_eq_getElem h]
  simp only [lift, Aeneas.Std.bind_ok, this, if_true, hget, listNext, rmpv_misc.language.match_one,
    Aeneas.Std.bind_assoc]
  congr 1
  funext y
  congr 1
  funext ⟨a1, a2⟩
  simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.bind_assoc]
  congr 1
  funext d
  congr 1
  funext e
  congr 1
  funext f
  split <;> rw [Aeneas.Std.bind_ok]

end

end Equiv
