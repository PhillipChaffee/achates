import Equiv.AppendCall
import Equiv.SimEscape

/-!
# A C string written as a string literal of JSON

`write_json_str (b, str)` appends the literal for the C string `str` to the
buffer of the `struct bstr` at `b`: a loop over the bytes that need an
escape, and in it a loop over the bytes that stand for themselves.

The port's result is known from the start (`h_<b>_room`), and
`Json.write_str_inv` says what it is: the bytes the vector held, then
`Json.strText`. So the script follows the C side alone. After the C side
has read `i` bytes of the string, the buffer holds a text `t`, and what
the port returned is `t`, then the text of the bytes from `i` on, then the
last quote (`Json.restText`).
-/

namespace Equiv
open Achates

/-! ## The bytes of the string -/

section
variable {M : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}

theorem write_add0 {l : List Aeneas.Std.U8} (hr : Region M (.obj b o) l) {j : Nat}
    (hj : j ≤ l.length) :
    (Ptr.add (.obj b (o + (j : Int))) 1 (SInt.toInt (0 : I32))).run M =
      .ok (.obj b (o + (j : Int)), M) := by
  have h := Loop.rg_add0 (Loop.region_drop hr j hj) (fun _ _ => rfl) 1 0 (by omega) (by omega)
  have h0 : SInt.toInt (0 : I32) = 0 := by decide
  rw [h0]
  simpa only [Int.zero_mul, Int.add_zero] using h

theorem write_add1 {l : List Aeneas.Std.U8} (hr : Region M (.obj b o) l) {j : Nat}
    (hj : j < l.length) {k : Int} (hk : k = 1) :
    (Ptr.add (.obj b (o + (j : Int))) 1 k).run M = .ok (.obj b (o + ((j + 1 : Nat) : Int)), M) := by
  subst hk
  have h := Loop.rg_add0 (Loop.region_drop hr j (by omega)) (fun _ _ => rfl) 1 1 (by omega)
    (by rw [List.length_drop]; omega)
  rw [h]
  congr 3
  omega

theorem write_load (hr : Region M (.obj b o) (s ++ [⟨0⟩])) {j : Nat} (hj : j ≤ s.length) :
    (Mem.load U8 (.obj b (o + (j : Int)))).run M = .ok (Loop.cU8 (Loop.cat s j), M) := by
  have h := Loop.rg_load hr (fun _ _ => rfl) (j : Int) (by omega)
    (by simp only [Int.toNat_natCast, List.length_append, List.length_singleton]; omega)
  rw [h]
  simp only [Int.toNat_natCast]
  rw [Loop.cat_get]

theorem write_index {l : List Aeneas.Std.U8} (hr : Region M (.obj b o) l) {j : Nat}
    (hj : j < l.length) {k : Int} (hk : k = j) :
    (Ptr.add (.obj b o) 1 k).run M = .ok (.obj b (o + (j : Int)), M) := by
  subst hk
  have h := Loop.rg_add0 hr (fun _ _ => rfl) 1 (j : Int) (by omega) (by omega)
  simpa using h

theorem write_load_char {l : List Aeneas.Std.U8} (hr : Region M (.obj b o) l) {j : Nat}
    (hj : j < l.length) :
    (Mem.load I8 (.obj b (o + (j : Int)))).run M = .ok (Loop.cI8 l[j], M) := by
  obtain ⟨blk, hb, hl, ho, hsz, hd⟩ := Loop.region_blk hr (m' := M) fun _ _ => rfl
  refine run_load hb hl (by omega) (by change o + j + (1 : Nat) ≤ _; omega) (.inl (by decide)) ?_
  have he : blk.data.extract (o + (j : Int)).toNat ((o + (j : Int)).toNat + CVal.size I8) =
      #[byte l[j]] := by
    apply Array.ext_getElem?
    intro k
    rw [Array.getElem?_extract]
    change (if k < min ((o + (j : Int)).toNat + 1) blk.data.size - (o + (j : Int)).toNat
      then _ else _) = _
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left (by omega), Nat.add_zero, show (o + (j : Int)).toNat = o.toNat + j by omega,
        hd j hj]
      rfl
    · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by simp; omega)]
  rw [he]
  change (do pure (⟨BitVec.ofNat 8 (← leNat #[MByte.byte (toU8 l[j])])⟩ : I8) : Except Err I8) = _
  rw [Loop.leNat_one]
  change Except.ok (⟨BitVec.ofNat 8 (toU8 l[j]).toNat⟩ : I8) = _
  congr 1
  simp only [Loop.cI8, toU8, UInt8.toNat_ofBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem write_diff {l : List Aeneas.Std.U8} (hr : Region M (.obj b o) l) {i j : Nat} (hi : i ≤ j)
    (hj : j ≤ l.length) (hl : l.length < 2 ^ 62) :
    (Ptr.diff (.obj b (o + (j : Int))) (.obj b (o + (i : Int))) 1).run M =
      .ok (SInt.ofInt 64 ((j - i : Nat) : Int), M) := by
  have h := Loop.run_diff_rg (Loop.region_drop hr i (by omega)) (m' := M) (fun _ _ => rfl) (j - i)
  rw [show o + (i : Int) + ((j - i : Nat) : Int) = o + (j : Int) by omega] at h
  rw [h, ite_eq_right (by omega)]

end

/-! ## The tests on a byte -/

theorem write_ge32 (x : Aeneas.Std.U8) :
    decide (UInt.toS 32 (Loop.cU8 x) ≥ (32 : I32)) = decide (32 ≤ x.val) := by
  obtain ⟨x⟩ := x
  revert x
  decide +kernel

theorem write_ne34 (x : Aeneas.Std.U8) :
    (UInt.toS 32 (Loop.cU8 x) != (34 : I32)) = decide (x ≠ 34#u8) := by
  rw [byte_ne_test x 34#u8 34 (by decide)]
  by_cases h : x = 34#u8 <;> simp [h]

theorem write_ne92 (x : Aeneas.Std.U8) :
    (UInt.toS 32 (Loop.cU8 x) != (92 : I32)) = decide (x ≠ 92#u8) := by
  rw [byte_ne_test x 92#u8 92 (by decide)]
  by_cases h : x = 92#u8 <;> simp [h]

theorem write_lt14 (x : Aeneas.Std.U8) :
    decide (UInt.toU 64 (Loop.cU8 x) < (14 : U64)) = decide (x.val < 14) := by
  obtain ⟨x⟩ := x
  revert x
  decide +kernel

theorem write_zero (x : Aeneas.Std.U8) : (!(Loop.cU8 x != 0)) = decide (x = 0#u8) := by
  obtain ⟨x⟩ := x
  revert x
  decide +kernel

theorem letter_small {x : Aeneas.Std.U8} (h : ¬ x.val < 14) : Json.letter x = 0#u8 := by
  unfold Json.letter
  have : ∀ c : Aeneas.Std.U8, c.val < 14 → x ≠ c := fun c hc e => h (e ▸ hc)
  rw [ite_eq_right (this _ (by decide)), ite_eq_right (this _ (by decide)),
    ite_eq_right (this _ (by decide)), ite_eq_right (this _ (by decide)),
    ite_eq_right (this _ (by decide))]

/-- The table of letters, as `init` leaves it. -/
def letters : List Aeneas.Std.U8 := (List.range 14).map fun i => Json.letter ⟨BitVec.ofNat 8 i⟩

theorem letters_get (x : Aeneas.Std.U8) (h : x.val < letters.length) :
    letters[x.val] = Json.letter x := by
  simp only [letters, List.getElem_map, List.getElem_range]
  congr 1
  apply Aeneas.Std.UScalar.eq_of_val_eq
  show (BitVec.ofNat 8 x.val).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))

theorem letter_test (x : Aeneas.Std.U8) :
    (SInt.toS 32 (Loop.cI8 (Json.letter x)) != 0) = decide (Json.letter x ≠ 0#u8) := by
  rw [Loop.toS_cI8_bne0]
  by_cases h : Json.letter x = 0#u8 <;> simp [h]

/-! ## The two formats -/

theorem letter_cases (x : Aeneas.Std.U8) : Json.letter x = 0#u8 ∨ Json.letter x = 98#u8 ∨
    Json.letter x = 102#u8 ∨ Json.letter x = 110#u8 ∨ Json.letter x = 114#u8 ∨
    Json.letter x = 116#u8 := by
  unfold Json.letter
  repeat' split
  all_goals simp

/-- The `int` a letter is passed as, as the port's argument, and the byte
`%c` writes for it. -/
theorem letter_arg (x : Aeneas.Std.U8) :
    Aeneas.Std.UScalar.cast .U8 (Aeneas.Std.IScalar.hcast .U32
      (i32 (SInt.toS 32 (Loop.cI8 (Json.letter x)))) : Aeneas.Std.U32) = Json.letter x := by
  rcases letter_cases x with h | h | h | h | h | h <;> rw [h] <;> rfl

theorem byte_arg (x : Aeneas.Std.U8) : (i32 (UInt.toS 32 (Loop.cU8 x))).val = x.val := by
  obtain ⟨x⟩ := x
  revert x
  decide +kernel

/-- `\u%04x` of a byte is the port's two digits after two zeros. -/
theorem byte_hex (n : Nat) (h : n < 256) :
    [92#u8, 117#u8] ++ (List.replicate (4 - (PrintfRun.digs 16 n).length) 48#u8 ++
      ((PrintfRun.digs 16 n).map PrintfRun.digit).reverse) =
    [92#u8, 117#u8, 48#u8, 48#u8, PrintfRun.digit (n / 16), PrintfRun.digit (n % 16)] := by
  rw [PrintfRun.digs_step (by decide)]
  by_cases h0 : n / 16 = 0
  · rw [ite_eq_left h0, h0]
    rfl
  · rw [ite_eq_right h0, PrintfRun.digs_step (by decide), Nat.mod_eq_of_lt (show n / 16 < 16 by
      omega),
      ite_eq_left (show n / 16 / 16 = 0 by omega)]
    rfl

theorem args_slice (x : Aeneas.Std.I32) :
    ∃ s : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg, s.val = [.Int x] :=
  ⟨.from [.Int x] (by have := usize_max_ge; simp only [List.length_singleton]; omega),
    Aeneas.Std.Slice.from_val _ _⟩

/-- What the port's `vsnprintf` gives for `\\%c` of a letter. -/
theorem letter_text (x : Aeneas.Std.U8) : ∃ (sf : Aeneas.Std.Slice Aeneas.Std.U8)
    (sa : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg), sf.val = [92#u8, 37#u8, 99#u8] ∧
      sa.val = [.Int (i32 (SInt.toS 32 (Loop.cI8 (Json.letter x))))] ∧
      ∃ z, rmpv_misc.cprintf.vsnprintf sf sa = .ok (.Ok z) ∧ z.val = [92#u8, Json.letter x] := by
  obtain ⟨sf, hf⟩ := slice_of [92#u8, 37#u8, 99#u8] (by decide)
  obtain ⟨sa, ha⟩ := args_slice (i32 (SInt.toS 32 (Loop.cI8 (Json.letter x))))
  obtain ⟨z, h1, h2⟩ := PrintfRun.text_c hf ha
  exact ⟨sf, sa, hf, ha, z, h1, by rw [h2, letter_arg]⟩

/-- What it gives for `\\u%04x` of a byte. -/
theorem hex_text (x : Aeneas.Std.U8) : ∃ (sf : Aeneas.Std.Slice Aeneas.Std.U8)
    (sa : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg),
      sf.val = [92#u8, 117#u8, 37#u8, 48#u8, 52#u8, 120#u8] ∧
      sa.val = [.Int (i32 (UInt.toS 32 (Loop.cU8 x)))] ∧
      ∃ z, rmpv_misc.cprintf.vsnprintf sf sa = .ok (.Ok z) ∧ z.val = [92#u8, 117#u8, 48#u8, 48#u8,
        PrintfRun.digit (x.val / 16), PrintfRun.digit (x.val % 16)] := by
  obtain ⟨sf, hf⟩ := slice_of [92#u8, 117#u8, 37#u8, 48#u8, 52#u8, 120#u8] (by decide)
  obtain ⟨sa, ha⟩ := args_slice (i32 (UInt.toS 32 (Loop.cU8 x)))
  have hx := byte_arg x
  have h256 : x.val < 256 := x.bv.isLt
  obtain ⟨z, h1, h2⟩ := PrintfRun.text_u hf ha (by omega) (by omega)
  refine ⟨sf, sa, hf, ha, z, h1, ?_⟩
  rw [h2, hx]
  exact byte_hex x.val h256

/-- An `int` as the one variadic argument. -/
theorem int_args {M : Mem} {ty : String} (v : I32)
    {sa : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg} (h : sa.val = [.Int (i32 v)]) :
    Contract.ArgsAre jsonArgs M [.sint ty v] sa.val := by
  rw [h]
  exact ⟨.inl ⟨rfl, _, rfl, rfl⟩, trivial⟩

theorem int_apart {w : Nat} (p q : Ptr) (ty : String) (v : SInt w) :
    ArgsApart p q [.sint ty v] := by
  intro x hx t r he
  rw [List.mem_singleton.mp hx] at he
  cases he

/-! ## The script's steps -/

theorem cstr_drop {M : Mem} {b : Nat} {o : Int} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr M (.obj b o) s) {i : Nat} (hi : i ≤ s.val.length) (hy : y.val = s.val.drop i) :
    IsCStr M (.obj b (o + (i : Int))) y := by
  have := Loop.region_drop h i (by simp; omega)
  rwa [List.drop_append_of_le_length hi, ← hy] at this

theorem cnt_drop {s : List Aeneas.Std.U8} {i : Nat} (hi : i ≤ (Loop.cnt s).length) :
    Loop.cnt (s.drop i) = (Loop.cnt s).drop i := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      unfold Loop.cnt at hi ih ⊢
      by_cases hx : (x != 0#u8) = true
      · rw [List.takeWhile_cons, ite_eq_left hx] at hi ⊢
        exact ih (by simpa using hi)
      · rw [List.takeWhile_cons, ite_eq_right hx] at hi
        simp at hi

theorem room_left {y t u z : List Aeneas.Std.U8} (h : TaRoom y) (hy : y = t ++ (u ++ z)) :
    (t ++ u).length < 2 * allocBound := by
  unfold TaRoom at h
  rw [hy, ← List.append_assoc, List.length_append] at h
  omega

/-- The slice of the bytes from `i` to `j`. -/
theorem part_slice (s : Aeneas.Std.Slice Aeneas.Std.U8) (i j : Nat) :
    ∃ y : Aeneas.Std.Slice Aeneas.Std.U8, y.val = Json.part s.val i j :=
  ⟨.from (Json.part s.val i j) (by
    have := s.property
    unfold Json.part
    simp only [List.length_take, List.length_drop]
    omega), Aeneas.Std.Slice.from_val _ _⟩

theorem taApart_block {p q : Ptr} {b : Nat} {o : Int} (h : TaApartPtr p q (.obj b o)) (o' : Int) :
    TaApartPtr p q (.obj b o') := by
  refine ⟨fun b1 o1 b2 o2 h1 h2 => ?_, fun b1 o1 b2 o2 h1 h2 => ?_⟩
  · cases h2; exact h.1 _ _ _ _ h1 rfl
  · cases h2; exact h.2 _ _ _ _ h1 rfl

/-- The slice of the bytes from `i` on. -/
theorem drop_slice (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Nat) :
    ∃ y : Aeneas.Std.Slice Aeneas.Std.U8, y.val = s.val.drop i :=
  ⟨.from (s.val.drop i) (by
    have := s.property
    simp only [List.length_drop]
    omega), Aeneas.Std.Slice.from_val _ _⟩

/-- The value `(struct bstr){str, cur - str}`. -/
theorem write_view {M : Mem} {b : Nat} {o : Int} {l : List Aeneas.Std.U8} {i j : Nat} {v : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hr : Region M (.obj b o) (l ++ [⟨0⟩])) (hi : i ≤ j)
    (hj : j ≤ l.length) (hsz : v.bytes.size = 16)
    (hp : Agg.get Ptr v 0 = .ok (.obj b (o + (i : Int))))
    (hn : Agg.get U64 v 8 = .ok (SInt.toU 64 (SInt.ofInt 64 ((j - i : Nat) : Int))))
    (hy : y.val = Json.part l i j) : IsBstr M v y := by
  rw [toU_diff] at hn
  refine isBstr_prefix hsz hp hn (Loop.region_drop hr i (by simp; omega)) (by simp; omega) ?_
  rw [hy, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rfl

theorem taApart_get {p q : Ptr} {b : Nat} {o o' : Int} {a : Agg}
    (ha : TaApartPtr p q (.obj b o)) (hg : Agg.get Ptr a 0 = .ok (.obj b o')) : TaApart p q a :=
  taApart_of_block ha ⟨b, o, o', List.mem_singleton.mpr rfl, hg⟩

/-- The table and the literals, for the static initialiser that `h` is
about. -/
theorem letters_table {init : Achates.M Unit} {m : Mem} {c : Ptr}
    (h : ∀ M, StaticsReady init M → Region M c letters) (_ : StaticsReady init m) :
    ∀ M, StaticsReady init M → Region M c letters := h

theorem literal_in {init : Achates.M Unit} {m : Mem} {c : Ptr} {l : List Aeneas.Std.U8}
    (h : Literal init c l) (_ : StaticsReady init m) : Literal init c l := h

/-! ## The two loops -/

section
variable {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot}
  {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
  {sb : Nat} {so : Int} {s y : List Aeneas.Std.U8}

/-- What the outer loop holds after `i` bytes: the pointer to the rest, and
a buffer whose text the rest completes to the port's `y`. -/
def WriteInv (init : Achates.M Unit) (m : Mem) (p q : Ptr) (fr : List Slot) (sb : Nat) (so : Int)
    (s y : List Aeneas.Std.U8) (b' : Ptr) (M : Mem) (i : Nat) : Prop :=
  b' = .obj sb (so + (i : Int)) ∧ i ≤ (Loop.cnt s).length ∧
    ∃ t, HeldText init m p q fr t M ∧ y = t ++ (Json.restText s i ++ [34#u8])

/-- What it leaves: the rest is all plain bytes. -/
def WriteEnd (init : Achates.M Unit) (m : Mem) (p q : Ptr) (fr : List Slot) (sb : Nat) (so : Int)
    (s y : List Aeneas.Std.U8) (b' : Ptr) (M : Mem) (_ : Aeneas.Std.Result γ) : Prop :=
  ∃ i, WriteInv init m p q fr sb so s y b' M i ∧ Json.restText s i = (Loop.cnt s).drop i

/-- The outer loop. -/
theorem Sim.write_rounds {t : List Aeneas.Std.U8} (hH : HeldText init m p q fr t M)
    (hv : y = t ++ (Json.restText s 0 ++ [34#u8])) {body : Nat → Unit → Ptr → Achates.M
        (ForInStep Ptr)}
    {k : Nat → Ptr → Achates.M α}
    (hbody : ∀ M i t, i ≤ (Loop.cnt s).length → HeldText init m p q fr t M →
      y = t ++ (Json.restText s i ++ [34#u8]) →
      Sim (Round (WriteEnd init m p q fr sb so s y) (fun _ => r)
        (WriteInv init m p q fr sb so s y) (fun i => (Loop.cnt s).length + 1 - i)
        ((Loop.cnt s).length + 1 - i)) (fun f => body f () (.obj sb (so + (i : Int)))) M r)
    (hk : ∀ M i t, i ≤ (Loop.cnt s).length → HeldText init m p q fr t M →
      y = t ++ (Loop.cnt (s.drop i) ++ [34#u8]) →
      Sim P (fun f => k f (.obj sb (so + (i : Int)))) M r) :
    Sim P (fun f => forIn (Fuel.mk f) (.obj sb so) (body f) >>= k f) M r := by
  refine Sim.loop_alone (WriteInv init m p q fr sb so s y)
    (fun i => (Loop.cnt s).length + 1 - i) (WriteEnd init m p q fr sb so s y)
    (s := 0) ⟨by simp, Nat.zero_le _, t, hH, hv⟩ ?_ ?_
  · rintro _ M1 i ⟨rfl, hi, t, hH, hv⟩
    exact hbody M1 i t hi hH hv
  · rintro _ M1 ⟨i, ⟨rfl, hi, t, hH, hv⟩, he⟩
    rw [he, ← cnt_drop hi] at hv
    exact hk M1 i t hi hH hv

/-- The end of a round: the pointer is past the byte `j`, whose text is
the last the buffer took. -/
theorem write_round {b : Nat} {j : Nat} {t : List Aeneas.Std.U8} (hj : j < (Loop.cnt s).length)
    (hb : (Loop.cnt s).length + 1 - (j + 1) < b) (hH : HeldText init m p q fr t M)
    (hv : y = t ++ (Json.restText s (j + 1) ++ [34#u8])) :
    Round (WriteEnd init m p q fr sb so s y) (fun _ => r) (WriteInv init m p q fr sb so s y)
      (fun i => (Loop.cnt s).length + 1 - i) b (.yield (.obj sb (so + ((j + 1 : Nat) : Int)))) M
      r :=
  ⟨j + 1, rfl, ⟨rfl, hj, t, hH, hv⟩, hb⟩

/-- What the inner loop holds: the bytes from `i` to `j` are plain. -/
def ScanInv (sb : Nat) (so : Int) (s : List Aeneas.Std.U8) (M : Mem) (i : Nat) (b' : Ptr)
    (M' : Mem) (j : Nat) : Prop :=
  M' = M ∧ b' = .obj sb (so + (j : Int)) ∧ i ≤ j ∧ j ≤ (Loop.cnt s).length ∧
    ∀ k, i ≤ k → k < j → Json.plain (Loop.cat s k)

def ScanStop (sb : Nat) (so : Int) (s : List Aeneas.Std.U8) (M : Mem) (i : Nat) (b' : Ptr)
    (M' : Mem) (_ : Aeneas.Std.Result γ) : Prop :=
  M' = M ∧ ∃ j : Nat, b' = .obj sb (so + (j : Int)) ∧ Json.ScanEnd s i j

/-- The inner loop. -/
theorem Sim.write_scan {i : Nat} (hi : i ≤ (Loop.cnt s).length)
    {body : Nat → Unit → Ptr → Achates.M (ForInStep Ptr)} {k : Nat → Ptr → Achates.M α}
    (hbody : ∀ j : Nat, i ≤ j → j ≤ (Loop.cnt s).length →
      (∀ k, i ≤ k → k < j → Json.plain (Loop.cat s k)) →
      Sim (Round (ScanStop sb so s M i) (fun _ => r) (ScanInv sb so s M i)
        (fun j => (Loop.cnt s).length + 1 - j) ((Loop.cnt s).length + 1 - j))
        (fun f => body f () (.obj sb (so + (j : Int)))) M r)
    (hk : ∀ j : Nat, Json.ScanEnd s i j → Sim P (fun f => k f (.obj sb (so + (j : Int)))) M r) :
    Sim P (fun f => forIn (Fuel.mk f) (.obj sb (so + (i : Int))) (body f) >>= k f) M r := by
  refine Sim.loop_alone (ScanInv sb so s M i) (fun j => (Loop.cnt s).length + 1 - j)
    (ScanStop sb so s M i) (s := i) ⟨rfl, rfl, Nat.le_refl _, hi, fun k h1 h2 => by omega⟩ ?_ ?_
  · rintro _ _ j ⟨rfl, rfl, hij, hj, hmid⟩
    exact hbody j hij hj hmid
  · rintro _ _ ⟨rfl, j, rfl, hE⟩
    exact hk j hE

theorem scan_stop {b i j : Nat} (hij : i ≤ j)
    (hmid : ∀ k, i ≤ k → k < j → Json.plain (Loop.cat s k)) (h : ¬ Json.plain (Loop.cat s j)) :
    Round (ScanStop sb so s M i) (fun _ => r) (ScanInv sb so s M i)
      (fun j => (Loop.cnt s).length + 1 - j) b (.done (.obj sb (so + (j : Int)))) M r :=
  ⟨rfl, j, rfl, hij, hmid, h⟩

theorem plain_scan_next {i j : Nat} (hij : i ≤ j) (hj : j ≤ (Loop.cnt s).length)
    (hmid : ∀ k, i ≤ k → k < j → Json.plain (Loop.cat s k)) (h : Json.plain (Loop.cat s j)) :
    Round (ScanStop sb so s M i) (fun _ => r) (ScanInv sb so s M i)
      (fun j => (Loop.cnt s).length + 1 - j) ((Loop.cnt s).length + 1 - j)
      (.yield (.obj sb (so + ((j + 1 : Nat) : Int)))) M r := by
  refine ⟨j + 1, rfl, ⟨rfl, rfl, by omega, Json.plain_next hj h, fun k h1 h2 => ?_⟩,
    by dsimp only; omega⟩
  by_cases hk : k = j
  · rw [hk]; exact h
  · exact hmid k h1 (by omega)

end

/-! ## The script -/

set_option hygiene false in
/-- `cur[0]`, the byte at `j`. -/
macro "write_byte" : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.step (Equiv.write_add0 hR (Nat.le_of_lt (hlt hj))) ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.write_load hR (hle hj)) ?_
  sim_norm))

set_option hygiene false in
/-- The table's letter for the byte at `j`, which is below 14. -/
macro "write_letter" : tactic => `(tactic| (
  write_byte
  refine Equiv.Sim.step (Equiv.write_index hT1 (hlet hc3) rfl) ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.write_load_char hT1 (hlet hc3)) ?_
  sim_norm
  rw [Equiv.letters_get]))

set_option hygiene false in
/-- `str = cur + 1` at the end of a round, where `hH'` is the state. -/
macro "write_next" : tactic => `(tactic| (
  clear hH hR hS hap hw
  obtain ⟨q1, w, hw, hS⟩ := id hH'
  have hR := hS.world.region hstr hbstr
  sim_norm
  refine Equiv.Sim.step (Equiv.write_add1 hR (hlt hj) (by decide)) ?_
  sim_norm
  refine Equiv.Sim.leaf ?_
  exact Equiv.write_round hjl (by omega) hH' (hv.trans (List.append_assoc _ _ _).symm)))

set_option hygiene false in
/-- `bstr_xappend(NULL, b, bstr_from_lit)` of the literal `h`, the bytes
`l`, made in the local in slot `j`. -/
macro "write_two " j:num h:ident l:term:max : tactic => `(tactic| (
  have hdec := ($h).decode
  sim_step
  sim_step
  sim_step
  sim_step
  sim_step
  have hS' := hS.forget (j := $j) rfl
  simp only [List.set_cons_zero, List.set_cons_succ] at hS'
  obtain ⟨sl, hsl⟩ := Equiv.slice_of $l (by decide)
  sim_norm
  refine Equiv.Sim.append_view hx hF hL hw hS'
    (($h).view (hS.world.statics) hv_size hv_ptr hv_len hsl)
    (($h).view_apart hS.world.statics hS.world.bstr hv_ptr)
    (by rw [hsl]; decide) (Equiv.room_left hroom (by rw [hsl]; exact hv)) (by sim_fuel_mono) ?_
  clear hS' hv_size hv_ptr hv_len
  intro M4 hH'
  rw [hsl] at hH'
  write_next))

set_option hygiene false in
/-- `bstr_xappend_asprintf` of the byte at `j` by the format `h`, whose
text `hu` gives. -/
macro "write_text " h:ident hu:term:max : tactic => `(tactic| (
  obtain ⟨sf, sargs, hsf, h_sa, hu⟩ := $hu
  refine Equiv.Sim.append_text hp hF hL hH (fun q1 w hS => ⟨($h).cstr hS.world.statics hsf,
    ($h).apart hS.world.statics hS.world.bstr, Equiv.int_args _ h_sa, Equiv.int_apart _ _ _ _⟩) hu
    (by rw [hsf]; decide) (Equiv.room_left hroom hv) (by sim_fuel_mono) ?_
  intro M4 _ hH'
  write_next))

set_option hygiene false in
/-- One round of the inner loop. -/
macro "write_scan_round" : tactic => `(tactic| (
  write_byte
  rw [Equiv.write_ge32]
  refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
  on_goal 2 =>
    sim_norm
    exact Equiv.Sim.leaf (Equiv.scan_stop hij hmid fun h => hc (decide_eq_true h.1))
  replace hc := of_decide_eq_true hc
  write_byte
  rw [Equiv.write_ne34]
  refine Equiv.Sim.ite (fun hc2 => ?_) (fun hc2 => ?_)
  on_goal 2 =>
    sim_norm
    exact Equiv.Sim.leaf (Equiv.scan_stop hij hmid fun h => hc2 (decide_eq_true h.2.1))
  replace hc2 := of_decide_eq_true hc2
  write_byte
  rw [Equiv.write_ne92]
  refine Equiv.Sim.ite (fun hc3 => ?_) (fun hc3 => ?_)
  · sim_norm
    exact Equiv.Sim.leaf (Equiv.scan_stop hij hmid fun h => by simp [h.2.2] at hc3)
  sim_norm
  refine Equiv.Sim.step (Equiv.write_add1 hR (hlt hj) rfl) ?_
  sim_norm
  exact Equiv.Sim.leaf (Equiv.plain_scan_next hij hj hmid ⟨hc, hc2, by simpa using hc3⟩)))

set_option hygiene false in
/-- `void f(bstr *b, const char *str)`: the string literal of JSON for
`str`. Of the literals, `quote` is `"`, `quoted` its escape, `slashed` the
backslash's, `letter` the format of a letter and `hex` that of a code;
`table` holds the letters. -/
macro "sim_write_str " &"buf" hb:ident hfits:ident &"str" hs:ident ss:ident &"small" hsm:ident
    &"apart" ha:ident &"room" hr:ident &"heap" hh:ident &"statics" hst:ident &"append" hxa:ident
    &"whole" hb0:ident &"print" hpr:ident &"by" hc:ident hcv:ident &"quote" cq:ident &"quoted" cq2:ident
    &"slashed" cb2:ident &"letter" cc:ident &"hex" cu:ident &"table" ct:ident : tactic => `(tactic| (
  have hx : Equiv.XappendSpec _ _ := $hxa
  have h0 : Equiv.Bstr0Spec _ := $hb0
  have hp : Equiv.AsprintfSpec _ _ := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 a22 => $hpr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
      a17 a18 a19 a20 a21 a22 _ $hc $hcv
  have hF : Equiv.Fixed _ _ := ⟨by clear * -; keeps_run, $hh⟩
  have hT := Equiv.letters_table (c := $ct) (by
    intro M hM
    clear * - hM
    static_region hM) $hst
  have hq := Equiv.literal_in (c := $cq) (l := [34#u8]) (by literal) $hst
  have hq2 := Equiv.literal_in (c := $cq2) (l := [92#u8, 34#u8]) (by literal) $hst
  have hb2 := Equiv.literal_in (c := $cb2) (l := [92#u8, 92#u8]) (by literal) $hst
  have hfc := Equiv.literal_in (c := $cc) (l := [92#u8, 37#u8, 99#u8]) (by literal) $hst
  have hfu := Equiv.literal_in (c := $cu)
    (l := [92#u8, 117#u8, 37#u8, 48#u8, 52#u8, 120#u8]) (by literal) $hst
  obtain ⟨y, hy, hroom⟩ := $hr
  rw [hy]
  have hv := Equiv.Json.write_str_inv hy
  clear hy
  have hsl : ($ss).val.length < Equiv.allocBound := $hsm
  have hbd : Equiv.allocBound < 2 ^ 31 := by decide
  have hcl := Equiv.Loop.cnt_length_le ($ss).val
  have hle : ∀ {j : Nat}, j ≤ (Equiv.Loop.cnt ($ss).val).length → j ≤ ($ss).val.length :=
    fun h => Nat.le_trans h hcl
  have hlt : ∀ {j : Nat}, j ≤ (Equiv.Loop.cnt ($ss).val).length →
      j < (($ss).val ++ [(⟨0⟩ : Aeneas.Std.U8)]).length := fun h => by
    rw [List.length_append]; have := hle h; simp only [List.length_singleton]; omega
  obtain ⟨sb, so, rfl⟩ := Equiv.region_obj $hs
  have hstr := $hs
  have hbstr := $ha
  refine Equiv.Sim.equal ?_
  sim_unfold
  generalize htab : $ct = tab at hT ⊢
  obtain ⟨tb, toff, rfl⟩ : ∃ tb toff, tab = Achates.Ptr.obj tb toff := by
    rw [← htab]
    exact ⟨_, _, rfl⟩
  clear htab
  sim_begin
  have hL : Equiv.Loose [Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8] := by loose
  have hH := Equiv.St.held (fr := [Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8]) hS
    $hst $hb $hfits
  clear hS
  sim_norm
  -- The first quote.
  refine Equiv.Sim.append_lit hx h0 hF hL hH hq (by decide) ?_ (by sim_fuel_mono)
    (fun a => by sim_fuel_mono) ?_
  · exact Equiv.room_left hroom (u := [34#u8]) (hv.trans (by
      simp only [Equiv.Json.strText, List.cons_append, List.nil_append]; rfl))
  clear hH
  intro M hH
  sim_norm
  refine Equiv.Sim.write_rounds (s := ($ss).val) (y := y.val) hH (hv.trans (by
      simp only [Equiv.Json.strText, Equiv.Json.restText, List.drop_zero, List.append_assoc,
        List.cons_append, List.nil_append])) ?_ ?_
  · clear hH hv
    intro M1 i t hi hH hv
    obtain ⟨q1, w, hw, hS⟩ := id hH
    have hR := hS.world.region hstr hbstr
    have hap := hS.world.apart hstr hbstr
    sim_norm
    refine Equiv.Sim.write_scan hi ?_ ?_
    · intro j hij hj hmid
      write_scan_round
    intro j hE
    have hj := hE.end_le hi
    have hij := hE.le
    write_byte
    rw [Equiv.write_zero]
    refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
    · replace hc := of_decide_eq_true hc
      sim_norm
      exact Equiv.Sim.leaf ⟨i, ⟨rfl, hi, t, hH, hv⟩, Equiv.Json.restText_plain hE hi hc⟩
    have hjl := Equiv.Json.lt_of_byte hj (fun h => hc (decide_eq_true h))
    clear hc
    -- The plain bytes before the byte.
    rw [Equiv.Json.restText_scan hE hi, List.append_assoc] at hv
    clear hH
    sim_step
    sim_step
    sim_norm
    replace hR := hS.world.region hstr hbstr
    refine Equiv.Sim.step (Equiv.write_diff hR hij (Nat.le_of_lt (hlt hj)) (by simp; omega)) ?_
    sim_step
    sim_step
    sim_step
    obtain ⟨sv, hsv⟩ := Equiv.part_slice $ss i j
    replace hR := hS.world.region hstr hbstr
    replace hS := hS.forget (j := 0) rfl
    simp only [List.set_cons_zero] at hS
    sim_norm
    rw [← hsv] at hv
    refine Equiv.Sim.append_view hx hF hL hw hS
      (Equiv.write_view hR hij (hle hj) hv_size hv_ptr hv_len hsv) (Equiv.taApart_get hap hv_ptr)
      (by rw [hsv, Equiv.Json.part_length (hle hj)]; omega) (Equiv.room_left hroom hv)
      (by sim_fuel_mono) ?_
    clear hS hv_size hv_ptr hv_len
    intro M2 hH
    rw [← List.append_assoc] at hv
    generalize t ++ sv.val = t at hH hv
    rw [Equiv.Json.restText_step hjl, List.append_assoc, Equiv.Json.charText,
      ite_eq_right hE.stop] at hv
    clear hR hap hw
    -- The byte's escape.
    obtain ⟨q1, w, hw, hS⟩ := id hH
    have hR := hS.world.region hstr hbstr
    have hap := hS.world.apart hstr hbstr
    write_byte
    rw [Equiv.byte_test _ 34#u8 _ (by decide)]
    refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
    · replace hc := of_decide_eq_true hc
      rw [Equiv.Json.escText, ite_eq_left hc] at hv
      write_two 1 hq2 [92#u8, 34#u8]
    replace hc : ¬ Equiv.Loop.cat ($ss).val j = 34#u8 := fun h => hc (decide_eq_true h)
    write_byte
    rw [Equiv.byte_test _ 92#u8 _ (by decide)]
    refine Equiv.Sim.ite (fun hc2 => ?_) (fun hc2 => ?_)
    · replace hc2 := of_decide_eq_true hc2
      rw [Equiv.Json.escText, ite_eq_right hc, ite_eq_left hc2] at hv
      write_two 2 hb2 [92#u8, 92#u8]
    replace hc2 : ¬ Equiv.Loop.cat ($ss).val j = 92#u8 := fun h => hc2 (decide_eq_true h)
    rw [Equiv.Json.escText, ite_eq_right hc, ite_eq_right hc2] at hv
    write_byte
    rw [Equiv.write_lt14]
    have hT1 := hT M2 hS.world.statics
    have hlet : ∀ {x : Aeneas.Std.U8}, x.val < 14 → x.val < Equiv.letters.length := id
    refine Equiv.Sim.ite (fun hc3 => ?_) (fun hc3 => ?_)
    on_goal 2 =>
      have hl := Equiv.letter_small (fun h => hc3 (decide_eq_true h))
      rw [ite_eq_right (not_not.mpr hl)] at hv
      write_byte
      write_text hfu (Equiv.hex_text (Equiv.Loop.cat ($ss).val j))
    replace hc3 := of_decide_eq_true hc3
    write_letter
    rw [Equiv.letter_test]
    refine Equiv.Sim.ite (fun hl => ?_) (fun hl => ?_)
    on_goal 2 =>
      replace hl := not_not.mp fun h => hl (decide_eq_true h)
      rw [ite_eq_right (not_not.mpr hl)] at hv
      write_byte
      write_text hfu (Equiv.hex_text (Equiv.Loop.cat ($ss).val j))
    replace hl := of_decide_eq_true hl
    rw [ite_eq_left hl] at hv
    write_letter
    write_text hfc (Equiv.letter_text (Equiv.Loop.cat ($ss).val j))
  -- The rest, which is plain, and the last quote.
  · clear hH hv
    intro M1 i t hi hH hv
    sim_norm
    obtain ⟨sr, hsr⟩ := Equiv.drop_slice $ss i
    rw [← hsr] at hv
    refine Equiv.Sim.append_str hx h0 hF hL hH
      (fun q1 w hS => ⟨Equiv.cstr_drop (hS.world.region hstr hbstr) (hle hi) hsr,
        Equiv.taApart_block (hS.world.apart hstr hbstr) _⟩) ?_ (Equiv.room_left hroom hv)
      (by sim_fuel_mono) (fun a => by sim_fuel_mono) ?_
    · have := Equiv.Loop.cnt_length_le sr.val
      rw [hsr] at this ⊢
      simp only [List.length_drop] at this
      omega
    clear hH
    intro M2 hH
    rw [← List.append_assoc] at hv
    sim_norm
    refine Equiv.Sim.append_lit hx h0 hF hL hH hq (by decide)
      (Equiv.room_left (z := []) hroom (by rw [List.append_nil]; exact hv)) (by sim_fuel_mono)
      (fun a => by sim_fuel_mono) ?_
    clear hH
    intro M3 hH
    rw [← hv] at hH
    sim_norm
    exact Equiv.Sim.leaf (hH.left rfl)))

end Equiv
