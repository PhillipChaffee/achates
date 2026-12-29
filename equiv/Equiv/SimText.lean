import Equiv.SimPort
import Equiv.BstrRef
import Equiv.Fill
import Equiv.CStrBack

/-!
# A C string rewritten in place

`mp_url_unescape_inplace (url)` reads and writes the bytes of its caller's
string, and makes no local whose address it takes. `Text m b o n w M` is
the world of such a function: `m` is the memory at the call, the string is
the `n` bytes at `.obj b o` and a NUL after them, and `M`, the memory now,
is `m` but for those bytes, which are the port's slice `w`.

* `Text.add`, `Text.load`: a place in the string and the byte there, 0 at
  its end.
* `Text.store`: a byte stored, or undefined where the string may not be
  written (a literal). The byte stored over the NUL has to be a NUL.
* `Text.call`: a callee that leaves its caller's memory as it is.

The port's own reads and writes of a string by an `int` index
(`cstr_at`, `url_put`) are `text_at` and `TextPut`: the script shows that
the port's functions are these, whatever their names.
-/

namespace Equiv
open Achates

/-! ## The world -/

/-- The slice `w` with the byte `c` at `k`; `w` where `k` is not in it. -/
def textPut (w : Aeneas.Std.Slice Aeneas.Std.U8) (k : Nat) (c : Aeneas.Std.U8) :
    Aeneas.Std.Slice Aeneas.Std.U8 :=
  .from (w.val.set k c) (by rw [List.length_set]; exact w.property)

theorem textPut_val (w : Aeneas.Std.Slice Aeneas.Std.U8) (k : Nat) (c : Aeneas.Std.U8) :
    (textPut w k c).val = w.val.set k c := Aeneas.Std.Slice.from_val _ _

/-- What a function that rewrites a C string has done to its caller's
memory `m` so far: see the head of this file. -/
structure Text (m : Mem) (b : Nat) (o : Int) (n : Nat) (w : Aeneas.Std.Slice Aeneas.Std.U8)
    (M : Mem) : Prop where
  rest : UnchangedIn m M [(.obj b o, n + 1)]
  len : w.val.length = n
  str : IsCStr M (.obj b o) w

section
variable {m M M' : Mem} {b : Nat} {o : Int} {n : Nat} {w : Aeneas.Std.Slice Aeneas.Std.U8}

theorem Text.start {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m (.obj b o) s) :
    Text m b o s.val.length s m := ⟨unchangedIn_refl _ _, rfl, h⟩

theorem Text.call (h : Text m b o n w M) (hU : Unchanged M M') : Text m b o n w M' :=
  ⟨unchangedIn_unchanged h.rest hU, h.len, region_frame h.str fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]⟩

/-- `url + i`. -/
theorem Text.add (h : Text m b o n w M) {i : I32} (h0 : 0 ≤ SInt.toInt i)
    (h1 : SInt.toInt i ≤ n) :
    (Ptr.add (.obj b o) 1 (SInt.toInt i)).run M = .ok (.obj b (o + SInt.toInt i), M) := by
  have h2 := Loop.rg_add0 h.str (fun _ _ => rfl) 1 (SInt.toInt i) (by simpa using h0) (by
    have := h.len
    simp only [List.length_append, List.length_singleton]
    push_cast
    omega)
  simpa using h2

/-- `url[i]`. -/
theorem Text.load (h : Text m b o n w M) {i : I32} (h0 : 0 ≤ SInt.toInt i)
    (h1 : SInt.toInt i ≤ n) :
    (Mem.load I8 (.obj b (o + SInt.toInt i))).run M =
      .ok (Loop.cI8 (Loop.cat w.val (SInt.toInt i).toNat), M) := by
  have h2 := Loop.walk_load h.str (fun _ _ => rfl) (SInt.toInt i).toNat (by
    have := h.len
    omega)
  rwa [Int.toNat_of_nonneg h0] at h2

/-- The string with one byte changed, or its NUL written over by another. -/
theorem text_put_append {l : List Aeneas.Std.U8} {k : Nat} {c : Aeneas.Std.U8}
    (hc : k < l.length ∨ k = l.length ∧ c = ⟨0⟩) :
    (l ++ [(⟨0⟩ : Aeneas.Std.U8)]).setSlice! k [c] = l.set k c ++ [⟨0⟩] := by
  rcases hc with hc | ⟨rfl, rfl⟩
  · simp only [List.setSlice!, List.length_append, List.length_singleton]
    rw [show min 1 (l.length + 1 - k) = 1 by omega, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.set_eq_take_append_cons_drop]
    simp [hc]
  · rw [List.set_eq_of_length_le (Nat.le_refl _)]
    simp [List.setSlice!]

/-- `url[k] = c`: undefined, or the port's write. -/
theorem Text.store (h : Text m b o n w M) {k : I32} (h0 : 0 ≤ SInt.toInt k) {c : I8}
    (hc : SInt.toInt k < n ∨ SInt.toInt k = n ∧ charU8 c = ⟨0⟩) :
    (∃ a M', (Mem.store (.obj b (o + SInt.toInt k)) c).run M = .ok (a, M') ∧
        Text m b o n (textPut w (SInt.toInt k).toNat (charU8 c)) M') ∨
      ∃ e, (Mem.store (.obj b (o + SInt.toInt k)) c).run M = .error e ∧ Undefined e := by
  rw [run_store_if M b _ c rfl]
  have hl := h.len
  have hk : (SInt.toInt k).toNat < w.val.length ∨
      (SInt.toInt k).toNat = w.val.length ∧ charU8 c = ⟨0⟩ := by
    rcases hc with hc | ⟨hc, h1⟩
    · exact .inl (by omega)
    · exact .inr ⟨by omega, h1⟩
  split
  · refine .inl ⟨_, _, rfl, ?_, ?_, ?_⟩
    · refine unchangedIn_wr_of h.rest ?_
      have h1 : (CVal.encode c).size = 1 := by rw [encode_i8]; rfl
      rw [h1]
      exact .inl ⟨rfl, by omega, by push_cast; omega⟩
    · rw [textPut_val, List.length_set, hl]
    · have h2 := region_wr_in (ds := [charU8 c]) (o := o + SInt.toInt k) (SInt.toInt k).toNat h.str
        (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
      rw [text_put_append hk, ← textPut_val] at h2
      rw [encode_i8]
      exact h2
  · exact .inr ⟨_, rfl, trivial⟩

end

/-- `url[k] = url[i]` for a place `k` that is not after `i`. -/
theorem Text.copy {m M : Mem} {b : Nat} {o : Int} {n : Nat} {w : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Text m b o n w M) {k i : I32} (h0 : 0 ≤ SInt.toInt k) (h1 : SInt.toInt k ≤ SInt.toInt i)
    (h2 : SInt.toInt i ≤ n) :
    (∃ a M', (Mem.store (.obj b (o + SInt.toInt k))
        (Loop.cI8 (Loop.cat w.val (SInt.toInt i).toNat))).run M = .ok (a, M') ∧
        Text m b o n (textPut w (SInt.toInt k).toNat (Loop.cat w.val (SInt.toInt i).toNat)) M') ∨
      ∃ e, (Mem.store (.obj b (o + SInt.toInt k))
        (Loop.cI8 (Loop.cat w.val (SInt.toInt i).toNat))).run M = .error e ∧ Undefined e := by
  refine h.store h0 ?_
  by_cases hk : SInt.toInt k < n
  · exact .inl hk
  · refine .inr ⟨by omega, ?_⟩
    have := h.len
    exact Loop.cat_ge (by omega)

/-! ## The port's side -/

/-- `i + k` in the port, where the C side's sum is defined. -/
theorem i32_add_lit {a k c : I32} {u : Aeneas.Std.I32} (h : SInt.add a k = .ok c)
    (hu : i32 k = u) : (i32 a + u : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) :=
  hu ▸ i32_add h

theorem port_isub {a k c : I32} (h : SInt.sub a k = .ok c) :
    (i32 a - i32 k : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) := by
  rw [c_ssub] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_isub]
    exact ite_eq_right hn

theorem port_imul {a k c : I32} (h : SInt.mul a k = .ok c) :
    (i32 a * i32 k : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) := by
  rw [c_smul] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    rw [r_imul]
    exact ite_eq_right hn

theorem smul_stops {w : Nat} {a b : SInt w} (e : Err) (h : SInt.mul a b = .error e) :
    Undefined e := checked_undef h

/-- The port's read of a string at an `int` index. -/
theorem text_at {f : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize →
      Aeneas.Std.Result Aeneas.Std.U8} (hf : f = rmpv_misc.clib.cstr_at)
    (w : Aeneas.Std.Slice Aeneas.Std.U8) {i : I32} (h : 0 ≤ SInt.toInt i) :
    f w (Aeneas.Std.IScalar.hcast .Usize (i32 i)) =
      .ok (Loop.cat w.val (SInt.toInt i).toNat) := by
  rw [hf, Loop.cstr_at_eq, hcast_index h]

/-- What a function of the port that writes a byte of a string at an `int`
index and gives the next index does. -/
def TextPut (f : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U8 →
    Aeneas.Std.Result (Aeneas.Std.I32 × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (w : Aeneas.Std.Slice Aeneas.Std.U8) (k k' : I32) (c : Aeneas.Std.U8), 0 ≤ SInt.toInt k →
    SInt.add k 1 = .ok k' → f w (i32 k) c = .ok (i32 k', textPut w (SInt.toInt k).toNat c)

/-- The write that `TextPut` asks for, below the string's end. -/
theorem text_update {w : Aeneas.Std.Slice Aeneas.Std.U8} {k : I32} (h : 0 ≤ SInt.toInt k)
    (c : Aeneas.Std.U8)
    (hk : Aeneas.Std.IScalar.hcast .Usize (i32 k) < Aeneas.Std.Slice.len w) :
    w.update (Aeneas.Std.IScalar.hcast .Usize (i32 k)) c =
      .ok (textPut w (SInt.toInt k).toNat c) := by
  have h1 : (Aeneas.Std.IScalar.hcast .Usize (i32 k)).val < w.val.length := by
    rw [← Loop.slice_len_val]
    exact hk
  simp only [Aeneas.Std.Slice.update, List.getElem?_eq_getElem h1]
  congr 1
  apply Aeneas.Std.Slice.ext
  rw [textPut_val, ← hcast_index h]
  exact Aeneas.Std.Slice.set_val_eq _ _ _

/-- The write that `TextPut` asks for, past the string's end. -/
theorem text_no_update {w : Aeneas.Std.Slice Aeneas.Std.U8} {k : I32} (h : 0 ≤ SInt.toInt k)
    (c : Aeneas.Std.U8)
    (hk : ¬ Aeneas.Std.IScalar.hcast .Usize (i32 k) < Aeneas.Std.Slice.len w) :
    textPut w (SInt.toInt k).toNat c = w := by
  apply Aeneas.Std.Slice.ext
  rw [textPut_val]
  refine List.set_eq_of_length_le ?_
  have h1 : ¬ (Aeneas.Std.IScalar.hcast .Usize (i32 k)).val < (Aeneas.Std.Slice.len w).val := hk
  rw [Loop.slice_len_val, hcast_index h] at h1
  omega

/-- Two sums with the same summands. -/
theorem sadd_eq {a a' k c c' : I32} (h : SInt.add a k = .ok c) (h' : SInt.add a' k = .ok c')
    (ha : a = a') : c' = c := by
  subst ha
  exact Except.ok.inj (h'.symm.trans h)

theorem toInt_ext {a b : I32} (h : SInt.toInt a = SInt.toInt b) : a = b := by
  cases a
  cases b
  exact congrArg _ (BitVec.eq_of_toInt_eq h)

/-- A sum that an `int` of the C side holds. -/
theorem sadd_of_toInt {a k c : I32} (h : SInt.toInt c = SInt.toInt a + SInt.toInt k) :
    SInt.add a k = .ok c := by
  have h1 : -(2 ^ 31 : Int) ≤ SInt.toInt c := BitVec.le_toInt c.bv
  have h2 : SInt.toInt c < 2 ^ 31 := BitVec.toInt_lt
  unfold SInt.add SInt.checked
  rw [ite_eq_left ⟨by rw [← h]; exact h1, by rw [← h]; exact h2⟩, ← h]
  exact congrArg _ (toInt_ext (by
    show (BitVec.ofInt 32 c.bv.toInt).toInt = _
    rw [BitVec.ofInt_toInt]
    rfl))

/-- `while (a <= b)`: C leaves the loop on the negated test. -/
theorem i32_not_le_test (a b : I32) : (!decide (a ≤ b)) = true ↔ ¬ i32 a ≤ i32 b := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- The port's `strlen` as an `int`, next to C's. -/
theorem port_ilen {k : Nat} (h : k < 2 ^ Aeneas.Std.UScalarTy.numBits .Usize) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.UScalar.ofNatCore k h) =
      i32 (UInt.toS 32 (UInt.ofNat 64 k)) := by
  have hv : (Aeneas.Std.UScalar.ofNatCore k h).val = k := Aeneas.Std.UScalar.ofNatCore_val_eq _
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [Aeneas.Std.UScalar.hcast_val_eq, hv]
  show _ = (BitVec.ofInt 32 ((UInt.ofNat 64 k).toNat : Int)).toInt
  rw [uint64_toNat (by have := usize_lt (Aeneas.Std.UScalar.ofNatCore k h); omega),
    BitVec.toInt_ofInt]
  rfl

/-- A `char` as an `int`, not a given ASCII character. -/
theorem text_ne_test (x : Aeneas.Std.U8) {c : I32} {u : Aeneas.Std.U8}
    (h : SInt.toS 32 (Loop.cI8 u) = c) : (SInt.toS 32 (Loop.cI8 x) != c) = true ↔ x ≠ u := by
  rw [bne_iff_ne, ← h]
  refine not_congr ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  have h2 := congrArg SInt.toInt h1
  rw [Loop.toS_cI8_toInt, Loop.toS_cI8_toInt] at h2
  have h3 := BitVec.eq_of_toInt_eq h2
  cases x
  cases u
  exact congrArg _ h3

/-- The same test, negated in both. -/
theorem text_is_test (x : Aeneas.Std.U8) {c : I32} {u : Aeneas.Std.U8}
    (h : SInt.toS 32 (Loop.cI8 u) = c) :
    (!(SInt.toS 32 (Loop.cI8 x) != c)) = true ↔ ¬ (x != u) = true := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, bne_iff_ne (a := x)]
  exact not_congr (text_ne_test x h)

/-- `a >= 0 && b >= 0` in C, and in the port one test after the other. -/
theorem both_nonneg (a b : I32) : (decide (a ≥ (0 : I32)) && decide (b ≥ (0 : I32))) = true ↔
    i32 a ≥ 0#i32 ∧ i32 b ≥ 0#i32 := by
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact Iff.rfl

theorem port_and {γ : Type} {p q : Prop} [Decidable p] [Decidable q]
    {a b : Aeneas.Std.Result γ} (h : p ∧ q) : (if p then if q then a else b else b) = a := by
  rw [ite_eq_left h.1, ite_eq_left h.2]

theorem port_not_and {γ : Type} {p q : Prop} [Decidable p] [Decidable q]
    {a b : Aeneas.Std.Result γ} (h : ¬(p ∧ q)) : (if p then if q then a else b else b) = b := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_right fun hq => h ⟨hp, hq⟩]
  · rw [ite_eq_right hp]

/-- The low byte of an `int`, stored as a `char` and as a byte. -/
theorem charU8_toS (x : I32) :
    charU8 (SInt.toS 8 x) = Aeneas.Std.IScalar.hcast .U8 (i32 x) := rfl

/-- The length `strlen` gives, as an `int`: at most the length of the
string, also where it does not fit. -/
theorem len_toS_le {k : Nat} (h : k < 2 ^ 64) :
    SInt.toInt (UInt.toS 32 (UInt.ofNat 64 k)) ≤ k := by
  have h1 : SInt.toInt (UInt.toS 32 (UInt.ofNat 64 k)) = Int.bmod k (2 ^ 32) := by
    show (BitVec.ofInt 32 ((UInt.ofNat 64 k).toNat : Int)).toInt = _
    rw [uint64_toNat h, BitVec.toInt_ofInt]
  rw [h1]
  simp only [Int.bmod]
  split <;> omega

end Equiv

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A C string rewritten in place by a loop that copies its bytes down and
puts one byte for a `%` and two hex digits. `h` is the argument's
hypothesis, `s` the port's slice, `hx` the theorem of the function that
reads a digit, `r` the port's function and `rl` its loop; `len`, `get` and
`put` are the port's `strlen`, its read of the string at an index, and
its write. -/
macro "sim_text_decode " h:ident s:ident &" digit " hx:ident &" port " r:ident &" loop " rl:ident
    &" length " len:ident &" get " get:ident &" put " put:ident : tactic => do
  let r1 := mkIdent (rl.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hat : @$get = @rmpv_misc.clib.cstr_at := by with_unfolding_all rfl
    have hput : Equiv.TextPut $put := by
      intro w k k' c h0 h1
      unfold $put
      have h2 := Equiv.i32_add_lit (u := 1#i32) h1 rfl
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, h2]
      split
      · rename_i hl
        simp only [Equiv.text_update h0 c hl, Aeneas.Std.bind_ok]
      · rename_i hl
        simp only [Equiv.text_no_update h0 c hl, Aeneas.Std.bind_ok]
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj $h
    have hS := Equiv.Text.start $h
    sim_unfold
    refine Equiv.Sim.step (Equiv.Loop.run_strlen_rg $h (fun _ _ => rfl)) ?_
    sim_norm
    sim_port [$r:ident,
      show $len $s = _ from
        (show _ = rmpv_misc.clib.strlen_loop $s 0#usize by with_unfolding_all rfl).trans (Equiv.Loop.strlen_loop_cnt $s),
      Equiv.port_ilen]
    have hlen := Equiv.len_toS_le (k := (Equiv.Loop.cnt ($s).val).length)
      (Nat.lt_of_le_of_lt (Equiv.Loop.cnt_length_le _) (Equiv.length_lt $s))
    generalize Achates.UInt.toS 32 (Achates.UInt.ofNat 64 (Equiv.Loop.cnt ($s).val).length) = len at hlen ⊢
    replace hlen : Achates.SInt.toInt len ≤ ($s).val.length := by
      have := Equiv.Loop.cnt_length_le ($s).val
      omega
    have e1 : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide
    have e2 : Achates.SInt.toInt (2 : Achates.I32) = 2 := by decide
    have e3 : Achates.SInt.toInt (3 : Achates.I32) = 3 := by decide
    refine Equiv.Sim.loop_end
      (rf := fun t => $rl t.1 (Equiv.i32 len) (Equiv.i32 t.2.1) (Equiv.i32 t.2.2))
      (s := ($s, (0 : Achates.I32), (0 : Achates.I32)))
      (fun st M t => st = t.2 ∧ Equiv.Text m b o ($s).val.length t.1 M ∧
        0 ≤ Achates.SInt.toInt t.2.2 ∧ Achates.SInt.toInt t.2.2 ≤ Achates.SInt.toInt t.2.1)
      (fun t => (Achates.SInt.toInt len + 1 - Achates.SInt.toInt t.2.1).toNat)
      (fun _ M p => ∃ w, p = .ok w ∧ Equiv.Text m b o ($s).val.length w M)
      ⟨rfl, hS, (by decide : 0 ≤ Achates.SInt.toInt (0 : Achates.I32)), Int.le_refl _⟩ ?_ ?_
    · rintro _ M ⟨w, i, k⟩ ⟨rfl, hS, h0, hle⟩
      simp only [] at h0 hle ⊢
      refine Equiv.Sim.port ($r1 _ _ _ _) ?_
      sim_if Equiv.i32_not_le_test _ _
      · exact Equiv.Sim.leaf (Equiv.Round.done ⟨w, rfl, hS⟩)
      replace hS : Equiv.Text m b o ($s).val.length w M := hS
      have hin : Achates.SInt.toInt i ≤ Achates.SInt.toInt len := hq
      have h0i : 0 ≤ Achates.SInt.toInt i := by omega
      refine Equiv.Sim.step (Equiv.Text.add hS h0i (by omega)) ?_
      refine Equiv.Sim.step (Equiv.Text.load hS h0i (by omega)) ?_
      sim_port [Equiv.text_at hat w h0i]
      sim_if Equiv.text_is_test _ (u := 37#u8) (by decide)
      · refine Equiv.Sim.lift Equiv.ssub_undef (fun x hx => ?_)
        sim_port [show (Equiv.i32 len - 3#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from Equiv.port_isub hx]
        have hxv := (Equiv.ssub_int hx).1
        sim_if Equiv.i32_gt_test _ _
        · refine Equiv.Sim.lift Equiv.sadd_undef (fun k1 hk1 => ?_)
          refine Equiv.Sim.step (Equiv.Text.add hS h0 (by omega)) ?_
          sim_norm
          refine Equiv.Sim.lift Equiv.sadd_undef (fun i1 hi1 => ?_)
          refine Equiv.Sim.step (Equiv.Text.add hS h0i (by omega)) ?_
          refine Equiv.Sim.step (Equiv.Text.load hS h0i (by omega)) ?_
          refine Equiv.Sim.step_or (Equiv.Text.copy hS h0 (by omega) (by omega)) (fun _ M hS => ?_)
          have vk1 := (Equiv.sadd_int hk1).1
          have vi1 := (Equiv.sadd_int hi1).1
          have pk1 := Equiv.i32_add_lit (u := 1#i32) hk1 rfl
          have pi1 := Equiv.i32_add_lit (u := 1#i32) hi1 rfl
          sim_port [hput w k k1 _ h0 hk1, pi1]
          exact Equiv.Sim.leaf (Equiv.Round.yield (_, i1, k1) rfl ⟨rfl, hS, by simp only []; omega, by simp only []; omega⟩ (by simp only []; omega))
        · have hxi : Achates.SInt.toInt i ≤ Achates.SInt.toInt x := by
            have : ¬ Achates.SInt.toInt i > Achates.SInt.toInt x := hq
            omega
          refine Equiv.Sim.lift Equiv.sadd_undef (fun i1 hi1 => ?_)
          have vi1 := (Equiv.sadd_int hi1).1
          have pi1 := Equiv.i32_add_lit (u := 1#i32) hi1 rfl
          have h0i1 : 0 ≤ Achates.SInt.toInt i1 := by omega
          refine Equiv.Sim.step (Equiv.Text.add hS h0i1 (by omega)) ?_
          refine Equiv.Sim.step (Equiv.Text.load hS h0i1 (by omega)) ?_
          sim_port [pi1, Equiv.text_at hat w h0i1]
          refine Equiv.Sim.call_eq ($hx _ _) (by sim_fuel_mono) rfl ?_
          rintro d1 M1 _ - ⟨hU, rfl⟩
          replace hS := hS.call hU
          refine Equiv.Sim.lift Equiv.sadd_undef (fun i2 hi2 => ?_)
          have vi2 := (Equiv.sadd_int hi2).1
          have pi2 := Equiv.i32_add_lit (u := 2#i32) hi2 rfl
          have h0i2 : 0 ≤ Achates.SInt.toInt i2 := by omega
          refine Equiv.Sim.step (Equiv.Text.add hS h0i2 (by omega)) ?_
          refine Equiv.Sim.step (Equiv.Text.load hS h0i2 (by omega)) ?_
          sim_port [pi2, Equiv.text_at hat w h0i2]
          refine Equiv.Sim.call_eq ($hx _ _) (by sim_fuel_mono) rfl ?_
          rintro d2 M2 _ - ⟨hU, rfl⟩
          replace hS := hS.call hU
          sim_norm
          refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
          · refine Equiv.Sim.port (Equiv.port_and ((Equiv.both_nonneg _ _).mp hc)) ?_
            refine Equiv.Sim.lift Equiv.sadd_undef (fun k1 hk1 => ?_)
            have vk1 := (Equiv.sadd_int hk1).1
            refine Equiv.Sim.step (Equiv.Text.add hS h0 (by omega)) ?_
            refine Equiv.Sim.lift Equiv.smul_stops (fun y hy => ?_)
            refine Equiv.Sim.lift Equiv.sadd_undef (fun z hz => ?_)
            refine Equiv.Sim.step_or (Equiv.Text.store hS h0 (.inl (by omega))) (fun _ M hS => ?_)
            refine Equiv.Sim.lift Equiv.sadd_undef (fun i3 hi3 => ?_)
            have vi3 := (Equiv.sadd_int hi3).1
            sim_port [show (16#i32 * Equiv.i32 d1 : Aeneas.Std.Result Aeneas.Std.I32) = _ from Equiv.port_imul hy, Equiv.i32_add hz,
              hput _ _ k1 _ h0 hk1, Equiv.i32_add_lit (u := 3#i32) hi3 rfl]
            exact Equiv.Sim.leaf (Equiv.Round.yield (_, i3, k1) rfl ⟨rfl, hS, by simp only []; omega, by simp only []; omega⟩ (by simp only []; omega))
          · refine Equiv.Sim.port (Equiv.port_not_and (mt (Equiv.both_nonneg _ _).mpr hc)) ?_
            refine Equiv.Sim.lift Equiv.sadd_undef (fun k1 hk1 => ?_)
            have vk1 := (Equiv.sadd_int hk1).1
            have pk1 := Equiv.i32_add_lit (u := 1#i32) hk1 rfl
            refine Equiv.Sim.step (Equiv.Text.add hS h0 (by omega)) ?_
            sim_norm
            refine Equiv.Sim.lift Equiv.sadd_undef (fun j1 hj1 => ?_)
            have vj1 := (Equiv.sadd_int hj1).1
            obtain rfl := Equiv.sadd_eq hi1 hj1 rfl
            refine Equiv.Sim.step (Equiv.Text.add hS h0i (by omega)) ?_
            refine Equiv.Sim.step (Equiv.Text.load hS h0i (by omega)) ?_
            refine Equiv.Sim.step_or (Equiv.Text.copy hS h0 (by omega) (by omega)) (fun _ M hS => ?_)
            sim_port [Equiv.text_at hat w h0i, hput _ _ k1 _ h0 hk1]
            have h0k1 : 0 ≤ Achates.SInt.toInt k1 := by omega
            refine Equiv.Sim.lift Equiv.sadd_undef (fun k2 hk2 => ?_)
            have vk2 := (Equiv.sadd_int hk2).1
            have pk2 := Equiv.i32_add_lit (u := 1#i32) hk2 rfl
            refine Equiv.Sim.step (Equiv.Text.add hS h0k1 (by omega)) ?_
            sim_norm
            refine Equiv.Sim.lift Equiv.sadd_undef (fun j2 hj2 => ?_)
            have vj2 := (Equiv.sadd_int hj2).1
            obtain rfl : j2 = i2 := Equiv.toInt_ext (by omega)
            refine Equiv.Sim.step (Equiv.Text.add hS h0i1 (by omega)) ?_
            refine Equiv.Sim.step (Equiv.Text.load hS h0i1 (by omega)) ?_
            refine Equiv.Sim.step_or (Equiv.Text.copy hS h0k1 (by omega) (by omega)) (fun _ M hS => ?_)
            sim_port [Equiv.text_at hat _ h0i1, hput _ _ k2 _ h0k1 hk2]
            have h0k2 : 0 ≤ Achates.SInt.toInt k2 := by omega
            refine Equiv.Sim.lift Equiv.sadd_undef (fun k3 hk3 => ?_)
            have vk3 := (Equiv.sadd_int hk3).1
            have pk3 := Equiv.i32_add_lit (u := 1#i32) hk3 rfl
            refine Equiv.Sim.step (Equiv.Text.add hS h0k2 (by omega)) ?_
            sim_norm
            refine Equiv.Sim.lift Equiv.sadd_undef (fun j3 hj3 => ?_)
            have vj3 := (Equiv.sadd_int hj3).1
            refine Equiv.Sim.step (Equiv.Text.add hS h0i2 (by omega)) ?_
            refine Equiv.Sim.step (Equiv.Text.load hS h0i2 (by omega)) ?_
            refine Equiv.Sim.step_or (Equiv.Text.copy hS h0k2 (by omega) (by omega)) (fun _ M hS => ?_)
            sim_port [Equiv.text_at hat _ h0i2, hput _ _ k3 _ h0k2 hk3]
            have h0k3 : 0 ≤ Achates.SInt.toInt k3 := by omega
            sim_port [Equiv.i32_add_lit (u := 3#i32) (Equiv.sadd_of_toInt (a := i) (k := 3) (c := j3) (by omega)) rfl]
            exact Equiv.Sim.leaf (Equiv.Round.yield (_, j3, k3) rfl ⟨rfl, hS, by simp only []; omega, by simp only []; omega⟩ (by simp only []; omega))
      · refine Equiv.Sim.lift Equiv.sadd_undef (fun k1 hk1 => ?_)
        refine Equiv.Sim.step (Equiv.Text.add hS h0 (by omega)) ?_
        sim_norm
        refine Equiv.Sim.lift Equiv.sadd_undef (fun i1 hi1 => ?_)
        refine Equiv.Sim.step (Equiv.Text.add hS h0i (by omega)) ?_
        refine Equiv.Sim.step (Equiv.Text.load hS h0i (by omega)) ?_
        refine Equiv.Sim.step_or (Equiv.Text.copy hS h0 (by omega) (by omega)) (fun _ M hS => ?_)
        have vk1 := (Equiv.sadd_int hk1).1
        have vi1 := (Equiv.sadd_int hi1).1
        have pk1 := Equiv.i32_add_lit (u := 1#i32) hk1 rfl
        have pi1 := Equiv.i32_add_lit (u := 1#i32) hi1 rfl
        sim_port [hput w k k1 _ h0 hk1, pi1]
        exact Equiv.Sim.leaf (Equiv.Round.yield (_, i1, k1) rfl ⟨rfl, hS, by simp only []; omega, by simp only []; omega⟩ (by simp only []; omega))
    · rintro _ M ⟨w, hw, hS⟩
      sim_norm
      exact Equiv.Sim.leaf ⟨w, hw, hS.rest, hS.str⟩))
