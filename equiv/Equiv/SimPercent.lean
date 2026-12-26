import Equiv.SimFilled
import Equiv.LoopCStr
import Equiv.CStrMoved
import Equiv.Fill
import Equiv.SimTactic

/-!
# A string copied with some of its bytes written as `%XX`

`mp_url_escape (talloc_ctx, url, ok)`: each byte of `url` that one of two
sets holds is copied, and the others are written as a `%` and two digits.
The sets are strings that `strchr` looks in: a static one, and the
argument `ok`, which may be NULL and, after a `~`, names the bytes to
write as digits. This file has what both sides compute for one byte, and
the script.
-/

namespace Equiv
open Achates

/-! ## `strchr` -/

/-- The byte C's `strchr` looks for, when it was read as a `char`. -/
theorem c8_cI8 (x : Aeneas.Std.U8) :
    UInt8.ofNat (SInt.toU 8 (SInt.toS 32 (Loop.cI8 x))).toNat = toU8 x := by
  have h : ∀ v : BitVec 8, UInt8.ofNat (SInt.toU 8 (SInt.toS 32 (Loop.cI8 ⟨v⟩))).toNat =
      toU8 ⟨v⟩ := by decide +kernel
  exact h x.bv

/-- Whether C's `strchr` finds the byte, and whether the port's does. -/
theorem strchr_found {m M : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) (x : Aeneas.Std.U8) :
    (Libc.strchr (.obj b o) (SInt.toS 32 (Loop.cI8 x))).run M =
      .ok (Loop.cstrchr b o s (toU8 x), M) := by
  rw [Loop.run_strchr h hf, c8_cI8]

theorem port_strchr (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    rmpv_misc.clib.strchr s c = .ok (Loop.rstrchr s c) := Loop.strchr_loop_zero s c

/-- `s + k`, for a `k` the string has. -/
theorem str_add {m M : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {q : I32} (k : Nat)
    (hq : SInt.toInt q = (k : Int)) (hk : k ≤ s.length) :
    (Ptr.add (.obj b o) 1 (SInt.toInt q)).run M = .ok (.obj b (o + (k : Int)), M) := by
  have h1 := Loop.rg_add0 h hf 1 (k : Int) (by omega) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  rw [hq]
  simpa using h1

/-- C's test of a `char` against `~`, and the port's. -/
theorem tilde_test (x : Aeneas.Std.U8) :
    (SInt.toS 32 (Loop.cI8 x) == (126 : I32)) = decide (x = 126#u8) := by
  have h : ∀ v : BitVec 8, (SInt.toS 32 (Loop.cI8 ⟨v⟩) == (126 : I32)) =
      decide ((⟨v⟩ : Aeneas.Std.U8) = 126#u8) := by decide +kernel
  exact h x.bv

/-! ## The digits -/

theorem hex_at (H : Aeneas.Std.Array Aeneas.Std.U8 16#usize) {d : Aeneas.Std.U8} {k : Nat}
    (hd : d.val = k) (hk : k < 16) :
    Aeneas.Std.Array.index_usize H (Aeneas.Std.UScalar.cast .Usize d) = .ok (Loop.cat H.val k) := by
  have h1 : (Aeneas.Std.UScalar.cast .Usize d : Aeneas.Std.Usize).val = k := by
    rw [Aeneas.Std.U8.cast_Usize_val_eq, hd]
  have hl : H.val.length = 16 := H.property
  have h2 : (Aeneas.Std.UScalar.cast .Usize d : Aeneas.Std.Usize).val < H.val.length := by omega
  unfold Aeneas.Std.Array.index_usize
  simp only [Aeneas.Std.Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem h2]
  subst h1
  simp only [Loop.cat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- `v / 16` as an `int`, and the port's. -/
theorem hex_high (x : Aeneas.Std.U8) (H : Aeneas.Std.Array Aeneas.Std.U8 16#usize) :
    ∃ q d, SInt.div (UInt.toS 32 (SInt.toU 8 (Loop.cI8 x))) 16 = .ok q ∧
      SInt.toInt q = ((x.val / 16 : Nat) : Int) ∧
      (x / 16#u8 : Aeneas.Std.Result Aeneas.Std.U8) = .ok d ∧
      Aeneas.Std.Array.index_usize H (Aeneas.Std.UScalar.cast .Usize d) =
        .ok (Loop.cat H.val (x.val / 16)) := by
  have h1 : ∀ v : BitVec 8, SInt.div (UInt.toS 32 (SInt.toU 8 (Loop.cI8 ⟨v⟩))) 16 =
      .ok ⟨BitVec.ofNat 32 (v.toNat / 16)⟩ ∧
      SInt.toInt (⟨BitVec.ofNat 32 (v.toNat / 16)⟩ : I32) = ((v.toNat / 16 : Nat) : Int) := by
    decide +kernel
  obtain ⟨d, hd, hv⟩ := Aeneas.Std.UScalar.div_spec x (y := 16#u8) (by decide)
  refine ⟨_, d, (h1 x.bv).1, (h1 x.bv).2, hd, ?_⟩
  exact hex_at H (hv.trans rfl) (Nat.div_lt_of_lt_mul x.bv.isLt)

theorem hex_low (x : Aeneas.Std.U8) (H : Aeneas.Std.Array Aeneas.Std.U8 16#usize) :
    ∃ q d, SInt.rem (UInt.toS 32 (SInt.toU 8 (Loop.cI8 x))) 16 = .ok q ∧
      SInt.toInt q = ((x.val % 16 : Nat) : Int) ∧
      (x % 16#u8 : Aeneas.Std.Result Aeneas.Std.U8) = .ok d ∧
      Aeneas.Std.Array.index_usize H (Aeneas.Std.UScalar.cast .Usize d) =
        .ok (Loop.cat H.val (x.val % 16)) := by
  have h1 : ∀ v : BitVec 8, SInt.rem (UInt.toS 32 (SInt.toU 8 (Loop.cI8 ⟨v⟩))) 16 =
      .ok ⟨BitVec.ofNat 32 (v.toNat % 16)⟩ ∧
      SInt.toInt (⟨BitVec.ofNat 32 (v.toNat % 16)⟩ : I32) = ((v.toNat % 16 : Nat) : Int) := by
    decide +kernel
  obtain ⟨d, hd, hv⟩ := spec_exists (Aeneas.Std.UScalar.rem_spec x (y := 16#u8) (by decide))
  refine ⟨_, d, (h1 x.bv).1, (h1 x.bv).2, hd, ?_⟩
  exact hex_at H (hv.trans rfl) (Nat.mod_lt _ (by decide))

theorem digit_add {m M : Mem} {b : Nat} {H : Aeneas.Std.Array Aeneas.Std.U8 16#usize}
    (h : IsCStr m (.obj b 0) H.to_slice)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {q : I32} {k : Nat}
    (hq : SInt.toInt q = (k : Int)) (hk : k < 16) :
    (Ptr.add (.obj b 0) 1 (SInt.toInt q)).run M = .ok (.obj b (0 + (k : Int)), M) := by
  have he : H.to_slice.val = H.val := by simp [Aeneas.Std.Array.to_slice]
  have hl : H.to_slice.val.length = 16 := by rw [he]; exact H.property
  have h1 := Loop.rg_add0 h hf 1 (k : Int) (by omega) (by
    simp only [List.length_append, List.length_singleton]
    omega)
  rw [hq]
  simpa using h1

theorem digit_load {m M : Mem} {b : Nat} {H : Aeneas.Std.Array Aeneas.Std.U8 16#usize}
    (h : IsCStr m (.obj b 0) H.to_slice)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {k : Nat} (hk : k < 16) :
    (Mem.load I8 (.obj b (0 + (k : Int)))).run M = .ok (Loop.cI8 (Loop.cat H.val k), M) := by
  have he : H.to_slice.val = H.val := by simp [Aeneas.Std.Array.to_slice]
  have hl : H.to_slice.val.length = 16 := by rw [he]; exact H.property
  rw [← he]
  exact Loop.walk_load h hf k (by omega)

/-! ## The block the result is written to -/

/-- `strlen (s) * 3 + 1` for a string short enough to allocate for. -/
theorem triple_size {n : Nat} (h : n < allocBound) :
    (UInt.ofNat 64 n * SInt.toU 64 (3 : I32) + SInt.toU 64 (1 : I32)).toNat = 3 * n + 1 := by
  have hb : allocBound = 1048576 := rfl
  have h1 : (UInt.ofNat 64 n * SInt.toU 64 (3 : I32) + SInt.toU 64 (1 : I32)).toNat =
      ((UInt.ofNat 64 n).toNat * 3 % 2 ^ 64 + 1) % 2 ^ 64 := rfl
  rw [h1, uint64_toNat (by omega)]
  omega

/-- C's test for the NUL, and the port's for the end of the content. -/
theorem content_end_test {s : List Aeneas.Std.U8} {u : Aeneas.Std.Slice Aeneas.Std.U8}
    (hu : u.val = Loop.cnt s) {i : Aeneas.Std.Usize} (hi : i.val ≤ u.val.length) :
    (!(Loop.cI8 (Loop.cat s i.val) != 0)) = true ↔ ¬ i < Aeneas.Std.Slice.len u := by
  have h0 : (Loop.cI8 (Loop.cat s i.val) = 0) ↔ Loop.cat s i.val = 0#u8 :=
    ⟨fun h => by
      generalize Loop.cat s i.val = c at h
      cases c
      exact congrArg _ (congrArg SInt.bv h), fun h => by rw [h]; rfl⟩
  have hb : ∀ c : I8, (!(c != 0)) = true ↔ c = 0 := fun c => by simp
  rw [hb, h0]
  have h1 : (i < Aeneas.Std.Slice.len u) ↔ i.val < u.val.length := by
    rw [← Loop.slice_len_val]
    exact Iff.rfl
  rw [h1]
  rw [hu] at hi ⊢
  constructor
  · intro h hlt
    have h2 := Loop.cnt_nz s _ (List.getElem_mem hlt)
    have h3 := Loop.cnt_get s i.val hlt
    rw [← h3] at h2
    have h4 : i.val < s.length := Nat.lt_of_lt_of_le hlt (Loop.cnt_length_le s)
    simp only [Loop.cat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4,
      Option.getD_some] at h
    rw [h] at h2
    exact h2 Loop.toU8_zero
  · intro h
    have h5 : i.val = (Loop.cnt s).length := by omega
    by_cases h4 : (Loop.cnt s).length < s.length
    · have h6 := Loop.cnt_end s h4
      rw [h5]
      simp only [Loop.cat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4,
        Option.getD_some]
      exact h6
    · exact Loop.cat_ge (by omega)

/-- A byte of the content. -/
theorem content_at {s : List Aeneas.Std.U8} {u : Aeneas.Std.Slice Aeneas.Std.U8}
    (hu : u.val = Loop.cnt s) {i : Aeneas.Std.Usize} (hi : i.val < u.val.length) :
    Aeneas.Std.Slice.index_usize u i = .ok (Loop.cat s i.val) := by
  rw [index_at rfl hi]
  have h1 : i.val < (Loop.cnt s).length := hu ▸ hi
  have h4 : i.val < s.length := Nat.lt_of_lt_of_le h1 (Loop.cnt_length_le s)
  simp only [hu, ← Loop.cnt_get s i.val h1, Loop.cat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h4, Option.getD_some]

/-- `url + 1`, `url` being at a byte of the string. -/
theorem content_next {m M : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {i : Nat} (hi : i < s.length) :
    (Ptr.add (.obj b (o + (i : Int))) 1 1).run M = .ok (.obj b (o + ((i + 1 : Nat) : Int)), M) := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := Loop.region_blk h hf
  simp only [List.length_append, List.length_singleton] at hsz
  rw [run_add hb hl (by omega) (by omega)]
  congr 3
  omega

/-! ## The loop -/

/-- The function's loop so far: it read `i` of the `N` bytes of the string
at `b`, `o`, and wrote the vector `w` to its block `B`, which has room for
three bytes for each byte of the string and a NUL. The local holds the
last byte read, which the next round does not look at. -/
structure Percent (par : Option Nat) (m : Mem) (b : Nat) (o : Int) (B N : Nat) (p : Ptr × Ptr)
    (M : Mem) (t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.Usize) : Prop where
  ptrs : p = (.obj b (o + (t.2.val : Int)), .obj B (t.1.val.length : Int))
  read : t.2.val ≤ N
  room : t.1.val.length ≤ 3 * t.2.val
  st : St (Filled par m 1 B (3 * N + 1) t.1.val) m.blocks.size [valS I8 none] M

theorem Percent.start {par : Option Nat} {m M : Mem} {b B N : Nat} {o : Int}
    (hS : St (Filled par m 1 B (3 * N + 1) []) m.blocks.size [rawS 1 1] M) :
    Percent par m b o B N (.obj b o, .obj B 0) M
      (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8, 0#usize) := by
  have h0 : (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8).val = [] := rfl
  have hS' : St (Filled par m 1 B (3 * N + 1) []) m.blocks.size [valS I8 none] M :=
    hS.raw_val I8 (j := 0) (Q := fun _ => True) rfl
  refine ⟨?_, Nat.zero_le _, Nat.zero_le _, hS'⟩
  rw [h0]
  show _ = (Ptr.obj b (o + ((0 : Nat) : Int)), Ptr.obj B ((0 : Nat) : Int))
  rw [Int.natCast_zero, Int.add_zero]

/-- The end of the function's body where it returns the string it made. -/
theorem St.left_vec {par : Option Nat} {m M : Mem} {n B : Nat} {fr : List Slot} {ps : List Ptr}
    {ctx : Ptr} {r : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {R : Ptr → Mem → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Prop}
    (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y) (hc : parentOf ctx = par)
    (hB0 : m.blocks.size + n ≤ B) (hB : IsCStr M (.obj B 0) y.slice)
    (h : ∀ M', Grown m M' ctx → IsCStr M' (.obj B 0) y.slice → R (.obj B 0) M' y) :
    Left ps R (.obj B 0) M r := by
  subst hps
  obtain ⟨M', hrun, hG, hK⟩ := hS.pop_grown hc
  exact ⟨y, hr, M', hrun, h M' hG (hK _ _ _ (by omega) hB)⟩

/-- The local, once its byte is not looked at again. -/
theorem St.unread {W : Mem → Prop} {k : Nat} {M : Mem} {v : Option I8}
    (hS : St W k [valS I8 v] M) : St W k [valS I8 none] M :=
  hS.raw_val I8 (j := 0) (Q := fun d => ∀ x, v = some x → CVal.decode d = .ok x) rfl

/-- After the loop: the vector it returns is what it wrote. -/
def Percent.Done (par : Option Nat) (m : Mem) (B N : Nat) (p : Ptr × Ptr) (M : Mem)
    (r : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ∃ w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8, r = .ok w ∧ p.2 = .obj B (w.val.length : Int) ∧
    w.val.length < 3 * N + 1 ∧
    St (Filled par m 1 B (3 * N + 1) w.val) m.blocks.size [valS I8 none] M

/-! ## The script

`sim_percent` gives the arguments and their hypotheses the names the
parts use. -/

set_option hygiene false in
/-- One round's end, where the byte `x` is written as three. -/
macro "sim_percent_digits " hex:ident : tactic =>
  `(tactic| focus (
    obtain ⟨i1, hi1, hiv⟩ := Equiv.usize_add (a := i) (b := 1#usize) (by omega)
    obtain ⟨q1, d1, hq1, hv1, hd1, hx1⟩ := Equiv.hex_high x $hex
    obtain ⟨q2, d2, hq2, hv2, hd2, hx2⟩ := Equiv.hex_low x $hex
    obtain ⟨w1, hp1, hw1⟩ := Equiv.fill_push w 37#u8 (by omega)
    have hl1 := congrArg List.length hw1
    obtain ⟨w2, hp2, hw2⟩ := Equiv.fill_push w1 (Equiv.Loop.cat ($hex).val (x.val / 16)) (by simp only [List.length_append, List.length_singleton] at hl1; omega)
    have hl2 := congrArg List.length hw2
    obtain ⟨w3, hp3, hw3⟩ := Equiv.fill_push w2 (Equiv.Loop.cat ($hex).val (x.val % 16)) (by simp only [List.length_append, List.length_singleton] at hl1 hl2; omega)
    have hl3 := congrArg List.length hw3
    simp only [List.length_append, List.length_singleton] at hl1 hl2 hl3
    refine Equiv.Sim.step (hS.next (by omega) 37#u8) ?_
    rw [← hw1]
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step_ex (hS.put rfl (by omega) 37#u8) (fun _ hS => ?_)
    rw [← hw1] at hS
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (hS.next (by omega) (Equiv.Loop.cat ($hex).val (x.val / 16))) ?_
    rw [← hw2]
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.lift_ok hq1 ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (Equiv.digit_add h_hex hS.old hv1 (Nat.div_lt_of_lt_mul x.bv.isLt)) ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (Equiv.digit_load h_hex hS.old (Nat.div_lt_of_lt_mul x.bv.isLt)) ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step_ex (hS.put rfl (by omega) _) (fun _ hS => ?_)
    rw [← hw2] at hS
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (hS.next (by omega) (Equiv.Loop.cat ($hex).val (x.val % 16))) ?_
    rw [← hw3]
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.lift_ok hq2 ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (Equiv.digit_add h_hex hS.old hv2 (Nat.mod_lt _ (by decide))) ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step (Equiv.digit_load h_hex hS.old (Nat.mod_lt _ (by decide))) ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step_ex (hS.put rfl (by omega) _) (fun _ hS => ?_)
    rw [← hw3] at hS
    refine Equiv.Sim.val ?_
    sim_port [hp1, hd1, hx1, hp2, hd2, hx2, hp3, hi1]
    sim_norm
    refine Equiv.Sim.step (Equiv.content_next h_url hS.old (by omega)) ?_
    exact Equiv.Sim.leaf (Equiv.Round.yield (w3, i1) rfl
      ⟨by simp only [hiv, hone, Equiv.roundVal], by simp only [hiv]; omega, by simp only [hiv]; omega, hS.unread⟩
      (by simp only [hiv]; omega))
  ))

set_option hygiene false in
/-- One round's end, where the byte `x` is copied. -/
macro "sim_percent_same" : tactic =>
  `(tactic| focus (
    obtain ⟨w1, hp1, hw1⟩ := Equiv.fill_push w x (by omega)
    obtain ⟨i1, hi1, hiv⟩ := Equiv.usize_add (a := i) (b := 1#usize) (by omega)
    have hl1 := congrArg List.length hw1
    simp only [List.length_append, List.length_singleton] at hl1
    refine Equiv.Sim.step (hS.next (by omega) x) ?_
    rw [← hw1]
    sim_norm
    refine Equiv.Sim.assoc ?_
    sim_line
    refine Equiv.Sim.assoc ?_
    refine Equiv.Sim.step_ex (hS.put rfl (by omega) x) (fun _ hS => ?_)
    rw [← hw1] at hS
    refine Equiv.Sim.val ?_
    sim_port [hp1, hi1]
    sim_norm
    refine Equiv.Sim.step (Equiv.content_next h_url hS.old (by omega)) ?_
    exact Equiv.Sim.leaf (Equiv.Round.yield (w1, i1) rfl
      ⟨by simp only [hiv, hone, Equiv.roundVal], by simp only [hiv]; omega, by simp only [hiv]; omega, hS.unread⟩
      (by simp only [hiv]; omega))
  ))

set_option hygiene false in
/-- The loop and what follows it, for the port's `ok` and `negate`; `t`
is the script for the test of the byte `x`, up to a round's end. -/
macro "sim_percent_loop " loop:ident k:term:max g:term:max " => " t:tacticSeq : tactic => do
  let eq := Lean.mkIdent (loop.getId ++ `eq_1)
  `(tactic| focus (
    have hn := Equiv.Loop.cnt_length_le s_url.val
    rw [← huv] at hS hn
    have hsm : u.val.length < 1048576 := Nat.lt_of_le_of_lt hn h_url_small
    refine Equiv.Sim.loop_end
      (rf := fun t => $loop $k t.1 $g u t.2)
      (Equiv.Percent (Equiv.parentOf talloc_ctx) m b o B u.val.length)
      (fun t => u.val.length - t.2.val)
      (Equiv.Percent.Done (Equiv.parentOf talloc_ctx) m B u.val.length)
      (Equiv.Percent.start hS) ?_ ?_
    · rintro _ M ⟨w, i⟩ ⟨rfl, hi, hw, hS⟩
      have hone : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
      simp only [] at hi hw hS ⊢
      refine Equiv.Sim.port ($eq _ _ _ _ _) ?_
      sim_port []
      refine Equiv.Sim.step (Equiv.Loop.walk_load h_url hS.old i.val (by omega)) ?_
      sim_lines
      sim_if Equiv.content_end_test huv hi
      · exact Equiv.Sim.leaf (Equiv.Round.done ⟨w, rfl, rfl, by omega, hS.unread⟩)
      have hlt : i.val < u.val.length := by
        rw [← Equiv.Loop.slice_len_val]
        exact hq
      sim_port [Equiv.content_at huv hlt]
      generalize Equiv.Loop.cat s_url.val i.val = x at hS ⊢
      refine Equiv.Sim.once ?_
      try simp only [Equiv.Loop.sofBool_bne0]
      sim_norm
      ($t)
    · rintro ⟨p1, p2⟩ M ⟨w, hw, rfl, hwl, hS⟩
      sim_norm
      refine Equiv.Sim.step_ex (hS.put rfl (by omega) 0#u8) (fun _ hS => ?_)
      refine Equiv.Sim.leaf ?_
      obtain ⟨hS, hB⟩ := hS.filled_str rfl
      exact hS.left_vec rfl hw rfl hB0 hB (fun _ hG hB => by
        first
        | exact ⟨hG, hB⟩
        | exact ⟨hG, hB, _, _, rfl, Nat.le_trans (Nat.le_add_right _ _) hB0⟩)
  ))

set_option hygiene false in
/-- The whole function: the theorems of its arguments, the two static
strings of the C side with the port's constants, and the port's functions
for the content of a C string, `strchr` and a byte of a C string. -/
macro "sim_percent " hu:ident su:ident " short " hsmall:ident " given " ok:ident sok:ident hok:ident
    " parent " ctx:ident hctx:ident " statics " hst:ident " mem " m:ident " guard " guard:ident
    " port " port:ident " loop " loop:ident " test " asis:ident " set " cset:ident set:ident
    " digits " chex:ident hex:ident " content " content:ident " find " find:ident
    " byte " byte:ident : tactic =>
  `(tactic| focus (
    rename' $hu => h_url, $su => s_url, $hsmall => h_url_small, $ok => ok, $sok => s_ok,
      $hok => h_ok, $ctx => talloc_ctx, $hctx => h_talloc_ctx, $m => m
    have h_ok1 : Equiv.IsCStr m $cset (Aeneas.Std.Array.to_slice $set) := by
      unfold $set
      static_region $hst
    have h_hex : Equiv.IsCStr m $chex (Aeneas.Std.Array.to_slice $hex) := by
      unfold $hex
      static_region $hst
    refine Equiv.Sim.equal ?_
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj h_url
    sim_unfold
    sim_begin
    replace hS := hS.kin rfl (Equiv.parentOf talloc_ctx)
    sim_norm
    refine Equiv.Sim.step (Equiv.Loop.run_strlen_rg h_url hS.old) ?_
    sim_norm
    have hsize := Equiv.triple_size (Nat.lt_of_le_of_lt (Equiv.Loop.cnt_length_le s_url.val) h_url_small)
    obtain ⟨B, M1, hrun, hBp, hB0, hS⟩ := hS.new_block rfl h_talloc_ctx rfl
      (size := Achates.UInt.ofNat 64 (Equiv.Loop.cnt s_url.val).length * Achates.SInt.toU 64 3 + Achates.SInt.toU 64 1)
      (by rw [hsize]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 3 (Nat.le_of_lt (Nat.lt_of_le_of_lt (Equiv.Loop.cnt_length_le s_url.val) h_url_small)))) (by decide))
    rw [hsize] at hS
    refine Equiv.Sim.step hrun ?_
    refine Equiv.Sim.step (Equiv.run_ta_dbg_set_loc hBp _) ?_
    simp only [show ∀ f, $guard f (.obj B 0) = pure (.obj B 0) from fun _ => rfl]
    sim_norm
    obtain ⟨u, hu, huv⟩ := Equiv.bstr0_ok s_url
    have hu' : $content s_url = .ok u := by
      rw [show @$content = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
      exact hu
    sim_port [$port:ident, hu']
    have hstr : ∀ s c, $find s c = .ok (Equiv.Loop.rstrchr s c) := by
      rw [show @$find = @rmpv_misc.clib.strchr by with_unfolding_all rfl]
      exact Equiv.port_strchr
    cases s_ok with
    | none =>
      obtain rfl : ok = .null := h_ok
      sim_steps
      sim_port []
      sim_percent_loop $loop none false =>
        sim_lines
        refine Equiv.Sim.step (Equiv.strchr_found h_ok1 hS.old x) ?_
        simp only [Equiv.Loop.cstrchr_bne, Equiv.Loop.sofBool_bne0]
        sim_port [$asis:ident, hstr, Aeneas.Std.core.option.Option.is_some, Equiv.Loop.rstrchr_isSome]
        generalize Equiv.Loop.cIn _ (Equiv.toU8 x) = d
        cases d
        · sim_steps
          sim_percent_digits $hex
        · sim_steps
          sim_percent_same
    | some k =>
      change Equiv.Region m ok (k.val ++ [⟨0⟩]) at h_ok
      obtain ⟨b1, o1, rfl⟩ := Equiv.region_obj h_ok
      refine Equiv.Sim.val ?_
      sim_norm
      refine Equiv.Sim.step (Equiv.str_add h_ok hS.old 0 rfl (Nat.zero_le _)) ?_
      sim_norm
      refine Equiv.Sim.step (Equiv.Loop.walk_load h_ok hS.old 0 (Nat.zero_le _)) ?_
      simp only [Equiv.tilde_test, Equiv.Loop.sofBool_bne0]
      have hcat : $byte k 0#usize = .ok (Equiv.Loop.cat k.val 0) := by
        rw [show @$byte = @rmpv_misc.clib.cstr_at by with_unfolding_all rfl]
        exact Equiv.Loop.cstr_at_eq _ _
      sim_port [hcat]
      refine Equiv.Sim.step_ex (hS.undefine rfl) (fun _ hS => ?_)
      generalize hgd : decide (Equiv.Loop.cat k.val 0 = 126#u8) = g
      cases g
      · sim_norm
        sim_percent_loop $loop (some k) false =>
          sim_lines
          refine Equiv.Sim.step (Equiv.strchr_found h_ok1 hS.old x) ?_
          simp only [Equiv.Loop.cstrchr_bne, Equiv.Loop.sofBool_bne0]
          sim_port [$asis:ident, hstr, Aeneas.Std.core.option.Option.is_some, Equiv.Loop.rstrchr_isSome]
          generalize Equiv.Loop.cIn _ (Equiv.toU8 x) = d
          cases d
          · sim_steps
            refine Equiv.Sim.step (Equiv.strchr_found h_ok hS.old x) ?_
            simp only [Equiv.Loop.cstrchr_bne]
            sim_port [hstr, Aeneas.Std.core.option.Option.is_some, Equiv.Loop.rstrchr_isSome]
            generalize Equiv.Loop.cIn _ (Equiv.toU8 x) = d
            cases d
            · sim_steps
              sim_percent_digits $hex
            · sim_steps
              sim_percent_same
          · sim_steps
            sim_percent_same
      · have hg := of_decide_eq_true hgd
        have hk1 : 1 ≤ k.val.length := by
          by_contra h
          rw [Equiv.Loop.cat_ge (by omega)] at hg
          exact absurd hg (by decide)
        have hkd : Aeneas.Std.core.slice.index.Slice.index
            (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) k { start := 1#usize } =
            .ok (k.drop 1#usize) := Equiv.index_from_ok k 1#usize hk1
        have h_rest := Equiv.Moved.region_tail h_ok (k := 1) (by decide) hk1 (t := (k.drop 1#usize).val) (by simp [Aeneas.Std.Slice.drop])
        sim_norm
        sim_percent_loop $loop (some k) true =>
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (Equiv.str_add (q := (1 : Achates.I32)) h_ok hS.old 1 (by decide) hk1) ?_
          sim_norm
          sim_lines
          rw [show (o1 + ((1 : Nat) : Int)) = o1 + 1 from rfl]
          refine Equiv.Sim.step (Equiv.strchr_found h_rest hS.old x) ?_
          simp only [Equiv.Loop.cstrchr_bne, Equiv.Loop.sofBool_bne0]
          sim_port [$asis:ident, hkd, hstr, Aeneas.Std.core.option.Option.is_none, Equiv.Loop.rstrchr_isNone, ite_true]
          generalize Equiv.Loop.cIn _ (Equiv.toU8 x) = d
          cases d
          · sim_steps
            sim_percent_same
          · sim_steps
            sim_percent_digits $hex
  ))

end Equiv
