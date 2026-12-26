import Equiv.SimEnds
import Equiv.EscapePort
import Equiv.Assert
import Equiv.ViewPos
import Equiv.LoopWalk
import Equiv.Keeps
import Equiv.MatchPort

/-!
# The width of a string on a terminal, and where to cut it

`term_disp_width` walks over a string and adds up how many cells each item
of it takes: an escape sequence none, a character one or two with all that
combines with it. Where the sum passes the caller's limit it stores a
pointer to the last item, through a pointer of the caller's, and stops.

The C side keeps what is left of the string in a local `struct bstr`, and
the pointer to the last item. The port keeps the slice that is left and the
item's position. `Rest` is what ties them: the local is a view of the
slice, and it ends where the string ends, so the length of what is left
says where it starts.
-/

namespace Equiv
open Achates

/-! ## What is left of the string -/

/-- The value `v` is a view of `s`, the end of the bytes at `.obj b o`, of
which there are `n`. -/
def Rest (m : Mem) (b : Nat) (o : Int) (n : Nat) (v : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Prop :=
  IsBstr m v s ∧ Agg.get Ptr v 0 = .ok (.obj b (o + (n : Int) - (s.val.length : Int))) ∧
    s.val.length ≤ n

theorem Rest.start {m : Mem} {b : Nat} {o : Int} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m v s) (hp : Agg.get Ptr v 0 = .ok (.obj b o)) : Rest m b o s.val.length v s :=
  ⟨h, ptr_eq hp (by omega), Nat.le_refl _⟩

/-- A step from what is left to an end of it. -/
theorem Rest.next {m : Mem} {b : Nat} {o : Int} {n : Nat} {v w : Agg}
    {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : Rest m b o n v s) (hw : IsBstr m w y)
    (hp : Agg.get Ptr w 0 =
      .ok (.obj b (o + (n : Int) - (s.val.length : Int) + s.val.length - y.val.length)))
    (hle : y.val.length ≤ s.val.length) : Rest m b o n w y :=
  ⟨hw, ptr_eq hp (by omega), Nat.le_trans hle h.2.2⟩

/-- What is left starts where the port counts from: at the length it
started with less the length left. -/
theorem Rest.pos {m : Mem} {b : Nat} {o : Int} {n : Nat} {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : Rest m b o n v s) {q : Nat}
    (hq : q + s.val.length = n) :
    Agg.get Ptr v 0 = .ok (.obj b (o + (q : Int))) := ptr_eq h.2.1 (by omega)

/-- The port's `total - rest.len`, as the place where the rest starts. -/
theorem left_pos {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : y.val.length ≤ s.val.length)
    {o : Int} :
    o + (((Aeneas.Std.UScalar.ofNatCore
      ((Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len y).val)
      (Loop.usize_sub_lt _ _) : Aeneas.Std.Usize).val : Nat) : Int) =
      o + (s.val.length : Int) - (y.val.length : Int) := by
  show o + (((Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len y).val : Nat) : Int) = _
  rw [Loop.slice_len_val, Loop.slice_len_val]
  omega

/-- The port's `total - rest.len` returns: where the rest starts. -/
theorem left_ok {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : y.val.length ≤ s.val.length) :
    ∃ e : Aeneas.Std.Usize, (Aeneas.Std.Slice.len s - Aeneas.Std.Slice.len y :
      Aeneas.Std.Result Aeneas.Std.Usize) = .ok e ∧ e.val + y.val.length = s.val.length := by
  have hs := Loop.slice_len_val s
  have hy := Loop.slice_len_val y
  refine ⟨_, Loop.usize_sub _ _ (by omega), ?_⟩
  show (Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len y).val + _ = _
  omega

/-- A count in C's `size_t` and in the port's `usize`, as an `int`. -/
theorem count_i32 {d : Aeneas.Std.Usize} {k : Nat} (h : d.val = k) :
    Aeneas.Std.UScalar.hcast .I32 d = i32 (UInt.toS 32 (UInt.ofNat 64 k)) := by
  subst h
  show (⟨d.bv.setWidth 32⟩ : Aeneas.Std.I32) = ⟨(BitVec.ofNat 64 d.bv.toNat).setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `if (s.len)`. -/
theorem len_ne_test {k : Nat} (h : k < 2 ^ 64) : (UInt.ofNat 64 k != 0) = true ↔ k ≠ 0 := by
  rw [uint64_eq_zero h]
  simp

/-- An `int` equality. -/
theorem i32_eq_test (a c : I32) : (a == c) = true ↔ i32 a = i32 c := by
  rw [beq_iff_eq, i32_eq_iff]

/-- A byte of a view against a character constant, by `>=` and `<=`. -/
theorem byte_ge_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    decide (UInt.toS 32 (Loop.cU8 x) ≥ c) = true ↔ x ≥ u := by
  rw [decide_eq_true_iff]
  show c.bv.toInt ≤ (x.bv.setWidth 32).toInt ↔ u.bv.toNat ≤ x.bv.toNat
  have hx : x.bv.toNat < 256 := x.bv.isLt
  have hu : u.bv.toNat < 256 := u.bv.isLt
  rw [h, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  omega

theorem byte_le_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    decide (UInt.toS 32 (Loop.cU8 x) ≤ c) = true ↔ x ≤ u := by
  rw [decide_eq_true_iff]
  show (x.bv.setWidth 32).toInt ≤ c.bv.toInt ↔ x.bv.toNat ≤ u.bv.toNat
  have hx : x.bv.toNat < 256 := x.bv.isLt
  have hu : u.bv.toNat < 256 := u.bv.isLt
  rw [h, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  omega

/-- The decoder's code for a sequence that is cut short. -/
theorem trunc_test (a : I32) :
    (a == SInt.ofInt 32 (-2)) = true ↔ i32 a = rmpv_misc.bstr.BSTR_DECODE_TRUNCATED_SEQUENCE := by
  rw [i32_eq_test]
  unfold rmpv_misc.bstr.BSTR_DECODE_TRUNCATED_SEQUENCE
  exact Iff.rfl

/-- C's `%` fails undefined or not at all. -/
theorem srem_undef {a b : I32} {e : Err} (h : SInt.rem a b = .error e) : Undefined e := by
  unfold SInt.rem at h
  split at h
  · cases h
    trivial
  · split at h
    · cases h
      trivial
    · cases h

/-- `a % 8` of C and of the port. -/
theorem i32_rem8 {a c : I32} (h : SInt.rem a 8 = .ok c) :
    (i32 a % 8#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) := by
  have h8 : SInt.toInt (8 : I32) = 8 := by decide
  unfold SInt.rem at h
  rw [h8, ite_eq_right (by decide), ite_eq_right (fun hx => absurd hx.2 (by decide))] at h
  cases h
  show Aeneas.Std.IScalar.rem _ _ = _
  unfold Aeneas.Std.IScalar.rem
  rw [ite_eq_left (show ((8#i32 : Aeneas.Std.I32).val != 0) = true by decide)]
  congr 1
  apply Aeneas.Std.IScalar.eq_of_val_eq
  show (BitVec.srem a.bv 8#32).toInt = (BitVec.ofInt 32 (Int.tmod a.bv.toInt 8)).toInt
  have h8' : (8#32 : BitVec 32).toInt = 8 := by decide
  have h0 := Int.tmod_lt_of_pos a.bv.toInt (show (0 : Int) < 8 by decide)
  have h1 := Int.lt_tmod_of_pos a.bv.toInt (show (0 : Int) < 8 by decide)
  rw [BitVec.toInt_srem, h8', BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## The port's callees leave no more than they are given -/

open Aeneas.Std in
theorem eatstart0_len {s y p : Aeneas.Std.Slice Aeneas.Std.U8} {r : Bool}
    (h : rmpv_misc.bstr.bstr_eatstart0 s p = .ok (r, y)) :
    y.val.length ≤ s.val.length ∧ (r = false → y = s) := by
  unfold rmpv_misc.bstr.bstr_eatstart0 at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  unfold rmpv_misc.bstr.bstr_eatstart at h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  cases t
  · cases Result.ok_injective h
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · simp only [if_true, lift, Aeneas.Std.bind_ok] at h
    obtain ⟨s1, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨cut_len_le hs, nofun⟩

open Aeneas.Std in
theorem decode_partial_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {r : Aeneas.Std.I32}
    (h : rmpv_misc.bstr.bstr_decode_partial_utf8 s = .ok (r, y)) (h0 : s.val.length ≠ 0) :
    y.val.length < s.val.length := by
  unfold rmpv_misc.bstr.bstr_decode_partial_utf8 at h
  simp only [core.slice.Slice.is_empty, lift, Aeneas.Std.bind_ok, decide_eq_true_eq] at h
  rw [ite_eq_right (show ¬ s.length = 0 from h0)] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨s1, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have h1 := index_from_len hs
    have h2 : (1#usize : Usize).val = 1 := rfl
    omega
  · obtain ⟨⟨res, pos⟩, hd, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have h1 : 1 ≤ pos.val := decode_sequence_pos hd
    have h2 := index_from_len hs
    omega

open Aeneas.Std in
/-- `bstr_cut(s, 1)` of a string drops a byte; of an empty one, nothing. -/
theorem cut_one_len {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_cut s 1#i32 = .ok y) : y.val.length = s.val.length - 1 := by
  have h1 : (1#i32 : Aeneas.Std.I32).val = 1 := rfl
  have h2 := cut_len_le h
  by_cases h0 : s.val.length = 0
  · omega
  · have := cut_len h (by rw [h1]; decide) (by rw [h1]; omega)
    omega

/-! ## A part of the C side that the port does in two steps -/

theorem Sim.both_two {α β γ δ ε : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {A : Aeneas.Std.Result δ} {B : δ → Aeneas.Std.Result ε} {T : δ → ε → Aeneas.Std.Result γ}
    (Q : β → Mem → δ × ε → Prop) {c : Nat → M β} {k : Nat → β → M α}
    (h : Sim (Ret Q) c m
      (Aeneas.Std.bind A fun x => Aeneas.Std.bind (B x) fun y => .ok (x, y)))
    (hk : ∀ a m' x y, Q a m' (x, y) → Sim P (fun f => k f a) m' (T x y)) :
    Sim P (fun f => c f >>= k f) m
      (Aeneas.Std.bind A fun x => Aeneas.Std.bind (B x) fun y => T x y) := by
  have he : (Aeneas.Std.bind A fun x => Aeneas.Std.bind (B x) fun y => T x y) =
      Aeneas.Std.bind (Aeneas.Std.bind A fun x => Aeneas.Std.bind (B x) fun y => .ok (x, y))
        fun z => T z.1 z.2 := by
    simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  rw [he]
  exact Sim.both h fun a m' y _ hQ => hk a m' y.1 y.2 hQ

/-- A checked sum of the port that C made too. -/
theorem Sim.port_add {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {c : Nat → M α} {k : Aeneas.Std.I32 → Aeneas.Std.Result γ} {a b d : I32}
    {x y : Aeneas.Std.I32} (h : SInt.add a b = .ok d) (hx : x = i32 a) (hy : y = i32 b)
    (hk : Sim P c m (k (i32 d))) : Sim P c m (Aeneas.Std.bind (x + y) k) := by
  rw [hx, hy, i32_add h, Aeneas.Std.bind_ok]
  exact hk

/-- `Sim.once` where nothing of the C side comes after the block. -/
theorem Sim.once_end {β γ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {init : β} {body : Nat → Unit → β → M (ForInStep β)}
    (h : Sim (fun x M' r => P (roundVal x) M' r) (fun f => body f () init) m r) :
    Sim P (fun f => forIn Once.mk init (body f)) m r :=
  Sim.tail (Sim.once (Sim.cut h fun _ _ hP => Sim.leaf hP))

/-- A scalar in a static object that the initial memory holds. -/
theorem static_val {α : Type} [CVal α] {m0 m : Mem} {b : Nat} {blk : Block} {x : α}
    (h0 : m0.blocks[b]? = some blk) (hx : Extends m0 m) (hl : blk.live = true)
    (hsz : CVal.size α ≤ blk.data.size) (hal : blk.align % CVal.align α = 0)
    (hv : CVal.decode (blk.data.extract 0 (0 + CVal.size α)) = .ok x) :
    (Mem.load α (.obj b 0)).run m = .ok (x, m) := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp h0).1
  have hb : m.blocks[b]? = some blk := by
    rw [← h0, Array.getElem?_eq_getElem hlt]
    exact hx.2 b hlt
  exact run_load hb hl (Int.le_refl _) (by omega) (Or.inr ⟨Nat.zero_mod _, hal⟩) hv

set_option hygiene false in
/-- `static_scalar h : c = r from init`: the static `int` at `c` holds the
port's constant `r` in every memory the static objects are ready in. -/
macro "static_scalar " h:ident " : " c:ident " = " r:ident &" from " i:ident : tactic =>
  `(tactic|
    have $h : ∀ M, Equiv.StaticsReady $i M →
        (Achates.Mem.load Achates.I32 $c).run M = .ok (⟨($r).bv⟩, M) := by
      clear * -
      as_aux_lemma =>
        rintro M ⟨m0, h0, hx⟩
        exact Equiv.static_val (Equiv.Eff.init (by eff_run) h0) hx rfl (by decide +kernel)
          (by decide +kernel) (by with_unfolding_all rfl))

/-! ## The test of the `assert` -/

section
variable {W : Mem → Prop} {m M : Mem} {k : Nat} {fr : List Slot} [Quiet W m]

/-- `s.start + s.len`, the end of the string `s` is the end of. -/
theorem St.add_len (hS : St W k fr M) {b : Nat} {o : Int} {n : Nat}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hr : Region m (.obj b (o + (n : Int) - (s.val.length : Int))) s.val) :
    (Ptr.add (.obj b (o + (n : Int) - (s.val.length : Int))) 1
      (UInt.toInt (UInt.ofNat 64 s.length))).run M = .ok (.obj b (o + (n : Int)), M) := by
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := hS.region hr
  cases he
  have e : UInt.toInt (UInt.ofNat 64 s.length) = (s.val.length : Int) :=
    congrArg Int.ofNat (uint64_toNat (length_lt s))
  rw [e, run_add hb hl (by omega) (by omega)]
  congr 3
  omega

/-- `p - q` for two pointers into one view of the caller's: the count of
bytes between them, unless C's `ptrdiff_t` cannot hold it. -/
theorem St.diff_or (hS : St W k fr M) {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) {i j : Nat} (hji : j ≤ i) (hi : i ≤ bs.length) :
    (∃ a m', (Ptr.diff (.obj b (o + (i : Int))) (.obj b (o + (j : Int))) 1).run M = .ok (a, m') ∧
      (a = SInt.ofInt 64 ((i - j : Nat) : Int) ∧ m' = M)) ∨
    ∃ e, (Ptr.diff (.obj b (o + (i : Int))) (.obj b (o + (j : Int))) 1).run M = .error e ∧
      Undefined e := by
  have h := Loop.run_diff_rg (Loop.region_drop hr j (by omega)) hS.old (i - j)
  rw [show o + (j : Int) + ((i - j : Nat) : Int) = o + (i : Int) by omega] at h
  split at h
  · exact Or.inr ⟨_, h, trivial⟩
  · exact Or.inl ⟨_, _, h, rfl, rfl⟩

/-- `p < q` for two places of one string. -/
theorem St.lt_in (hS : St W k fr M) {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) {i j : Nat} (h : i < j) :
    (Ptr.lt (.obj b (o + (i : Int))) (.obj b (o + (j : Int)))).run M = .ok (true, M) := by
  obtain ⟨blk, hb, hl, -⟩ := Loop.region_blk hr hS.old
  unfold Ptr.lt Ptr.cmp
  simp only [StateT.run_bind]
  rw [run_live (off := o + i) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o + j) hb hl]
  simp only [Equiv.except_bind_ok, StateT.run_pure, Equiv.except_pure]
  simp [h]
  rfl

end

/-! ## The store through the caller's pointer -/

/-- The state after a store of the pointer `.obj qb qo` through the
caller's `p`. -/
theorem St.wrote_ptr {m M : Mem} {n : Nat} {fr : List Slot} {p : Ptr} (qb : Nat) (qo : Int)
    (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n) (hp : PtrSlot m p) :
    ∃ M' mb, (Mem.store p (Ptr.obj qb qo)).run M = .ok ((), M') ∧
      St (Wrote m n [(p, 8)] mb) m.blocks.size fr M' ∧
      ∀ m', Unchanged mb m' → FieldIs m' p 0 Ptr (.obj qb qo) := by
  obtain ⟨b, o, rfl, hacc⟩ := hp
  obtain ⟨M', hrun, hS', hacc', hby, -⟩ :=
    hS.wrote_bytes hn hacc (CStr.size_encode_ptr (.obj qb qo))
  refine ⟨M', _, hrun, hS', fun m' hU => fieldIs_of_block
    (sameOld_of_unchanged hU b (accessOk_lt hacc')) ⟨.obj b o, ?_, ?_⟩⟩
  all_goals
    have hb := Array.getElem?_eq_getElem (accessOk_lt hacc')
    unfold AccessOk at hacc'
    rw [hb] at hacc'
    obtain ⟨hl, h0, hsz, -, hal⟩ := hacc'
  · have := run_add (es := 1) (i := 0) (off := o) hb hl (by omega) (by omega)
    rwa [Int.zero_mul, Int.add_zero] at this
  · refine run_load hb hl h0 hsz hal ?_
    simp only [bytesAt, blockOf_eq hb] at hby
    exact (congrArg CVal.decode hby).trans (CStr.decode_encode_obj qb qo)

/-! ## The scripts -/

set_option hygiene false in
/-- An `if` of C whose test the port makes inside a step that has more
after it: `h` says that the two tests agree, `hc` and `hq` how C's and the
port's came out. -/
macro "sim_test " h:term : tactic =>
  `(tactic| (
    sim_norm
    refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
    on_goal 1 =>
      have hq := ($h).mp hc
      simp only [hq, ite_true, decide_true, Aeneas.Std.bind_ok]
    on_goal 2 =>
      have hq := mt ($h).mpr hc
      simp only [hq, ite_false, decide_false, Bool.false_eq_true, Aeneas.Std.bind_ok]))

set_option hygiene false in
/-- `s = bstr_cut(s, 1)` of the local in slot 0, whose view `hr` says is
what is left (`Rest`): what is left then, `hr'`, and `hl` its length. `hc`
is the theorem of the cut with where its view ends. -/
macro "sim_drop_one " hr:ident &" cut " hc:ident &" to " hr':ident hl:ident : tactic =>
  `(tactic| (
    sim_line
    have hr_view := ($hr).1
    sim_call $hc
    clear hr_view
    rintro a M' y hy ⟨hU, ha, hab, hE⟩
    replace hS := hS.call hU
    obtain ⟨hva, hpa⟩ := hS.view_end ha hab hE ($hr).1 ($hr).2.1
    have $hr' := ($hr).next hva hpa (Equiv.cut_len_le hy)
    have $hl := Equiv.cut_one_len hy
    have ha_size := hva.1
    clear hU ha hab hE hva hpa hy
    sim_line))

set_option hygiene false in
/-- An item of so many columns is read, with less of the view left (`hr`,
`hl`): every other local is forgotten. `hp` says where the item starts. -/
macro "sim_item " hr:ident hl:ident hp:ident : tactic =>
  `(tactic| (
    replace hS :=
      (((hS.forget (j := 2) rfl).forget (j := 3) rfl).forget (j := 4) rfl).forget (j := 5) rfl
    first
      | exact Equiv.Sim.leaf ⟨_, rfl, _, _, _, rfl, rfl, hS, $hr, $hl, $hp⟩
      | exact ⟨_, rfl, _, _, _, rfl, rfl, hS, $hr, $hl, $hp⟩))

end Equiv
