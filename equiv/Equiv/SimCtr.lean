import Equiv.ByteOrder
import Equiv.Aes
import Equiv.Chain
import Equiv.SimAvio
import Equiv.SimTactic
import Equiv.MatchPort
import Equiv.CStrMoved
import Equiv.RingSteps

/-!
# A buffer xored with a counter mode's key stream

The template for a function that fills a local with the counter's blocks,
has them encrypted in place, and xors the caller's buffer with them, a
block of the local at a time. The local is the one block the function
makes; its frame is what `UnchangedIn` says of the local and the buffer, so
that what holds of the caller's records holds past each write.
-/

namespace Equiv
section
open Aeneas.Std Aeneas.Std.Result

/-! ## The port's numbers, a byte at a time -/

/-- A sum within a slice. -/
theorem usize_add_in {α : Type} (s : Slice α) {a b : Usize} (h : a.val + b.val ≤ s.length) :
    ∃ c : Usize, (a + b : Result Usize) = .ok c ∧ c.val = a.val + b.val := by
  have h1 := s.property
  obtain ⟨c, hc, hv⟩ := spec_exists (UScalar.add_spec (x := a) (y := b) (by
    have : s.length = s.val.length := by simp
    scalar_tac))
  exact ⟨c, hc, hv⟩

/-- The port's loop that reads a number from its highest byte down. -/
theorem read_be {f : Slice U8 → Usize → U64 → Usize → Result U64}
    (hf : ∀ p at' v i, f p at' v i = if i < 8#usize then do
        let i1 ← v <<< 8#i32
        let i2 ← at' + i
        let i3 ← Slice.index_usize p i2
        let i4 ← lift (UScalar.cast .U64 i3)
        let v1 ← lift (i1 ||| i4)
        let i5 ← i + 1#usize
        f p at' v1 i5
      else ok v) (p : Slice U8) (at' : Usize) (h : at'.val + 8 ≤ p.length) :
    f p at' 0#u64 0#usize = .ok ⟨beNum 0 ((p.val.drop at'.val).take 8)⟩ := by
  have key : ∀ (n : Nat) (v : BitVec 64) (i : Usize), i.val + n = 8 →
      f p at' ⟨v⟩ i = .ok ⟨beNum v (((p.val.drop at'.val).drop i.val).take n)⟩ := by
    intro n
    induction n with
    | zero =>
      intro v i hi
      rw [hf, if_neg (by scalar_tac)]
      simp [beNum]
    | succ n ih =>
      intro v i hi
      have hl : p.val.length = p.length := by simp
      rw [hf, if_pos (by scalar_tac)]
      obtain ⟨j, hj, hjv⟩ := usize_add_in p (a := at') (b := i) (by omega)
      obtain ⟨i', hi', hiv⟩ := usize_add_in p (a := i) (b := 1#usize) (by scalar_tac)
      have hlt : j.val < p.val.length := by omega
      have hx : Slice.index_usize p j = .ok p.val[j.val] := by
        unfold Slice.index_usize
        simp [hlt]
      have hs : ((⟨v⟩ : U64) <<< 8#i32 : Result U64) = .ok ⟨v <<< 8⟩ := by rfl
      simp only [hs, bind_ok, hj, hx, hi', lift]
      have hv : ((⟨v <<< 8⟩ : U64) ||| UScalar.cast .U64 p.val[j.val]) =
          ⟨v <<< 8 ||| (p.val[j.val]).bv.setWidth 64⟩ := rfl
      rw [hv]
      have hiv' : i'.val = i.val + 1 := hiv
      refine (ih _ i' (by omega)).trans ?_
      have hd : ((p.val.drop at'.val).drop i.val) =
          p.val[j.val] :: ((p.val.drop at'.val).drop i'.val) := by
        rw [List.drop_drop, List.drop_drop, hiv', ← Nat.add_assoc]
        rw [← hjv]
        exact List.drop_eq_getElem_cons hlt
      rw [hd, List.take_succ_cons]
      rfl
  have h1 := key 8 0 0#usize rfl
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at h1
  exact h1

/-- The port's loop that writes a number from its highest byte down. -/
theorem write_be {f : Slice U8 → Usize → U64 → Usize → Result (Slice U8)}
    (hf : ∀ p at' v i, f p at' v i = if i < 8#usize then do
        let i1 ← 8#usize * i
        let i2 ← 56#usize - i1
        let i3 ← v >>> i2
        let i4 ← at' + i
        let i5 ← lift (UScalar.cast .U8 i3)
        let s ← Slice.update p i4 i5
        let i6 ← i + 1#usize
        f s at' v i6
      else ok p) (p : Slice U8) (at' : Usize) (v : U64) (h : at'.val + 8 ≤ p.length) :
    ∃ q, f p at' v 0#usize = .ok q ∧ q.length = p.length ∧
      q.val.take (at'.val + 8) = p.val.take at'.val ++ beBytes v.bv := by
  have key : ∀ (n : Nat) (i : Usize) (p : Slice U8), i.val + n = 8 → at'.val + 8 ≤ p.length →
      ∃ q, f p at' v i = .ok q ∧ q.length = p.length ∧
        q.val.take (at'.val + 8) = p.val.take (at'.val + i.val) ++ (beBytes v.bv).drop i.val := by
    intro n
    induction n with
    | zero =>
      intro i p hi h
      rw [hf, if_neg (by scalar_tac)]
      refine ⟨p, rfl, rfl, ?_⟩
      have : i.val = 8 := by omega
      rw [this]
      simp [beBytes]
    | succ n ih =>
      intro i p hi h
      have hl : p.val.length = p.length := by simp
      rw [hf, if_pos (by scalar_tac)]
      obtain ⟨j, hj, hjv⟩ := usize_add_in p (a := at') (b := i) (by omega)
      obtain ⟨i', hi', hiv⟩ := usize_add_in p (a := i) (b := 1#usize) (by scalar_tac)
      have hlt : j.val < p.val.length := by omega
      have hiv' : i'.val = i.val + 1 := hiv
      have hm : ∃ i1 : Usize, (8#usize * i : Result Usize) = .ok i1 ∧ i1.val = 8 * i.val :=
        spec_exists (UScalar.mul_spec (x := 8#usize) (y := i) (by scalar_tac))
      obtain ⟨i1, h1, h1v⟩ := hm
      have hm : ∃ i2 : Usize, (56#usize - i1 : Result Usize) = .ok i2 ∧ i2.val = 56 - 8 * i.val := by
        obtain ⟨z, hz, hz'⟩ := spec_exists (UScalar.sub_spec (x := 56#usize) (y := i1) (by scalar_tac))
        exact ⟨z, hz, by scalar_tac⟩
      obtain ⟨i2, h2, h2v⟩ := hm
      have hs : (v >>> i2 : Result U64) = .ok ⟨v.bv >>> (56 - 8 * i.val)⟩ := by
        rw [← h2v]
        show UScalar.shiftRight v i2.val = _
        unfold UScalar.shiftRight
        rw [if_pos (by scalar_tac)]
        rfl
      have hu : ∀ x : U8, Slice.update p j x = .ok (p.set j x) := by
        intro x
        unfold Slice.update
        simp [hlt]
        rfl
      simp only [h1, h2, hs, bind_ok, hj, hu, hi', lift]
      obtain ⟨q, hq, hql, hqv⟩ := ih i' (p.set j (UScalar.cast .U8 (⟨v.bv >>> (56 - 8 * i.val)⟩ : U64)))
        (by omega) (by simpa using h)
      refine ⟨q, hq, by simpa using hql, hqv.trans ?_⟩
      have hb : (beBytes v.bv).drop i.val =
          UScalar.cast .U8 (⟨v.bv >>> (56 - 8 * i.val)⟩ : U64) :: (beBytes v.bv).drop i'.val := by
        rw [hiv']
        have : i.val < 8 := by omega
        generalize i.val = k at this
        interval_cases k <;> rfl
      rw [hb, hiv', ← Nat.add_assoc, ← hjv]
      simp only [Slice.set_val_eq]
      rw [List.take_succ_eq_append_getElem (by simpa using hlt), List.take_set_of_le (Nat.le_refl _)]
      simp
  simpa using key 8 0#usize p rfl h

end

/-! ## A function's one local -/

section
open Achates

variable {m M : Mem} {n al : Nat}

/-- The memory once the local is made. -/
def withLocal (m : Mem) (n al : Nat) : Mem :=
  { m with blocks := m.blocks.push { data := .replicate n .undef, align := al, kind := .stack } }

theorem run_alloca_local (h : n < Mem.allocLimit) :
    (Mem.alloca n al).run m = .ok (.obj m.blocks.size 0, withLocal m n al) := s_alloca n al m h

theorem run_undefine_local :
    (Mem.undefine (.obj m.blocks.size 0) n).run (withLocal m n al) = .ok ((), withLocal m n al) :=
  run_undefine_new m n al

theorem withLocal_old {i : Nat} (hi : i < m.blocks.size) :
    (withLocal m n al).blocks[i]? = m.blocks[i]? := push_get_lt m _ hi

theorem withLocal_access : AccessOk (withLocal m n al) m.blocks.size 0 n 1 true :=
  (accessOk_push_new m _ 0 n 1 true).mpr ⟨rfl, le_refl _, by simp, fun _ => rfl, .inl (le_refl _)⟩

/-- Part of a block that may be written. -/
theorem accessOk_part {b : Nat} (h : AccessOk M b 0 n 1 true) {o : Int} {k : Nat} (h0 : 0 ≤ o)
    (hk : o + k ≤ n) : AccessOk M b o k 1 true := by
  unfold AccessOk at h ⊢
  split at h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h0, by omega, h4, .inl (le_refl _)⟩
  · exact h.elim

/-- No bytes, at the start of a block. -/
theorem region_none {b : Nat} (h : AccessOk M b 0 n 1 true) : Region M (.obj b 0) [] := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    exact ⟨b, 0, blk, rfl, hb, h.1, le_refl _, by simp, fun i hi => absurd hi (by simp)⟩
  · exact h.elim

/-- Bytes stored right after those known. -/
theorem region_wr_past {b : Nat} {cs ds : List Aeneas.Std.U8} (h : Region M (.obj b 0) cs) {o : Int}
    (ho : o = cs.length) (ha : AccessOk M b o ds.length 1 true) :
    Region (wr M b o (ds.map byte).toArray) (.obj b 0) (cs ++ ds) := by
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  unfold AccessOk at ha
  rw [hb] at ha
  obtain ⟨-, h1, h2, -⟩ := ha
  subst ho
  refine ⟨b, 0, { blk with data := write blk.data cs.length (ds.map byte).toArray }, rfl, ?_, hl,
    le_refl _, ?_, fun i hi => ?_⟩
  · rw [wr_getElem?, if_pos ⟨h1, rfl⟩, hb]
    rfl
  · simp only [Loop.size_write, List.length_append]
    push_cast
    omega
  · rw [List.length_append] at hi
    simp only [Int.toNat_zero, Nat.zero_add] at hd ⊢
    rw [Loop.write_get]
    by_cases hc : cs.length ≤ i
    · rw [if_pos (by simp only [List.size_toArray, List.length_map]; omega)]
      rw [List.getElem_append_right hc]
      simp only [List.getElem?_toArray, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [if_neg (by omega), hd i (by omega), List.getElem_append_left (by omega)]

/-- An address in a block that may be written. -/
theorem run_add_part {b : Nat} (h : AccessOk M b 0 n 1 true) {i : Int} (h0 : 0 ≤ i) (hn : i ≤ n) :
    (Ptr.add (.obj b 0) 1 i).run M = .ok (.obj b i, M) := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    rw [run_add hb h.1 (by omega) (by have := h.2.2.1; omega)]
    simp
  · exact h.elim

/-- Bytes stored right after those known of the local, from a memory where
nothing else has changed since `M0`. -/
theorem run_store_after {M0 : Mem} {b : Nat} {cs ds : List Aeneas.Std.U8} {bs : Array MByte} {o : Int}
    (h : AccessOk M0 b 0 n 1 true) (hu : UnchangedIn M0 M [(.obj b 0, n)]) (hr : Region M (.obj b 0) cs)
    (ho : o = cs.length) (hb : bs = (ds.map byte).toArray) (hn : cs.length + ds.length ≤ n) :
    ∃ M', (Mem.storeBytes (.obj b o) bs 1).run M = .ok ((), M') ∧ UnchangedIn M0 M' [(.obj b 0, n)] ∧
      Region M' (.obj b 0) (cs ++ ds) := by
  have hs : bs.size = ds.length := by rw [hb]; simp
  have ha : AccessOk M b o bs.size 1 true :=
    accessOk_part (accessOk_past hu h) (by omega) (by omega)
  refine ⟨wr M b o bs, by rw [run_storeBytes_if, if_pos ha],
    unchangedIn_wr hu (List.mem_singleton.mpr rfl) (by omega) (by omega), ?_⟩
  rw [hs] at ha
  rw [hb]
  exact region_wr_past hr ho ha

/-- A call that may write the first bytes of a buffer, as one that may
write it all. -/
theorem unchangedIn_widen {b k n' : Nat} {o : Int} (hu : UnchangedIn m M [(.obj b o, k)]) (h : k ≤ n') :
    UnchangedIn m M [(.obj b o, n')] := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨h1, fun i hi => ?_, h3⟩
  obtain ⟨blk', hb, he, hs, hd⟩ := h2 i hi
  refine ⟨blk', hb, he, hs, fun j hj => hd j fun r hr => ?_⟩
  rw [List.mem_singleton.mp hr]
  have := hj _ (List.mem_singleton.mpr rfl)
  simp only [ApartAt] at this ⊢
  omega

/-- The end of the local: nothing but `rs` has changed for the caller, and
its bytes are as the function left them. -/
theorem local_end {rs : List (Ptr × Nat)}
    (hu : UnchangedIn (withLocal m n al) M ((.obj m.blocks.size 0, n) :: rs)) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0]).run M = .ok ((), M') ∧ UnchangedIn m M' rs ∧
      ∀ b o bs, b < m.blocks.size → Region M (.obj b o) bs → Region M' (.obj b o) bs := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hsz : (withLocal m n al).blocks.size = m.blocks.size + 1 := by simp [withLocal]
  refine ⟨_, s_popFrame _ _, ⟨?_, fun i hi => ?_, fun i hi hle => ?_⟩, fun b o bs hb h => ?_⟩
  · simp only [List.foldl, Array.size_modify]
    omega
  · obtain ⟨blk', hb, he, hs, hd⟩ := h2 i (by omega)
    have hblk : (withLocal m n al).blocks[i]'(by omega) = m.blocks[i] := by
      have := withLocal_old (n := n) (al := al) hi
      rwa [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hi, Option.some.injEq]
        at this
    rw [hblk] at he hs hd
    refine ⟨blk', ?_, he, hs, fun j hj => hd j fun r hr => ?_⟩
    · simp only [List.foldl, Array.getElem?_modify]
      rw [if_neg (by omega)]
      exact hb
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (by omega)
      · exact hj r hr
  · simp only [List.foldl, Array.size_modify] at hi
    simp only [List.foldl, Array.getElem_modify]
    split
    · rfl
    · exact h3 i hi (by omega)
  · obtain ⟨_, _, blk, he, hblk, rest⟩ := h
    cases he
    refine ⟨b, o, blk, rfl, ?_, rest⟩
    simp only [List.foldl, Array.getElem?_modify]
    rw [if_neg (by omega)]
    exact hblk

end

/-! ## The numbers of the two sides -/

section
open Achates

theorem sdiv16 {a c : I32} (h : SInt.div a 16 = .ok c) (h0 : 0 ≤ SInt.toInt a) :
    SInt.toInt c = SInt.toInt a / 16 ∧
      (i32 a / 16#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 c) := by
  have h1 := sdiv32_ok h
  have h16 : SInt.toInt (16 : I32) = 16 := by decide
  rw [show c.toInt = SInt.toInt c from rfl, show (16 : I32).toInt = 16 from h16,
    show a.toInt = SInt.toInt a from rfl, Int.tdiv_eq_ediv_of_nonneg h0] at h1
  refine ⟨h1, ?_⟩
  obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.I32.div_spec (x := i32 a) (y := 16#i32) (by decide)
    (by simp))
  rw [hz]
  congr 1
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [hv]
  show _ = SInt.toInt c
  rw [h1]
  show Int.tdiv (SInt.toInt a) 16 = _
  rw [Int.tdiv_eq_ediv_of_nonneg h0]

/-- The port rounds up with `+ 15` where C has `+ 16 - 1`. -/
theorem i32_add_15 {a c : I32} (h0 : 0 ≤ SInt.toInt a) (h1 : SInt.toInt a ≤ 4096)
    (h : SInt.toInt c = SInt.toInt a + 15) :
    (Equiv.i32 a + 15#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (Equiv.i32 c) := by
  replace h0 : 0 ≤ (Equiv.i32 a).val := h0
  replace h1 : (Equiv.i32 a).val ≤ 4096 := h1
  replace h : (Equiv.i32 c).val = (Equiv.i32 a).val + 15 := h
  obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.I32.add_spec (x := Equiv.i32 a) (y := 15#i32)
    (by scalar_tac) (by scalar_tac))
  rw [hz]
  congr 1
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [hv, h]
  rfl

theorem sdiv_undef {w : Nat} {a b : Achates.SInt w} (e : Achates.Err)
    (h : Achates.SInt.div a b = .error e) : Undefined e := by
  unfold Achates.SInt.div at h
  split at h
  · cases h
    exact trivial
  · exact checked_undef h

/-- The carry of a counter's low half into its high half. -/
theorem ctr_carry (x y : Achates.U64) :
    (if Equiv.u64 x < Equiv.u64 y then .ok 1#u64 else .ok 0#u64 : Aeneas.Std.Result Aeneas.Std.U64) =
      .ok (Equiv.u64 (Achates.SInt.toU 64 (Achates.SInt.ofBool 32 (decide (x < y))))) := by
  by_cases h : x < y
  · rw [if_pos (show Equiv.u64 x < Equiv.u64 y from h), decide_eq_true h]
    rfl
  · rw [if_neg (show ¬ Equiv.u64 x < Equiv.u64 y from h), decide_eq_false h]
    rfl

/-- An `int` that is not negative, as the port's `usize`. -/
theorem usize_of_int {i : I32} (h : 0 ≤ SInt.toInt i) :
    (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i)).val = (SInt.toInt i).toNat := by
  rw [Loop.hcast_usize (Equiv.i32 i) h, Aeneas.Std.UScalar.ofNatCore_val_eq]
  rfl

/-- `av_bswap64`, whatever file of the C side it is in. -/
theorem Sim.bswap64 {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {c : Nat → M U64} {k : Nat → U64 → M α} (x : U64)
    (hc : ∀ f, c f = Equiv.bswap64 x) (hk : Sim P (fun f => k f ⟨swap64 x.bv⟩) m r) :
    Sim P (fun f => c f >>= k f) m r := by
  rw [show c = fun _ => Equiv.bswap64 x from funext hc]
  exact Sim.step (run_bswap64 x m) hk

/-- The block a sum is taken in. -/
theorem add_block {m m' : Mem} {p q : Ptr} {es : Nat} {i : Int} (h : (Ptr.add p es i).run m = .ok (q, m')) :
    ∃ b o, p = .obj b o ∧ b < m.blocks.size := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  refine ⟨b, off, rfl, ?_⟩
  unfold AddOk at hok
  split at hok
  · rename_i blk hb
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact hok.elim

theorem add_withLocal {m : Mem} {n al : Nat} {p q : Ptr} {es : Nat} {i : Int}
    (h : (Ptr.add p es i).run m = .ok (q, m)) :
    (Ptr.add p es i).run (withLocal m n al) = .ok (q, withLocal m n al) := by
  obtain ⟨b, off, rfl, hb⟩ := add_block h
  rw [run_add_local (withLocal_old hb), h]
  rfl

theorem fieldIs_withLocal {α : Type} [CVal α] {m : Mem} {n al : Nat} {p : Ptr} {o : Int} {x : α}
    (h : FieldIs m p o α x) : FieldIs (withLocal m n al) p o α x := by
  obtain ⟨q, hq, hl⟩ := h
  refine ⟨q, add_withLocal hq, ?_⟩
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  obtain ⟨_, _, he, hb⟩ := add_block hq
  cases he
  rw [run_load_local (withLocal_old hb), hl]
  rfl

/-- Eight bytes of the IV, read from the lowest up and turned round. -/
theorem rb64_iv {x : Aeneas.Std.Array Aeneas.Std.U8 16#usize} (k : Nat) (h : k + 8 ≤ 16) :
    swap64 (leNum ((x.val.drop k).take 8)) = beNum 0 ((x.val.drop k).take 8) := by
  have hl : ((x.val.drop k).take 8).length = 8 := by
    have : x.val.length = 16 := x.property
    simp [this]; omega
  match (x.val.drop k).take 8, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact swap64_leNum b0 b1 b2 b3 b4 b5 b6 b7

theorem div_16 (x : U64) : UInt.div x (SInt.toU 64 (16 : I32)) = .ok ⟨x.bv / 16#64⟩ := by
  unfold UInt.div
  rw [if_neg (by decide), show SInt.toU 64 (16 : I32) = ⟨16#64⟩ from by decide]
  refine congrArg (fun b => Except.ok (UInt.mk b)) (BitVec.eq_of_toNat_eq ?_)
  have := x.bv.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this)

theorem rem_16 (x : U64) : UInt.rem x (SInt.toU 64 (16 : I32)) = .ok ⟨x.bv % 16#64⟩ := by
  unfold UInt.rem
  rw [if_neg (by decide), show SInt.toU 64 (16 : I32) = ⟨16#64⟩ from by decide]
  refine congrArg (fun b => Except.ok (UInt.mk b)) (BitVec.eq_of_toNat_eq ?_)
  have := x.bv.isLt
  rw [BitVec.toNat_ofNat, BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) this)

theorem port_div_16 (x : Aeneas.Std.U64) :
    (x / 16#u64 : Aeneas.Std.Result Aeneas.Std.U64) = .ok ⟨x.bv / 16#64⟩ := by
  show Aeneas.Std.UScalar.div x _ = _
  unfold Aeneas.Std.UScalar.div
  rw [if_pos (by decide)]
  rfl

theorem port_rem_16 (x : Aeneas.Std.U64) :
    (x % 16#u64 : Aeneas.Std.Result Aeneas.Std.U64) = .ok ⟨x.bv % 16#64⟩ := by
  show Aeneas.Std.UScalar.rem x _ = _
  unfold Aeneas.Std.UScalar.rem
  rw [if_pos (by decide)]
  rfl

/-- `while (n > 0)`: C leaves the loop on the negated test. -/
theorem not_pos_test (n : I32) : (!decide (n > 0)) = true ↔ ¬ Equiv.i32 n > 0#i32 := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- `vec![0; n]`: its length. -/
theorem from_elem_len (x : Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∃ v, Aeneas.Std.alloc.vec.from_elem Aeneas.Std.core.clone.CloneU8 x n = .ok v ∧
      v.slice.length = n.val := by
  obtain ⟨v, hv, h1, -⟩ := spec_exists
    (Aeneas.Std.alloc.vec.from_elem_spec Aeneas.Std.core.clone.CloneU8 x n rfl)
  refine ⟨v, hv, ?_⟩
  have h2 : v.slice.val.length = n.val := (congrArg List.length h1).trans List.length_replicate
  exact h2

theorem ctr_offset (pos : BitVec 64) :
    0 ≤ SInt.toInt (UInt.toS 32 (⟨pos % 16#64⟩ : U64)) ∧ SInt.toInt (UInt.toS 32 (⟨pos % 16#64⟩ : U64)) < 16 := by
  have h : (pos % 16#64).toNat < 16 := by
    rw [BitVec.toNat_umod]
    exact Nat.mod_lt _ (by decide)
  show 0 ≤ ((pos % 16#64).setWidth 32).toInt ∧ ((pos % 16#64).setWidth 32).toInt < 16
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_setWidth]; omega), BitVec.toNat_setWidth]
  omega

/-- What holds at the head of the loop over the blocks of the local: where
the C side's pointer is in the port's buffer, and that what is left is in
its first `L` bytes, the only ones the C buffer is known to hold. The
others are those of `d0`, the port's buffer at the start. -/
structure CtrInv (m1 : Mem) (k b : Nat) (o : Int) (L : Nat) (d0 : List Aeneas.Std.U8) (dv : Ptr) (lv : I32)
    (off : I32) (M : Mem) (data : Aeneas.Std.Slice Aeneas.Std.U8)
    (ks : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (at' : Aeneas.Std.Usize) : Prop where
  ptr : dv = .obj b (o + at'.val)
  at_le : at'.val ≤ L
  left : at'.val + SInt.toInt lv ≤ L
  off0 : 0 ≤ SInt.toInt off
  off1 : SInt.toInt off < 16
  ks : ks.slice.length = 4096
  len : data.length = d0.length
  mem : UnchangedIn m1 M [(.obj k 0, 4096), (.obj b o, L)]
  bytes : Region M (.obj b o) (data.val.take L)
  rest : data.val.drop L = d0.drop L


/-! ## The two loops of a round -/

variable {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {M : Mem}

/-- The local filled with the counter's blocks: `n` of them, each the high
half and the low half of the counter from the highest byte down. -/
theorem Sim.ctr_blocks {hi lo ix : U64} {n : I32} {kb : Nat}
    {swap : Nat → U64 → Achates.M U64} (h_swap : ∀ f x, swap f x = Equiv.bswap64 x)
    {wb : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.U64 →
      Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)}
    (h_wb : ∀ (p : Aeneas.Std.Slice Aeneas.Std.U8) at' v, at'.val + 8 ≤ p.length →
      ∃ q, wb p at' v = .ok q ∧ q.length = p.length ∧
        q.val.take (at'.val + 8) = p.val.take at'.val ++ beBytes v.bv)
    {loop : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U64 → Aeneas.Std.U64 → Aeneas.Std.U64 →
      Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)}
    (h_loop : ∀ ks high low index blocks i, loop ks high low index blocks i =
      if i < blocks then do
        let i1 ← Aeneas.Std.lift (Aeneas.Std.core.num.U64.wrapping_add low index)
        let i2 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .U64 i)
        let l ← Aeneas.Std.lift (Aeneas.Std.core.num.U64.wrapping_add i1 i2)
        let carry ← if l < low then .ok 1#u64 else .ok 0#u64
        let i3 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i)
        let i4 ← i3 * 16#usize
        let i5 ← Aeneas.Std.lift (Aeneas.Std.core.num.U64.wrapping_add high carry)
        let ks1 ← wb ks i4 i5
        let i6 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i)
        let i7 ← i6 * 16#usize
        let i8 ← i7 + 8#usize
        let ks2 ← wb ks1 i8 l
        let i9 ← i + 1#i32
        loop ks2 high low index blocks i9
      else .ok ks)
    {ks : Aeneas.Std.Slice Aeneas.Std.U8} (h_ks : ks.length = 4096)
    (h_n : 16 * SInt.toInt n ≤ 4096) (h_n0 : 0 ≤ SInt.toInt n)
    (h_room : AccessOk M kb 0 4096 1 true)
    {k : Nat → I32 → Achates.M α} {rk : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hk : ∀ i M' (y : Aeneas.Std.Slice Aeneas.Std.U8), y.length = 4096 →
      UnchangedIn M M' [(.obj kb 0, 4096)] →
      Region M' (.obj kb 0) (y.val.take (16 * (SInt.toInt n).toNat)) →
      Sim P (fun f => k f i) M' (rk y)) :
    Sim P (fun f => (forIn (Fuel.mk f) (0 : I32) fun _ i =>
        if (!decide (i < n)) = true then pure (ForInStep.done i) else do
          forIn Once.mk PUnit.unit fun _ _ => do
            let t1 ← liftM (SInt.mul i 16)
            let t2 ← Ptr.add (.obj kb 0) 1 (SInt.toInt t1)
            let t3 ← swap f (hi + SInt.toU 64 (SInt.ofBool 32 (decide (lo + ix + SInt.toU 64 i < lo))))
            Mem.storeBytes t2 (CVal.encode t3)
            let t4 ← liftM (SInt.mul i 16)
            let t5 ← liftM (SInt.add t4 8)
            let t6 ← Ptr.add (.obj kb 0) 1 (SInt.toInt t5)
            let t7 ← swap f (lo + ix + SInt.toU 64 i)
            Mem.storeBytes t6 (CVal.encode t7)
            pure (ForInStep.yield PUnit.unit)
          let t8 ← liftM (SInt.add i 1)
          pure (ForInStep.yield t8)) >>= k f) M
      (Aeneas.Std.bind (loop ks (Equiv.u64 hi) (Equiv.u64 lo) (Equiv.u64 ix) (Equiv.i32 n) 0#i32) rk) := by
  refine Sim.loop_both (rf := fun (s : Aeneas.Std.Slice Aeneas.Std.U8 × I32) =>
      loop s.1 (Equiv.u64 hi) (Equiv.u64 lo) (Equiv.u64 ix) (Equiv.i32 n) (Equiv.i32 s.2))
    (s := (ks, (0 : I32)))
    (fun i M' s => i = s.2 ∧ s.1.length = 4096 ∧ 0 ≤ SInt.toInt i ∧ SInt.toInt i ≤ SInt.toInt n ∧
      UnchangedIn M M' [(.obj kb 0, 4096)] ∧
      Region M' (.obj kb 0) (s.1.val.take (16 * (SInt.toInt i).toNat)))
    (fun s => (SInt.toInt n - SInt.toInt s.2).toNat)
    (fun _ M' y => y.length = 4096 ∧ UnchangedIn M M' [(.obj kb 0, 4096)] ∧
      Region M' (.obj kb 0) (y.val.take (16 * (SInt.toInt n).toNat)))
    ⟨rfl, h_ks, le_refl _, h_n0, unchangedIn_refl _ _, region_none h_room⟩ ?_
    fun i M' y _ h => hk i M' y h.1 h.2.1 h.2.2
  rintro i M' ⟨ks', _⟩ ⟨rfl, h_len, h_i0, h_in, h_u, h_reg⟩
  simp only at *
  rw [h_loop]
  refine Sim.ite_flip (i32_not_lt_test i n) (fun _ hq => ?_) (fun _ hq => ?_)
  · have : SInt.toInt i = SInt.toInt n := by
      have hq' : ¬ SInt.toInt i < SInt.toInt n := hq
      omega
    rw [this] at h_reg
    exact Sim.leaf ⟨ks', rfl, h_len, h_u, h_reg⟩
  replace hq : SInt.toInt i < SInt.toInt n := hq
  refine Sim.once ?_
  have h_16 : SInt.toInt (16 : I32) = 16 := by decide
  have h_8 : SInt.toInt (8 : I32) = 8 := by decide
  have h_mul : ∀ {t : I32}, SInt.mul i 16 = .ok t → SInt.toInt t = 16 * SInt.toInt i := by
    intro t ht
    have := smul32_ok ht
    rw [show t.toInt = SInt.toInt t from rfl, show (16 : I32).toInt = 16 from h_16] at this
    rw [this]
    exact Int.mul_comm _ _
  obtain ⟨iN, h_iN⟩ : ∃ iN : Nat, SInt.toInt i = iN := ⟨_, (Int.toNat_of_nonneg h_i0).symm⟩
  rw [h_iN, Int.toNat_natCast] at h_reg
  have h_ix : (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i)).val = iN := by
    rw [usize_of_int h_i0, h_iN]; rfl
  obtain ⟨j, hj, hjv⟩ : ∃ j : Aeneas.Std.Usize,
      (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i) * 16#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok j ∧
        j.val = iN * 16 := by
    obtain ⟨j, hj, hv⟩ := spec_exists (Aeneas.Std.UScalar.mul_spec
      (x := Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i)) (y := 16#usize) (by
        rw [h_ix]; scalar_tac))
    exact ⟨j, hj, by rw [hv, h_ix]; rfl⟩
  obtain ⟨j8, hj8, hj8v⟩ := usize_add_in ks' (a := j) (b := 8#usize) (by
    rw [h_len, hjv]; show iN * 16 + 8 ≤ 4096; omega)
  replace hj8v : j8.val = iN * 16 + 8 := hj8v.trans (by rw [hjv]; rfl)
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok]
  have h_low : Aeneas.Std.core.num.U64.wrapping_add (Aeneas.Std.core.num.U64.wrapping_add (Equiv.u64 lo) (Equiv.u64 ix))
      (Aeneas.Std.IScalar.hcast .U64 (Equiv.i32 i)) = Equiv.u64 (lo + ix + SInt.toU 64 i) := rfl
  have h_high : ∀ x : U64, Aeneas.Std.core.num.U64.wrapping_add (Equiv.u64 hi) (Equiv.u64 x) =
      Equiv.u64 (hi + x) := fun _ => rfl
  simp only [h_low, ctr_carry, hj, hj8, h_high, Aeneas.Std.bind_ok, result_bind_ok]
  generalize hi + SInt.toU 64 (SInt.ofBool 32 (decide (lo + ix + SInt.toU 64 i < lo))) = high
  generalize lo + ix + SInt.toU 64 i = low
  obtain ⟨q1, hq1, hl1, hv1⟩ := h_wb ks' j (Equiv.u64 high) (by rw [h_len, hjv]; omega)
  obtain ⟨q2, hq2, hl2, hv2⟩ := h_wb q1 j8 (Equiv.u64 low) (by rw [hl1, h_len, hj8v]; omega)
  simp only [hq1, hq2, Aeneas.Std.bind_ok, result_bind_ok]
  have h_take : (ks'.val.take (16 * iN)).length = 16 * iN := by
    have : ks'.val.length = 4096 := h_len
    rw [List.length_take]; omega
  have h_be : ∀ v, (beBytes v).length = 8 := fun _ => rfl
  -- The first half.
  refine Sim.assoc (Sim.lift smul_undef fun t1 ht1 => ?_)
  replace ht1 := h_mul ht1
  refine Sim.assoc (Sim.step (run_add_part (accessOk_past h_u h_room) (by omega) (by omega)) ?_)
  refine Sim.assoc (Sim.bswap64 _ (fun f => h_swap f _) ?_)
  obtain ⟨M1, h_run1, h_u1, h_r1⟩ := run_store_after h_room h_u h_reg (ds := beBytes high.bv)
    (o := SInt.toInt t1) (by rw [h_take, ht1]; omega) (encode_swap _) (by rw [h_take, h_be]; omega)
  refine Sim.assoc (Sim.step h_run1 ?_)
  rw [show ks'.val.take (16 * iN) ++ beBytes high.bv = q1.val.take (16 * iN + 8) from by
    rw [Nat.mul_comm, ← hjv]; exact hv1.symm] at h_r1
  -- The second half.
  refine Sim.assoc (Sim.lift smul_undef fun t4 ht4 => ?_)
  replace ht4 := h_mul ht4
  refine Sim.assoc (Sim.lift sadd_undef fun t5 ht5 => ?_)
  replace ht5 := (sadd_int ht5).1
  replace ht5 : SInt.toInt t5 = SInt.toInt t4 + 8 := ht5
  refine Sim.assoc (Sim.step (run_add_part (accessOk_past h_u1 h_room) (by omega) (by omega)) ?_)
  refine Sim.assoc (Sim.bswap64 _ (fun f => h_swap f _) ?_)
  have h_take1 : (q1.val.take (16 * iN + 8)).length = 16 * iN + 8 := by
    have : q1.val.length = 4096 := hl1.trans h_len
    rw [List.length_take]; omega
  obtain ⟨M2, h_run2, h_u2, h_r2⟩ := run_store_after h_room h_u1 h_r1 (ds := beBytes low.bv)
    (o := SInt.toInt t5) (by rw [h_take1]; omega) (encode_swap _) (by rw [h_take1, h_be]; omega)
  refine Sim.assoc (Sim.step h_run2 ?_)
  rw [show q1.val.take (16 * iN + 8) ++ beBytes low.bv = q2.val.take (16 * iN + 8 + 8) from by
    rw [show 16 * iN + 8 = j8.val from by omega]; exact hv2.symm] at h_r2
  refine Sim.val ?_
  refine Sim.lift sadd_undef fun t8 ht8 => ?_
  have h_next := (sadd_int ht8).1
  replace h_next : SInt.toInt t8 = SInt.toInt i + 1 := h_next
  refine Sim.leaf (Round.yield (q2, t8) ?_ ⟨rfl, hl2.trans (hl1.trans h_len), ?_, ?_, h_u2, ?_⟩ ?_)
  · simp only [show (1#i32 : Aeneas.Std.I32) = Equiv.i32 (1 : I32) from rfl, i32_add ht8,
      Aeneas.Std.bind_ok, result_bind_ok]
  · omega
  · omega
  · rw [show 16 * (SInt.toInt t8).toNat = 16 * iN + 8 + 8 from by omega]
    exact h_r2
  · simp only
    omega

/-- The slice a vector was made from. -/
theorem vec_from_slice (s : Aeneas.Std.Slice Aeneas.Std.U8) (h) :
    Aeneas.Std.Slice.from (Aeneas.Std.alloc.vec.Vec.val ⟨s⟩) h = s := by
  apply Aeneas.Std.Slice.ext
  simp [Aeneas.Std.alloc.vec.Vec.val]

theorem setSlice_one (l : List Aeneas.Std.U8) (k : Nat) (x : Aeneas.Std.U8) (h : k < l.length) :
    l.setSlice! k [x] = l.set k x := by
  simp only [List.setSlice!, List.length_singleton]
  rw [show min 1 (l.length - k) = 1 by omega, List.set_eq_take_append_cons_drop]
  simp [h]

/-- A byte of a block that may be written. -/
theorem accessOk_byte {M : Mem} {b : Nat} {o x : Int} {n : Nat} (h : AccessOk M b o n 1 true)
    (h0 : o ≤ x) (hn : x + 1 ≤ o + n) : AccessOk M b x 1 1 true := by
  unfold AccessOk at h ⊢
  split at h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, by omega, by omega, h4, .inl (le_refl _)⟩
  · exact h.elim

/-- One byte xored with another, as `int`s cut back to a byte. -/
theorem encode_xor (x y : Aeneas.Std.U8) :
    CVal.encode (SInt.toU 8 (SInt.bxor (UInt.toS 32 (⟨x.bv⟩ : U8)) (UInt.toS 32 (⟨y.bv⟩ : U8)))) =
      (([x ^^^ y] : List Aeneas.Std.U8).map byte).toArray := by
  have h : SInt.toU 8 (SInt.bxor (UInt.toS 32 (⟨x.bv⟩ : U8)) (UInt.toS 32 (⟨y.bv⟩ : U8))) =
      (⟨x.bv ^^^ y.bv⟩ : U8) := by
    show (⟨(x.bv.setWidth 32 ^^^ y.bv.setWidth 32).signExtend 8⟩ : U8) = _
    rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide)]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 32 by omega]
  rw [h]
  show leBytes 1 (x.bv ^^^ y.bv).toNat = _
  apply Array.ext
  · simp [leBytes]
  · intro i h1 h2
    obtain rfl : i = 0 := by simp [leBytes] at h1; omega
    simp only [leBytes, Array.getElem_ofFn, List.getElem_toArray, List.map_cons, List.getElem_cons_zero, byte]
    congr 1
    apply UInt8.toBitVec_inj.mp
    show BitVec.ofNat 8 ((x.bv ^^^ y.bv).toNat >>> 0) = x.bv ^^^ y.bv
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The local xored into the first `L` bytes of the caller's buffer, `n`
bytes of it from byte `off`. -/
theorem Sim.ctr_xor {kb b : Nat} {o : Int} {n off : I32} {K L : Nat} {at' : Aeneas.Std.Usize}
    {loop : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)}
    (h_loop : ∀ d at' ks off n i, loop d at' ks off n i =
      if i < n then do
        let i1 ← off + i
        let i2 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i1)
        let i3 ← Aeneas.Std.Slice.index_usize ks i2
        let i4 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize i)
        let i5 ← at' + i4
        let i6 ← Aeneas.Std.Slice.index_usize d i5
        let i7 ← Aeneas.Std.lift (i6 ^^^ i3)
        let s ← Aeneas.Std.Slice.update d i5 i7
        let i8 ← i + 1#i32
        loop s at' ks off n i8
      else .ok d)
    {d ks : Aeneas.Std.Slice Aeneas.Std.U8} (h_b : b ≠ kb)
    (h_ks : Region M (.obj kb 0) (ks.val.take K)) (h_d : Region M (.obj b o) (d.val.take L))
    (h_L : L ≤ d.length) (h_rw : AccessOk M b o L 1 true) (h_off : 0 ≤ SInt.toInt off)
    (h_K : SInt.toInt off + SInt.toInt n ≤ K) (h_Kl : K ≤ ks.length) (h_n0 : 0 ≤ SInt.toInt n)
    (h_n : at'.val + SInt.toInt n ≤ L)
    {k : Nat → I32 → Achates.M α} {rk : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hk : ∀ i M' (y : Aeneas.Std.Slice Aeneas.Std.U8), y.length = d.length →
      UnchangedIn M M' [(.obj b o, L)] → Region M' (.obj b o) (y.val.take L) →
      y.val.drop L = d.val.drop L →
      Sim P (fun f => k f i) M' (rk y)) :
    Sim P (fun f => (forIn (Fuel.mk f) (0 : I32) fun _ i =>
        if (!decide (i < n)) = true then pure (ForInStep.done i) else do
          forIn Once.mk PUnit.unit fun _ _ => do
            let t1 ← Ptr.add (.obj b (o + at'.val)) 1 (SInt.toInt i)
            let t2 ← Mem.load U8 t1
            let t3 ← liftM (SInt.add off i)
            let t4 ← Ptr.add (.obj kb 0) 1 (SInt.toInt t3)
            let t5 ← Mem.load U8 t4
            Mem.store t1 (SInt.toU 8 (SInt.bxor (UInt.toS 32 t2) (UInt.toS 32 t5)))
            pure (ForInStep.yield PUnit.unit)
          let t6 ← liftM (SInt.add i 1)
          pure (ForInStep.yield t6)) >>= k f) M
      (Aeneas.Std.bind (loop d at' ks (Equiv.i32 off) (Equiv.i32 n) 0#i32) rk) := by
  refine Sim.loop_both (rf := fun (s : Aeneas.Std.Slice Aeneas.Std.U8 × I32) =>
      loop s.1 at' ks (Equiv.i32 off) (Equiv.i32 n) (Equiv.i32 s.2))
    (s := (d, (0 : I32)))
    (fun i M' s => i = s.2 ∧ s.1.length = d.length ∧ 0 ≤ SInt.toInt i ∧ SInt.toInt i ≤ SInt.toInt n ∧
      UnchangedIn M M' [(.obj b o, L)] ∧ Region M' (.obj b o) (s.1.val.take L) ∧
      s.1.val.drop L = d.val.drop L)
    (fun s => (SInt.toInt n - SInt.toInt s.2).toNat)
    (fun _ M' y => y.length = d.length ∧ UnchangedIn M M' [(.obj b o, L)] ∧
      Region M' (.obj b o) (y.val.take L) ∧ y.val.drop L = d.val.drop L)
    ⟨rfl, rfl, le_refl _, h_n0, unchangedIn_refl _ _, h_d, rfl⟩ ?_
    fun i M' y _ h => hk i M' y h.1 h.2.1 h.2.2.1 h.2.2.2
  rintro i M' ⟨d', _⟩ ⟨rfl, h_len, h_i0, h_in, h_u, h_reg, h_rest⟩
  simp only at *
  rw [h_loop]
  refine Sim.ite_flip (i32_not_lt_test i n) (fun _ hq => ?_) (fun _ hq => ?_)
  · exact Sim.leaf ⟨d', rfl, h_len, h_u, h_reg, h_rest⟩
  replace hq : SInt.toInt i < SInt.toInt n := hq
  replace h_ks : Region M' (.obj kb 0) (ks.val.take K) := region_past h_u (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact .inl (Ne.symm h_b)) h_ks
  have h_acc := accessOk_past h_u h_rw
  obtain ⟨iN, h_iN⟩ : ∃ iN : Nat, SInt.toInt i = iN := ⟨_, (Int.toNat_of_nonneg h_i0).symm⟩
  have h_ix : (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i)).val = iN := by
    rw [usize_of_int h_i0, h_iN]; rfl
  obtain ⟨j, hj, hjv⟩ := usize_add_in d' (a := at')
    (b := Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 i)) (by rw [h_len, h_ix]; omega)
  rw [h_ix] at hjv
  have h_dl : d'.val.length = d.length := h_len
  have h_Ll : (d'.val.take L).length = L := by rw [List.length_take]; omega
  have h_kl : (ks.val.take K).length = K := by
    have : ks.val.length = ks.length := rfl
    rw [List.length_take]; omega
  have h_jl : j.val < d'.val.length := by omega
  refine Sim.once ?_
  refine Sim.assoc (Sim.step (s_add_frame (k := iN) (Loop.region_drop h_reg at'.val (by omega)) (fun _ _ => rfl)
    (by rw [h_iN]; simp) (by omega) (by rw [List.length_drop]; omega)) ?_)
  refine Sim.assoc (Sim.step (s_load_u8_frame h_reg (fun _ _ => rfl) (by omega) (by omega)) ?_)
  refine Sim.assoc (Sim.lift sadd_undef fun t3 ht3 => ?_)
  have h_t3 := (sadd_int ht3).1
  replace h_t3 : SInt.toInt t3 = SInt.toInt off + SInt.toInt i := h_t3
  refine Sim.assoc (Sim.step (s_add_frame (k := SInt.toInt t3) h_ks (fun _ _ => rfl)
    (by simp) (by omega) (by omega)) ?_)
  refine Sim.assoc (Sim.step (s_load_u8_frame h_ks (fun _ _ => rfl) (by omega) (by omega)) ?_)
  have h_t3n : (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 t3)).val = (SInt.toInt t3).toNat :=
    usize_of_int (by omega)
  have h_tl : (SInt.toInt t3).toNat < ks.val.length := by
    have : ks.val.length = ks.length := rfl
    omega
  have h_x : ∀ h, (d'.val.take L)[(o + (at'.val : Int) + (iN : Int) - o).toNat]'h = d'.val[j.val] := by
    intro h
    rw [List.getElem_take]
    congr 1
    omega
  have h_y : ∀ h, (ks.val.take K)[(0 + SInt.toInt t3 - 0).toNat]'h = ks.val[(SInt.toInt t3).toNat] := by
    intro h
    rw [List.getElem_take]
    congr 1
    omega
  have h_i3 : Aeneas.Std.Slice.index_usize ks (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 t3)) =
      .ok ks.val[(SInt.toInt t3).toNat] := by
    unfold Aeneas.Std.Slice.index_usize
    simp [h_t3n, h_tl]
  have h_i6 : Aeneas.Std.Slice.index_usize d' j = .ok d'.val[j.val] := by
    unfold Aeneas.Std.Slice.index_usize
    simp [h_jl]
  rw [h_x, h_y]
  generalize d'.val[j.val] = x at h_i6
  generalize ks.val[(SInt.toInt t3).toNat] = y at h_i3
  have h_upd : Aeneas.Std.Slice.update d' j (x ^^^ y) = .ok (d'.set j (x ^^^ y)) := by
    unfold Aeneas.Std.Slice.update
    simp [h_jl]
    rfl
  have h_enc := encode_xor x y
  generalize SInt.toU 8 (SInt.bxor (UInt.toS 32 (⟨x.bv⟩ : U8)) (UInt.toS 32 (⟨y.bv⟩ : U8))) = v at h_enc
  have h_sz : (CVal.encode v).size = 1 := Loop.size_leBytes _ _
  refine Sim.assoc (Sim.step (a := ()) (m' := wr M' b (o + at'.val + iN) (CVal.encode v)) ?_ ?_)
  · rw [run_store_if _ _ _ _ rfl, if_pos]
    rw [h_sz]
    exact accessOk_byte h_acc (by omega) (by omega)
  rw [h_enc]
  refine Sim.val ?_
  refine Sim.lift sadd_undef fun t6 ht6 => ?_
  have h_next := (sadd_int ht6).1
  replace h_next : SInt.toInt t6 = SInt.toInt i + 1 := h_next
  refine Sim.leaf (Round.yield (d'.set j (x ^^^ y), t6) ?_ ⟨rfl, by simpa using h_len, ?_, ?_, ?_, ?_, ?_⟩ ?_)
  · simp only [show (1#i32 : Aeneas.Std.I32) = Equiv.i32 (1 : I32) from rfl, i32_add ht3, i32_add ht6,
      Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok, h_i3, hj, h_i6, h_upd]
  · omega
  · omega
  · exact unchangedIn_wr h_u (List.mem_singleton.mpr rfl) (by omega) (by
      show _ + ((1 : Nat) : Int) ≤ _
      omega)
  · have := region_wr_in (ds := [x ^^^ y]) j.val h_reg (o := o + at'.val + iN) (by omega) (by simp; omega)
    rw [setSlice_one _ _ _ (by omega)] at this
    show Region _ _ ((d'.set j (x ^^^ y)).val.take L)
    rw [Aeneas.Std.Slice.set_val_eq, List.take_set]
    exact this
  · show (d'.set j (x ^^^ y)).val.drop L = _
    rw [Aeneas.Std.Slice.set_val_eq, List.drop_set_of_lt (by omega)]
    exact h_rest
  · simp only
    omega

/-- The end of a round: where the next one starts, on both sides. -/
theorem ctr_next {b L : Nat} {o : Int} {n : I32} {at' : Aeneas.Std.Usize} {d : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Region M (.obj b o) (d.val.take L)) (h_L : L ≤ d.length) (h0 : 0 ≤ SInt.toInt n)
    (hn : at'.val + SInt.toInt n ≤ L) :
    ∃ at1 : Aeneas.Std.Usize,
      (at' + Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 n) : Aeneas.Std.Result Aeneas.Std.Usize) = .ok at1 ∧
      (at1.val : Int) = at'.val + SInt.toInt n ∧
      (Ptr.add (.obj b (o + at'.val)) 1 (SInt.toInt n)).run M = .ok (.obj b (o + at1.val), M) := by
  have h_dl : d.val.length = d.length := rfl
  have h_Ll : (d.val.take L).length = L := by rw [List.length_take]; omega
  have h_c : (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 n)).val = (SInt.toInt n).toNat := usize_of_int h0
  obtain ⟨at1, h1, h2⟩ := usize_add_in d (a := at')
    (b := Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 n)) (by rw [h_c]; omega)
  rw [h_c] at h2
  refine ⟨at1, h1, by omega, ?_⟩
  rw [s_add_frame (k := SInt.toInt n) (Loop.region_drop h at'.val (by omega)) (fun _ _ => rfl)
    (by simp) h0 (by rw [List.length_drop]; omega)]
  rw [show o + (at'.val : Int) + SInt.toInt n = o + at1.val by omega]

end

end Equiv
