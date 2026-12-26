import Equiv.SimFill
import Equiv.Host
import Equiv.Measure
import Equiv.SimSplit
import Equiv.SimWords

/-!
# Where a view that a callee moves on ends

`bstr_cut` drops bytes at the start of a view, and `bstr_eatstart` cuts a
prefix off the `struct bstr` at a pointer. What is left ends where the view
ended. A function that keeps a pointer into the view tells from that how
far the start has moved (`SameEnd`, `ViewStays`).
-/

namespace Equiv
open Achates

/-- The view `r` ends where the view `a` ends. -/
def SameEnd (a r : Agg) : Prop :=
  ∃ (b : Nat) (o o' : Int) (n n' : U64), Agg.get Ptr a 0 = .ok (.obj b o) ∧
    Agg.get Ptr r 0 = .ok (.obj b o') ∧ Agg.get U64 a 8 = .ok n ∧ Agg.get U64 r 8 = .ok n' ∧
    o' + (n'.bv.toNat : Int) = o + (n.bv.toNat : Int)
/-- `n + s.len` cut to an `int`, with the length as the C side writes it. -/
theorem wrap_len (n : I32) (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.core.num.Usize.wrapping_add
        (Aeneas.Std.IScalar.hcast .Usize (i32 n)) (Aeneas.Std.Slice.len s)) =
      i32 (UInt.toS 32 (SInt.toU 64 n + UInt.ofNat 64 s.length)) := hcast_add_len n s

/-- `s.len` cut to an `int`. -/
theorem len_i32 (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s) =
      i32 (UInt.toS 32 (UInt.ofNat 64 s.length)) := by
  have hl : (Aeneas.Std.Slice.len s).bv = BitVec.ofNat _ s.length :=
    (Aeneas.Std.Usize.BitVec_ofNat_val _).symm.trans
      (congrArg (BitVec.ofNat _) (Loop.slice_len_val s))
  show (⟨(Aeneas.Std.Slice.len s).bv.setWidth 32⟩ : Aeneas.Std.I32) =
    ⟨(BitVec.ofNat 64 s.length).setWidth 32⟩
  rw [hl, BitVec.setWidth_ofNat_of_le (show 32 ≤ System.Platform.numBits from usize_bits),
    BitVec.setWidth_ofNat_of_le (by decide)]

/-- `n > s.len` for an `int` that is not negative. -/
theorem index_gt_test (s : Aeneas.Std.Slice Aeneas.Std.U8) {n : I32} (h : 0 ≤ SInt.toInt n) :
    decide (SInt.toU 64 n > UInt.ofNat 64 s.length) = true ↔
      Aeneas.Std.IScalar.hcast .Usize (i32 n) > Aeneas.Std.Slice.len s := by
  have h1 : SInt.toU 64 n = UInt.ofNat 64 (SInt.toInt n).toNat := Loop.toU64_cI32 (i32 n) h
  have h3 : (SInt.toInt n).toNat < 2 ^ 64 := by
    have := (i32 n).hmax
    have h4 : (i32 n).val = SInt.toInt n := rfl
    simp only [Aeneas.Std.IScalarTy.numBits] at this
    omega
  rw [decide_eq_true_iff, h1]
  show (UInt.ofNat 64 s.length).toNat < (UInt.ofNat 64 (SInt.toInt n).toNat).toNat ↔
    (Aeneas.Std.Slice.len s).val < (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val
  rw [uint64_toNat (length_lt s), uint64_toNat h3, hcast_index h, Loop.slice_len_val]

/-- The length as an `int`, where some `int` is above it. -/
theorem len_int {s : Aeneas.Std.Slice Aeneas.Std.U8} {n : I32} (h : 0 ≤ SInt.toInt n)
    (hq : Aeneas.Std.IScalar.hcast .Usize (i32 n) > Aeneas.Std.Slice.len s) :
    SInt.toInt (UInt.toS 32 (UInt.ofNat 64 s.length)) = s.val.length := by
  have h1 : (Aeneas.Std.Slice.len s).val < (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val := hq
  rw [hcast_index h, Loop.slice_len_val] at h1
  have h2 := (i32 n).hmax
  have h4 : (i32 n).val = SInt.toInt n := rfl
  simp only [Aeneas.Std.IScalarTy.numBits] at h2
  show ((BitVec.ofNat 64 s.length).setWidth 32).toInt = _
  rw [BitVec.setWidth_ofNat_of_le (by decide), BitVec.toInt_ofNat', Int.bmod]
  have : s.length = s.val.length := rfl
  omega

/-- A view of what is left after the first `n` bytes. -/
theorem cut_view {m : Mem} {a v : Agg} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {n : I32} (ha : IsBstr m a s) (hp : Agg.get Ptr a 0 = .ok (.obj b o))
    (h0 : 0 ≤ SInt.toInt n) (hn : SInt.toInt n ≤ s.val.length) (hsz : v.bytes.size = 16)
    (hvp : Agg.get Ptr v 0 = .ok (.obj b (o + SInt.toInt n)))
    (hvn : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.length - SInt.toU 64 n)) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s
        { start := Aeneas.Std.IScalar.hcast .Usize (i32 n) } = .ok y ∧
      IsBstr m v y ∧ SameBlock [a] v ∧ SameEnd a v := by
  obtain ⟨-, p, hp', hl, hr⟩ := ha
  cases hp.symm.trans hp'
  have hi := hcast_index h0
  have h1 : SInt.toU 64 n = UInt.ofNat 64 (SInt.toInt n).toNat := Loop.toU64_cI32 (i32 n) h0
  have hlt := length_lt s
  have hsl : s.length = s.val.length := rfl
  have hsub : UInt.ofNat 64 s.length - SInt.toU 64 n =
      UInt.ofNat 64 (s.val.length - (SInt.toInt n).toNat) := by
    rw [h1, hsl]
    exact congrArg UInt.mk (BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega))
  rw [hsub] at hvn
  refine ⟨_, index_from_ok s _ (by rw [show (Aeneas.Std.UScalar.bv _).toNat = _ from hi]; omega),
    ?_, ⟨a, List.mem_singleton_self _, b, o, _, hp, hvp⟩,
    ⟨b, o, _, _, _, hp, hvp, hl, hvn, ?_⟩⟩
  · refine isBstr_mid (i := (SInt.toInt n).toNat) (j := s.val.length) hsz ?_ hvn hr (by omega)
      (Nat.le_refl _) ?_
    · rw [hvp]
      congr 2
      omega
    · rw [drop_val, show (Aeneas.Std.UScalar.bv _).toNat = _ from hi,
        List.take_of_length_le (by rw [List.length_drop])]
  · show _ + ((UInt.ofNat 64 _).toNat : Int) = _ + ((UInt.ofNat 64 _).toNat : Int)
    rw [uint64_toNat (by omega), uint64_toNat hlt]
    omega
theorem not_neg_int {n : I32} (h : ¬ decide (n < (0 : I32)) = true) : 0 ≤ SInt.toInt n :=
  Int.not_lt.mp fun h' => h (decide_eq_true h')

/-- The test of a cut's count against the length, and the count each way:
the length as an `int` where the count is past it, else the count. -/
theorem cut_count {s : Aeneas.Std.Slice Aeneas.Std.U8} {n : I32} (h : 0 ≤ SInt.toInt n) :
    (Aeneas.Std.IScalar.hcast .Usize (i32 n) > Aeneas.Std.Slice.len s →
      0 ≤ SInt.toInt (UInt.toS 32 (UInt.ofNat 64 s.length)) ∧
        SInt.toInt (UInt.toS 32 (UInt.ofNat 64 s.length)) ≤ (s.val.length : Int)) ∧
    (¬ Aeneas.Std.IScalar.hcast .Usize (i32 n) > Aeneas.Std.Slice.len s →
      SInt.toInt n ≤ (s.val.length : Int)) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [len_int h hq]
    omega
  · have h1 : ¬ (Aeneas.Std.Slice.len s).val < (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val := hq
    rw [hcast_index h, Loop.slice_len_val] at h1
    omega

set_option hygiene false in
/-- The end of a cut: the last bytes from the count on, which `h1` and `h2`
say is in the view. -/
macro "sim_cut_end" : tactic => `(tactic| (
  sim_norm
  sim_line
  sim_line
  refine Equiv.Sim.step (hS.add_view h_reg h1 h2) ?_
  sim_lines
  obtain ⟨y, hy, hv⟩ := Equiv.cut_view hview h_ptr h1 h2 hv_size hv_ptr hv_len
  rw [hy]
  exact hS.left rfl rfl fun M' hU => ⟨hU, Equiv.IsBstr.still hU hv.1, hv.2⟩))

set_option hygiene false in
/-- A cut at a count that `h0` says is not negative: at the length where the
count is past it. -/
macro "sim_cut_at " h0:term : tactic => `(tactic| (
  have h1 := $h0
  rw [Equiv.len_i32]
  sim_lines
  sim_if (Equiv.index_gt_test _ h1)
  · replace h1 := (Equiv.cut_count h1).1 hq
    obtain ⟨h1, h2⟩ := h1
    sim_line
    sim_line
    sim_norm
    generalize Achates.UInt.toS 32 (Achates.UInt.ofNat 64 (Aeneas.Std.Slice.length _)) = c
      at h1 h2 ⊢
    sim_cut_end
  · have h2 := (Equiv.cut_count h1).2 hq
    sim_cut_end))

set_option hygiene false in
/-- `bstr_cut`: `h` is the hypothesis of the argument `a`, `s` the port's
slice, `n` the count and `r` the port's function. -/
macro "sim_cut " h:ident s:ident n:ident &" port " r:ident : tactic => `(tactic| (
  refine Equiv.Sim.equal ?_
  have hview := $h
  obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := $h
  obtain ⟨b, o, rfl⟩ := Equiv.region_obj h_reg
  sim_unfold
  sim_begin
  sim_lines
  sim_port [$r:ident]
  sim_if (Equiv.i32_neg_test _)
  · sim_lines
    sim_port [Equiv.wrap_len]
    simp only []
    generalize Achates.UInt.toS 32 (Achates.SInt.toU 64 $n + Achates.UInt.ofNat 64 ($s).length) = c
    sim_if (Equiv.i32_neg_test _)
    · rw [show (0#i32 : Aeneas.Std.I32) = Equiv.i32 0 from rfl]
      sim_norm
      have hz : (0 : Int) ≤ Achates.SInt.toInt (0 : Achates.I32) := by decide
      generalize (0 : Achates.I32) = z at hz ⊢
      sim_cut_at hz
    · sim_cut_at (Equiv.not_neg_int hc)
  · sim_cut_at (Equiv.not_neg_int hc)))

/-! ## The view at a pointer of the caller's -/

/-- The `struct bstr` at a pointer of the caller's read whole: the value
its 16 bytes are. -/
theorem St.load_at {W : Mem → Prop} {m M : Mem} {k : Nat} {fr : List Slot} [Quiet W m]
    (hS : St W k fr M) {b : Nat} {o : Int} {v : Agg} (ha : AccessOk m b o 16 8 true)
    (hby : bytesAt m b o 16 = v.bytes) :
    (Mem.loadAgg (.obj b o) 16 8).run M = .ok (v, M) := by
  have hlt : b < m.blocks.size := accessOk_lt ha
  have hg : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hlt
  have hM : M.blocks[b]? = some m.blocks[b] := (hS.old b hlt).trans hg
  unfold AccessOk at ha
  rw [hg] at ha
  obtain ⟨hl, h0, hsz, -, hal⟩ := ha
  have ha' : AccessOk M b o 16 8 false := by
    unfold AccessOk
    rw [hM]
    exact ⟨hl, h0, hsz, nofun, hal⟩
  rw [s_loadAgg ha', blockOf_eq hM]
  simp only [bytesAt, blockOf_eq hg] at hby
  rw [hby]

/-- A view stored where the one it is the end of was. -/
theorem viewStays_store {m mb M : Mem} {b : Nat} {o : Int} {v a : Agg} (h0 : 0 ≤ o)
    (hby : bytesAt m b o 16 = v.bytes) (hE : SameEnd v a) (hby2 : bytesAt mb b o 16 = a.bytes)
    (hlt : b < mb.blocks.size) (hU : Unchanged mb M) : ViewStays m M (.obj b o) := by
  obtain ⟨ab, ao, ao', n, n', hvp, hap, hvn, han, hsum⟩ := hE
  have hM : bytesAt M b o 16 = a.bytes := by
    rw [← hby2]
    simp only [bytesAt, blockOf, sameOld_of_unchanged hU b hlt]
  have lo : ∀ {X : Mem} {w : Agg}, bytesAt X b o 16 = w.bytes →
      CVal.decode (α := Ptr) (bytesAt X b o 8) = Agg.get Ptr w 0 := @fun X w h => by
    show _ = CVal.decode (w.bytes.extract 0 (0 + 8))
    rw [← h, extract_bytesAt _ _ _ _ _ _ h0 (by omega) (by omega),
      show o + ((0 : Nat) : Int) = o by omega]
  have hi : ∀ {X : Mem} {w : Agg}, bytesAt X b o 16 = w.bytes →
      CVal.decode (α := U64) (bytesAt X b (o + 8) 8) = Agg.get U64 w 8 := @fun X w h => by
    show _ = CVal.decode (w.bytes.extract 8 (8 + 8))
    rw [← h, extract_bytesAt _ _ _ _ _ _ h0 (by omega) (by omega)]
    rfl
  intro b' o' qb qo he hq
  cases he
  rw [lo hby, hvp] at hq
  cases hq
  refine ⟨ao', (lo hM).trans hap, fun k hk => ⟨n', (hi hM).trans han, ?_⟩⟩
  rw [hi hby, hvn] at hk
  cases hk
  exact hsum

/-- The end of a function that cut the start off the `struct bstr` at a
pointer. -/
theorem eaten {m mb M : Mem} {b : Nat} {o : Int} {v a : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (h0 : 0 ≤ o)
    (hby : bytesAt m b o 16 = v.bytes) (hov : OtherView (.obj b o) v)
    (hF : UnchangedIn m mb [(.obj b o, 16)]) (hU : Unchanged mb M)
    (hacc : AccessOk mb b o 16 8 true) (hby2 : bytesAt mb b o 16 = a.bytes)
    (ha : IsBstr m a y) (hab : SameBlock [v] a) (hE : SameEnd v a)
    (hsame : ∀ i, i < m.blocks.size → i ≠ b → mb.blocks[i]? = m.blocks[i]?) :
    UnchangedIn m M [(.obj b o, 16)] ∧ BstrIn M (.obj b o) y ∧ ViewStays m M (.obj b o) := by
  have hoa : OtherView (.obj b o) a := OtherView.same (fun x hx => by
    obtain rfl : x = v := by simpa using hx
    exact hov) hab
  have hB : BstrIn mb (.obj b o) y := ⟨b, o, a, rfl, hacc, hby2, ha.other hoa hsame, hoa⟩
  exact ⟨unchangedIn_unchanged hF hU, hB.frame (unchanged_frame hU),
    viewStays_store h0 hby hE hby2 (accessOk_lt hacc) hU⟩

/-- The end of a function that left the `struct bstr` at a pointer as it
was. -/
theorem not_eaten {m M : Mem} {p : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m p y) (hU : Unchanged m M) :
    UnchangedIn m M [(p, 16)] ∧ BstrIn M p y ∧ ViewStays m M p := by
  refine ⟨Host.unchangedIn_of_unchanged hU _, h.frame (unchanged_frame hU), ?_⟩
  obtain ⟨b, o, v, rfl, hacc, -, -, -⟩ := h
  have hlt := accessOk_lt hacc
  have hb : ∀ x n, bytesAt M b x n = bytesAt m b x n := fun x n => by
    simp only [bytesAt, blockOf, sameOld_of_unchanged hU b hlt]
  intro b' o' qb qo he hq
  cases he
  exact ⟨qo, by rw [hb]; exact hq, fun n hn => ⟨n, by rw [hb]; exact hn, rfl⟩⟩

set_option hygiene false in
/-- `bstr_eatstart`: `h` is the hypothesis of the pointer, `hp` that of the
prefix; `ht` is the theorem of the test for the prefix, `hcut` that of the
cut with where its view ends, and `r` the port's function. -/
macro "sim_eat " h:ident &" prefix " hp:ident &" test " ht:ident &" cut " hcut:ident
    &" port " r:ident : tactic => `(tactic| (
  refine Equiv.Sim.equal ?_
  obtain ⟨b, o, v, rfl, hacc, hby, hv, hov⟩ := id $h
  have h_size := ($hp).1
  have h_len := ($hp).2.choose_spec.2.1
  sim_unfold
  sim_begin
  sim_lines
  sim_port [$r:ident]
  refine Equiv.Sim.step (hS.load_at hacc hby) ?_
  sim_lines
  sim_call $ht
  rintro _ M1 t - ⟨hU, rfl⟩
  replace hS := hS.call hU
  sim_norm
  cases t
  · sim_port [Bool.false_eq_true, ite_false]
    refine Equiv.Sim.ite (fun _ => ?_) (fun hc => absurd rfl hc)
    sim_lines
    exact hS.left rfl rfl fun M' hU => by
      obtain ⟨h1, h2, h3⟩ := Equiv.not_eaten $h hU
      exact ⟨h1, rfl, h2, h3⟩
  · sim_port [ite_true]
    refine Equiv.Sim.ite (fun hc => Bool.noConfusion hc) (fun _ => ?_)
    refine Equiv.Sim.step (hS.load_at hacc hby) ?_
    sim_lines
    rw [Equiv.len_i32]
    sim_call $hcut
    rintro a M2 y - ⟨hU2, ha, hab, hE⟩
    replace hS := hS.call hU2
    replace ha := hS.view ha hab hv
    obtain ⟨M3, hrun, hS, hacc3, hby3, hsame⟩ :=
      Equiv.St.wrote_store hS rfl ⟨b, o, rfl, hacc⟩ ha.1
    refine Equiv.Sim.step hrun ?_
    sim_lines
    exact Equiv.St.left_wrote hS rfl rfl fun M' hF hU' => by
      obtain ⟨h1, h2, h3⟩ := Equiv.eaten (Equiv.accessOk_facts hacc).1 hby hov hF hU' hacc3 hby3
        ha hab hE hsame
      exact ⟨h1, rfl, h2, h3⟩))

/-- `ViewStays` from before a call that changed nothing. -/
theorem ViewStays.after {m M m' : Mem} {b : Nat} {o : Int} (hU : Unchanged m M)
    (hlt : b < m.blocks.size) (h : ViewStays M m' (.obj b o)) : ViewStays m m' (.obj b o) := by
  have hb : ∀ x n, bytesAt M b x n = bytesAt m b x n := fun x n => by
    simp only [bytesAt, blockOf, sameOld_of_unchanged hU b hlt]
  intro b' o' qb qo he hq
  cases he
  obtain ⟨qo', h1, h2⟩ := h b o qb qo rfl (by rw [hb]; exact hq)
  exact ⟨qo', h1, fun n hn => h2 n (by rw [hb]; exact hn)⟩

set_option hygiene false in
/-- `bstr_eatstart0`: a C string's `bstr` cut off. `h` is the hypothesis of
the pointer, `ho` that the string is in another block, `hz` the theorem of
the callee that makes the `bstr`, `he`
that of the one that cuts it off, and `r` the port's function. -/
macro "sim_eat0 " h:ident &" other " ho:ident &" view " hz:ident &" eat " he:ident
    &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    obtain ⟨b, o, v, rfl, hacc, hby, hv, hov⟩ := id $h
    sim_unfold
    sim_begin
    sim_port [$r:ident]
    sim_call $hz
    rintro a M1 y - ⟨hU, ha, hab⟩
    refine Equiv.Sim.tail ?_
    refine Equiv.Sim.call_end ($he M1 _ _ (h_s.frame (Equiv.unchanged_frame hU)) _ _ ha
      (Equiv.OtherView.ptr (fun q hq => ?_) hab)) (by sim_fuel_mono) rfl fun r M2 y _ hR => ?_
    · obtain rfl := List.mem_singleton.mp hq
      exact $ho
    · obtain ⟨h1, h2, h3, h4⟩ := hR
      exact Equiv.Sim.leaf ⟨y, rfl, Equiv.unchanged_unchangedIn hU h1, h2, h3,
        Equiv.ViewStays.after hU (Equiv.accessOk_lt hacc) h4⟩))

/-! ## A local a callee moved on -/

section
variable {W : Mem → Prop} {m M M' : Mem} {k j : Nat} {fr : List Slot} [Quiet W m]

/-- The state after a callee that cut the start off the view in the
function's local `j`, and wrote nothing else: the local's view starts as
many bytes further on as it is shorter. -/
theorem St.call_moved {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (hS : St W k fr M)
    (hj : fr[j]? = some (aggS a)) (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)])
    (hB : BstrIn M' (.obj (k + j) 0) y) (hV : ViewStays M M' (.obj (k + j) 0))
    (ha : IsBstr m a s) {b : Nat} {o : Int} (hp : Agg.get Ptr a 0 = .ok (.obj b o)) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr m v y ∧
      Agg.get Ptr v 0 = .ok (.obj b (o + (s.val.length : Int) - (y.val.length : Int))) := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨_, _, v, h_p, -, hby, hv, -⟩ := hB
  cases h_p
  have hS' : St W k (fr.set j (aggS v)) M' := by
    refine St.call_local (m := m) (Q' := fun d => d = v.bytes) hS hj hU fun blk hb hs => ?_
    rw [← hby]
    simp only [bytesAt, blockOf_eq hb]
    exact (extract_all _ _ hs).symm
  obtain ⟨blk, hb, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  obtain ⟨blk', hb', -, -, -, hsz', hd'⟩ :=
    hS'.slots j (aggS v) (List.getElem?_set_self hjn)
  have h8 : (0 + 8 : Int).toNat = 8 := rfl
  obtain ⟨-, _, hp', hla, -⟩ := id ha
  have hsv := id hv
  obtain ⟨-, _, hvp, hlv, -⟩ := hv
  have e : ∀ {X : Mem} {blk : Block} {w : Agg}, X.blocks[k + j]? = some blk → blk.data = w.bytes →
      CVal.decode (α := Ptr) (bytesAt X (k + j) 0 8) = Agg.get Ptr w 0 ∧
        CVal.decode (α := U64) (bytesAt X (k + j) (0 + 8) 8) = Agg.get U64 w 8 :=
    @fun X blk w hb hd => by
      simp only [bytesAt, blockOf_eq hb, hd]
      exact ⟨rfl, rfl⟩
  obtain ⟨e1, e2⟩ := e hb hd
  obtain ⟨e3, e4⟩ := e hb' hd'
  obtain ⟨qo', hq, hn⟩ := hV _ _ _ _ rfl (e1.trans hp)
  obtain ⟨n', hn', hsum⟩ := hn _ (e2.trans hla)
  rw [e3] at hq
  rw [e4, hlv] at hn'
  cases hn'
  have h1 : (UInt.ofNat 64 s.length).bv.toNat = s.val.length := uint64_toNat (length_lt s)
  have h2 : (UInt.ofNat 64 y.length).bv.toNat = y.val.length := uint64_toNat (length_lt y)
  rw [h1, h2] at hsum
  refine ⟨v, hS', hS'.view hsv ⟨a, List.mem_singleton_self _, _, _, _, hp, hq⟩ ha, ?_⟩
  rw [hq]
  congr 2
  omega

/-- A view a callee returned that is the end of its argument, as a view of
the caller's memory: its start is as far into the argument as it is
shorter. -/
theorem St.view_end {a r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (hS : St W k fr M)
    (h : IsBstr M r y) (hb : SameBlock [a] r) (hE : SameEnd a r) (ha : IsBstr m a s)
    {b : Nat} {o : Int} (hp : Agg.get Ptr a 0 = .ok (.obj b o)) :
    IsBstr m r y ∧
      Agg.get Ptr r 0 = .ok (.obj b (o + (s.val.length : Int) - (y.val.length : Int))) := by
  have hv := hS.view h hb ha
  refine ⟨hv, ?_⟩
  obtain ⟨b', o1, o2, n, n', h1, h2, h3, h4, hsum⟩ := hE
  obtain ⟨-, -, -, hla, -⟩ := ha
  obtain ⟨-, -, -, hlv, -⟩ := hv
  cases hp.symm.trans h1
  cases hla.symm.trans h3
  cases hlv.symm.trans h4
  have e1 : (UInt.ofNat 64 s.length).bv.toNat = s.val.length := uint64_toNat (length_lt s)
  have e2 : (UInt.ofNat 64 y.length).bv.toNat = y.val.length := uint64_toNat (length_lt y)
  rw [e1, e2] at hsum
  rw [h2]
  congr 2
  omega

end

end Equiv
