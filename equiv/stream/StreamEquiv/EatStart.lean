import StreamEquiv.OpenSteps
import Equiv.SimSplit
import Equiv.SimCStr
import Equiv.SimTactic
import Equiv.SimMade
import Equiv.Bits
import Equiv.Host
import Equiv.Measure
import Equiv.PrintPort
import Equiv.LoopRegion
import Equiv.Asprintf
import Equiv.InRange
import Equiv.Views
import Equiv.Tactic
import Equiv.OffsetsCalls
import MiscRec
import Misc
import Stream
import StreamRec

/-!
# Where the text after a prefix lies

`bstr_eatstart0 (&s, prefix)` cuts `prefix` off the start of `s`. Its
theorem says which bytes are left; a caller that prints them with `%.*s`
passes the pointer, so it needs that they are the end of the same text too,
with the text's own NUL after them (`stream_env.c`).

`bstr_startswith` and `bstr_cut` are proved here again, by the tactics of
their generated proofs: those import this library.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv

/-- What `a'` views is the end of what `a` views. -/
def EndOf (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (a' : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  ∃ (i : Nat) (o : Int) (k : Nat), Agg.get Ptr a 0 = .ok (.obj i o) ∧
    Agg.get Ptr a' 0 = .ok (.obj i (o + k)) ∧ y.val = s.val.drop k ∧ k ≤ s.val.length

theorem starts_steps (m : Mem) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_a : IsBstr m a s)
    (b : Agg) (t : Aeneas.Std.Slice Aeneas.Std.U8) (h_b : IsBstr m b t) :
    Equal (fun r m' y => Unchanged m m' ∧ y = r)
      (fun fuel => Misc.Misc.Bstr_h.bstr_startswith fuel a b) m
      (rmpv_stream.rmpv_misc.bstr.bstr_startswith s t) := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr_startswith = @rmpv_misc.bstr.bstr_startswith by
    with_unfolding_all rfl]
  equiv_tier2 [Misc.Misc.Bstr_h.bstr_startswith, rmpv_misc.bstr.bstr_startswith, rmpv_misc.clib.memcmp]

/-- `bstr_cut (s, t.len)` as the port does it. -/
theorem port_cut (s t : Aeneas.Std.Slice Aeneas.Std.U8) (hs : s.length < 2 ^ 31) (ht : t.length < 2 ^ 31) :
    ∃ y, rmpv_stream.rmpv_misc.bstr.bstr_cut s (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len t)) =
      .ok y ∧ y.val = s.val.drop (min t.length s.length) := by
  have hn : ¬ (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len t) : Aeneas.Std.I32) < 0#i32 := by
    rw [Aeneas.Std.IScalar.lt_equiv, PrintPort.hcast_len t ht]
    simp
  unfold rmpv_stream.rmpv_misc.bstr.bstr_cut
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, if_neg hn, hcast_hcast_len t ht]
  by_cases h : Aeneas.Std.Slice.len t > Aeneas.Std.Slice.len s
  · have h' : s.length < t.length := by simpa using h
    simp only [if_pos h, Aeneas.Std.bind_ok, hcast_hcast_len s hs]
    rw [index_from_ok _ _ (by simp)]
    exact ⟨_, rfl, by simp [Nat.min_eq_right h'.le]⟩
  · have h' : t.length ≤ s.length := by simpa using h
    simp only [if_neg h, Aeneas.Std.bind_ok, hcast_hcast_len t ht]
    rw [index_from_ok _ _ (by simpa using h')]
    exact ⟨_, rfl, by simp [Nat.min_eq_left h']⟩

/-- `bstr_cut` once it has its place `k`. -/
theorem cut_rest {m M : Mem} {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h_a : IsBstr m a s)
    (hs : s.length < 2 ^ 31) {k : Nat} (hk : k ≤ s.length) (hy : y.val = s.val.drop k)
    (hS : St (Still m 2) m.blocks.size [aggS a, rawS 16 8] M) :
    Sim (Left [Ptr.obj (m.blocks.size + 0) 0, Ptr.obj (m.blocks.size + 1) 0] fun r m' y =>
        Unchanged m m' ∧ IsBstr m r y ∧ EndOf a s r y)
      (fun _ => do
        Mem.undefine (Ptr.obj (m.blocks.size + 1) 0) 16
        let t11 ← Mem.load Ptr (Ptr.obj (m.blocks.size + 0) 0)
        let t12 ← Ptr.add t11 1 (UInt.toS 32 (UInt.ofNat 64 k)).toInt
        Mem.store (Ptr.obj (m.blocks.size + 1) 0) t12
        let t13 ← Ptr.add (Ptr.obj (m.blocks.size + 0) 0) 1 8
        let t14 ← Mem.load U64 t13
        let t15 ← Ptr.add (Ptr.obj (m.blocks.size + 1) 0) 1 8
        Mem.store t15 (t14 - SInt.toU 64 (UInt.toS 32 (UInt.ofNat 64 k)))
        Mem.loadAgg (Ptr.obj (m.blocks.size + 1) 0) 16 8)
      M (.ok y) := by
  obtain ⟨h_size, q, h_ptr, h_len, h_reg⟩ := id h_a
  obtain ⟨i, o, rfl⟩ := region_obj h_reg
  have hsv : s.length = s.val.length := rfl
  have hk31 : k < 2 ^ 31 := by omega
  rw [toU_toS_len _ hk31, toInt_toS_len hk31]
  refine Sim.step_ex (hS.undefine (j := 1) rfl) fun M2 hS => ?_
  sim_by hS.load_ptr_agg (j := 0) rfl h_ptr
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := hS.region h_reg
  cases he
  sim_by run_add (es := 1) (i := (k : Int)) hb hl (by omega) (by rw [← hsv] at hsz; omega)
  refine Sim.step_ex ((hS.raw_bstr (j := 1) rfl).store_ptr (j := 1) rfl (CStr.decode_encode_obj _ _)) fun M3 hS => ?_
  sim_by hS.add8 (j := 0) rfl
  sim_by hS.load_len_agg (j := 0) rfl h_len
  sim_by hS.add8 (j := 1) rfl
  refine Sim.step_ex (hS.store_len (j := 1) rfl) fun M4 hS => ?_
  obtain ⟨v, M5, hrun, hS, h1, h2, h3⟩ := hS.loadAgg_bstr (j := 1) rfl
  refine Sim.tail (Sim.step hrun (Sim.leaf ?_))
  refine hS.left rfl rfl fun M' hU => ⟨hU, ⟨h1, _, h2, ?_, ?_⟩, i, o, k, h_ptr, ?_, hy, hk⟩
  · rw [h3]
    refine congrArg Except.ok (((uint_eq_iff _ _).mpr ?_))
    show ((BitVec.ofNat 64 s.length) - (BitVec.ofNat 64 k)).toNat = (BitVec.ofNat 64 y.val.length).toNat
    rw [hy, List.length_drop, ← hsv, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · rw [hy, Nat.cast_one, mul_one]
    exact Loop.region_drop h_reg k (by omega)
  · rw [h2, Nat.cast_one, mul_one]

/-- `bstr_cut (s, t.len)`, with where the view it returns lies. -/
theorem cut_steps (m : Mem) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_a : IsBstr m a s)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (hs : s.length < 2 ^ 31) (ht : t.length < 2 ^ 31) :
    Equal (fun r m' y => Unchanged m m' ∧ IsBstr m r y ∧ EndOf a s r y)
      (fun fuel => Misc.Misc.Bstr_h.bstr_cut fuel a (UInt.toS 32 (UInt.ofNat 64 t.length))) m
      (rmpv_stream.rmpv_misc.bstr.bstr_cut s
        (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len t))) := by
  obtain ⟨h_size, q, h_ptr, h_len, h_reg⟩ := id h_a
  obtain ⟨i, o, rfl⟩ := region_obj h_reg
  obtain ⟨y, hy, hyv⟩ := port_cut s t hs ht
  rw [hy]
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  refine Sim.step_ex (hS.storeAgg (j := 0) rfl h_size) fun M1 hS => ?_
  rw [ite_eq_right (by
    rw [i32_lt_test, Aeneas.Std.IScalar.lt_equiv]
    show ¬ SInt.toInt (UInt.toS 32 (UInt.ofNat 64 t.length)) < _
    rw [toInt_toS_len ht]
    exact not_lt.mpr (Int.natCast_nonneg _))]
  sim_by hS.add8 (j := 0) rfl
  sim_by hS.load_len_agg (j := 0) rfl h_len
  rw [toU_toS_len _ ht]
  have hgt : decide (UInt.ofNat 64 t.length > UInt.ofNat 64 s.length) = true ↔ s.length < t.length := by
    rw [decide_eq_true_iff]
    show (BitVec.ofNat 64 s.length).toNat < (BitVec.ofNat 64 t.length).toNat ↔ _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Sim.ite (fun h => ?_) (fun h => ?_)
  · sim_by hS.add8 (j := 0) rfl
    sim_by hS.load_len_agg (j := 0) rfl h_len
    rw [Nat.min_eq_right (by have := hgt.mp h; omega)] at hyv
    exact cut_rest h_a hs (Nat.le_refl _) hyv hS
  · rw [Nat.min_eq_left (by have := mt hgt.mpr h; omega)] at hyv
    exact cut_rest h_a hs (by have := mt hgt.mpr h; omega) hyv hS

theorem eatstart_end (m : Mem) (b : Nat) (a : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (hacc : AccessOk m b 0 16 8 true)
    (hby : bytesAt m b 0 16 = a.bytes) (hv : IsBstr m a s) (ho : OtherView (.obj b 0) a)
    (hs : s.length < 2 ^ 31) (c : Agg) (t : Aeneas.Std.Slice Aeneas.Std.U8) (hc : IsBstr m c t)
    (ht : t.length < 2 ^ 31) :
    Equal (fun r m' y => UnchangedIn m m' [(.obj b 0, 16)] ∧ y.1 = r ∧
        ∃ a', AccessOk m' b 0 16 8 true ∧ bytesAt m' b 0 16 = a'.bytes ∧ IsBstr m' a' y.2 ∧
          EndOf a s a' y.2)
      (fun fuel => Misc.Misc.Bstr_c.bstr_eatstart fuel (.obj b 0) c) m
      (rmpv_stream.rmpv_misc.bstr.bstr_eatstart s t) := by
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  have hold : ∀ {fr : List Slot} {M : Mem}, St (Still m 1) m.blocks.size fr M →
      (Mem.loadAgg (.obj b 0) 16 8).run M = .ok (a, M) := fun hS => by
    have hsame := hS.world.old b (accessOk_lt hacc)
    rw [run_loadAgg_if, ite_eq_left ((accessOk_local hsame _ _ _ _).mpr (accessOk_read_of_write hacc)),
      bytesAt_local hsame, hby]
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart
  refine Sim.step_ex (hS.storeAgg (j := 0) rfl hc.1) fun M1 hS => ?_
  sim_by hold hS
  sim_by hS.loadAgg (j := 0) rfl
  refine Sim.call (starts_steps _ _ _ (hS.bstr hv) _ _ (hS.bstr hc)) (by sim_fuel_mono) ?_
  rintro r M2 y - ⟨hU, rfl⟩
  have hS2 := hS.call hU
  replace hS := hS2
  cases y with
  | false =>
    refine Sim.ite (fun _ => ?_) (fun h => absurd rfl h)
    refine Sim.leaf (hS.left rfl rfl fun M' hU => ⟨Equiv.Host.unchangedIn_of_unchanged hU _, rfl, a, ?_⟩)
    have hsame : M'.blocks[b]? = m.blocks[b]? := by
      have hlt := accessOk_lt hacc
      rw [hU.2.1 b hlt, Array.getElem?_eq_getElem hlt]
    refine ⟨(accessOk_local hsame _ _ _ _).mpr hacc, (bytesAt_local hsame _ _).trans hby,
      hv.still hU, ?_⟩
    obtain ⟨-, q, hq, -, i, o, blk, rfl, -⟩ := hv
    exact ⟨i, o, 0, hq, by simpa using hq, rfl, Nat.zero_le _⟩
  | true =>
    refine Sim.ite (fun h => absurd h (by decide)) (fun _ => ?_)
    sim_by hold hS
    sim_by hS.add8 (j := 0) rfl
    sim_by hS.load_len_agg (j := 0) rfl hc.2.choose_spec.2.1
    simp only [ite_true, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    refine Sim.call (cut_steps _ _ _ (hS.bstr hv) _ hs ht) (by sim_fuel_mono) ?_
    rintro r M3 y - ⟨hU, hy, hend⟩
    have hsb : Equiv.SameBlock [a] r := by
      obtain ⟨i, o, k, h1, h2, -⟩ := id hend
      exact ⟨a, List.mem_singleton.mpr rfl, i, o, _, h1, h2⟩
    replace hS := hS.call hU
    obtain ⟨M4, hrun, hS4, hacc4, hby4, hsame4⟩ := hS.wrote_store rfl ⟨b, 0, rfl, hacc⟩ hy.1
    sim_by hrun
    have hr : IsBstr m r y := hS2.view hy hsb hv
    have hor : OtherView (.obj b 0) r := OtherView.same (fun x hx => by
      obtain rfl : x = a := by simpa using hx
      exact ho) hsb
    refine Sim.leaf (hS4.left_wrote rfl rfl fun M' hin hU => ?_)
    have hsame : M'.blocks[b]? = (callerOf m.blocks.size M4).blocks[b]? := by
      have hlt := accessOk_lt hacc4
      rw [hU.2.1 b hlt, Array.getElem?_eq_getElem hlt]
    refine ⟨unchangedIn_unchanged hin hU, rfl, r, (accessOk_local hsame _ _ _ _).mpr hacc4,
      (bytesAt_local hsame _ _).trans hby4, (hr.other hor hsame4).still hU, ?_⟩
    exact hend

/-- `bstr0`: the view starts at the string, and the string is one of what it
views: what comes after its first NUL is not looked at. -/
theorem bstr0_text (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_p : IsCStr m p s) :
    Equal (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ Agg.get Ptr r 0 = .ok p ∧ IsCStr m' p y)
      (fun fuel => Stream.Misc.Bstr_h.bstr0 fuel p) m (rmpv_stream.rmpv_misc.bstr.bstr0 s) := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl,
    show @Stream.Misc.Bstr_h.bstr0 = @Misc.Misc.Bstr_h.bstr0 by with_unfolding_all rfl]
  have h : Equal (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ PtrBlock [p] r ∧ StartsAt p r)
      (fun fuel => Misc.Misc.Bstr_h.bstr0 fuel p) m (rmpv_misc.bstr.bstr0 s) := by
    equiv_tier2 [Misc.Misc.Bstr_h.bstr0, rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen]
  refine Sim.equal ?_
  refine Sim.port (bind_pure (rmpv_misc.bstr.bstr0 s)).symm ?_
  refine Sim.tail (Sim.call h (by sim_fuel_mono) ?_)
  rintro r M y hy ⟨hU, hr, -, hst⟩
  refine Sim.leaf ⟨y, rfl, hU, hr, hst, ?_⟩
  exact region_frame (h_p.content hy) (unchanged_frame hU)

/-- A view that is the end of a string's text is a string: the NUL after
the text is after the view. -/
theorem EndOf.text {m : Mem} {a a' : Agg} {p : Ptr} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : EndOf a s a' y) (ha : Agg.get Ptr a 0 = .ok p) (hs : IsCStr m p s) :
    ∃ q, Agg.get Ptr a' 0 = .ok q ∧ q ≠ .null ∧ IsCStr m q y := by
  obtain ⟨i, o, k, h1, h2, h3, h4⟩ := h
  rw [ha] at h1
  cases h1
  refine ⟨_, h2, nofun, ?_⟩
  have := Loop.region_drop hs k (by rw [List.length_append]; omega)
  rwa [List.drop_append_of_le_length h4, ← h3] at this

/-- `bstr_eatstart0 (&s, prefix)`, with where what is left lies. -/
theorem eatstart0_end (m : Mem) (b : Nat) (a : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (hacc : AccessOk m b 0 16 8 true)
    (hby : bytesAt m b 0 16 = a.bytes) (hv : IsBstr m a s) (ho : OtherView (.obj b 0) a)
    (hs : s.length < 2 ^ 31) (p : Ptr) (t : Aeneas.Std.Slice Aeneas.Std.U8) (hp : IsCStr m p t)
    (ht : t.length < 2 ^ 31) :
    Equal (fun r m' y => UnchangedIn m m' [(.obj b 0, 16)] ∧ y.1 = r ∧
        ∃ a', AccessOk m' b 0 16 8 true ∧ bytesAt m' b 0 16 = a'.bytes ∧ IsBstr m' a' y.2 ∧
          OtherView (.obj b 0) a' ∧ EndOf a s a' y.2)
      (fun fuel => @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fuel⟩ fuel (.obj b 0) p)
      m (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 s t) := by
  refine equal_c_congr (c' := fun fuel => Misc.Misc.Bstr_h.bstr_eatstart0 fuel (.obj b 0) p)
    (by with_unfolding_all rfl) ?_
  refine Sim.equal ?_
  unfold Misc.Misc.Bstr_h.bstr_eatstart0 rmpv_stream.rmpv_misc.bstr.bstr_eatstart0
  sim_head
  refine Sim.call (bstr0_text m p t hp) (by sim_fuel_mono) ?_
  rintro c M1 t1 ht1 ⟨hU, hc, -, -⟩
  have hsame : M1.blocks[b]? = m.blocks[b]? := by
    have hlt := accessOk_lt hacc
    rw [hU.2.1 b hlt, Array.getElem?_eq_getElem hlt]
  refine Sim.port (bind_pure (rmpv_stream.rmpv_misc.bstr.bstr_eatstart s t1)).symm ?_
  refine Sim.tail (Sim.call (eatstart_end M1 b a s ((accessOk_local hsame _ _ _ _).mpr hacc)
    ((bytesAt_local hsame _ _).trans hby) (hv.still hU) ho hs c t1 hc
    (by have := port_bstr0_len ht1; have : t1.length ≤ t.length := this; omega)) (by sim_fuel_mono) ?_)
  rintro r M2 y - ⟨hin, hr, a', h1, h2, h3, h4⟩
  refine Sim.leaf ⟨y, rfl, unchanged_unchangedIn hU hin, hr, a', h1, h2, h3, ?_, h4⟩
  obtain ⟨i, o, k, h5, h6, -⟩ := h4
  exact OtherView.same (fun x hx => by
    obtain rfl : x = a := by simpa using hx
    exact ho) ⟨a, List.mem_singleton.mpr rfl, i, o, _, h5, h6⟩

/-- The view of a string whose block was there at the call is in no local. -/
theorem other_start {m : Mem} {a : Agg} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s)
    (hp : Agg.get Ptr a 0 = .ok p) (j : Nat) : OtherView (.obj (m.blocks.size + j) 0) a := by
  obtain ⟨b, o, blk, rfl, hb, -⟩ := h
  refine other_of fun i o' hg => ?_
  rw [hp] at hg
  cases hg
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- What `%.*s` prints of a view: its length and its start. -/
theorem view_args {M : Mem} {q : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M q y)
    (hy : y.length < 2 ^ 31) :
    Host.ArgsAre M [VArg.sint "int" (UInt.toS 32 (UInt.ofNat 64 y.length)), VArg.ptr "char" q]
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [
        rmpv_stream.rmpv_misc.cprintf.CArg.Int (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len y)),
        rmpv_stream.rmpv_misc.cprintf.CArg.Str (some y)])).val :=
  ⟨⟨rfl, by rw [toInt_toS_len hy, PrintPort.hcast_len y hy]⟩, h, trivial⟩

/-- The port's `bstrdup0` copies no NUL. -/
theorem cut_no_nul {l : List Aeneas.Std.U8} {n : Nat} : ∀ b ∈ cut l n, b ≠ (⟨0⟩ : Aeneas.Std.U8) := by
  intro b hb h
  have := CStr.mem_takeWhile_imp hb
  rw [h] at this
  exact absurd this (by decide)

/-- `bstr0` of the port, for the string's text at another time. -/
theorem text_of {M : Mem} {p : Ptr} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M p s)
    (hy : rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok y) : IsCStr M p y := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl] at hy
  exact h.content hy

end Equiv.StreamGen
