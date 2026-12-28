import Equiv.OneMade
import Equiv.SimMade
import Equiv.SimTags
import Misc
import MiscRec
import Stream
import StreamRec

/-!
# The copies of a string a stream keeps

`bstrdup`, `bstrdup0` and `bstr_decode_hex` (misc/bstr.c, misc/bstr.h) as
callees whose result a stream keeps: the pointer they return is the start of
the one allocation they made (`OneMade`), which is under the parent they were
given.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv

/-- The agg `r` is `{.obj nb 0, n}`. -/
def ViewOf (r : Agg) (nb n : Nat) : Prop :=
  r.bytes.size = 16 ∧ Agg.get Ptr r 0 = .ok (.obj nb 0) ∧ Agg.get U64 r 8 = .ok (UInt.ofNat 64 n)

theorem txtS_new {p : Nat} {bs : List Aeneas.Std.U8} {al : Nat} :
    txtS (some p) bs
      { data := (bs.map byte).toArray, align := al, kind := .talloc, parent := some p } := by
  refine ⟨rfl, rfl, rfl, rfl, by simp, fun i h => by simp [h]⟩

theorem bstrdup_made (m : Mem) (p : Nat) (hp : TallocParent m (.obj p 0)) (str : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s) (hs : s.length < allocBound) :
    Equal (fun r m' y => y.val = s.val ∧ ∃ nb, ViewOf r nb s.length ∧
        OneMade (fun _ => False) m m' nb (txtS (some p) s.val))
      (fun fuel => Stream.Misc.Bstr_h.bstrdup fuel (.obj p 0) str) m
      (rmpv_stream.rmpv_misc.bstr.bstrdup s) := by
  obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h_str
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  have hsl : s.length = s.val.length := by simp
  have hn : (UInt.ofNat 64 s.length).toNat = s.val.length := by
    unfold allocBound at hs
    exact (Nat.mod_eq_of_lt (show s.length < 2 ^ 64 by omega)).trans hsl
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_steps
  sim_by run_ta_xmemdup (tallocParent_frame hp (hS.still rfl).old) ((hS.still rfl).region hr) hn
    (by rw [hn]; unfold allocBound at hs; unfold Mem.allocLimit; omega)
  replace hS := hS.hold rfl (txtS_new (p := p) (bs := s.val) (al := 16))
  sim_by run_ta_dbg_set_loc (tallocParent_obj (by simp) (by simp) (by simp)) _
  refine Sim.step_ex (hS.store_ptr (j := 1) rfl (CStr.decode_encode_obj _ _)) fun M1 hS => ?_
  sim_head
  obtain ⟨v, M2, hrun, hS, h1, h2, h3⟩ := hS.loadAgg_bstr (j := 1) rfl
  refine Sim.tail (Sim.step hrun (Sim.leaf ?_))
  exact hS.hold_left rfl (to_vec_u8 s) fun M' hM => ⟨rfl, _, ⟨h1, h2, h3⟩, hM⟩

theorem bstrdup0_made (m : Mem) (p : Nat) (hp : TallocParent m (.obj p 0)) (str : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s) (hs : s.length < allocBound) :
    Equal (fun r m' y => y.val = cut s.val s.length ∧ ∃ nb, r = .obj nb 0 ∧
        OneMade (fun _ => False) m m' nb (txtS (some p) (y.val ++ [⟨0⟩])))
      (fun fuel => Stream.Misc.Bstr_h.bstrdup0 fuel (.obj p 0) str) m
      (rmpv_stream.rmpv_misc.bstr.bstrdup0 s) := by
  obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h_str
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  have hsl : s.length = s.val.length := by simp
  have hn : (UInt.ofNat 64 s.length).toNat = s.val.length := by
    unfold allocBound at hs
    exact (Nat.mod_eq_of_lt (show s.length < 2 ^ 64 by omega)).trans hsl
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_steps
  refine Sim.step (run_ta_xstrndup (tallocParent_frame hp (hS.still rfl).old) ((hS.still rfl).region hr) (Nat.le_of_eq hn)
    (by rw [← hsl];  unfold allocBound at hs; unfold Mem.allocLimit; omega)) (Sim.leaf ?_)
  obtain ⟨v, hy, hv⟩ : ∃ v, rmpv_stream.rmpv_misc.bstr.bstrdup0 s = .ok v ∧
      v.val = cut s.val s.length := by
    rw [show @rmpv_stream.rmpv_misc.bstr.bstrdup0 = @rmpv_misc.bstr.bstrdup0 by
      with_unfolding_all rfl]
    exact ⟨_, strndup_ok s (Aeneas.Std.Slice.len s), Aeneas.Std.Slice.from_val _ _⟩
  rw [show (UInt.ofNat 64 s.length).toNat = s.length from hn.trans hsl.symm]
  replace hS := hS.hold rfl (txtS_new (p := p) (bs := cut s.val s.length ++ [⟨0⟩]) (al := 16))
  exact hS.hold_left rfl hy fun M' hM => ⟨hv, M.blocks.size, rfl, by rw [hv]; exact hM⟩

/-- The array `bstr_decode_hex` fills: `cap` bytes, the first of which are
`bs`. -/
def fillS (p cap : Nat) (bs : List Aeneas.Std.U8) : Slot := fun blk =>
  txtS (some p) bs blk ∧ blk.data.size = cap ∧ blk.readonly = false

theorem fillS_new {p cap : Nat} : fillS p cap []
    { data := Array.replicate cap .undef, align := 16, kind := .talloc, parent := some p } :=
  ⟨⟨rfl, rfl, rfl, rfl, Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero i)⟩,
    Array.size_replicate, rfl⟩

theorem fillS_push {p cap : Nat} {bs : List Aeneas.Std.U8} {blk : Block} {x : Aeneas.Std.U8}
    (h : fillS p cap bs blk) (hc : bs.length < cap) :
    fillS p cap (bs ++ [x]) { blk with data := write blk.data bs.length #[byte x] } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := h
  refine ⟨⟨h1, h2, h3, h4, by simp [size_write]; omega, fun i hi => ?_⟩, by simp [size_write, h7], h8⟩
  simp only [List.length_append, List.length_singleton] at hi
  rw [getElem?_write]
  by_cases h : i = bs.length
  · subst h
    rw [ite_eq_left ⟨Nat.le_refl _, by simp, by omega⟩]
    simp
  · rw [ite_eq_right (by simp; omega), h6 i (by omega), List.getElem_append_left (by omega)]

theorem sshl_undef {a : I32} {n : Int} (e : Err) (h : SInt.shl a n = .error e) : Undefined e := by
  rw [fill_c_sshl] at h
  split at h
  · cases h; trivial
  split at h
  · cases h; trivial
  split at h
  · cases h
  · cases h; trivial

theorem sshl_four {a c : I32} (h : SInt.shl a (SInt.toInt (4 : I32)) = .ok c) : c = ⟨a.bv <<< 4⟩ := by
  rw [fill_toInt_four, fill_c_sshl] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact (Except.ok.inj h).symm
  · cases h

theorem index_usize_get (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (h : i.val < s.val.length) : s.index_usize i = .ok s.val[i.val] := by
  unfold Aeneas.Std.Slice.index_usize
  rw [show s[i]? = some s.val[i.val] from List.getElem?_eq_getElem h]

theorem sint_of_toInt {a b : I32} (h : a.toInt = b.toInt) : a = b := by
  cases a
  cases b
  exact congrArg _ (BitVec.eq_of_toInt_eq h)

/-- The loop of `bstr_decode_hex` at the start of a round: the C side has the
count and the array of the port's vector, and a view of the digits left. -/
def HexInv (m : Mem) (p qb nb n : Nat) (c : Option Bool × I32) (M : Mem)
    (st : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  ∃ (v : Agg) (o' : Int), c = (none, SInt.ofInt 32 st.2.val.length) ∧ v.bytes.size = 16 ∧
    Agg.get Ptr v 0 = .ok (.obj qb o') ∧ Agg.get U64 v 8 = .ok (UInt.ofNat 64 st.1.val.length) ∧
    Region m (.obj qb o') st.1.val ∧ 2 * st.2.val.length + st.1.val.length ≤ n ∧
    St (Holding m 2 nb (fillS p (n / 2) st.2.val)) m.blocks.size [aggS v, rawS 16 8] M

/-- After it: the array, or at a byte that is no digit nothing. -/
def HexDone (m : Mem) (p nb n : Nat) (c : Option Bool × I32) (M : Mem)
    (r : Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))) : Prop :=
  ∃ v : Agg, (∃ a : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8, r = .ok (some a) ∧
      c = (none, SInt.ofInt 32 a.val.length) ∧ 2 * a.val.length ≤ n ∧
      St (Holding m 2 nb (fillS p (n / 2) a.val)) m.blocks.size [aggS v, rawS 16 8] M) ∨
    (r = .ok none ∧ c.1 = some false ∧ St (Still m 2) m.blocks.size [aggS v, rawS 16 8] M)

set_option maxHeartbeats 1000000 in
theorem bstr_decode_hex_made
    (h_digit : ∀ (m : Mem) (c : U8), Equal (fun r m' y => Unchanged m m' ∧ y = i32 r)
      (fun fuel => Stream.Misc.Bstr_c.h_to_i fuel c) m (rmpv_stream.rmpv_misc.bstr.h_to_i (u8 c)))
    (h_splice : ∀ (m : Mem) (a : Agg) (t : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m a t →
      ∀ i j : I32, Equal (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ SameBlock [a] r ∧
          TailAt a t r y (i32 i).val j)
        (fun fuel => Stream.Misc.Bstr_c.bstr_splice fuel a i j) m
        (rmpv_stream.rmpv_misc.bstr.bstr_splice t (i32 i) (i32 j)))
    (m : Mem) (h_parents : ParentsIn m) (p : Nat)
    (hp : TallocParent m (.obj p 0)) (hex : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_hex : IsBstr m hex s) (hs : s.length < allocBound) (o : Nat) {Q : Array MByte → Prop}
    (h_out : ∃ blk, m.blocks[o]? = some blk ∧ slotS 16 8 Q blk) :
    Equal (fun r m' y => match y with
        | none => r = false ∧ Unchanged m m'
        | some v => r = true ∧ ∃ nb a, ViewOf a nb v.val.length ∧
          OneMade (fun i => i = o) m m' nb (txtS (some p) v.val) ∧
          (∀ blk, m'.blocks[o]? = some blk → aggS a blk) ∧ v.val.length < allocBound)
      (fun fuel => Stream.Misc.Bstr_c.bstr_decode_hex fuel (.obj p 0) hex (.obj o 0)) m
      (rmpv_stream.rmpv_misc.bstr.bstr_decode_hex s) := by
  obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h_hex
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_steps
  have hsl : s.length = s.val.length := by simp
  have hs' : s.val.length < 2 ^ 20 := by rw [← hsl]; exact hs
  refine Sim.lift_ok (udiv_ofNat _ _ (by omega) (by rw [toU64_two]; decide)) ?_
  sim_by run_ta_calc_array_size_one _ _
  have hcap : (UInt.ofNat 64 (s.length / (SInt.toU 64 (2 : I32)).toNat)).toNat = s.val.length / 2 := by
    rw [toU64_two, uofNat_toNat_lt (by omega), hsl]
  sim_by run_ta_alloc_size (tallocParent_frame hp (hS.still rfl).old) _
    (by rw [hcap]; unfold Mem.allocLimit; omega)
  rw [hcap]
  replace hS := hS.hold rfl (fillS_new (p := p) (cap := s.val.length / 2))
  sim_by run_ta_dbg_set_loc (tallocParent_obj (by simp) (by simp) (by simp)) _
  have hport : rmpv_stream.rmpv_misc.bstr.bstr_decode_hex s =
      rmpv_stream.rmpv_misc.bstr.bstr_decode_hex_loop s (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) := by
    have h2 : (Aeneas.Std.Slice.len s / 2#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok _ :=
      Equiv.r_udiv _ _ (by decide)
    simp only [rmpv_stream.rmpv_misc.bstr.bstr_decode_hex, h2, Aeneas.Std.bind_ok]
    rfl
  rw [hport]
  simp only [Stream.Ta.Ta_h.ta_oom_p]
  sim_steps
  generalize M.blocks.size = nb at hS ⊢
  refine Sim.loop_end (b := (none, 0)) (rf := fun st => rmpv_stream.rmpv_misc.bstr.bstr_decode_hex_loop st.1 st.2)
    (HexInv m p qb nb s.val.length) (fun st => st.1.val.length) (HexDone m p nb s.val.length) (s := (s, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8))
    ⟨hex, qo, ?_, hv_size, hv_ptr, ?_, hr, ?_, hS⟩ ?_ ?_
  · rfl
  · rw [← hsl]; exact hv_len
  · simp
  · clear hS hport
    rintro _ M1 ⟨hx, arr⟩ ⟨v, o', rfl, hv1, hv2, hv3, hr1, hlen, hS⟩
    dsimp only at hv3 hr1 hlen hS ⊢
    rw [rmpv_stream.rmpv_misc.bstr.bstr_decode_hex_loop]
    sim_step
    sim_by hS.load_len_agg (j := 0) rfl hv3
    have hxl : hx.length = hx.val.length := by simp
    have hx20 : hx.val.length < 2 ^ 20 := by omega
    have h_ge : (hx.len ≥ 2#usize) = (2 ≤ hx.val.length) := by
      rw [← hxl]
      exact propext ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
    have h_geC : (UInt.ofNat 64 hx.val.length ≥ SInt.toU 64 (2 : I32)) = (2 ≤ hx.val.length) := by
      show ((SInt.toU 64 (2 : I32)).toNat ≤ (UInt.ofNat 64 hx.val.length).toNat) = _
      rw [toU64_two, uofNat_toNat_lt (by omega)]
    simp only [h_ge, h_geC]
    refine Sim.ite (fun hc => ?_) (fun hc => ?_)
    · have h2 : ¬ 2 ≤ hx.val.length := by simpa using hc
      refine Sim.leaf (Round.done ⟨v, .inl ⟨arr, ite_eq_right h2, rfl, by omega, hS⟩⟩)
    have hx2 : 2 ≤ hx.val.length := by
      by_contra h
      exact hc (by simp [h])
    refine Sim.port (ite_eq_left hx2) ?_
    have e0 : hx.index_usize 0#usize = .ok (u8 (Loop.cU8 (hx.val[0]'(by omega)))) := by
      exact index_usize_get hx 0#usize (by show 0 < _; omega)
    have e1 : hx.index_usize 1#usize = .ok (u8 (Loop.cU8 (hx.val[1]'(by omega)))) := by
      exact index_usize_get hx 1#usize hx2
    have hrM := hS.region hr1
    simp only [e0, e1, Aeneas.Std.bind_ok, Aeneas.Std.lift]
    sim_by hS.load_ptr_agg (j := 0) rfl hv2
    sim_by Loop.rg_add0 hrM (fun _ _ => rfl) 1 0 (by omega) (by omega)
    sim_by Loop.rg_load hrM (fun _ _ => rfl) 0 (by omega) (by simpa using by omega)
    refine Sim.call (h_digit _ _) (by sim_fuel_mono) ?_
    rintro d1 M2 _ - ⟨hU, rfl⟩
    replace hS := hS.call hU
    have hrM := hS.region hr1
    sim_by hS.load_ptr_agg (j := 0) rfl hv2
    sim_by Loop.rg_add0 hrM (fun _ _ => rfl) 1 1 (by omega) (by omega)
    sim_by Loop.rg_load hrM (fun _ _ => rfl) 1 (by omega) (by simpa using by omega)
    refine Sim.call (h_digit _ _) (by sim_fuel_mono) ?_
    rintro d2 M3 _ - ⟨hU, rfl⟩
    replace hS := hS.call hU
    sim_by hS.loadAgg (j := 0) rfl
    sim_step
    sim_by hS.load_len_agg (j := 0) rfl hv3
    have hb : IsBstr M3 v hx := ⟨hv1, _, hv2, by rw [hxl]; exact hv3, hS.region hr1⟩
    have hj : Aeneas.Std.UScalar.hcast Aeneas.Std.IScalarTy.I32 hx.len =
        i32 (UInt.toS 32 (UInt.ofNat 64 hx.val.length)) := by
      show (⟨hx.len.bv.setWidth 32⟩ : Aeneas.Std.I32) = ⟨(BitVec.ofNat 64 hx.val.length).setWidth 32⟩
      refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, len_bv, hxl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show hx.val.length < 2 ^ 64 by omega)]
    rw [hj]
    refine Sim.call (h_splice _ _ _ hb 2 _) (by sim_fuel_mono) ?_
    rintro v1 M4 hx1 - ⟨hU, hb1, hsame, htail⟩
    replace hS := hS.call hU
    refine Sim.step_ex (hS.storeAgg (j := 0) rfl hb1.1) fun M5 hS => ?_
    obtain ⟨b1, o1, k, hk0, hk1, hk2, hk3⟩ := htail rfl (by omega)
    obtain rfl : k = 2 := by
      have := hk3 (by decide) (by rw [hxl]; have : (i32 2).val = 2 := by decide
                                  omega)
      have h2 : (i32 2).val = 2 := by decide
      omega
    obtain ⟨rfl, rfl⟩ : qb = b1 ∧ o' = o1 := by
      rw [hv2] at hk0
      cases hk0
      exact ⟨rfl, rfl⟩
    have hrel : ∀ blk, fillS p (s.val.length / 2) arr.val blk → blk.live = true ∧
        blk.kind = .talloc ∧ blk.dtor = none ∧ ∀ q, blk.parent = some q → q < m.blocks.size := by
      rintro blk ⟨⟨h1, h2, h3, h4, -⟩, -⟩
      refine ⟨h1, h2, h3, fun q hq => ?_⟩
      rw [h4] at hq
      cases hq
      rcases hp with hp | ⟨_, _, hp, hb, -⟩
      · cases hp
      · cases hp
        exact (Array.getElem?_eq_some_iff.mp hb).1
    have hl1 := hb1.2
    have hneg : ∀ d : I32, (d < 0) = (i32 d < 0#i32) := fun d => propext (i32_neg_iff d).symm
    simp only [hneg]
    by_cases hd1 : i32 d1 < 0#i32
    · refine Sim.port (ite_eq_left hd1) ?_
      simp only [hd1, decide_true, Bool.true_or, ite_true]
      refine Sim.step_ex (hS.hold_free rfl h_parents hrel) fun M6 hS => ?_
      exact Sim.leaf (Round.done ⟨v1, .inr ⟨rfl, rfl, hS⟩⟩)
    by_cases hd2 : i32 d2 < 0#i32
    · refine Sim.port ((ite_eq_right hd1).trans (ite_eq_left hd2)) ?_
      simp only [hd2, decide_true, Bool.or_true, ite_true]
      refine Sim.step_ex (hS.hold_free rfl h_parents hrel) fun M6 hS => ?_
      exact Sim.leaf (Round.done ⟨v1, .inr ⟨rfl, rfl, hS⟩⟩)
    refine Sim.port ((ite_eq_right hd1).trans (ite_eq_right hd2)) ?_
    simp only [hd1, hd2, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
    refine Sim.lift sadd_undef fun c hc => ?_
    have hc1 := (sadd_int hc).1
    rw [fill_toInt_ofNat _ (by omega)] at hc1
    rw [fill_toInt_ofNat _ (by omega)]
    obtain ⟨blk, hblk, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hS.world.holds
    sim_by run_add hblk h1 (by omega) (by rw [h7]; push_cast; omega)
    refine Sim.lift sshl_undef fun x hx' => ?_
    obtain rfl := sshl_four hx'
    rw [fill_rshl]
    obtain ⟨arr1, hpush, harr1⟩ := fill_push arr (Aeneas.Std.IScalar.hcast Aeneas.Std.UScalarTy.U8
      ((⟨(i32 d1).bv.shiftLeft 4⟩ : Aeneas.Std.I32) ||| i32 d2)) (by omega)
    simp only [Aeneas.Std.bind_ok, hpush]
    have hstore := run_storeBytes (bs := CVal.encode (SInt.toS 8 (SInt.bor ⟨d1.bv <<< 4⟩ d2)))
      (off := 0 + (arr.val.length : Int) * (1 : Nat)) (al := 1) hblk h1 (by omega)
      (by rw [encode_i8, h7]; simp; omega) h8 (.inl (by decide))
    refine Sim.step hstore ?_
    have ht : (0 + (arr.val.length : Int) * (1 : Nat)).toNat = arr.val.length := by omega
    rw [ht, encode_i8, fill_byte]
    refine Sim.leaf (Round.yield (hx1, arr1) rfl ⟨v1, o' + (2 : Nat), ?_, hb1.1, hk1, ?_, ?_, ?_, ?_⟩ ?_)
    · dsimp only
      rw [harr1]
      refine congrArg (Prod.mk none) (sint_of_toInt ?_)
      rw [hc1, fill_toInt_ofNat _ (by simp; omega)]
      simp
      decide
    · obtain ⟨-, -, -, h, -⟩ := hb1
      simpa using h
    · dsimp only
      rw [hk2]
      exact Loop.region_drop hr1 2 (by omega)
    · dsimp only
      rw [hk2, harr1]
      simp
      omega
    · dsimp only
      rw [harr1]
      exact hS.hold_put rfl fun blk h => fillS_push h (by omega)
    · dsimp only
      rw [hk2]
      simp
      omega
  · clear hport
    rintro c M1 ⟨v, ⟨a, hra, rfl, hlen, hS⟩ | ⟨hrn, hc, hS⟩⟩
    · dsimp only
      refine Sim.step_ex (hS.undefine (j := 1) rfl) fun M2 hS => ?_
      replace hS := hS.raw_bstr (j := 1) rfl
      refine Sim.step_ex (hS.store_ptr (j := 1) rfl (CStr.decode_encode_obj _ _)) fun M3 hS => ?_
      sim_by hS.add8 (j := 1) rfl
      rw [fill_toU_ofNat _ (by omega)]
      refine Sim.step_ex (hS.store_len (j := 1) rfl) fun M4 hS => ?_
      obtain ⟨v, M5, hrun, hS, h1, h2, h3⟩ := hS.loadAgg_bstr (j := 1) rfl
      sim_by hrun
      obtain ⟨M6, hrun, hQ⟩ := hS.hold_out rfl h_out h1
      sim_by hrun
      refine Sim.leaf (hQ rfl hra fun M' hM hA => ?_)
      obtain ⟨blk, hb, h⟩ := hM.holds
      exact ⟨rfl, nb, v, ⟨h1, h2, h3⟩, ⟨hM.size, hM.same, hM.kept, hM.at_new, ⟨blk, hb, h.1⟩, hM.dead⟩,
        hA, by unfold allocBound; omega⟩
    · obtain ⟨c1, c2⟩ := c
      cases hc
      refine Sim.leaf ?_
      rw [hrn]
      exact hS.left rfl rfl fun M' hU => ⟨rfl, hU⟩

end Equiv.StreamGen
