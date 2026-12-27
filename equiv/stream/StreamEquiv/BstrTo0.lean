import StreamEquiv.BstrMade
import Equiv.NullBstr
import Equiv.NullView
import Equiv.SimPair
import Equiv.Regrow
import Equiv.PortLen
import Equiv.StaticOnce

/-!
# The protocol of a URL, as an open keeps it

`mp_split_proto (url, NULL)` (misc/path_utils.c), whose result is a view of
the URL or `(bstr){0}`, and `bstrto0` (misc/bstr.h), which copies such a
`struct bstr`, NULL or not, into one allocation under the parent it is
given (`OneMade`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv

/-- The state after a callee that made one allocation. -/
theorem _root_.Equiv.St.hold_call {m M M' : Mem} {n nb : Nat} {s : Slot} {fr : List Slot}
    (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (h : OneMade (fun _ => False) M M' nb s) : St (Holding m n nb s) m.blocks.size fr M' := by
  have hsz := hS.world.size
  have h1 := h.at_new
  have h2 := h.size
  refine ⟨⟨by omega, fun i hi => (h.same i (by omega) id).trans (hS.world.old i hi), by omega, h.holds,
    fun i blk hi hne hb => h.dead i blk (by omega) hne hb, fun i blk h3 h4 hb =>
      hS.world.bare i blk h3 ((h.same i (by omega) id).symm.trans hb)⟩, fun j t hj => ?_,
    fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  obtain ⟨blk, hb, ht⟩ := hS.slots j t hj
  exact ⟨blk, (h.same _ (Array.getElem?_eq_some_iff.mp hb).1 id).trans hb, ht⟩

/-- `""` -/
def noText : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 0#usize [])

/-- `"://"` -/
def schemeText : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [58#u8, 47#u8, 47#u8])

/-- The two literals the C side has them in. -/
theorem protocol_texts {M : Mem} (h_statics : StaticsReady Stream.Statics.init M) :
    IsCStr M Stream.Statics.str_62 noText ∧ IsCStr M Stream.Statics.str_156 schemeText := by
  static_strings_once [Stream.Statics.str_62, Stream.Statics.str_156, noText, schemeText]
  exact ⟨by assumption, by assumption⟩

/-- `bstrto0`: a copy of the bytes up to a NUL, and a NUL; of none where the
`start` is NULL. -/
theorem bstrto0_made (m : Mem) (h_statics : StaticsReady Stream.Statics.init m) (p : Nat)
    (hp : TallocParent m (.obj p 0)) (str : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_str : IsBstrOrNull m str s) (hs : s.length < allocBound) :
    Equal (fun r m' y => y.val = cut s.val s.length ∧ ∃ nb, r = .obj nb 0 ∧
        OneMade (fun _ => False) m m' nb (txtS (some p) (y.val ++ [⟨0⟩])))
      (fun fuel => Stream.Misc.Bstr_h.bstrto0 fuel (.obj p 0) str) m
      (rmpv_stream.rmpv_misc.bstr.bstrto0 s) := by
  have h_empty : Region m Stream.Statics.str_62 [⟨0⟩] := (protocol_texts h_statics).1
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  rcases id h_str with h1 | h1
  · obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h1
    obtain ⟨qb, qo, rfl⟩ := region_obj hr
    refine Sim.step_ex (hS.storeAgg (j := 0) rfl hv_size) fun M1 hS => ?_
    sim_by hS.load_ptr_agg (j := 0) rfl hv_ptr
    sim_by hS.loadAgg (j := 0) rfl
    have h2 : IsBstr M1 str s := ⟨hv_size, _, hv_ptr, hv_len, (hS.still rfl).region hr⟩
    refine Sim.call_end (bstrdup0_made M1 p (tallocParent_frame hp (hS.still rfl).old) str s h2 hs)
      (by sim_fuel_mono) rfl ?_
    rintro r M2 y - ⟨hy, nb, rfl, hmade⟩
    exact Sim.leaf <| (hS.hold_call rfl hmade).hold_left rfl rfl fun M' hM => ⟨hy, nb, rfl, hM⟩
  · obtain ⟨hv_size, hv_ptr, hv_len, h0⟩ := id h1
    refine Sim.step_ex (hS.storeAgg (j := 0) rfl hv_size) fun M1 hS => ?_
    sim_by hS.load_ptr_agg (j := 0) rfl hv_ptr
    obtain ⟨qb, qo, hq⟩ := region_obj h_empty
    have h_empty' := h_empty
    rw [hq] at h_empty' ⊢
    sim_by Regrow.run_ta_xstrdup (c := []) (tallocParent_frame hp (hS.still rfl).old)
      ((hS.still rfl).region h_empty') (by simp) (by decide)
    have hy : ∃ v, rmpv_stream.rmpv_misc.bstr.bstrto0 s = .ok v ∧ v.val = cut s.val s.length := by
      rw [show @rmpv_stream.rmpv_misc.bstr.bstrto0 = @rmpv_misc.bstr.bstrdup0 by
        with_unfolding_all rfl]
      exact ⟨_, strndup_ok s (Aeneas.Std.Slice.len s), Aeneas.Std.Slice.from_val _ _⟩
    obtain ⟨v, hy, hv⟩ := hy
    have hv0 : v.val = [] := by rw [hv, h0]; simp [cut]
    replace hS := hS.hold rfl (txtS_new (p := p) (bs := ([] : List Aeneas.Std.U8) ++ [⟨0⟩]) (al := 16))
    exact Sim.leaf (hS.hold_left rfl hy fun M' hM => ⟨hv, M1.blocks.size, rfl, by rw [hv0]; exact hM⟩)

theorem index_none (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ e, Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
        { «end» := 0#usize } = .ok e ∧ e.val = [] := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left (by simp)]
  exact ⟨_, rfl, by simp [List.slice]⟩

/-- `mp_split_proto (path, NULL)`. The rest of the URL goes to a local that
nothing reads. -/
theorem split_proto_null (m : Mem) (h_statics : StaticsReady Stream.Statics.init m)
    (h_url : ∀ (m : Mem) (_ : StaticsReady Stream.Statics.init m) (a : Agg)
      (s : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m a s →
      Equal (fun r m' y => Unchanged m m' ∧ y = r) (fun fuel => Stream.Misc.Path_utils_c.mp_is_url fuel a) m
        (rmpv_stream.rmpv_misc.path_utils.mp_is_url s))
    (h_split : ∀ (m : Mem) (str : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m str s →
      ∀ (tok : Ptr) (t : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m tok t →
      ∀ (l : Ptr), BstrSlot m l → ∀ (r : Ptr), BstrSlot m r → OtherView l str → OtherBlock l tok →
      ApartAt l 16 r 16 → OtherView r str → OtherBlock r tok → s.length < 2 ^ 31 →
      Equal (fun r' m' y => UnchangedIn m m' [(l, 16), (r, 16)] ∧ y.1 = r' ∧ BstrIn m' l y.2.1 ∧
          SlotView m' l [str] ∧ BstrIn m' r y.2.2 ∧ SlotView m' r [str])
        (fun fuel => Misc.Misc.Bstr_c.bstr_split_tok fuel str tok l r) m
        (rmpv_stream.rmpv_misc.bstr.bstr_split_tok s t))
    (path : Agg) (s o : Aeneas.Std.Slice Aeneas.Std.U8) (h_path : IsBstr m path s)
    (hs : s.length < 2 ^ 31) :
    Equal (fun r m' y => Unchanged m m' ∧ IsBstrOrNull m r y.1 ∧ SameBlockOrNull [path] r ∧
        y.1.length ≤ s.length)
      (fun fuel => @Stream.Misc.Path_utils_c.mp_split_proto ⟨Misc.Misc.Bstr_c.bstr_split_tok fuel⟩ fuel path .null)
      m (rmpv_stream.rmpv_misc.path_utils.mp_split_proto s o) := by
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  refine Sim.step_ex (hS.storeAgg (j := 0) rfl h_path.1) fun M1 hS => ?_
  sim_by hS.loadAgg (j := 0) rfl
  refine Sim.call (h_url _ (hS.statics h_statics) _ _ (hS.bstr h_path)) (by sim_fuel_mono) ?_
  rintro _ M2 b - ⟨hU, rfl⟩
  replace hS := hS.call hU
  clear hU
  cases b with
  | false =>
    refine Sim.ite (fun _ => ?_) (fun h => absurd rfl h)
    refine Sim.step_ex (hS.undefine (j := 2) rfl) fun _ hS => ?_
    replace hS := hS.raw_bstr (j := 2) rfl
    refine Sim.step_ex (hS.store_ptr (j := 2) rfl (by rfl)) fun M3 hS => ?_
    sim_by hS.add8 (j := 2) rfl
    refine Sim.step_ex (hS.zero_len (j := 2) rfl) fun M4 hS => ?_
    obtain ⟨v, M5, hrun, hS, h1, h2, h3⟩ := hS.loadAgg_bstr (j := 2) rfl
    refine Sim.tail (Sim.step hrun (Sim.leaf ?_))
    obtain ⟨e, he, he0⟩ := index_none s
    refine hS.left rfl (y := (e, o)) (by rw [if_neg (by decide), he]; exact Aeneas.Std.bind_ok _ _) fun m' hU => ⟨hU, .inr ⟨h1, h2, h3, he0⟩, .inl h2, ?_⟩
    simp [he0]
  | true =>
    refine Sim.ite (fun h => absurd h (by decide)) (fun _ => ?_)
    refine Sim.step_ex (hS.undefine (j := 1) rfl) fun _ hS => ?_
    sim_by hS.loadAgg (j := 0) rfl
    refine Sim.step_ex (hS.undefine (j := 3) rfl) fun _ hS => ?_
    refine Sim.step_ex ((hS.raw_bstr (j := 3) rfl).store_ptr (j := 3) rfl (by rfl)) fun _ hS => ?_
    sim_by hS.add8 (j := 3) rfl
    refine Sim.step_ex (hS.zero_len (j := 3) rfl) fun M4 hS => ?_
    have h_path' := hS.bstr h_path
    have ht := (protocol_texts (hS.statics h_statics)).2
    have ht0 := (protocol_texts h_statics).2
    refine Sim.port (if_pos rfl) ?_
    refine Sim.port (Aeneas.Std.bind_ok _ _) ?_
    refine Sim.call (h_split _ _ _ h_path' _ _ ht _ (hS.bstrSlot (j := 1) rfl) _ (hS.bstrSlot (j := 3) rfl)
      h_path.other_local (IsCStr.null_other_local ht0) (.inl (by omega)) h_path.other_local
      (IsCStr.null_other_local ht0) hs) (by sim_fuel_mono) ?_
    rintro r M5 ⟨b, l, u⟩ hy ⟨hU, rfl, hB1, hV1, hB2, hV2⟩
    obtain ⟨pa, ul, hS, hp, hpb, -, -⟩ := hS.call_out_both (i := 1) (j := 3) rfl rfl (by decide) hU hB1 hV1 hB2 hV2 h_path
    refine Sim.tail ?_
    sim_by hS.loadAgg (j := 1) rfl
    refine Sim.leaf (hS.left rfl rfl fun m' hU => ⟨hU, .inl hp, .inr hpb, ?_⟩)
    exact split_tok_left ((show @rmpv_stream.rmpv_misc.bstr.bstr_split_tok = @rmpv_misc.bstr.bstr_split_tok by
      with_unfolding_all rfl) ▸ hy)

end Equiv.StreamGen
