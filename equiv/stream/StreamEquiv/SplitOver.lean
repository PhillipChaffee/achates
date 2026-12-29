import StreamEquiv.CbSteps
import Equiv.SimSplit
import Equiv.SimKept

/-!
# The protocol cut off a URL, over the caller's own `struct bstr`

`mp_split_proto (range, &range)` leaves the rest of `range` in the struct it
was read from. `split_proto_over` says so with the block the rest points into:
the block the URL is in.
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n j b : Nat} {o : Int} {fr : List Slot}

/-- The state after a callee that wrote a local and a `struct bstr` of the
caller's: the caller's blocks are as they were but for those 16 bytes. -/
theorem St.wrote_both {Q : Array MByte → Prop} (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 16 8 Q)) (hb : b < m.blocks.size)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 16), (.obj b o, 16)]) :
    St (Wrote m n [(.obj b o, 16)] (callerOf m.blocks.size M')) m.blocks.size (fr.set j (rawS 16 8)) M' := by
  have hW := hS.world
  have hszM := hW.size
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  have hcsz : (callerOf m.blocks.size M').blocks.size = m.blocks.size := callerOf_size (by have := hU.1; omega)
  have hsame : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → i ≠ b → M'.blocks[i]? = M.blocks[i]? :=
    fun i hi h1 h2 => StreamGen.unchangedIn_other hU hi fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, _, rfl, Ne.symm h1⟩
      · exact ⟨_, _, rfl, Ne.symm h2⟩
  refine ⟨⟨hcsz, ⟨Nat.le_of_eq hcsz.symm, fun i hi => ?_, fun i hi hk => absurd hi (by omega)⟩,
    Nat.le_trans hszM hU.1, fun i hi => (callerOf_get hi).symm, fun i blk hi hblk => ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by simpa [hn] using hi) f⟩
  · obtain ⟨blk, h1, h2, h3, h4⟩ := hU.2.1 i (by omega)
    have hMi : M.blocks[i]'(by omega) = m.blocks[i] := by
      have := hW.old i hi
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [hMi] at h2 h3 h4
    refine ⟨blk, (callerOf_get hi).trans h1, h2, h3, fun a ha => h4 a fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (by omega)
    · exact ha _ (List.mem_singleton_self _)
  · by_cases hM : i < M.blocks.size
    · rw [hsame i hM (by omega) (by omega)] at hblk
      exact hW.past i blk hi hblk
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hblk
      exact hU.2.2 i hlt (by omega)
  · rw [List.getElem?_set] at hi
    split at hi
    · rename_i he
      subst he
      split at hi
      · cases hi
        exact StreamGen.unchangedIn_slot hU (hS.slots j _ hj)
      · cases hi
    · rename_i hne
      obtain ⟨blk, hbk, hs⟩ := hS.slots i t hi
      have hi' := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨blk, (hsame _ (Array.getElem?_eq_some_iff.mp hbk).1 (by omega) (by omega)).trans hbk, hs⟩

/-- A view a callee left in the caller's slot, once the callee's locals are
gone: its bytes and the block it points into are the caller's. -/
theorem BstrIn.kept {M m' : Mem} {b k : Nat} {o : Int} {s x : Aeneas.Std.Slice Aeneas.Std.U8} {path : Agg}
    (h : BstrIn M (.obj b o) s) (hv : SlotView M (.obj b o) [path]) (hb : b < k)
    (hp : IsBstr m path x) (hk : m.blocks.size ≤ k) (hs : ∀ i, i < k → m'.blocks[i]? = M.blocks[i]?) :
    BstrIn m' (.obj b o) s ∧ SlotView m' (.obj b o) [path] := by
  obtain ⟨b1, o1, a, he, hacc, hby, ⟨hsz, q, hq, hl, hr⟩, ho⟩ := h
  cases he
  obtain ⟨b2, o2, he, -, h1⟩ := hv
  cases he
  have hby' : bytesAt m' b o 16 = bytesAt M b o 16 := by
    unfold bytesAt blockOf
    rw [hs b hb]
  have hacc' : AccessOk m' b o 16 8 true := accessOk_same_block (hs b hb) hacc
  refine ⟨⟨b, o, a, rfl, hacc', hby'.trans hby, ⟨hsz, q, hq, hl, ?_⟩, ho⟩, b, o, rfl, accessOk_lt hacc', by
    rw [hby']; exact h1⟩
  obtain ⟨i, x1, rfl⟩ := region_obj hr
  obtain ⟨-, q', hq', -, hr'⟩ := hp
  obtain ⟨i', x2, rfl⟩ := region_obj hr'
  have hlt := region_lt hr'
  rw [hby] at h1
  obtain ⟨u, hu, c, c1, c2, h2, h3⟩ := h1
  obtain rfl := List.mem_singleton.mp hu
  rw [hq'] at h2
  rw [hq] at h3
  cases h2
  cases h3
  exact region_at_block (hs _ (by omega)) hr

end

end Equiv

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- `mp_split_proto (path, out)` where `out` holds a view into the block of
`path`. What the function returns is not claimed: `out`'s caller drops it. -/
theorem split_proto_over (m : Mem) (h_statics : StaticsReady Stream.Statics.init m)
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
    (path : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_path : IsBstr m path s)
    (hs : s.length < 2 ^ 31) (b : Nat) (o : Int) (h_out : BstrIn m (.obj b o) s)
    (h_view : SlotView m (.obj b o) [path]) (h_other : OtherView (.obj b o) path)
    (h_tok : ∀ i k, Stream.Statics.str_156 = .obj i k → b ≠ i) :
    Equal (fun _ m' y => UnchangedIn m m' [(.obj b o, 16)] ∧ BstrIn m' (.obj b o) y.2 ∧
        SlotView m' (.obj b o) [path] ∧ y.2.length ≤ s.length)
      (fun fuel => @Stream.Misc.Path_utils_c.mp_split_proto ⟨Misc.Misc.Bstr_c.bstr_split_tok fuel⟩ fuel path
        (.obj b o))
      m (rmpv_stream.rmpv_misc.path_utils.mp_split_proto s s) := by
  have h_slot : BstrSlot m (.obj b o) := by
    obtain ⟨b', o', a, he, hacc, -⟩ := h_out
    exact ⟨b', o', he, hacc⟩
  have hb : b < m.blocks.size := by
    obtain ⟨b', o', he, h, -⟩ := h_view
    cases he
    exact h
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  refine Sim.step_ex (hS.storeAgg (j := 0) rfl h_path.1) fun M1 hS => ?_
  sim_by hS.loadAgg (j := 0) rfl
  refine Sim.call (h_url _ (hS.statics h_statics) _ _ (hS.bstr h_path)) (by sim_fuel_mono) ?_
  rintro _ M2 c - ⟨hU, rfl⟩
  replace hS := hS.call hU
  clear hU
  cases c with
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
    refine hS.left rfl (y := (e, s)) (by rw [if_neg (by decide), he]; exact Aeneas.Std.bind_ok _ _) fun m' hU => ⟨?_, h_out.frame (unchanged_frame hU), h_view.frame (unchanged_frame hU), le_refl _⟩
    exact Host.unchangedIn_of_unchanged hU _
  | true =>
    refine Sim.ite (fun h => absurd h (by decide)) (fun _ => ?_)
    refine Sim.step_ex (hS.undefine (j := 1) rfl) fun M3 hS => ?_
    sim_by hS.loadAgg (j := 0) rfl
    have h_path' := hS.bstr h_path
    have ht := (protocol_texts (hS.statics h_statics)).2
    have ht0 := (protocol_texts h_statics).2
    refine Sim.port (if_pos rfl) ?_
    refine Sim.port (Aeneas.Std.bind_ok _ _) ?_
    have h_slot' : BstrSlot M3 (.obj b o) := by
      obtain ⟨b', o', he, hacc⟩ := h_slot
      cases he
      refine ⟨b, o, rfl, ?_⟩
      unfold AccessOk at hacc ⊢
      rw [hS.old b hb]
      exact hacc
    refine Sim.call (h_split _ _ _ h_path' _ _ ht _ (hS.bstrSlot (j := 1) rfl) _ h_slot'
      h_path.other_local (IsCStr.null_other_local ht0) (.inl (by omega)) h_other
      (fun b1 o1 b2 o2 h1 h2 => by cases h1; exact h_tok _ _ h2) hs) (by sim_fuel_mono) ?_
    rintro r M5 ⟨c, l, u⟩ hy ⟨hU, rfl, -, -, hB2, hV2⟩
    replace hS := hS.wrote_both rfl (j := 1) rfl hb hU
    obtain ⟨v, hrun, -, -⟩ := hS.loadAgg_all (j := 1) rfl (.inr rfl)
    refine Sim.tail ?_
    refine Sim.step hrun ?_
    refine Sim.leaf (hS.left_wrote rfl rfl fun m' h1 h2 => ?_)
    have hszm : (callerOf m.blocks.size M5).blocks.size = m.blocks.size := hS.world.bsize
    have hk := hB2.kept hV2 hb h_path (le_refl _) (m' := m') fun i hi => by
      rw [h2.2.1 i (by omega), ← callerOf_get (M := M5) hi, Array.getElem?_eq_getElem (by omega)]
    exact ⟨unchangedIn_unchanged h1 h2, hk.1, hk.2,
      split_tok_right ((show @rmpv_stream.rmpv_misc.bstr.bstr_split_tok = @rmpv_misc.bstr.bstr_split_tok by
        with_unfolding_all rfl) ▸ hy)⟩

end Equiv.StreamGen
