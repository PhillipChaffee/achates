import StreamEquiv.BstrMade
import Equiv.LavfPort
import Equiv.Regrow
import Equiv.CStrMoved
import StreamEquiv.OpenSteps
import StreamEquiv.CbSteps
import Equiv.SimGrown
import Equiv.StaticOnce

/-!
# The path of a `file://` URL, as an open keeps it

`mp_file_url_to_filename` (stream/stream_file.c) as a callee whose result a
stream keeps: NULL and nothing made, or the start of the one allocation it
made (`OneMade`), which is under the parent it was given.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv

/-- `"file"` -/
abbrev fileText : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 4#usize [102#u8, 105#u8, 108#u8, 101#u8])

theorem file_text {M : Mem} (h_statics : StaticsReady Stream.Statics.init M) :
    IsCStr M Stream.Statics.str_60 fileText := by
  static_strings_once [Stream.Statics.str_60, fileText]
  assumption

/-- The world of a function whose callees make nothing that lives on, and
whose locals are no allocation's: `Still`, with what `Pristine` says of the
locals. -/
structure Alone (m : Mem) (n : Nat) (M : Mem) : Prop where
  still : Still m n M
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → i < m.blocks.size + n →
    M.blocks[i]? = some blk → blk.parent = none

section
variable {m M M' : Mem} {n : Nat} {fr : List Slot}

theorem Alone.call (h : Alone m n M) (hU : Unchanged M M') : Alone m n M' := by
  have hsz := h.still.size
  refine ⟨⟨Nat.le_trans hsz hU.1, fun i hi => ?_, fun i blk hi hb => ?_, h.still.dead⟩, fun i blk h1 h2 hb => ?_⟩
  · rw [hU.2.1 i (by omega), ← h.still.old i hi, Array.getElem?_eq_getElem]
  · by_cases hM : i < M.blocks.size
    · refine h.still.past i blk hi ?_
      rw [Array.getElem?_eq_getElem hM, ← hU.2.1 i hM, hb]
    · obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact hU.2.2 i h1 (by omega)
  · refine h.bare i blk h1 h2 ?_
    rw [Array.getElem?_eq_getElem (by omega), ← hU.2.1 i (by omega), hb]

instance : Quiet (Alone m n) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.still.size, fun h => h.still.old, fun h hU => h.call hU⟩

theorem _root_.Equiv.St.alone (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) :
    St (Alone m n) m.blocks.size fr M := by
  refine ⟨⟨(hS.still hn).world, fun i blk h1 _ hb => hS.world.bare i blk h1 hb⟩, hS.slots,
    fun M j f hj hd hW => ⟨hW.still.modify (hn ▸ hj) f, fun i blk h1 h2 hb => ?_⟩⟩
  simp only [Array.getElem?_modify] at hb
  split at hb
  · rename_i he
    subst he
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (congrArg Block.parent (hd x hx)).trans (hW.bare _ x h1 h2 hx)
  · exact hW.bare i blk h1 h2 hb

theorem _root_.Equiv.St.alone_still (hS : St (Alone m n) m.blocks.size fr M) (hn : fr.length = n) :
    St (Still m n) m.blocks.size fr M :=
  ⟨hS.world.still, hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩

/-- The state after a callee that made one allocation. -/
theorem _root_.Equiv.St.alone_hold {nb : Nat} {s : Slot} (hS : St (Alone m n) m.blocks.size fr M)
    (hn : fr.length = n) (h : OneMade (fun _ => False) M M' nb s) :
    St (Holding m n nb s) m.blocks.size fr M' := by
  have hsz := hS.world.still.size
  have h1 := h.at_new
  have h2 := h.size
  refine ⟨⟨by omega, fun i hi => (h.same i (by omega) id).trans (hS.world.still.old i hi), by omega,
    h.holds, fun i blk hi hne hb => ?_, fun i blk h3 h4 hb =>
      hS.world.bare i blk h3 h4 ((h.same i (by omega) id).symm.trans hb)⟩, fun j t hj => ?_,
    fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · by_cases hM : i < M.blocks.size
    · exact hS.world.still.past i blk hi ((h.same i hM id).symm.trans hb)
    · exact h.dead i blk (by omega) hne hb
  · obtain ⟨blk, hb, ht⟩ := hS.slots j t hj
    exact ⟨blk, (h.same _ (Array.getElem?_eq_some_iff.mp hb).1 id).trans hb, ht⟩

end

/-- The bytes an allocation holds, rewritten in place by a callee that keeps
a C string in it. -/
theorem _root_.Equiv.St.hold_rewrite {m M M' : Mem} {n nb : Nat} {par : Option Nat} {fr : List Slot}
    {l : List Aeneas.Std.U8} {k : Nat} {w : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Holding m n nb (txtS par l)) m.blocks.size fr M) (hn : fr.length = n)
    (hU : UnchangedIn M M' [(.obj nb 0, k)]) (hw : IsCStr M' (.obj nb 0) w) :
    St (Holding m n nb (txtS par (w.val ++ [⟨0⟩]))) m.blocks.size fr M' := by
  have hW := hS.world
  have hsz := hW.size
  have hnew := hW.at_new
  have hother : ∀ i, i < M.blocks.size → i ≠ nb → M'.blocks[i]? = M.blocks[i]? := fun i hi hne =>
    unchangedIn_other hU hi fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨nb, 0, rfl, Ne.symm hne⟩
  obtain ⟨blk, hb, h1, h2, h3, h4, -, -⟩ := hW.holds
  obtain ⟨hnl, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, -, -⟩ := hU.2.1 nb hnl
  rw [hbe] at he
  obtain ⟨b, o, blk2, hp, hb2, -, -, hlen, hget⟩ := hw
  cases hp
  obtain rfl := Option.some.inj (hb'.symm.trans hb2)
  refine ⟨⟨Nat.le_trans hW.size hU.1, fun i hi => (hother i (by omega) (by omega)).trans (hW.old i hi),
    hW.at_new, ⟨blk', hb', (congrArg Block.live he).trans h1, (congrArg Block.kind he).trans h2,
      (congrArg Block.dtor he).trans h3, (congrArg Block.parent he).trans h4, by simp at hlen ⊢; omega,
      fun i hi => by simpa using hget i hi⟩, fun i x hi hne hx => ?_, fun i x h5 h6 hx =>
        hW.bare i x h5 h6 ((hother i (by omega) (by omega)).symm.trans hx)⟩, fun j t hj => ?_,
    fun M j f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · by_cases hM : i < M.blocks.size
    · exact hW.dead i x hi hne ((hother i hM hne).symm.trans hx)
    · obtain ⟨h7, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
      exact hU.2.2 i h7 (by omega)
  · obtain ⟨x, hx, ht⟩ := hS.slots j t hj
    have hjl : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨x, (hother _ (Array.getElem?_eq_some_iff.mp hx).1 (by omega)).trans hx, ht⟩

/-- `mp_file_url_to_filename`: NULL, or the one allocation it made under its
parent, which starts with the path. The hypotheses are the theorems of the
functions it calls. -/
theorem file_url_made (m : Mem) (h_statics : StaticsReady Stream.Statics.init m)
    (inst_strncasecmp : Misc.Ext.strncasecmp)
    (h_split : ∀ (m : Mem), StaticsReady Stream.Statics.init m → ∀ (path : Agg)
      (s : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m path s → ∀ (out : Ptr)
      (o : Aeneas.Std.Slice Aeneas.Std.U8), BstrIn m out o → OtherView out path → s.length < 2 ^ 31 →
      Equal (fun r m' y => UnchangedIn m m' [(out, 16)] ∧ IsBstrOrNull m' r y.1 ∧ BstrIn m' out y.2)
        (fun fuel => @Stream.Misc.Path_utils_c.mp_split_proto ⟨Misc.Misc.Bstr_c.bstr_split_tok fuel⟩ fuel path out)
        m (rmpv_stream.rmpv_misc.path_utils.mp_split_proto s o))
    (h_same : ∀ (m : Mem) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8), IsBstr m a s → ∀ (q : Ptr)
      (t : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m q t →
      Equal (fun r m' y => Unchanged m m' ∧ y = i32 r)
        (fun fuel => @Stream.Misc.Bstr_h.bstrcasecmp0 ⟨Misc.Misc.Bstr_c.bstrcasecmp fuel⟩ fuel a q) m
        (rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 s t))
    (h_unescape : ∀ (m : Mem) (q : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m q s →
      Equal (fun _ m' y => UnchangedIn m m' [(q, s.length + 1)] ∧ IsCStr m' q y)
        (fun fuel => Stream.Stream.Stream_c.mp_url_unescape_inplace fuel q) m
        (rmpv_stream.stream.mp_url_unescape_inplace s))
    (p : Nat) (hp : TallocParent m (.obj p 0)) (url : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_url : IsBstr m url s) (hs : s.length < allocBound) :
    Equal (fun r m' y => match y with
        | none => r = .null ∧ Unchanged m m'
        | some v => ∃ nb, r = .obj nb 0 ∧ OneMade (fun _ => False) m m' nb (txtS (some p) (v.val ++ [⟨0⟩])))
      (fun fuel => @Stream.Stream.Stream_file_c.mp_file_url_to_filename ⟨Misc.Misc.Bstr_c.bstr_split_tok fuel⟩
        ⟨Misc.Misc.Bstr_c.bstrcasecmp fuel⟩ fuel (.obj p 0) url) m
      (rmpv_stream.stream_file.mp_file_url_to_filename s) := by
  have h_lit0 := file_text h_statics
  refine Sim.equal ?_
  sim_unfold
  have hS := Begin.nil m
  refine Sim.step_ex (hS.alloca (j := 0) rfl (by decide)) (fun M1 hS => ?_)
  refine Sim.step_ex (hS.blank (j := 1) rfl (by decide)) (fun M2 hS => ?_)
  replace hS : St (Alone m 2) m.blocks.size [rawS 16 8, slotS 16 8 Blank] M2 := (hS.pristine (n := 2) rfl).alone rfl
  refine Sim.body ?_
  have hsz := And.left h_url
  sim_steps
  sim_port [rmpv_stream.stream_file.mp_file_url_to_filename]
  refine Sim.call (h_split _ (hS.statics h_statics) _ _ (hS.bstr h_url) _ _ (hS.bstrIn_local rfl h_url)
    (IsBstr.other_local h_url) (Nat.lt_trans hs (by decide))) (by sim_fuel_mono) ?_
  rintro t M ⟨proto, rest⟩ hy ⟨hU, hr, hB⟩
  obtain ⟨v, hS, hv⟩ := hS.call_left rfl hU hB
  have hts : t.bytes.size = 16 := hr.elim (·.1) (·.1)
  refine Sim.step_ex (hS.fill rfl hts) (fun M3 h => ?_)
  obtain ⟨hS, hF⟩ := h
  replace hr : IsBstrOrNull M3 t proto := hr.imp (·.of_region hF) id
  replace hv := hv.of_region hF
  replace hS : St (Alone m 2) m.blocks.size [aggS v, aggS t] M3 := hS
  replace hv : IsBstr M3 v rest := hv
  have hrl : rest.length ≤ s.length := by
    rw [show @rmpv_stream.rmpv_misc.path_utils.mp_split_proto = @rmpv_misc.path_utils.mp_split_proto by
      with_unfolding_all rfl] at hy
    exact split_proto_len hy (Nat.le_refl _)
  sim_steps
  sim_port []
  refine Sim.call_eq (R := fun r m' y => Unchanged M3 m' ∧ y = i32 r) (?_ : Equal _ _ _ _) (by sim_fuel_mono) rfl ?_
  · have h_lit := hS.cstr h_lit0
    rcases hr with hr | hr
    · exact h_same _ _ _ hr _ _ h_lit
    · clear hS
      sim_compare_none hr with h_lit port rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 whole rmpv_stream.rmpv_misc.bstr.bstr0 inner rmpv_stream.rmpv_misc.bstr.bstrcasecmp
  rintro t4 M4 y4 - ⟨hU, rfl⟩
  replace hS := hS.call hU
  replace hv := hv.still hU
  sim_if i32_ne_zero_test _
  · exact Sim.leaf ((hS.alone_still rfl).left rfl rfl fun M' hU => ⟨rfl, hU⟩)
  sim_steps
  sim_port []
  refine Sim.call (bstrto0_made _ (hS.statics h_statics) p (tallocParent_frame hp (hS.alone_still rfl).old) _ _ (.inl hv)
    (Nat.lt_of_le_of_lt hrl hs)) (by sim_fuel_mono) ?_
  rintro _ M5 y - ⟨-, nb, rfl, hmade⟩
  replace hS := hS.alone_hold rfl hmade
  obtain ⟨c, hc, hcv⟩ := bstr0_ok y.slice
  have hc' : rmpv_stream.rmpv_misc.clib.cstr y.slice = .ok c := by
    rw [show @rmpv_stream.rmpv_misc.clib.cstr = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
    exact hc
  have hp5 : IsCStr M5 (.obj nb 0) y.slice := by
    obtain ⟨blk, hb, h1⟩ := hS.world.holds
    exact h1.region hb
  sim_port [vec_deref, rmpv_stream.stream.mp_url_unescape, hc', to_vec_u8, Aeneas.Std.alloc.vec.Vec.deref_mut]
  sim_norm
  refine Sim.call_eq (h_unescape _ _ _ (hp5.content hc)) (by sim_fuel_mono) rfl ?_
  rintro _ M6 w - ⟨hU6, hw⟩
  obtain ⟨c2, hc2, hcv2⟩ := bstr0_ok w
  have hcut := hc2
  simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, strlen_cnt, Aeneas.Std.bind_ok] at hcut
  have hlen : ∀ s, rmpv_stream.rmpv_misc.clib.strlen s = _ := fun s =>
    (show rmpv_stream.rmpv_misc.clib.strlen s = rmpv_misc.clib.strlen_loop s 0#usize by
      with_unfolding_all rfl).trans (Loop.strlen_loop_cnt s)
  sim_port [hlen, rmpv_stream.stream.cstr_prefix, vec_deref_mk, hcut, to_vec_u8]
  sim_norm
  exact Sim.leaf ((hS.hold_rewrite rfl hU6 (hw.content hc2)).hold_left rfl rfl fun M' hM => ⟨nb, rfl, hM⟩)

end Equiv.StreamGen
