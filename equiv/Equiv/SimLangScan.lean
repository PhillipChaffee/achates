import Equiv.SimLang
import Equiv.SlotSame

/-!
# The template of the language that a file's name ends in

`mp_guess_lang_from_filename` (`misc/language.c`) looks for a language tag at
the end of a file's name, from the end back: `film.en.srt`, `film.en-US.srt`,
`film.en.hi.srt`, `film (en).srt`. It returns the tag, and stores where the
tag starts and what the parts after it say (forced, default, for the hearing
impaired) through two pointers that may be NULL.

The C side is one loop that looks at one part of the name per round, and in
it one loop over a part's letters and one over the static table of suffixes.
The port has functions for the two inner loops and for the parts, and keeps
what a round leaves in a struct (`LangScan`); the facts of `Equiv.SimLang`
say what one round of each does in one form.

The macros share the names of `sim_lang`, whose first step gives the
function's arguments and the theorems of its callees the names that the rest
uses. `hS` is the state, `hO` what the two pointers point to, `z` the name
without its extension and blanks and `e2` the delimiter before the tag.
-/

namespace Equiv
open Achates
open Lean (mkIdent)

set_option hygiene false in
/-- The name without its extension and the blanks around it, and the first
values of what the two pointers point to. -/
macro "sim_lang_start " r:ident : tactic =>
  `(tactic| (
    sim_unfold
    sim_begin
    sim_lines
    sim_port [$r:ident]
    sim_call h_mp_strip_ext
    rintro a M1 y hy ⟨hU, ha, hab⟩
    replace hS := hS.call hU
    replace ha := hS.view ha hab h_name
    sim_norm
    sim_call h_bstr_strip
    rintro v M2 z hz ⟨hU2, hv, hvb⟩
    replace hS := hS.call hU2
    replace hv := hS.view hv hvb ha
    have hv_size := hv.1
    have hshort : z.val.length < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.le_trans (Equiv.strip_le
        hz) (Equiv.strip_ext_le hy)) h_name_short
    have hA : Equiv.OutsApart init lang_start flags v :=
      ⟨(h_lang_start_name.same_one hab).same_one hvb, (h_flags_name.same_one hab).same_one
          hvb, h_lang_start_flags, h_lang_start_heap, h_flags_heap⟩
    clear hy hz ha hab hvb hU hU2 h_lang_start_name h_flags_name h_lang_start_heap
        h_flags_heap h_lang_start_flags h_mp_strip_ext h_bstr_strip h_name_short
    sim_line
    replace hS := hS.may_write rfl rfl [(lang_start, 4), (flags, 4)]
    sim_join (fun _ M' => ∃ mb, Equiv.St (Equiv.Wrote m 7 [(lang_start, 4), (flags, 4)] mb)
        m.blocks.size [Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 4 4,
        Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8] M' ∧ Equiv.IsBstr mb v z ∧
        Equiv.StaticsReady init mb ∧ (lang_start ≠ .null → Equiv.CellIs mb lang_start
        (Achates.SInt.ofInt 32 (-1))) ∧ Equiv.IntSlot mb flags 4)
    · sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · have h0 : lang_start ≠ .null := bne_iff_ne.mp hc
        obtain ⟨M3, mb, hrun, hS, hcell, hP⟩ := hS.store_out (Achates.SInt.ofInt 32 (-1)) rfl
            rfl h_lang_start rfl h0 rfl rfl (List.Mem.head _)
        sim_norm
        refine Equiv.Sim.step hrun ?_
        sim_jump (hk () _ ⟨mb, hS, hv.past_store hP hA.langText hcell.obj, hA.langStatic.ready
            hP hcell.obj h_statics, fun _ => hcell, h_flags.past hP⟩)
      · have h0 : lang_start = .null := Classical.not_not.mp fun h => hc (bne_iff_ne.mpr h)
        sim_jump (hk () _ ⟨m, hS, hv, h_statics, fun h => absurd h0 h, h_flags⟩)
    clear hS
    rintro - M3 ⟨mb, hS, hv, hrdy, hl, hf⟩
    sim_join (fun _ M' => ∃ mb, Equiv.St (Equiv.Wrote m 7 [(lang_start, 4), (flags, 4)] mb)
        m.blocks.size [Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 4 4,
        Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8] M' ∧ Equiv.Outs init mb lang_start
        flags v z (Achates.SInt.ofInt 32 (-1)) 0)
    · sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · have h0 : flags ≠ .null := bne_iff_ne.mp hc
        obtain ⟨M4, mb', hrun, hS, hcell, hP⟩ := hS.store_out (0 : Achates.U32) rfl rfl hf rfl
            h0 rfl rfl (List.Mem.tail _ (List.Mem.head _))
        sim_norm
        refine Equiv.Sim.step hrun ?_
        sim_jump (hk () _ ⟨mb', hS, hv.past_store hP hA.flagText hcell.obj,
            hA.flagStatic.ready hP hcell.obj hrdy, fun h => (hl h).past hP hA.both, fun _ =>
            hcell⟩)
      · have h0 : flags = .null := Classical.not_not.mp fun h => hc (bne_iff_ne.mpr h)
        sim_jump (hk () _ ⟨mb, hS, hv, hrdy, hl, fun h => absurd h0 h⟩)
    clear hS hv hrdy hl hf
    rintro - M4 ⟨mb, hS, hO⟩
    have hv := hO.text
    obtain ⟨_, _, hv_ptr, hv_len, hv_reg⟩ := id hv
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj hv_reg
    obtain ⟨none1, hn1, hn0⟩ := Equiv.index_to_ok z 0#usize (Nat.zero_le _)
    rw [hn1]
    sim_port []
    sim_lines
    sim_if Equiv.len_lt_test (s := z) (c := 2) (u := 2#usize) rfl
    · sim_lines
      exact hO.left hS rfl (.inr ⟨hv_size, hv_ptr, hv_len, hn0⟩) rfl rfl
    have h2 : 2 ≤ z.val.length := by
      have h : ¬ (Aeneas.Std.Slice.len z).val < 2 := hq
      rw [Equiv.Loop.slice_len_val] at h
      exact Nat.not_lt.mp h
  ))

set_option hygiene false in
/-- The last byte of the name: `)` and `]` stand for the bracket that opens
the tag, and any other byte for a dot. `cl` is the port's function for the
two brackets. -/
macro "sim_lang_delimiter " cl:ident : tactic =>
  `(tactic| (
    obtain ⟨n0, hn, hni, hnp⟩ := Equiv.last_index (by omega) hshort
    sim_line
    sim_line
    sim_line
    sim_port []
    rw [hn, hnp]
    sim_port_keep [$cl:ident]
    have h0 : 0 ≤ Achates.SInt.toInt n0 := by omega
    sim_char hv_reg h0 hni
    have hdot : Equiv.DelimIs (Achates.SInt.toS 8 (46 : Achates.I32)) 46#u8 := ⟨rfl, by
        decide, .inl rfl⟩
    have h40 : Equiv.DelimIs (Achates.SInt.toS 8 (40 : Achates.I32)) 40#u8 := ⟨rfl, by decide,
        .inr ⟨by decide, by decide⟩⟩
    have h91 : Equiv.DelimIs (Achates.SInt.toS 8 (91 : Achates.I32)) 91#u8 := ⟨rfl, by decide,
        .inr ⟨by decide, by decide⟩⟩
    sim_join_both (fun a M' y => M' = M4 ∧ y.2 = Equiv.i32 a.1 ∧ Equiv.DelimIs a.2 y.1 ∧ 0 ≤
        Achates.SInt.toInt a.1 ∧ Achates.SInt.toInt a.1 < z.val.length)
    · sim_test Equiv.byte_eq_test _ 41#u8 41 rfl
      · sim_line
        rw [show (Equiv.i32 n0 - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from
            Equiv.i32_sub hx]
        sim_port []
        have := (Equiv.ssub_int hx).1
        have h1 : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl
        sim_jump (hk (x, _) _ (40#u8, Equiv.i32 x) ⟨rfl, rfl, h40, by dsimp only; omega, by
            dsimp only; omega⟩)
      · sim_jump (hk (n0, _) _ (_, Equiv.i32 n0) ⟨rfl, rfl, hdot, by dsimp only; omega, by
            dsimp only; omega⟩)
    clear h0 hni hn hdot
    rintro ⟨n1, d1⟩ M5 ⟨e1, p1⟩ ⟨hM, hp1, hd1, h1, h1l⟩
    dsimp only at hp1 hd1 h1 h1l
    subst hM hp1
    sim_line
    sim_port_keep []
    sim_char hv_reg h1 h1l
    sim_join_both (fun a M' y => M' = M5 ∧ y.2 = Equiv.i32 a.1 ∧ Equiv.DelimIs a.2 y.1 ∧
        Achates.SInt.toInt a.1 < z.val.length)
    · sim_test Equiv.byte_eq_test _ 93#u8 93 rfl
      · sim_line
        rw [show (Equiv.i32 n1 - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from
            Equiv.i32_sub hx]
        sim_port []
        have := (Equiv.ssub_int hx).1
        have h1 : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl
        sim_jump (hk (x, _) _ (91#u8, Equiv.i32 x) ⟨rfl, rfl, h91, by dsimp only; omega⟩)
      · sim_jump (hk (n1, _) _ (_, Equiv.i32 n1) ⟨rfl, rfl, hd1, h1l⟩)
    clear h1 h1l hd1
    rintro ⟨n2, d2⟩ M6 ⟨e2, p2⟩ ⟨hM, hp2, hd, h2l⟩
    subst hM
    dsimp only at hp2 hd h2l
    subst hp2
    sim_join (fun f M' => f = (if flags = .null then .obj (m.blocks.size + 3) 0 else flags) ∧
        Equiv.St (Equiv.Wrote m 7 [(lang_start, 4), (flags, 4)] mb) m.blocks.size [Equiv.aggS
        v, Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.cellS (flags = .null) Achates.U32 0,
        Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8] M')
    · sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · have h0 : flags ≠ .null := bne_iff_ne.mp hc
        sim_jump (hk _ _ ⟨(ite_eq_right h0).symm, hS.cell_unused (j := 3) 0 h0 rfl⟩)
      · have h0 : flags = .null := Classical.not_not.mp fun h => hc (bne_iff_ne.mpr h)
        sim_lines
        sim_jump (hk _ _ ⟨(ite_eq_left h0).symm, hS.cell_val (j := 3) (flags = .null) rfl⟩)
    rintro f M7 ⟨hf, hS⟩
    have hG : Equiv.GuessMem init m lang_start flags v z 0 M7 := ⟨mb, hS, hO⟩
    clear hS hO hv hv_reg h40 h91 hc hq hn1 h2 hnp
    sim_port []
  ))

set_option hygiene false in
/-- One loop over the letters that a part of the name ends in. -/
macro "sim_lang_letters " skl:ident : tactic => do
  let skl1 := mkIdent (skl.getId ++ `eq_1)
  `(tactic|
    refine Equiv.Sim.loop_both (rf := fun q => $skl z q.1 q.2)
      (s := (Equiv.i32 I, 0#i32)) (fun x M' q => Equiv.GuessMem init m lang_start flags v z fl
          M' ∧ Equiv.SkipIs L I x q)
      (fun q => (q.1.val + 1).toNat)
      (fun x M' q => Equiv.GuessMem init m lang_start flags v z fl M' ∧ Equiv.SkipIs L I x q)
          ⟨hG, .zero L I⟩ ?_ ?_)

set_option hygiene false in
/-- One letter. -/
macro "sim_lang_letter " skl:ident : tactic => do
  let skl1 := mkIdent (skl.getId ++ `eq_1)
  `(tactic| (
    clear hG
    rintro ⟨L1, I1⟩ M' ⟨i1, c1⟩ ⟨⟨mb, hS, hO⟩, hK⟩
    have hr := hO.text.region_at hv_ptr
    obtain ⟨c, hq, hc0, hc1, hc2⟩ := id hK
    dsimp only at hq hc1 hc2 ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    rw [$skl1:ident]
    sim_norm
    sim_test Equiv.ge0_test I1
    · have h1 := Equiv.ge0_int hq
      have h1l : Achates.SInt.toInt I1 < z.val.length := by omega
      sim_line
      sim_port_keep []
      sim_char hr h1 h1l
      sim_norm
      have ha := h_mp_isalpha M' (Achates.UInt.toS 8 (Equiv.Loop.cU8
          (z.val[(Achates.SInt.toInt I1).toNat]'(by omega))))
      rw [Equiv.char_byte] at ha
      sim_call ha
      rintro r M'' y - ⟨hU, rfl⟩
      replace hS := hS.call hU
      sim_norm
      cases y
      · sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, ⟨mb, hS, hO⟩, _, rfl, hc0, hc1, hc2⟩)
      · sim_norm
        sim_line
        sim_line
        obtain ⟨q', e1, e2, e3, hK'⟩ := hK.next hlow ‹_› hx
        have hi := (Equiv.ssub_int hx).1
        dsimp only at e1 e2
        rw [e1, e2]
        sim_port [ite_true]
        exact Equiv.Sim.leaf (Equiv.Round.yield q' rfl ⟨⟨mb, hS, hO⟩, hK'⟩ (by
          rw [e3]
          show (Achates.SInt.toInt x + 1).toNat < (Achates.SInt.toInt I1 + 1).toNat
          have : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl
          omega))
    · sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, ⟨mb, hS, hO⟩, _, rfl, hc0, hc1, hc2⟩)
  ))

set_option hygiene false in
/-- One round of the loop over the table of suffixes. -/
macro "sim_lang_suffix" : tactic =>
  `(tactic| (
    rintro ⟨x1, n⟩ M j ⟨hj, h0, hn, hT⟩
    dsimp only at h0 hn
    subst h0
    sim_norm
    refine Equiv.Sim.step (a := (3 : Achates.U64)) rfl ?_
    refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
    · have hj3 : j = 3 := by have := (Equiv.suf_test hn).mp hc; omega
      subst hj3
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨false, rfl, fl, Equiv.FlagsIs.none fl, hT⟩)
    · have hj3 : j < 3 := Classical.not_not.mp fun h => hc ((Equiv.suf_test hn).mpr h)
      sim_norm
      refine Equiv.Sim.once ?_
      sim_norm
      obtain ⟨a, M', hrun, hT, ha⟩ := hT.load hview
      obtain ⟨p, s, ⟨q, hadd, hload⟩, hstr, hstep⟩ := (hstat _ hT.ready).table.round tag hj3
      rw [hstep, Equiv.orTag, hn]
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.step hrun ?_
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.step hadd ?_
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.step hload ?_
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.call (h_bstrcasecmp0 _ _ _ ha _ _ hstr _ ‹_›) (by sim_fuel_mono) ?_
      rintro r M'' y - ⟨hU, rfl⟩
      replace hT := hT.call hU
      sim_if Equiv.same_test r
      · obtain ⟨hl, hs⟩ := hT.flag hA hf
        obtain ⟨M3, hst, hT⟩ := hs (Achates.UInt.bor fl (Achates.SInt.toU 32 4))
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.step hl ?_
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.step hst ?_
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨true, rfl, _, ⟨rfl, rfl⟩, hT⟩)
      · refine Equiv.Sim.val ?_
        sim_norm
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun n' hx => ?_
        sim_norm
        have hn' := (Equiv.sadd_int hx).1
        exact Equiv.Sim.leaf (Equiv.Round.yield (j + 1) rfl ⟨hj3, rfl, by rw [hn', hn]; rfl,
            hT⟩ (by omega))
  ))

set_option hygiene false in
/-- One of the two other parts that say something: `field` of `hstat` is its
string, and `bit` and `c` its flag for the two sides. -/
macro "sim_lang_word " field:ident ppSpace bit:term:max ppSpace c:term:max : tactic =>
  `(tactic| (
    obtain ⟨a, M', hrun, hT, ha⟩ := hT.load hview
    have hstr := (hstat _ hT.ready).$field:ident
    sim_norm
    refine Equiv.Sim.step hrun ?_
    rw [Equiv.orFlag]
    sim_port_keep []
    refine Equiv.Sim.call (h_bstrcasecmp0 _ _ _ ha _ _ hstr _ ‹_›) (by sim_fuel_mono) ?_
    rintro r M'' _ - ⟨hU, rfl⟩
    replace hT := hT.call hU
    sim_join_both (fun a M' found => ∃ y, Equiv.FlagsIs fl a y found ∧ Equiv.TagMem init m
        lang_start flags v z (.obj b (o + Achates.SInt.toInt I1 + 1)) (Achates.SInt.toU 64 L1)
        y M')
    · sim_test Equiv.same_test r
      · obtain ⟨hl, hs⟩ := hT.flag hA hf
        obtain ⟨M3, hst, hT⟩ := hs (Achates.UInt.bor y (Achates.SInt.toU 32 $bit))
        refine Equiv.Sim.step hl ?_
        refine Equiv.Sim.step hst ?_
        sim_jump (hk _ _ _ ⟨_, hF.add (c := $c) (by decide), hT⟩)
      · sim_jump (hk _ _ _ ⟨_, hF, hT⟩)
    rintro matched M found ⟨y, hF, hT⟩
  ))

set_option hygiene false in
/-- What a part says, stored in the flags. -/
macro "sim_lang_flags" : tactic =>
  `(tactic| (
    rcases Equiv.flagsAt_eq (s := z) (e := e2) (i := I1) (suf := Equiv.i32 S) (fl := ⟨fl.bv⟩)
        (f := false) hlow1 hfit1 hshort with ⟨ht, tag, htv, hfl⟩ | ⟨ht, hfl⟩
    · rw [ht, hfl, Equiv.suffix_flags_eq]
      refine Equiv.Sim.ite (fun _ => ?_) (fun h => absurd rfl h)
      sim_norm
      have h1 : 0 ≤ Achates.SInt.toInt I1 := (of_decide_eq_true ht).1
      sim_line
      refine Equiv.Sim.step (hS.add_view hr h1 (by omega)) ?_
      refine Equiv.Sim.step (hS.add_next hr h1 (by omega)) ?_
      sim_line
      sim_line
      sim_line
      have hT : Equiv.TagMem init m lang_start flags v z _ _ fl _ := ⟨mb, hS, hO⟩
      have hview := fun (mb : Achates.Mem) (a : Achates.Agg) h => Equiv.tag_view (v := a) (mb
          := mb) h hv_ptr h1 hlow1 hfit1 htv
      clear hS hO hr hfl
      sim_port_keep []
      refine Equiv.Sim.loop_both (rf := Equiv.hearingFrom tag) (s := 0)
        (Equiv.SufInv (Equiv.TagMem init m lang_start flags v z (.obj b (o +
            Achates.SInt.toInt I1 + 1)) (Achates.SInt.toU 64 L1)) fl) (fun j => 3 - j)
        (Equiv.SufEnd (Equiv.TagMem init m lang_start flags v z (.obj b (o +
            Achates.SInt.toInt I1 + 1)) (Achates.SInt.toU 64 L1)) fl)
        ⟨by decide, rfl, rfl, hT⟩ ?_ ?_
      · clear hT
        sim_lang_suffix
      clear hT
      rintro ⟨matched, n⟩ M b' - ⟨y, hF, hT⟩
      dsimp only at hF
      sim_lang_word forced 32 32#u32
      sim_lang_word dflt 64 64#u32
      refine Equiv.Sim.ite (fun hm => ?_) fun hm => ?_
      · sim_norm
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun i2 hx => ?_
        sim_norm
        rw [Equiv.scanOn_found hd hF hm hx, Aeneas.Std.bind_ok]
        have hlt := Equiv.sub_less hx
        exact Equiv.Sim.leaf (Equiv.Round.yield (⟨Equiv.i32 i2, 0#i32, Equiv.i32 S, ⟨y.bv⟩,
            false⟩, true) rfl ⟨rfl, rfl, y, hT.done, rfl, Int.le_refl 0, by
          show Achates.SInt.toInt i2 + 0 < _
          omega⟩ (by
          show (Achates.SInt.toInt i2 + 1).toNat < (Achates.SInt.toInt I + 1).toNat
          omega))
      · obtain ⟨rfl, rfl⟩ := hF.zero (Bool.eq_false_iff.mpr hm)
        sim_jump (hk _ _ _ ⟨rfl, hT.done, rfl⟩)
    · rw [ht, hfl]
      refine Equiv.Sim.ite (fun h => by cases h) fun _ => ?_
      sim_port_keep []
      sim_jump (hk _ _ _ ⟨rfl, ⟨mb, hS, hO⟩, rfl⟩)
  ))

set_option hygiene false in
/-- What a part after the tag says: one of the suffixes for the hearing
impaired, `forced` or `default`. Where it is one, the scan goes on before
it. -/
macro "sim_lang_part " rl:ident : tactic =>
  `(tactic| (
    rintro ⟨L1, I1⟩ M1 q - ⟨⟨mb, hS, hO⟩, c, rfl, hc0, hc1, hc2⟩
    have hr := hO.text.region_at hv_ptr
    dsimp only at hc1 hc2
    sim_proj
    sim_port_keep []
    rw [show (Equiv.i32 L + Equiv.i32 c : Aeneas.Std.Result Aeneas.Std.I32) = _ from
        Equiv.i32_add (Equiv.sadd_of_int hc1), Aeneas.Std.bind_ok, Equiv.scan_step]
    have hlow1 : 0 ≤ Achates.SInt.toInt L1 := by omega
    have hfit1 : Achates.SInt.toInt I1 + Achates.SInt.toInt L1 < z.val.length := by omega
    have hle : Achates.SInt.toInt I1 ≤ Achates.SInt.toInt I := by omega
    clear hlow hfit hc0 hc1 hc2
    sim_join (fun a M' => M' = M1 ∧ a = Equiv.tagged z e2 L1 I1)
    · sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · obtain ⟨h1, h2⟩ := Equiv.tag_test.mp hc
        sim_line
        refine Equiv.Sim.step (hS.add_view hr h1 (by omega)) ?_
        refine Equiv.Sim.step (hS.load_byte hr h1 (by omega)) ?_
        sim_jump (hk _ _ ⟨rfl, Equiv.tagged_byte hd h1 h2 (by omega)⟩)
      · sim_jump (hk _ _ ⟨rfl, (Equiv.not_tagged fun h => hc (Equiv.tag_test.mpr h)).symm⟩)
    rintro _ M2 ⟨hM, rfl⟩
    subst hM
    sim_join_at (fun a M' r' => a = (L1, I1) ∧ Equiv.GuessMem init m lang_start flags v z fl
        M' ∧ r' = Aeneas.Std.bind (Equiv.scanOn z e2 ⟨Equiv.i32 I1, Equiv.i32 L1, Equiv.i32 S,
        ⟨fl.bv⟩, false⟩ 0#u32) fun x => $rl z e2 x.2 x.1)
    · sim_lang_flags
    rintro _ M3 _ ⟨rfl, hG, rfl⟩
    clear hr
    sim_proj
    rw [Equiv.scanOn_zero]
    sim_line
    sim_port_keep []
    rw [show (Equiv.i32 S + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from Equiv.i32_add
        hx]
    sim_port_keep []
  ))

set_option hygiene false in
/-- The part before the tag, if there is one with a dash after it
(`en-US`), and the round's end. -/
macro "sim_lang_dash " rl:ident : tactic =>
  `(tactic| (
    sim_join_at (fun a M' r' => Equiv.GuessMem init m lang_start flags v z fl M' ∧ r' =
        Aeneas.Std.bind (if a = true then .ok (false, ⟨Equiv.i32 I1, Equiv.i32 L1, Equiv.i32
        S, ⟨fl.bv⟩, true⟩) else Equiv.dashAt z ⟨Equiv.i32 I1, Equiv.i32 L1, Equiv.i32 S,
        ⟨fl.bv⟩, false⟩) fun x => $rl z e2 x.2 x.1)
    · refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · have hq := (Equiv.not_lt_test _ _).mp hc
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun x8 hx8 => ?_
        rw [show (Equiv.i32 S + 8#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from
            Equiv.i32_add hx8]
        by_cases h8 : Equiv.i32 L1 > Equiv.i32 x8
        · sim_port_keep [hq, h8, ite_false, ite_true]
          sim_jump (hk _ _ _ ⟨hG, by simp only [Equiv.gt_test, h8, decide_true, ite_true,
              Aeneas.Std.bind_ok]⟩)
        · sim_port_keep [hq, h8, ite_false]
          sim_jump (hk _ _ _ ⟨hG, by simp only [Equiv.gt_test, h8, decide_false, ite_false,
              Bool.false_eq_true]⟩)
      · have hq := Classical.not_not.mp (mt (Equiv.not_lt_test _ _).mpr hc)
        sim_port_keep [hq, ite_true]
        sim_jump (hk _ _ _ ⟨hG, by simp only [ite_true, Aeneas.Std.bind_ok]⟩)
    clear hG hx
    rintro bad M _ ⟨⟨mb, hS, hO⟩, rfl⟩
    have hr := hO.text.region_at hv_ptr
    cases bad
    · sim_port_keep [Bool.false_eq_true, ite_false]
      refine Equiv.Sim.ite (fun h => by cases h) fun _ => ?_
      sim_join (fun a M' => M' = M ∧ a = Equiv.dashed z I1)
      · refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
        · have h1 := Equiv.ge0_int ((Equiv.ge0_test I1).mp hc)
          sim_line
          refine Equiv.Sim.step (hS.add_view hr h1 (by omega)) ?_
          refine Equiv.Sim.step (hS.load_byte hr h1 (by omega)) ?_
          sim_jump (hk _ _ ⟨rfl, Equiv.dashed_byte h1 (by omega)⟩)
        · sim_jump (hk _ _ ⟨rfl, (Equiv.not_dashed (mt (Equiv.ge0_test I1).mpr hc)).symm⟩)
      rintro _ M' ⟨hM, rfl⟩
      subst hM
      cases hd1 : Equiv.dashed z I1
      · rw [Equiv.dashAt_no hd1 (by omega)]
        sim_port_keep [Equiv.lang_scan_stop]
        refine Equiv.Sim.ite (fun h => by cases h) fun _ => ?_
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, fl, ⟨mb, hS, hO⟩, .inr ⟨rfl, rfl,
            hlow1, hfit1⟩⟩)
      · refine Equiv.Sim.ite (fun _ => ?_) fun h => absurd rfl h
        have h1 : 0 ≤ Achates.SInt.toInt I1 := (of_decide_eq_true hd1).1
        sim_norm
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun l2 hl2 => ?_
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun i2 hi2 => ?_
        sim_norm
        rw [Equiv.dashAt_yes hd1 (by omega) hl2 hi2, Aeneas.Std.bind_ok]
        have e1 := (Equiv.sadd_int hl2).1
        have e2 := (Equiv.ssub_int hi2).1
        have e3 : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl
        exact Equiv.Sim.leaf (Equiv.Round.yield (⟨Equiv.i32 i2, Equiv.i32 l2, Equiv.i32 l2,
            ⟨fl.bv⟩, false⟩, true) rfl
          ⟨rfl, rfl, fl, ⟨mb, hS, hO⟩, rfl, by dsimp only; omega, by dsimp only; omega⟩ (by
            show (Achates.SInt.toInt i2 + 1).toNat < (Achates.SInt.toInt I + 1).toNat
            omega))
    · sim_port_keep [ite_true, Equiv.lang_scan_stop]
      refine Equiv.Sim.ite (fun _ => ?_) fun h => absurd rfl h
      sim_lines
      exact Equiv.Round.done ⟨_, rfl, fl, ⟨mb, hS.forget (j := 4) rfl, hO⟩, .inl ⟨v, rfl,
          ⟨hv_size, hv_ptr, hv_len, hn0⟩, rfl, rfl⟩⟩
  ))

set_option hygiene false in
/-- After the loop: whether what it found is a tag, and what the function
returns and stores for it. -/
macro "sim_lang_result" : tactic =>
  `(tactic| (
    rintro ⟨r, L, I, S⟩ M scan - ⟨fl, ⟨mb, hS, hO⟩, ⟨a, hr, hnull, hfail, hfl⟩ | ⟨hr, hscan⟩⟩
    · dsimp only at hr
      subst hr
      sim_norm
      sim_port [hfail, ite_true]
      exact Equiv.Sim.leaf (hO.left hS rfl (.inr hnull) rfl (by rw [hfl]))
    dsimp only at hr hscan
    subst hr
    obtain ⟨rfl, hlow, hfit⟩ := hscan
    have hr := hO.text.region_at hv_ptr
    sim_proj
    sim_line
    sim_port_keep [Bool.false_eq_true, ite_false]
    rw [show (Equiv.i32 S + 2#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from Equiv.i32_add
        hx]
    sim_port_keep []
    sim_join_at (fun a M' r' => M' = M ∧ r' = if a = true then .ok (none1, (-1)#i32, ⟨fl.bv⟩)
        else Equiv.delimEnd z none1 e2 ⟨Equiv.i32 I, Equiv.i32 L, Equiv.i32 S, ⟨fl.bv⟩,
        false⟩)
    · refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
      · have hq := (Equiv.not_lt_test _ _).mp hc
        refine Equiv.Sim.lift (fun _ => Equiv.checked_undef) fun x3 hx3 => ?_
        rw [show (Equiv.i32 S + 3#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from
            Equiv.i32_add hx3]
        by_cases h3 : Equiv.i32 L > Equiv.i32 x3
        · sim_port_keep [hq, h3, ite_false, ite_true]
          sim_jump (hk _ _ _ ⟨rfl, by simp only [Equiv.gt_test, h3, decide_true, ite_true]⟩)
        · sim_port_keep [hq, h3, ite_false]
          sim_jump (hk _ _ _ ⟨rfl, by simp only [Equiv.gt_test, h3, decide_false, ite_false,
              Bool.false_eq_true, Equiv.delimEnd, Equiv.tagEnd, Aeneas.Std.lift,
              Aeneas.Std.bind_ok, Equiv.result_bind_ok]⟩)
      · have hq := Classical.not_not.mp (mt (Equiv.not_lt_test _ _).mpr hc)
        sim_port_keep [hq, ite_true]
        sim_jump (hk _ _ _ ⟨rfl, by simp only [ite_true]⟩)
    rintro bad N1 _ ⟨hM, rfl⟩
    subst hM
    sim_join_at (fun a M' r' => M' = N1 ∧ (a = false → 0 ≤ Achates.SInt.toInt I) ∧ r' = if a =
        true then .ok (none1, (-1)#i32, ⟨fl.bv⟩) else Equiv.tagEnd z ⟨Equiv.i32 I, Equiv.i32
        L, Equiv.i32 S, ⟨fl.bv⟩, false⟩)
    · rw [Equiv.delimEnd_eq (by omega)]
      cases bad
      · sim_port_keep [Bool.false_eq_true, ite_false]
        refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
        · have h1 : 0 < Achates.SInt.toInt I := Classical.not_not.mp fun h => by
            rw [(Equiv.le0_test I).mpr h] at hc
            cases hc
          sim_line
          refine Equiv.Sim.step (hS.add_view hr (Int.le_of_lt h1) (by omega)) ?_
          refine Equiv.Sim.step (hS.load_byte hr (Int.le_of_lt h1) (by omega)) ?_
          rw [← Equiv.noDelim_byte hd h1 (by omega)]
          sim_norm
          refine hk _ _ _ ?_
          exact ⟨rfl, fun _ => Int.le_of_lt h1, rfl⟩
        · have h1 : ¬ 0 < Achates.SInt.toInt I := (Equiv.le0_test I).mp (by
            cases h : decide (I ≤ 0)
            · rw [h] at hc
              exact absurd rfl hc
            · rfl)
          have h2 : Equiv.noDelim z e2 I = true := decide_eq_true fun h => h1 h.1
          rw [h2]
          sim_norm
          refine hk _ _ _ ?_
          exact ⟨rfl, fun h => (by cases h), rfl⟩
      · refine Equiv.Sim.ite (fun h => by cases h) fun _ => ?_
        sim_jump (hk _ _ _ ⟨rfl, fun h => (by cases h), rfl⟩)
    clear bad
    rintro bad N2 _ ⟨hM, hi0, rfl⟩
    subst hM
    cases bad
    · refine Equiv.Sim.ite (fun h => by cases h) fun _ => ?_
      sim_port_keep [Bool.false_eq_true, ite_false]
      replace hi0 := hi0 rfl
      obtain ⟨i1, i2, tag, e1, e2, e3, htv⟩ := Equiv.tag_slice (s := z) (len := L) (i := I)
          hi0 hlow hfit hshort
      rw [Equiv.tagEnd, show (Equiv.i32 I + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = _ from
          e1]
      sim_port_keep []
      rw [e2]
      sim_port_keep []
      rw [e3]
      sim_port_keep []
      have hview := fun (mb : Achates.Mem) (a : Achates.Agg) h => Equiv.tag_view (v := a) (mb
          := mb) h hv_ptr hi0 hlow hfit htv
      sim_join (fun _ M' => ∃ mb, Equiv.St (Equiv.Wrote m 7 [(lang_start, 4), (flags, 4)] mb)
          m.blocks.size [Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.cellS (flags =
          .null) Achates.U32 fl, Equiv.rawS 16 8, Equiv.rawS 16 8, Equiv.rawS 16 8] M' ∧
          Equiv.Outs init mb lang_start flags v z I fl)
      · refine Equiv.Sim.ite (fun hc => ?_) fun hc => ?_
        · have h0 : lang_start ≠ .null := bne_iff_ne.mp hc
          obtain ⟨M', mb', hrun, hS, hcell, hP⟩ := hS.store_out I rfl rfl (hO.langIs h0).slot
              rfl h0 rfl rfl (List.Mem.head _)
          refine Equiv.Sim.step hrun ?_
          sim_jump (hk () _ ⟨mb', hS, hO.lang hA hcell hP⟩)
        · have h0 : lang_start = .null := Classical.not_not.mp fun h => hc (bne_iff_ne.mpr h)
          sim_jump (hk () _ ⟨mb, hS, hO.text, hO.ready, fun h => absurd h0 h, hO.flagIs⟩)
      clear hS hO hr
      rintro _ M' ⟨mb, hS, hO⟩
      have hr := hO.text.region_at hv_ptr
      sim_line
      sim_line
      refine Equiv.Sim.step (hS.add_view hr hi0 (by omega)) ?_
      refine Equiv.Sim.step (hS.add_next hr hi0 (by omega)) ?_
      sim_lines
      exact hO.left hS rfl (.inl (hview _ _ hO.text hv_size hv_ptr hv_len)) rfl rfl
    · refine Equiv.Sim.ite (fun _ => ?_) fun h => absurd rfl h
      sim_port_keep [ite_true]
      sim_lines
      exact hO.left hS rfl (.inr ⟨hv_size, hv_ptr, hv_len, hn0⟩) rfl rfl
  ))

open Lean in
set_option hygiene false in
/-- The proof. The arguments are the function's parameters, the theorems of
its callees in the order it calls them, its static objects, and the port's
functions. -/
macro "sim_lang " m:ident ppSpace nm:ident ls:ident fs:ident
    &" init " init:ident &" table " t:ident " [" a:ident ", " b:ident ", " c:ident "]"
    &" forced " f:ident &" default " d:ident
    &" ext " hext:ident &" strip " hstrip:ident &" alpha " halpha:ident &" same " hsame:ident
    &" port " r:ident &" loop " rl:ident &" bracket " cl:ident &" letters " skl:ident :
    tactic => do
  let rl1 := mkIdent (rl.getId ++ `eq_1)
  let h (s : String) (x : TSyntax `ident) (e : String) : TSyntax `ident :=
    mkIdent (.mkSimple s!"{s}{x.getId}{e}")
  `(tactic| (
    refine Equiv.Sim.equal ?_
    lang_statics hstat : $t $a $b $c $f $d from $init
    rename' $m:ident => m, $nm:ident => nm1, $ls:ident => lang_start, $fs:ident => flags,
      $(h "h_" nm ""):ident => h_name, $(h "h_" nm "_short"):ident => h_name_short,
      $(h "h_" ls ""):ident => h_lang_start, $(h "h_" fs ""):ident => h_flags,
      $(h "h_" ls ("_" ++ toString nm.getId)):ident => h_lang_start_name,
      $(h "h_" fs ("_" ++ toString nm.getId)):ident => h_flags_name,
      $(h "h_" ls ("_" ++ toString fs.getId)):ident => h_lang_start_flags,
      $(h "h_" ls "_heap"):ident => h_lang_start_heap, $(h "h_" fs "_heap"):ident => h_flags_heap,
      $hext:ident => h_mp_strip_ext, $hstrip:ident => h_bstr_strip, $halpha:ident => h_mp_isalpha,
      $hsame:ident => h_bstrcasecmp0
    have h_size := h_name.1
    generalize $init = init at *
    sim_lang_start $r
    sim_lang_delimiter $cl
    refine Equiv.Sim.loop_both (rf := fun q => $rl z e2 q.1 q.2)
      (s := (⟨Equiv.i32 n2, 0#i32, 0#i32, 0#u32, false⟩, true))
      (Equiv.LangScanInv (Equiv.GuessMem init m lang_start flags v z) z)
      (fun q => (q.1.i.val + 1).toNat)
      (Equiv.ScanEnd (Equiv.GuessMem init m lang_start flags v z) z none1)
      ⟨rfl, rfl, 0, hG, rfl, Int.le_refl 0, by
        show Achates.SInt.toInt n2 + 0 < _
        omega⟩ ?_ ?_
    · clear hG
      rintro ⟨x0, L, I, S⟩ M ⟨scan, more⟩ ⟨hmore, hnone, fl, hG, hscan⟩
      dsimp only at hmore hnone hscan
      subst hmore hnone
      obtain ⟨rfl, hlow, hfit⟩ := hscan
      rw [$rl1:ident]
      sim_port [ite_true]
      refine Equiv.Sim.ite (fun hc => absurd hc (by decide)) fun _ => ?_
      sim_lang_letters $skl
      · sim_lang_letter $skl
      sim_lang_part $rl
      sim_lang_dash $rl
    clear hG
    sim_lang_result))

end Equiv
