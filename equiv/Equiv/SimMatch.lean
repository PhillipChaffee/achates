import Equiv.LocalCStrView
import Equiv.MatchPort

/-!
# A string's parts against those of each string of a list

`sim_match_parts` is the script for `misc/language.c`'s `mp_match_lang`:
three loops, one after another or nested, that the port has as loop
functions of their own. The first takes the string apart into an array
(`Equiv/SimParts.lean`), the second walks the list, and the third takes a
string of the list apart and compares part by part. The C side and the port
go round each loop together. An `int` that overflows is undefined in C, so
the theorem asks nothing of the length of the list; the string is short,
because C's array of its parts has to fit in memory.

`Equiv/LocalCStrView.lean` is imported for the split at a separator, one of
the functions called: it returns a view of a view and stores another.
-/

namespace Equiv

set_option hygiene false in
/-- `hl` says that the list is a NULL-terminated array of C strings with the
bytes of `sl`, `hp` that the string is one with those of `sp`, `hsm` that it
is short, and `hst` that the C side's literal `"-"` is the port's. `m` is
the memory at the call, and `hpar` says that no block in it has a later one
for its talloc parent. `oom` is the C function that hands a talloc context
through. The callees are the view of a C string, the cut of a string at a
separator, the lookup of a language's usual name, and the comparison of two
strings without regard to case. -/
macro "sim_match_parts " hl:ident sl:ident &" string " hp:ident sp:ident &" short " hsm:ident
    &" separator " hst:ident &" mem " m:ident &" parents " hpar:ident &" context " oom:ident
    &" view " h1:ident &" split " h2:ident &" lookup " h3:ident &" compare " h4:ident
    &" port " rf:ident : tactic => `(tactic| (
  have hoom : ∀ f b M, ($oom f (.obj b 0)).run M = .ok (.obj b 0, M) := fun _ _ _ => rfl
  refine Equiv.Sim.equal ?_
  obtain ⟨_, _, rfl⟩ := Equiv.region_obj $hp
  obtain ⟨lb, lo, rfl⟩ := ($hl).obj
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_norm
  sim_lines
  sim_norm
  obtain ⟨M1, hrun, hS'⟩ := hS.parts_begin rfl
  replace hS := hS'
  clear hS'
  refine Equiv.Sim.step hrun ?_
  clear hrun
  sim_norm
  try sim_line
  sim_norm
  refine Equiv.Sim.step_fuel (fun f => hoom f _ _) ?_
  sim_lines
  sim_port [$rf:ident]
  sim_call $h1
  rintro v0 M2 s hs0 ⟨hU, hv0, hb0⟩
  replace hS := hS.call hU
  replace hv0 := hS.view_ptr hv0 hb0 ($hp).region
  have hv_size := hv0.1
  sim_lines
  have hsl : s.val.length < 2 ^ 20 := by
    obtain ⟨y, hy, hc⟩ := Equiv.bstr0_ok $sp
    cases Equiv.ok_inj (hy.symm.trans hs0)
    rw [hc]
    exact Nat.lt_of_le_of_lt (List.takeWhile_sublist _).length_le $hsm
  generalize hck : ($m).blocks.size + 7 = c at hS ⊢
  refine Equiv.Sim.loop_both
    (σ := Aeneas.Std.alloc.vec.Vec (Aeneas.Std.Usize × Aeneas.Std.Usize) ×
      Aeneas.Std.Slice Aeneas.Std.U8)
    (rf := fun x => rmpv_misc.language.mp_match_lang_loop0 s x.1 x.2)
    (fun _ M x => ∃ q d v j, Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
        [Equiv.valS Achates.Ptr (some (.obj c 0)),
          Equiv.valS Achates.I32 (some (Achates.SInt.ofInt 32 (x.1.val.length : Int))),
          Equiv.valS Achates.Ptr (some q), Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 4 4,
          Equiv.rawS 16 8] M ∧
      Equiv.IsBstr $m v x.2 ∧ j ≤ s.val.length ∧ x.2.val = s.val.drop j ∧
      Equiv.PartsAt $m s x.1.val d ∧ x.1.val.length + x.2.val.length ≤ s.val.length)
    (fun x => x.2.val.length)
    (fun _ M y => ∃ q d v, Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
        [Equiv.valS Achates.Ptr (some (.obj c 0)),
          Equiv.valS Achates.I32 (some (Achates.SInt.ofInt 32 (y.val.length : Int))),
          Equiv.valS Achates.Ptr (some q), Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 4 4,
          Equiv.rawS 16 8] M ∧ Equiv.PartsAt $m s y.val d ∧ y.val.length < 2 ^ 20)
    (s := (Aeneas.Std.alloc.vec.Vec.new _, s))
    ⟨_, _, _, 0, hS, hv0, Nat.zero_le _, rfl, Equiv.partsAt_nil,
      by simp [Aeneas.Std.alloc.vec.Vec.new]⟩ ?_ ?_
  · clear hS
    rintro _ M ⟨ps, r⟩ ⟨q, d, v, j, hS, hv, hj, hr, hd, hlen⟩
    dsimp only at hS hv hr hd hlen ⊢
    obtain ⟨hv_size, _, hv_ptr, hv_len, -⟩ := id hv
    sim_line
    sim_line
    sim_norm
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_)
    · have h0 : r.val.length = 0 := (Equiv.len_zero_test (Equiv.length_lt r)).mp hq
      rw [Equiv.parts_end h0]
      sim_lines
      exact Equiv.Round.done ⟨_, rfl, q, d, v, hS, hd, by omega⟩
    have h0 : r.val.length ≠ 0 := fun h => hq ((Equiv.len_zero_test (Equiv.length_lt r)).mpr h)
    rw [Equiv.parts_round h0]
    sim_line
    sim_call $h2
    · exact ($hst).other_local
    rintro w M2 ⟨a, b⟩ hsp ⟨hU, hw, hws, hB, hV⟩
    dsimp only at hw hB
    obtain ⟨v', hS, hv', -⟩ := hS.call_out_block rfl hU hB hV hv
    replace hw := hS.view hw hws hv
    simp only [List.set] at hS
    clear hU hws hB hV
    obtain ⟨ps', i, hnext, hps', hi, h_ae, ⟨j', hj', hbe⟩, hlt⟩ :=
      Equiv.parts_next (ps := ps) hj hr hsp h0 (by omega)
    dsimp only at hnext h_ae hbe hlt hw hv'
    rw [hnext]
    have hwz := hw.1
    sim_line
    have hn : ps.val.length < 2 ^ 20 := by omega
    have hni := Equiv.ofInt_val ps.val.length (by omega)
    refine Equiv.Sim.loop_one (fun M => ∃ q d, Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
        [Equiv.valS Achates.Ptr (some (.obj c 0)),
          Equiv.valS Achates.I32 (some (Achates.SInt.ofInt 32 (ps'.val.length : Int))),
          Equiv.valS Achates.Ptr (some q), Equiv.aggS v', Equiv.aggS w, Equiv.rawS 4 4,
          Equiv.rawS 16 8] M ∧ Equiv.PartsAt $m s ps'.val d) ?_ ?_
    on_goal 2 =>
      clear hS
      rintro M ⟨q, d, hS, hd⟩
      replace hS := Equiv.St.forget (j := 4) hS rfl
      simp only [List.set] at hS
      sim_lines
      refine Equiv.Round.yield (ps', b) rfl ⟨q, d, v', j', hS, hv', hj', hbe, hd, ?_⟩ hlt
      dsimp only
      rw [hps', List.length_append, List.length_singleton]
      omega
    sim_line
    sim_line
    refine Equiv.Sim.loop_one (fun M => ∃ q d, Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
        [Equiv.valS Achates.Ptr (some (.obj c 0)),
          Equiv.valS Achates.I32 (some (Achates.SInt.ofInt 32 (ps.val.length : Int))),
          Equiv.valS Achates.Ptr (some q), Equiv.aggS v', Equiv.aggS w, Equiv.rawS 4 4,
          Equiv.rawS 16 8] M ∧ Equiv.PartsAt $m s ps.val d ∧
              16 * (ps.val.length + 1) ≤ d.size) ?_ ?_
    · sim_line
      sim_lines
      refine Equiv.Sim.step hS.parts_size ?_
      have hdv := Equiv.Tree.udiv16 (Achates.UInt.ofNat 64 d.size)
      sim_lines
      sim_norm
      rw [Equiv.parts_full hn hd.1]
      refine Equiv.Sim.ite_bind (fun hq => ?_) (fun hq => ?_)
      · replace hq := of_decide_eq_true hq
        sim_line
        refine Equiv.Sim.loop_one (fun M => ∃ q d,
            Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
            [Equiv.valS Achates.Ptr (some (.obj c 0)),
              Equiv.valS Achates.I32 (some (Achates.SInt.ofInt 32 (ps.val.length : Int))),
              Equiv.valS Achates.Ptr (some q), Equiv.aggS v', Equiv.aggS w, Equiv.rawS 4 4,
              Equiv.rawS 16 8] M ∧ Equiv.PartsAt $m s ps.val d ∧
              16 * (ps.val.length + 1) ≤ d.size) ?_ ?_
        · sim_line
          sim_lines
          sim_norm
          rw [Equiv.Tree.toU64_ofInt32 _ (by omega)]
          refine Equiv.Sim.step (Equiv.Tree.run_prealloc _ (by omega) _) ?_
          sim_lines
          refine Equiv.Sim.step (Equiv.Tree.run_array_size _ (by omega) _) ?_
          sim_lines
          have hgs := Equiv.Tree.grow_size ps.val.length (by omega)
          obtain ⟨q', M2, hrun, hloc, d', hS, hds, hdd⟩ := hS.parts_grow rfl $hpar
            (by rw [hgs]; omega)
            (by rw [hgs]; exact Nat.lt_of_lt_of_le (by omega : _ < 2 ^ 26) (by decide))
          rw [hgs] at hds
          refine Equiv.Sim.step hrun ?_
          sim_lines
          refine Equiv.Sim.step (hloc _) ?_
          have hcode := hS.parts_code
          clear hrun hloc
          sim_lines
          exact ⟨rfl, q', d', hS, hd.grown (by omega) (by omega) hdd, by omega⟩
        · clear hS hd
          rintro M ⟨q, d, hS, hd, hsz⟩
          sim_lines
          exact ⟨rfl, q, d, hS, hd, hsz⟩
      · sim_lines
        exact ⟨rfl, q, d, hS, hd,
          Nat.le_of_not_lt fun h => hq (decide_eq_true h)⟩
    · clear hS hd
      rintro M ⟨q, d, hS, hd, hsz⟩
      sim_lines
      obtain ⟨a', rfl, hadd⟩ := hS.parts_ptr (i := Achates.SInt.ofInt 32 (ps.val.length : Int))
        (by omega) (by omega)
      refine Equiv.Sim.step hadd ?_
      clear hadd
      sim_lines
      obtain ⟨M2, hrun, hS⟩ := hS.parts_put rfl rfl
        (i := Achates.SInt.ofInt 32 (ps.val.length : Int))
        (by omega) (by omega) hwz
      refine Equiv.Sim.step hrun ?_
      clear hrun
      sim_lines
      have hl : ps'.val.length = ps.val.length + 1 := by
        rw [hps', List.length_append, List.length_singleton]
      rw [Equiv.count_next (by omega) hx, ← hl, hni, Int.toNat_natCast] at hS
      replace hd := hd.push hsz hi h_ae hw
      rw [← hps'] at hd
      exact ⟨rfl, _, _, hS, hd⟩
  · clear hS
    rintro _ M ps - ⟨q, d, v, hS, hd, hn⟩
    replace hS := Equiv.St.forget (j := 3) hS rfl
    simp only [List.set] at hS
    sim_lines
    sim_norm
    sim_port [Equiv.vec_empty]
    sim_if (Equiv.count_zero_test (by omega))
    · sim_lines
      obtain ⟨M2, hrun, hS⟩ := hS.parts_free rfl $hpar
      refine Equiv.Sim.step hrun ?_
      clear hrun
      sim_lines
      exact hS.left rfl rfl fun M' hU => ⟨hU, rfl⟩
    have hp : (Aeneas.Std.alloc.vec.Vec.deref ps).val = ps.val := Equiv.parts_slice ps
    have hpn : Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.Slice.len (Aeneas.Std.alloc.vec.Vec.deref ps)) =
        Equiv.i32 (Achates.SInt.ofInt 32 (ps.val.length : Int)) := by
      have hl : (Aeneas.Std.Slice.len (Aeneas.Std.alloc.vec.Vec.deref ps)).val = ps.val.length := by
        rw [Equiv.Loop.slice_len_val, hp]
      rw [Equiv.i32_len _ (by omega), hl]
    have hni := Equiv.ofInt_val ps.val.length (by omega)
    generalize hN : Achates.SInt.ofInt 32 (ps.val.length : Int) = N at hS hpn hni ⊢
    sim_lines
    refine Equiv.Sim.loop_end
      (σ := Aeneas.Std.I32 × Aeneas.Std.I32)
      (rf := fun x => rmpv_misc.language.mp_match_lang_loop1 $sl s ps x.1 x.2)
      (fun b M x => x.2 = Equiv.i32 b ∧ 0 ≤ Achates.SInt.toInt b ∧
        (Achates.SInt.toInt b).toNat ≤ ($sl).val.length ∧ ∃ e, x.1 = Equiv.i32 e ∧
        Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
          [Equiv.valS Achates.Ptr (some (.obj c 0)), Equiv.valS Achates.I32 (some N),
            Equiv.valS Achates.Ptr (some q), Equiv.rawS 16 8, Equiv.rawS 16 8,
            Equiv.valS Achates.I32 (some e), Equiv.rawS 16 8] M)
      (fun x => ($sl).val.length - x.2.val.toNat)
      (fun _ M y => ∃ e, y = .ok (Equiv.i32 e) ∧ Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
          [Equiv.valS Achates.Ptr (some (.obj c 0)), Equiv.valS Achates.I32 (some N),
            Equiv.valS Achates.Ptr (some q), Equiv.rawS 16 8, Equiv.rawS 16 8,
            Equiv.valS Achates.I32 (some e), Equiv.rawS 16 8] M)
      (s := (0#i32, 0#i32))
      ⟨rfl, by decide, Nat.zero_le _, 0, rfl, hS⟩ ?_ ?_
    on_goal 2 =>
      clear hS
      rintro _ M ⟨e, hy, hS⟩
      sim_lines
      obtain ⟨M2, hrun, hS⟩ := hS.parts_free rfl $hpar
      refine Equiv.Sim.step hrun ?_
      clear hrun
      sim_lines
      exact hS.left rfl hy fun M' hU => ⟨hU, rfl⟩
    clear hS
    rintro b M ⟨_, _⟩ ⟨rfl, hb0, hbl, e, rfl, hS⟩
    dsimp only at hb0 hbl hS ⊢
    sim_norm
    refine Equiv.Sim.step (($hl).add hS.old _ hb0 (by omega)) ?_
    sim_norm
    refine Equiv.Sim.step (($hl).load hS.old _ hb0 (by omega)) ?_
    sim_norm
    rw [($hl).bne_null _ hbl]
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_)
    · have hup : ($sl).val.length ≤ (Achates.SInt.toInt b).toNat := by simpa using hq
      rw [Equiv.list_end hb0 hup]
      sim_lines
      exact Equiv.Round.done ⟨e, rfl, hS⟩
    have hbl' : (Achates.SInt.toInt b).toNat < ($sl).val.length := by simpa using hq
    rw [Equiv.list_round hb0 hbl']
    sim_line
    sim_line
    refine Equiv.Sim.step (($hl).add hS.old _ hb0 (by omega)) ?_
    sim_line
    refine Equiv.Sim.step (($hl).load hS.old _ hb0 (by omega)) ?_
    sim_line
    have hsx := ($hl).cstr (fun _ _ => rfl) _ _ rfl hbl'
    sim_call $h1
    rintro v1 M2 t ht ⟨hU, hv1, hb1⟩
    replace hS := hS.call hU
    replace hv1 := hS.view_ptr hv1 hb1 hsx.region
    have hv1z := hv1.1
    clear hU hb1 hsx
    sim_lines
    unfold Equiv.listNext
    rw [hpn]
    refine Equiv.Sim.loop_both
      (σ := Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.I32)
      (rf := fun x => rmpv_misc.language.match_one_loop s (Aeneas.Std.alloc.vec.Vec.deref ps)
        (Equiv.i32 b) (Equiv.i32 N) x.1 x.2.1 x.2.2 false)
      (fun b M x => x.2 = (Equiv.i32 b.1, Equiv.i32 b.2) ∧ 0 ≤ Achates.SInt.toInt b.1 ∧
        Achates.SInt.toInt b.1 ≤ ps.val.length ∧ ∃ v,
        Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
          [Equiv.valS Achates.Ptr (some (.obj c 0)), Equiv.valS Achates.I32 (some N),
            Equiv.valS Achates.Ptr (some q), Equiv.aggS v, Equiv.rawS 16 8,
            Equiv.valS Achates.I32 (some e), Equiv.rawS 16 8] M ∧ Equiv.IsBstr $m v x.1)
      (fun x => x.1.val.length)
      (fun b M y => y = (Equiv.i32 b.1, Equiv.i32 b.2) ∧ ∃ v,
        Equiv.St (Equiv.Parts $m 7 c q d) ($m).blocks.size
          [Equiv.valS Achates.Ptr (some (.obj c 0)), Equiv.valS Achates.I32 (some N),
            Equiv.valS Achates.Ptr (some q), Equiv.aggS v, Equiv.rawS 16 8,
            Equiv.valS Achates.I32 (some e), Equiv.rawS 16 8] M)
      (s := (t, 0#i32, 0#i32))
      ⟨rfl, by decide, by dsimp only; exact Int.natCast_nonneg _, v1, hS, hv1⟩ ?_ ?_
    on_goal 2 =>
      clear hS
      rintro ⟨p, sc⟩ M _ - ⟨rfl, v, hS⟩
      replace hS := Equiv.St.forget (j := 3) hS rfl
      simp only [List.set] at hS
      dsimp only
      sim_lines
      sim_port [Equiv.i32_sub hx]
      refine Equiv.Sim.lift Equiv.smul_undef (fun x1 hx1 => ?_)
      have hk : Equiv.i32 (1000 : Achates.I32) = 1000#i32 := rfl
      rw [← hk, Equiv.i32_mul hx1]
      sim_lines
      sim_port [Equiv.i32_sub hx]
      refine Equiv.Sim.ite_bind (fun hc => ?_) (fun hc => ?_)
      · rw [ite_eq_left ((Equiv.i32_gt_test _ _).mp hc)]
        sim_lines
        rw [Equiv.i32_succ_ok hx, Aeneas.Std.bind_ok]
        have hs := Equiv.succ_int hx
        exact Equiv.Round.yield (_, _) rfl ⟨rfl, by omega, by omega, _, rfl, hS⟩
          (Equiv.walk_lt hx hb0 hbl')
      · rw [ite_eq_right (mt (Equiv.i32_gt_test _ _).mpr hc)]
        sim_lines
        rw [Equiv.i32_succ_ok hx, Aeneas.Std.bind_ok]
        have hs := Equiv.succ_int hx
        exact Equiv.Round.yield (_, _) rfl ⟨rfl, by omega, by omega, _, rfl, hS⟩
          (Equiv.walk_lt hx hb0 hbl')
    clear hS
    rintro ⟨p, sc⟩ M ⟨r, _, _⟩ ⟨h_pe, hp0, hpl, v, hS, hv⟩
    cases h_pe
    dsimp only at hp0 hpl hv ⊢
    obtain ⟨hv_size, _, hv_ptr, hv_len, -⟩ := id hv
    sim_line
    sim_line
    sim_norm
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_)
    · rw [Equiv.match_end ((Equiv.len_zero_test (Equiv.length_lt r)).mp hq)]
      sim_lines
      exact Equiv.Round.done ⟨_, rfl, rfl, v, hS⟩
    have h0 : r.val.length ≠ 0 := fun h => hq ((Equiv.len_zero_test (Equiv.length_lt r)).mpr h)
    have hz := Equiv.i32_zero_test p
    by_cases hpz : Equiv.i32 p = 0#i32
    · replace hz := hz.mpr hpz
      obtain rfl : p = 0 := (Equiv.i32_eq_iff p 0).mp hpz
      rw [hpz, Equiv.match_first h0]
      sim_line
      sim_call $h2
      · exact ($hst).other_local
      rintro w M2 ⟨a, r'⟩ hsp ⟨hU, hw, hws, hB, hV⟩
      dsimp only at hw hB
      obtain ⟨v', hS, hv', -⟩ := hS.call_out_block rfl hU hB hV hv
      replace hw := hS.view hw hws hv
      simp only [List.set] at hS
      obtain ⟨-, -, -, -, hlt⟩ := Equiv.split_read hsp
      replace hlt := hlt (Nat.pos_of_ne_zero h0)
      clear hU hws hB hV
      have hwz := hw.1
      sim_lines
      unfold Equiv.matchFirst
      dsimp only
      have hd1 := hd.2.1
      obtain ⟨x0, hx0, hv0'⟩ := hd.part hp (i := 0#usize) (show 0 < ps.val.length by omega)
      obtain ⟨ab, rfl, hadd⟩ := hS.parts_ptr (i := 0) (by decide)
        (show 16 * ((0 : Int) + 1) ≤ d.size by omega)
      refine Equiv.Sim.step hadd ?_
      sim_norm
      refine Equiv.Sim.step (hS.parts_at rfl (i := 0) (by decide)
        (show 16 * ((0 : Int) + 1) ≤ d.size by omega)) ?_
      sim_norm
      clear hadd
      rw [hx0, Aeneas.Std.bind_ok]
      replace hv0' : Equiv.IsBstr $m ⟨d.extract (16 * (Achates.SInt.toInt (0 : Achates.I32)).toNat)
        (16 * (Achates.SInt.toInt (0 : Achates.I32)).toNat + 16)⟩ x0 := hv0'
      sim_call $h3
      rintro r1 M3 y1 - ⟨hU, hb1⟩
      replace hS := hS.call hU
      clear hU
      sim_line
      sim_call $h3
      rintro r2 M4 y2 - ⟨hU, hb2⟩
      replace hS := hS.call hU
      replace hb1 := hb1.still hU
      clear hU
      sim_call $h4
      rintro r3 M5 _ - ⟨hU, rfl⟩
      replace hS := hS.call hU
      clear hU hb1 hb2
      replace hS := Equiv.St.forget (j := 6) hS rfl
      simp only [List.set] at hS
      sim_if (Equiv.i32_ne_test _)
      · sim_lines
        exact Equiv.Round.done ⟨_, by rw [← hpz], rfl, v', hS⟩
      sim_line
      have hmax : Aeneas.Std.core.num.I32.MAX = Equiv.i32 (2147483647 : Achates.I32) := by
        first | rfl | decide
      rw [hmax, Equiv.i32_sub hx, Aeneas.Std.bind_ok]
      sim_line
      rw [← hpz, Equiv.i32_succ_ok hx, Aeneas.Std.bind_ok]
      have hs := Equiv.succ_int hx
      have h00 : Achates.SInt.toInt (0 : Achates.I32) = 0 := rfl
      sim_lines
      exact Equiv.Round.yield (r', _, _) rfl ⟨rfl, by dsimp only; omega, by dsimp only; omega,
        v', hS, hv'⟩ hlt
    · replace hz := mt hz.mp hpz
      rw [Equiv.match_next h0 hpz]
      sim_line
      sim_call $h2
      · exact ($hst).other_local
      rintro w M2 ⟨a, r'⟩ hsp ⟨hU, hw, hws, hB, hV⟩
      dsimp only at hw hB
      obtain ⟨v', hS, hv', -⟩ := hS.call_out_block rfl hU hB hV hv
      replace hw := hS.view hw hws hv
      simp only [List.set] at hS
      obtain ⟨-, -, -, -, hlt⟩ := Equiv.split_read hsp
      replace hlt := hlt (Nat.pos_of_ne_zero h0)
      clear hU hws hB hV
      have hwz := hw.1
      sim_lines
      unfold Equiv.matchNext
      dsimp only
      refine Equiv.Sim.ite (fun h => absurd h hz) (fun _ => ?_)
      sim_line
      sim_if (Equiv.i32_ge_test _ _)
      · replace hS := Equiv.St.forget (j := 6) hS rfl
        simp only [List.set] at hS
        sim_lines
        exact Equiv.Round.done ⟨_, rfl, rfl, v', hS⟩
      have hpn' : Achates.SInt.toInt p < ps.val.length := by
        have h1 : ¬ Achates.SInt.toInt N ≤ Achates.SInt.toInt p := hq
        omega
      sim_line
      have hd1 := hd.2.1
      have hpi := Equiv.index_i32 hp0
      obtain ⟨x0, hx0, hv0'⟩ := hd.part hp (i := Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 p))
        (by omega)
      rw [hpi] at hv0'
      obtain ⟨ab, rfl, hadd⟩ := hS.parts_ptr hp0 (by omega)
      refine Equiv.Sim.step hadd ?_
      sim_norm
      refine Equiv.Sim.step (hS.parts_at rfl hp0 (by omega)) ?_
      sim_line
      clear hadd
      rw [hx0, Aeneas.Std.bind_ok]
      sim_call $h4
      rintro r3 M5 _ - ⟨hU, rfl⟩
      replace hS := hS.call hU
      clear hU
      replace hS := Equiv.St.forget (j := 6) hS rfl
      simp only [List.set] at hS
      sim_port []
      have hk : Equiv.i32 (1000 : Achates.I32) = 1000#i32 := rfl
      rw [← hk]
      sim_if (Equiv.i32_ne_test _)
      · sim_line
        rw [Equiv.i32_sub hx, Aeneas.Std.bind_ok]
        sim_line
        rw [Equiv.i32_succ_ok hx, Aeneas.Std.bind_ok]
        have hs := Equiv.succ_int hx
        sim_lines
        exact Equiv.Round.yield (r', _, _) rfl ⟨rfl, by dsimp only; omega, by dsimp only; omega,
          v', hS, hv'⟩ hlt
      · sim_line
        rw [Equiv.i32_succ_ok hx, Aeneas.Std.bind_ok]
        have hs := Equiv.succ_int hx
        sim_lines
        exact Equiv.Round.yield (r', _, _) rfl ⟨rfl, by dsimp only; omega, by dsimp only; omega,
          v', hS, hv'⟩ hlt))

end Equiv
