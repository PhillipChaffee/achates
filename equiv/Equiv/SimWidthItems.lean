import Equiv.SimWidth

/-!
# The proof of a string's width on a terminal

The script of `term_disp_width`, in the facts of `Equiv/SimWidth.lean`. One
round of the loop takes an item off the string. The port has that as a
function of its own, which returns the item's width, what is left, and
where the item starts; C does it in a block that it leaves with `break`.
The two meet after the block. Each kind of item has a macro here, and so
has the sum after it.

The parts share the names of `sim_width`: `hS` is the state, `hr2`, `hr3`
and `hr4` say what is left of the string (`Rest`), and `hposlt` that the
item starts inside it.
-/

namespace Equiv
open Achates
open Lean (mkIdent)

set_option hygiene false in
/-- An escape sequence: its parameters are skipped up to the byte that ends
it, and that byte is dropped. `sk` is the port's function for the
parameters and `skl` its loop. -/
macro "sim_width_escape " m:ident s:ident &" port " sk:ident &" loop " skl:ident
    &" cut " hcut:ident : tactic => do
  let sk1 := mkIdent (skl.getId ++ `eq_1)
  `(tactic| (
    sim_port [ite_true, $sk:ident]
    sim_norm
    refine Equiv.Sim.loop_both (rf := $skl) (s := s2)
      (fun _ M t => ∃ v, Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size
        [Equiv.aggS v, Equiv.valS Achates.I32 (some 0), Equiv.rawS 4 4, Equiv.rawS 16 8,
        Equiv.rawS 4 4, Equiv.rawS 16 8] M ∧
        Equiv.Rest ($m) b o ($s).val.length v t ∧ t.val.length ≤ s.val.length)
      (fun t => t.val.length)
      (fun _ M t => ∃ v, Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size
        [Equiv.aggS v, Equiv.valS Achates.I32 (some 0), Equiv.rawS 4 4, Equiv.rawS 16 8,
        Equiv.rawS 4 4, Equiv.rawS 16 8] M ∧
        Equiv.Rest ($m) b o ($s).val.length v t ∧ t.val.length ≤ s.val.length)
      ⟨_, hS, hr2, hle2⟩ ?_ ?_
    · clear hS hU hB hV hvw2 hp2 hr2 hle2 hsame hy
      rintro _ M2 t ⟨v3, hS, hr3, hle3⟩
      have hvw3 := hr3.1
      obtain ⟨hv_size3, _, hv_ptr3, hv_len3, hv_reg3⟩ := id hvw3
      cases hr3.2.1.symm.trans hv_ptr3
      rw [$sk1:ident]
      simp only [Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok]
      sim_line
      sim_line
      sim_norm
      by_cases ht : t.length = 0
      · refine Equiv.Sim.ite
          (fun h => absurd ht ((Equiv.len_ne_test (Equiv.length_lt _)).mp h)) fun _ => ?_
        simp only [ht, decide_true, ite_true]
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, hS, hr3, hle3⟩)
      · refine Equiv.Sim.ite (fun _ => ?_) fun h =>
          absurd ((Equiv.len_ne_test (Equiv.length_lt _)).mpr ht) h
        have ht0 : 0 < t.val.length := Nat.pos_of_ne_zero ht
        simp only [ht, decide_false, Bool.false_eq_true, ite_false]
        rw [Equiv.index_at (i := 0#usize) (k := 0) rfl ht0, Aeneas.Std.bind_ok]
        sim_line
        sim_line
        sim_if (Equiv.byte_ge_test _ 64#u8 64 (by decide))
        on_goal 1 =>
          sim_line
          sim_line
          sim_norm
          refine Equiv.Sim.ite_flip (Equiv.not_test (Equiv.byte_le_test _ 126#u8 126 (by decide)))
            (fun _ hq => ?_) fun _ hq => ?_
          on_goal 2 =>
            sim_norm
            exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, hS, hr3, hle3⟩)
        all_goals
          sim_line
          sim_line
          rw [Equiv.byte_test _ 109#u8 109 (by decide), Bool.not_not]
          refine Equiv.Sim.ite_same decide_eq_true_iff (fun _ _ => ?_) (fun _ _ => ?_)
          · exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, hS, hr3, hle3⟩)
          · sim_drop_one hr3 cut $hcut to hr4 hl4
            exact Equiv.Sim.leaf (Equiv.Round.yield _ rfl ⟨_, hS, hr4, by omega⟩
              (by show y.val.length < _; omega))
    · rintro _ M3 s3 _ ⟨v3, hS, hr3, hle3⟩
      simp only [Bool.false_eq_true, ite_false]
      sim_drop_one hr3 cut $hcut to hr4 hl4
      have hs0 : 0 < s.val.length := Nat.pos_of_ne_zero h0
      exact Equiv.Sim.leaf
        ⟨_, rfl, w, 0, _, rfl, rfl, hS, hr4, by show y.val.length < _; omega, hpp⟩))

set_option hygiene false in
/-- Bytes that are no character. Where the string ends inside a character,
its bytes so far take one cell if they can still become one. -/
macro "sim_width_partial " s:ident &" valid " hvalid:ident : tactic =>
  `(tactic| (
    sim_line
    sim_line
    refine Equiv.Sim.step_or (hS.diff_or h_reg hPosEnd hEndLen) ?_
    rintro _ _ ⟨rfl, rfl⟩
    rw [Equiv.toU_diff]
    sim_line
    sim_line
    sim_line
    rw [he_eq, Aeneas.Std.bind_ok, Equiv.Loop.usize_sub e pos hPosEnd]
    simp only [Aeneas.Std.bind_ok]
    rw [Equiv.count_i32 (k := e.val - pos.val) rfl]
    sim_test Equiv.trunc_test _
    · obtain ⟨vp, hS, hvp_size, hvp_ptr, hvp_len⟩ := hS.whole (j := 3) rfl
      simp only [List.set] at hS
      obtain ⟨cutoff, hcut_eq, hcut⟩ := Equiv.slice_range_ok ($s) pos e hPosEnd hEndLen
      have hvp := Equiv.isBstr_mid hvp_size hvp_ptr hvp_len h_reg hPosEnd hEndLen hcut
      rw [he_eq, Aeneas.Std.bind_ok, hcut_eq, Aeneas.Std.bind_ok]
      sim_line
      sim_call $hvalid
      rintro _ M' ok hok ⟨hU, rfl⟩
      replace hS := hS.call hU
      rw [Equiv.Loop.sofBool_bne0]
      cases ok
      · sim_norm
        simp only [Bool.false_eq_true, ite_false]
        sim_lines
        sim_item hr3 hlt3 hposlt
      · sim_norm
        simp only [ite_true]
        sim_lines
        sim_item hr3 hlt3 hposlt
    · sim_line
      sim_line
      sim_line
      sim_item hr3 hlt3 hposlt))

set_option hygiene false in
/-- A character and all that combines with it. The width is the sum of
theirs, and at most 2. `cl` is the port's function and `innerLoop` its loop. -/
macro "sim_width_cluster " m:ident s:ident &" statics " hst:ident &" look " hlook:ident
    &" cells " hcell:ident &" next " hnext:ident &" joins " hjoin:ident &" done " hdone:ident
    &" port " cl:ident &" loop " innerLoop:ident :
    tactic => do
  let cl1 := mkIdent (innerLoop.getId ++ `eq_1)
  `(tactic| (
    sim_port [$cl:ident]
    refine Equiv.Sim.loop_both
      (σ := Aeneas.Std.I32 × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.I32)
      (rf := fun x => $innerLoop x.1 x.2.1 x.2.2.1 x.2.2.2)
      (s := (_, s3, 0#i32, 0#i32))
      (fun _ M x => ∃ v cp cw st,
        x.1 = Equiv.i32 cp ∧ x.2.2.1 = Equiv.i32 cw ∧ x.2.2.2 = Equiv.i32 st ∧
        Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size [Equiv.aggS v,
          Equiv.valS Achates.I32 (some cw), Equiv.valS Achates.I32 (some cp), Equiv.rawS 16 8,
          Equiv.valS Achates.I32 (some st), Equiv.rawS 16 8] M ∧
        Equiv.Rest ($m) b o ($s).val.length v x.2.1 ∧ x.2.1.val.length < s2.val.length)
      (fun x => x.2.1.val.length)
      (fun _ M y => ∃ v cw, y.1 = Equiv.i32 cw ∧
        Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size [Equiv.aggS v,
          Equiv.valS Achates.I32 (some cw), Equiv.rawS 4 4, Equiv.rawS 16 8, Equiv.rawS 4 4,
          Equiv.rawS 16 8] M ∧
        Equiv.Rest ($m) b o ($s).val.length v y.2 ∧ y.2.val.length < s2.val.length)
      ⟨_, _, _, _, rfl, rfl, rfl, hS, hr3, hlt3⟩ ?_ ?_
    · clear hS hr3 hlt3 hc hq
      rintro _ M ⟨cp', t, cw', st'⟩ ⟨v4, cp, cw, st, hcp, hcw, hst, hS, hr4, hlt4⟩
      dsimp only at hcp hcw hst hr4 hlt4 ⊢
      subst hcp hcw hst
      have hvw4 := hr4.1
      have hv_ptr4 := hr4.2.1
      obtain ⟨hv_size4, _, _, hv_len4, _⟩ := id hvw4
      have hrdy := hS.statics $hst
      refine Equiv.Sim.ite (fun h => absurd h (by decide)) fun _ => ?_
      rw [$cl1:ident]
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      sim_line
      sim_call $hlook
      rintro lead M' _ - ⟨hU, rfl⟩
      replace hS := hS.call hU
      sim_call $hcell
      rintro wd M' _ - ⟨hU, rfl⟩
      replace hS := hS.call hU
      sim_test (show _ ↔ _ = 3#i32 from Equiv.i32_eq_test _ 3)
      on_goal 1 => refine Equiv.Sim.step (hamb _ (hS.statics $hst)) ?_
      all_goals
        sim_line
        sim_test (show _ ↔ _ = 65039#i32 from Equiv.i32_eq_test _ 65039)
      all_goals
        sim_line
        refine Equiv.Sim.lift (x := Achates.SInt.add _ _)
          (fun _ h => Equiv.checked_undef h) fun cw1 hcw1 => ?_
        refine Equiv.Sim.port_add hcw1 rfl rfl ?_
        simp only [Aeneas.Std.bind_ok, Aeneas.Std.core.slice.Slice.is_empty]
        sim_line
        sim_line
        sim_line
        sim_test Equiv.len_zero_test (Equiv.length_lt _)
        · replace hS := ((hS.forget (j := 2) rfl).forget (j := 4) rfl)
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, cw1, rfl, hS, hr4, hlt4⟩)
        sim_line
        sim_line
        sim_call $hnext
        rintro c M' ⟨c', t'⟩ hdec ⟨hU, hcc, hok, hneg⟩
        dsimp only at hcc hok hneg
        obtain rfl : c' = Equiv.i32 c := hcc
        simp only [Aeneas.Std.uncurry_apply_pair]
        by_cases hneg0 : Achates.SInt.toInt c < 0
        · obtain ⟨hU', -⟩ := hneg hneg0
          replace hS := hS.call hU'
          sim_line
          sim_line
          sim_test Equiv.i32_neg_test _
          · replace hS := ((hS.forget (j := 2) rfl).forget (j := 4) rfl)
            exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, cw1, rfl, hS, hr4, hlt4⟩)
          · exact absurd (decide_eq_true hneg0) hc
        obtain ⟨hB, hV, hE⟩ := hok (by omega)
        obtain ⟨v5, hS, hvw5, hp5⟩ := hS.call_out_ends rfl hU hB hV hE hvw4 hv_ptr4
        simp only [List.set] at hS
        have hv_size5 := hvw5.1
        have hlt5 := Equiv.decode_utf8_lt hdec (show 0 ≤ Achates.SInt.toInt c by omega)
        have hr5 := hr4.next hvw5 hp5 (Nat.le_of_lt hlt5)
        sim_line
        sim_line
        sim_test Equiv.i32_neg_test _
        · exact absurd (of_decide_eq_true hc) hneg0
        sim_line
        have hrdy := hS.statics $hst
        sim_call $hlook
        rintro trail M' _ - ⟨hU, rfl⟩
        replace hS := hS.call hU
        replace hrdy := hS.statics $hst
        sim_line
        sim_call $hjoin
        on_goal 1 => exact hrdy
        rintro st1 M' _ - ⟨hU, rfl⟩
        replace hS := hS.call hU
        sim_line
        sim_line
        sim_call $hdone
        rintro _ M' stop - ⟨hU, rfl⟩
        replace hS := hS.call hU
        sim_norm
        cases stop
        · simp only [Bool.false_eq_true, ite_false]
          sim_lines
          replace hS := hS.forget (j := 5) rfl
          exact Equiv.Round.yield (_, t', _, _) rfl
            ⟨v5, c, cw1, st1, rfl, rfl, rfl, hS, hr5, Nat.lt_trans hlt5 hlt4⟩ hlt5
        · simp only [ite_true]
          replace hS := (((hS.forget (j := 2) rfl).forget (j := 4) rfl).forget (j := 5) rfl)
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, _, cw1, rfl, hS, hr4, hlt4⟩)
    · rintro _ M ⟨wc, s4⟩ - ⟨v4, cw, hcw, hS, hr4, hlt4⟩
      dsimp only at hcw hr4 hlt4 ⊢
      subst hcw
      simp only [Aeneas.Std.uncurry_apply_pair]
      sim_line
      sim_test (show _ ↔ _ > 2#i32 from Equiv.i32_gt_test _ 2)
      · sim_lines
        sim_item hr4 hlt4 hposlt
      · sim_lines
        sim_item hr4 hlt4 hposlt))

set_option hygiene false in
/-- The item's width added to the sum. Past the limit `mx`, C stores the
item's start through the caller's pointer (`ho`); at the limit, the start
of what is left. -/
macro "sim_width_sum " s:ident &" max " mx:ident &" out " ho:ident : tactic =>
  `(tactic| (
    rintro ⟨w', prev⟩ M' ⟨⟨iw, rest, tr⟩, w1, pp1⟩ ⟨w2, cw⟩
      ⟨w', c, v', hw, hcw, hS, hv', hlt, hpp'⟩
    cases hw
    cases hcw
    dsimp only at hv' hlt hpp' ⊢
    obtain ⟨hv_size', hv_ptr', hle⟩ := hv'
    have hvw' := hv_size'
    obtain ⟨hv_size', _, hv_ptr'', hv_len', hv_reg'⟩ := hv_size'
    cases hv_ptr'.symm.trans hv_ptr''
    clear hv_ptr''
    sim_line
    refine Equiv.Sim.lift (x := Achates.SInt.add _ _)
      (fun _ h => Equiv.checked_undef h) fun i hi => ?_
    have hle0 : (Aeneas.Std.Slice.len rest).val ≤ (Aeneas.Std.Slice.len ($s)).val := by
      rw [Equiv.Loop.slice_len_val, Equiv.Loop.slice_len_val]
      exact hle
    have hpp0 : pp1 < Aeneas.Std.Slice.len ($s) := by
      show pp1.val < (Aeneas.Std.Slice.len ($s)).val
      rw [Equiv.Loop.slice_len_val]
      exact hpp'
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [Equiv.i32_add hi, Equiv.Loop.usize_sub _ _ hle0]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.massert, hpp0, decide_true, Bool.or_true, ite_true]
    sim_norm
    sim_if (Equiv.i32_gt_test _ _)
    · sim_line
      sim_line
      sim_line
      refine Equiv.Sim.step (hS.add_len hv_reg') ?_
      refine Equiv.Sim.step (hS.lt_in h_reg hpp') ?_
      sim_norm
      obtain ⟨M2, mb, hrun, hS, hf⟩ := hS.wrote_ptr b (o + (pp1.val : Int)) rfl $ho
      refine Equiv.Sim.step hrun ?_
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, _, rfl, Or.inr ⟨mb, hS, hf⟩⟩)
    · sim_line
      refine Equiv.Sim.lift_ok hi ?_
      sim_norm
      refine Equiv.Sim.ite_same (Equiv.i32_eq_test i $mx) (fun _ _ => ?_) fun _ _ => ?_
      · sim_line
        sim_line
        sim_norm
        by_cases hr0 : rest.length = 0
        · refine Equiv.Sim.ite
            (fun h => absurd hr0 ((Equiv.len_ne_test (Equiv.length_lt _)).mp h)) fun _ => ?_
          simp only [hr0, decide_true, ite_true]
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, _, rfl, Or.inl ⟨hS, rfl⟩⟩)
        · refine Equiv.Sim.ite (fun _ => ?_) fun h =>
            absurd ((Equiv.len_ne_test (Equiv.length_lt _)).mpr hr0) h
          simp only [hr0, decide_false, Bool.false_eq_true, ite_false]
          sim_line
          obtain ⟨M2, mb, hrun, hS, hf⟩ := hS.wrote_ptr b _ rfl $ho
          refine Equiv.Sim.step hrun ?_
          refine Equiv.Sim.leaf (Equiv.Round.done ⟨_, _, rfl, Or.inr ⟨mb, hS, fun m' hU => ?_⟩⟩)
          rw [Equiv.left_pos hle]
          exact hf m' hU
      · exact Equiv.Sim.leaf (Equiv.Round.yield (rest, i, pp1) rfl
          ⟨rfl, fun _ => hpp', _, (hS.forget (j := 1) rfl), hvw', hv_ptr', hle⟩ hlt)))

set_option hygiene false in
/-- The width of a string on a terminal. `h` is the hypothesis of the
string and `s` its slice, `mx` the limit, `ho` the hypothesis of the
caller's pointer `out` and `xo` its value in the port. The callees'
theorems follow in the order of the C side's calls. `esc` is the static
object of the escape sequence's first bytes, which are `lit` in the port,
and `wide` the one that holds the port's constant `one`. -/
macro "sim_width " m:ident h:ident s:ident &" max " mx:ident &" out " out:ident ho:ident xo:ident
    &" statics " hst:ident &" init " init:ident &" escape " esc:ident lit:term:max
    &" wide " wide:ident one:ident
    &" eat " heat:ident &" cut " hcut:ident &" part " hpart:ident &" valid " hvalid:ident
    &" look " hlook:ident &" cells " hcell:ident &" next " hnext:ident &" joins " hjoin:ident
    &" done " hdone:ident &" port " r:ident &" loop " rl:ident &" item " item:ident
    &" skip " sk:ident &" loop " skl:ident &" cluster " cl:ident &" loop " innerLoop:ident :
    tactic => do
  let r1 := mkIdent (rl.getId ++ `eq_1)
  `(tactic| (
    have hesc : Equiv.IsCStr $m $esc $lit := by
      clear * - $hst
      as_aux_lemma => static_region $hst
    static_scalar hamb : $wide = $one from $init
    refine Equiv.Sim.equal ?_
    obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := id $h
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj h_reg
    sim_unfold
    sim_begin
    sim_lines
    sim_port [$r:ident]
    sim_norm
    refine Equiv.Sim.loop_end
      (σ := Aeneas.Std.Slice Aeneas.Std.U8 × Achates.I32 × Aeneas.Std.Usize)
      (rf := fun x =>
        $rl (Equiv.i32 $mx) (Aeneas.Std.Slice.len ($s)) ($s) x.1 $xo (Equiv.i32 x.2.1) x.2.2)
      (fun a M x => a = (x.2.1, .obj b (o + (x.2.2.val : Int))) ∧
        (x.1.val.length ≠ 0 → x.2.2.val < ($s).val.length) ∧ ∃ v,
        Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size [Equiv.aggS v, Equiv.rawS 4 4,
          Equiv.rawS 4 4, Equiv.rawS 16 8, Equiv.rawS 4 4, Equiv.rawS 16 8] M ∧
        Equiv.Rest ($m) b o ($s).val.length v x.1)
      (fun x => x.1.val.length)
      (fun a M r => ∃ y fr, r = .ok (Equiv.i32 a.1, y) ∧
        ((Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size fr M ∧ y = $xo) ∨
          ∃ mb, Equiv.St (Equiv.Wrote ($m) 6 [(($out), 8)] mb) ($m).blocks.size fr M ∧
            ∀ m', Equiv.Unchanged mb m' →
              Equiv.FieldIs m' $out 0 Achates.Ptr (.obj b (o + (y.val : Int)))))
      (s := (($s), 0, 0#usize)) ⟨?_, ?_, _, hS, Equiv.Rest.start $h h_ptr⟩ ?_ ?_
    · exact congrArg (fun x => ((0 : Achates.I32), Achates.Ptr.obj b x))
          (show o = o + ((0 : Nat) : Int) by omega)
    · exact fun h => Nat.pos_of_ne_zero h
    · clear hS
      rintro _ M ⟨s, w, pp⟩ ⟨rfl, hpp, v, hS, hv⟩
      dsimp only at hpp hv ⊢
      have hvw := id hv.1
      obtain ⟨hv_size, _, hv_ptr, hv_len, hv_reg⟩ := id hvw
      cases hv.2.1.symm.trans hv_ptr
      rw [$r1:ident]
      simp only [Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok]
      sim_line
      sim_line
      sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
      · have h0 : s.length = 0 := (Equiv.len_zero_test (Equiv.length_lt _)).mp hc
        refine Equiv.Sim.leaf (Equiv.Round.done ⟨_, _, ?_, Or.inl ⟨hS, rfl⟩⟩)
        simp only [h0, decide_true, ite_true]
      have h0 : s.length ≠ 0 := fun h => hc ((Equiv.len_zero_test (Equiv.length_lt _)).mpr h)
      replace hpp := hpp h0
      simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      refine Equiv.Sim.both_two (Q := fun a M z => ∃ w c v,
          a = (w, .obj b (o + (z.1.2.2.val : Int))) ∧ z.2 = (Equiv.i32 w, Equiv.i32 c) ∧
          Equiv.St (Equiv.Still ($m) 6) ($m).blocks.size [Equiv.aggS v,
            Equiv.valS Achates.I32 (some c), Equiv.rawS 4 4, Equiv.rawS 16 8, Equiv.rawS 4 4,
            Equiv.rawS 16 8] M ∧
          Equiv.Rest ($m) b o ($s).val.length v z.1.1.2.1 ∧ z.1.1.2.1.val.length < s.val.length ∧
          z.1.2.2.val < ($s).val.length) ?_ ?_
      · refine Equiv.Sim.once_end ?_
        dsimp only
        sim_line
        sim_port [$item:ident]
        sim_call $heat
        · exact Equiv.IsCStr.other_local hesc
        rintro _ M1 ⟨t, s2⟩ hy ⟨hU, rfl, hB, hV⟩
        obtain ⟨hle2, hsame⟩ := Equiv.eatstart0_len hy
        obtain ⟨v2, hS, hvw2, hp2⟩ := hS.call_moved rfl hU hB hV hvw hv_ptr
        simp only [List.set] at hS
        dsimp only at hB hvw2 hp2
        have hr2 := hv.next hvw2 hp2 hle2
        cases t
        on_goal 2 =>
          sim_width_escape $m $s port $sk loop $skl cut $hcut
        have hs2 := hsame rfl
        subst hs2
        have hv_ptr2 := hr2.2.1
        sim_port [Bool.false_eq_true, ite_false]
        sim_norm
        simp only [Bool.false_eq_true, ite_false]
        sim_line
        have hs2pos : 0 < s2.val.length := Nat.pos_of_ne_zero h0
        obtain ⟨pos, hpos_eq, hpos⟩ := Equiv.left_ok hr2.2.2
        have hposlt : pos.val < ($s).val.length := by omega
        have hposi : o + (($s).val.length : Int) - (s2.val.length : Int) =
            o + (pos.val : Int) := by omega
        rw [hposi] at hv_ptr2 ⊢
        rw [hpos_eq]
        simp only [Aeneas.Std.bind_ok]
        sim_call $hpart
        rintro _ M2 ⟨r, s3⟩ hy3 ⟨hU3, rfl, hB3, hV3⟩
        dsimp only at hB3 hy3
        have hlt3 := Equiv.decode_partial_len hy3 (Nat.ne_of_gt hs2pos)
        obtain ⟨v3, hS, hvw3, hp3⟩ := hS.call_moved rfl hU3 hB3 hV3 hvw2 hv_ptr2
        simp only [List.set] at hS
        rw [← hposi] at hp3
        have hr3 := hr2.next hvw3 hp3 (Nat.le_of_lt hlt3)
        clear hU hB hV hU3 hB3 hV3 hy hsame hp2 hp3
        sim_line
        sim_line
        obtain ⟨e, he_eq, he⟩ := Equiv.left_ok hr3.2.2
        have hPosEnd : pos.val ≤ e.val := by omega
        have hEndLen : e.val ≤ ($s).val.length := by omega
        have hv_ptr3 := Equiv.ptr_eq hr3.2.1 (show _ = o + (e.val : Int) by omega)
        simp only [Aeneas.Std.uncurry_apply_pair]
        sim_test Equiv.i32_neg_test _
        · sim_width_partial $s valid $hvalid
        sim_line
        sim_test (show _ ↔ _ = Aeneas.Std.UScalar.hcast .I32 13#u8 from Equiv.i32_eq_test _ 13)
        · sim_item hr3 hlt3 hposlt
        sim_line
        sim_test (show _ ↔ _ = Aeneas.Std.UScalar.hcast .I32 9#u8 from Equiv.i32_eq_test _ 9)
        · refine Equiv.Sim.lift (x := Achates.SInt.rem _ _)
            (fun _ h => Equiv.srem_undef h) fun i3 hi3 => ?_
          refine Equiv.Sim.lift (x := Achates.SInt.sub _ _)
            (fun _ h => Equiv.checked_undef h) fun i4 hi4 => ?_
          rw [Equiv.i32_rem8 hi3, Aeneas.Std.bind_ok, show 8#i32 = Equiv.i32 8 from rfl,
            Equiv.i32_sub hi4]
          simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false]
          sim_lines
          sim_item hr3 hlt3 hposlt
        sim_line
        sim_test (show _ ↔ _ < 32#i32 from Equiv.i32_lt_test _ 32)
        · sim_item hr3 hlt3 hposlt
        sim_line
        sim_test (show _ ↔ _ ≤ 126#i32 from Equiv.i32_le_test _ 126)
        · sim_lines
          sim_item hr3 hlt3 hposlt
        sim_line
        sim_width_cluster $m $s statics $hst look $hlook cells $hcell next $hnext joins $hjoin
          done $hdone port $cl loop $innerLoop
      · sim_width_sum $s max $mx out $ho
    · rintro ⟨w, pp⟩ M ⟨y, fr, hr, h⟩
      rw [hr]
      sim_norm
      refine Equiv.Sim.leaf ?_
      rcases h with ⟨hS, rfl⟩ | ⟨mb, hS, hf⟩
      · exact hS.left rfl rfl fun M' hU =>
          ⟨Equiv.Host.unchangedIn_of_unchanged hU _, rfl, Or.inl ⟨hU, rfl⟩⟩
      · exact hS.left_wrote rfl rfl fun M' hF hU =>
          ⟨Equiv.unchangedIn_unchanged hF hU, rfl, Or.inr ⟨b, o, h_ptr, hf M' hU⟩⟩))

end Equiv
