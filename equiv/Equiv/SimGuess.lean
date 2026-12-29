import Equiv.SimLog

/-!
# A guess that takes the first answer it finds

The tactic of a function that names what a text is written in
(`mp_charset_guess` of `misc/charset_conv.c`), a cascade in which the first
that holds is the answer:

* the name the caller gives, without its first byte, where that is a `+`;
* the string that a callee looks up in static tables by how the text
  starts (`static_first`);
* a literal, where a check of the text gives no error, or only that its
  last character is cut off and the caller's flag allows that;
* another literal or the name the caller gives, by whether the name is the
  literal that asks for a guess.

Each answer is logged. The port finds the answer in one function (`inner`)
and logs in another (`port`), which takes the same tests again. So the C
side is followed on its own, each call by its theorem and each test by the
port's, and the port's function, whole until then, is reduced once at each
end by all that is known there.
-/

open Lean in
set_option hygiene false in
/-- `buf` and `name` are the text's and the caller's name's hypothesis,
argument and view; `first`, `utf8` and `valid` the theorems of the callees
that look the text up, compare a name with UTF-8's, and check the text;
`one` and `none` the port's functions that log one string and none; `log`
and `case` the contracts of `mp_msg` and `strcasecmp`; `texts` the bytes of
the C side's literals, in the order its body first uses them. -/
macro "sim_guess " &"text " hb:ident buf:ident sb:ident &" name " hcp:ident sc:ident
    &" flags " fl:ident cut:ident &" first " bom:ident &" utf8 " is:ident &" valid " val:ident
    &" port " port:ident &" inner " inner:ident &" content " bstr0:ident &" get " «at»:ident
    &" compare " strcmp:ident &" names " utf8:ident broken:ident &" one " one:ident
    &" none " none:ident &" log " msg:ident &" case " cmp:ident
    &" texts " t2:ident t3:ident t4:ident t5:ident t1:ident t6:ident t7:ident t8:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    have hsz := And.left $hb
    sim_begin
    obtain ⟨b, o, rfl⟩ := Equiv.region_obj $hcp
    obtain ⟨c, hc, hcv⟩ := Equiv.bstr0_ok $sc
    have hcp := ($hcp).content hc
    have hat : @$«at» = @rmpv_misc.clib.cstr_at := by with_unfolding_all rfl
    have hc' : $bstr0 $sc = .ok c := by
      rw [show @$bstr0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
      exact hc
    have hz : ((0#usize : Aeneas.Std.Usize).val) = 0 := rfl
    sim_step
    sim_norm
    refine Equiv.Sim.step (hS.add_view0 $hcp) ?_
    sim_norm
    refine Equiv.Sim.step (Equiv.Loop.walk_load0 $hcp hS.old) ?_
    sim_norm
    have hcp1 : Equiv.IsCStr m (.obj b o) c := hcp
    have h_cn : @$strcmp = @rmpv_misc.clib.strcmp := by with_unfolding_all rfl
    have hk := And.intro hc' (And.intro hat (And.intro h_cn (And.intro hcv hz)))
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_) <;>
      rw [Equiv.text_eq_test (Equiv.Loop.cat ($sc).val 0)
        (c := (43 : Achates.I32)) (u := 43#u8) (by decide)] at hq
    · have hl1 : 1 ≤ c.val.length := by
        have := Equiv.Loop.cat_lt_of_ne (s := c.val) (i := 0)
          (by rw [hcv, Equiv.cat_cnt_zero, hq]; decide)
        omega
      obtain ⟨y, hy, hyv⟩ := Equiv.index_from_one c hl1
      have hcr := hcp.rest hl1 hyv
      have h_add : ∀ M, Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS $buf] M →
          (Achates.Ptr.add (.obj b o) 1 (Achates.SInt.toInt (1 : Achates.I32))).run M =
            .ok (.obj b (o + 1), M) :=
        fun M hS => hS.add_view hcp (i := 1) (by decide) (by simp only [List.length_append]; omega)
      sim_whole [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
        $none:ident, hk, hq, hy]
      refine Equiv.Sim.step (h_add _ hS) ?_
      sim_msg $msg text $t2 args exact ⟨hS.cstr hcr, trivial⟩
      refine Equiv.Sim.tail (Equiv.Sim.step (h_add _ hS) ?_)
      exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hcr.still hU⟩)
    sim_step
    refine Equiv.Sim.known ($bom _ hS.old (hS.bstr $hb)) (by sim_fuel_mono) ?_ ?_
    · sim_fails [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
        $none:ident, hk, hq]
    rintro r M y hy1 ⟨hU, hr⟩
    replace hS := hS.call hU
    rcases y with _ | y
    case some =>
      have hr1 : Equiv.IsCStr m r y := hr
      obtain ⟨b1, o1, rfl⟩ := Equiv.region_obj hr1
      sim_whole [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
        $none:ident, hk, hq, hy1]
      sim_norm
      sim_msg $msg text $t3 args exact ⟨hS.cstr hr1, trivial⟩
      sim_norm
      exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hr1.still hU⟩)
    obtain rfl : r = .null := hr
    sim_norm
    sim_step
    refine Equiv.Sim.known ($val _ _ _ (hS.bstr $hb)) (by sim_fuel_mono) ?_ ?_
    · sim_fails [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
        $none:ident, hk, hq, hy1]
    rintro r M _ hy2 ⟨hU, rfl⟩
    replace hS := hS.call hU
    have h0 : decide (r ≥ (0 : Achates.I32)) = true ↔ Equiv.i32 r ≥ 0#i32 :=
      Equiv.i32_ge_test r 0
    have h1 : decide (r > Achates.SInt.ofInt 32 (-8)) = true ↔ Equiv.i32 r > (-8)#i32 :=
      Equiv.i32_gt_test r (Achates.SInt.ofInt 32 (-8))
    have h2 : (Achates.SInt.band $fl 2 != 0) = true ↔ (Equiv.i32 $fl &&& 2#i32 != 0#i32) = true :=
      Equiv.i32_ne_zero_test (Achates.SInt.band $fl 2)
    sim_norm
    refine Equiv.Sim.ite (fun ht => ?_) (fun ht => ?_) <;>
      rw [Bool.or_eq_true, Bool.and_eq_true, h0, h1, h2] at ht
    · rcases Equiv.or_known ht with a | a <;> (
        obtain ⟨y, hy3, hrun⟩ := Equiv.Tree.strcmp_eq (hS.cstr $hcp) (hS.cstr $t4)
        refine Equiv.Sim.step hrun ?_
        sim_norm
        refine Equiv.Sim.ite (fun hz4 => ?_) (fun hz4 => ?_) <;>
          rw [Equiv.i32_ne_zero_test (Equiv.Tree.cI32 y),
            show Equiv.i32 (Equiv.Tree.cI32 y) = y from rfl] at hz4
        · refine Equiv.Sim.known ($is _ (hS.statics h_statics) _ _ (hS.cstr $hcp) _ $cmp)
            (by sim_fuel_mono) ?_ ?_
          · sim_fails [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
              $none:ident, hk, hq, hy1, hy2, a, hy3, hz4]
          rintro _ M t hy4 ⟨hU, rfl⟩
          replace hS := hS.call hU
          sim_whole [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
            $none:ident, hk, hq, hy1, hy2, a, hy3, hz4, hy4]
          cases t
          · sim_norm
            sim_port []
            sim_msg $msg text $t5 args exact trivial
            sim_norm
            exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, ($t1).still hU⟩)
          · sim_norm
            sim_port []
            exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, ($t1).still hU⟩)
        · sim_whole [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
            $none:ident, hk, hq, hy1, hy2, a, hy3, hz4]
          exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, ($t1).still hU⟩))
    · rcases Equiv.neither_known ht with a | a <;> (
        sim_norm
        refine Equiv.Sim.known (($cmp _ _ _ _ _ (hS.cstr hcp1) (hS.cstr $t4)).also
          ($cmp _ _ _ _ _ (hS.cstr $hcp) (hS.cstr $t4))) (by sim_fuel_mono) ?_ ?_
        · sim_fails [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
            $none:ident, hk, hq, hy1, hy2, a]
        rintro t M _ hy3 ⟨⟨hU, rfl⟩, _, hy4, -, rfl⟩
        replace hS := hS.call hU
        sim_norm
        refine Equiv.Sim.ite (fun hz4 => ?_) (fun hz4 => ?_) <;>
          rw [Equiv.scan_zero_test t] at hz4 <;>
          sim_whole [$port:ident, $inner:ident, $cut:ident, $utf8:ident, $broken:ident, $one:ident,
            $none:ident, hk, hq, hy1, hy2, a, hy3, hz4, hy4]
        · sim_norm
          sim_msg $msg text $t6 args exact trivial
          sim_norm
          sim_msg $msg text $t8 args exact ⟨hS.cstr $t7, trivial⟩
          sim_norm
          exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, ($t7).still hU⟩)
        · sim_norm
          sim_msg $msg text $t8 args exact ⟨hS.cstr hcp1, trivial⟩
          sim_norm
          exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hcp1.still hU⟩))))
