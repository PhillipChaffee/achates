import Equiv.NumberErrnoModel
import Equiv.SimReadSub
import Equiv.ReadValue

/-!
# The script of a value's reader

`sim_read_value` proves the step of the reader of a value (`json.c`'s
`json_parse`): its theorem at a depth (`Equiv.Read.ValueSpec`), from that of
the reader of a list at one less. The `val_` tactics are its branches.
-/

namespace Equiv.Read
open Achates

theorem port_add {S : Aeneas.Std.Slice Aeneas.Std.U8} {p n : Aeneas.Std.Usize}
    (h : p.val + n.val ≤ S.length) :
    ∃ q : Aeneas.Std.Usize, (p + n : Aeneas.Std.Result Aeneas.Std.Usize) = .ok q ∧
      q.val = p.val + n.val := by
  have := S.property
  exact spec_exists (Aeneas.Std.Usize.add_spec (x := p) (y := n) (by
    simp only [Aeneas.Std.Slice.length] at h; scalar_tac))

end Equiv.Read

open Lean in
set_option hygiene false in
/-- A leaf that returns -1. -/
macro "val_fail " node:ident : tactic => `(tactic| (
  obtain ⟨M', h1, h2⟩ := hT.fail (Equiv.Tree.Holds ($node (fun _ => True))) v
  exact Equiv.Sim.leaf ⟨M', h1, _, rfl, h2⟩))

open Lean in
set_option hygiene false in
/-- A literal that was there: the cursor moves by `n`. -/
macro "val_word " n:num nz:term:max : tactic => `(tactic| (
  have hlen := Equiv.Read.word_len hw $nz hT.at_.le
  refine Equiv.Sim.step hT.at_.load ?_
  sim_norm
  refine Equiv.Sim.step (hT.at_.add (k := p.val) (d := $n) (Nat.le_succ_of_le hlen)) ?_
  sim_norm
  obtain ⟨M3, h1, hT3⟩ := hT.move hlen
  refine Equiv.Sim.step h1 ?_
  sim_norm
  obtain ⟨q, hq, hqv⟩ := Equiv.Read.port_add (S := s) (p := p) (n := $n#usize) hlen
  rw [hq]
  simp only [Aeneas.Std.bind_ok]
  have hqv' : q.val = p.val + $n := hqv
  rw [← hqv'] at hT3))

open Lean in
set_option hygiene false in
/-- The tests on a known byte, on both sides. -/
macro "val_known " hx:ident : tactic => `(tactic| (
  simp -failIfUnchanged only [$hx:ident]
  simp (config := { decide := true }) only [decide_true, decide_false, ite_true, ite_false,
    Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or, Bool.false_eq_true]
  sim_norm))

open Lean in
set_option hygiene false in
/-- A node of one scalar. -/
macro "val_scalar " node:ident t:term:max x:term:max y:term:max hn:term:max he:term:max hR:term:max &"with" v:term:max : tactic => `(tactic| (
  obtain ⟨h1, M4, h2, M5, h3, M6, h4, h5⟩ := hT3.scalar (R := Equiv.Tree.Holds
      ($node (fun _ => True)))
    (v := $v) $t $x $y $hn $he
    (by first
      | exact Equiv.CStr.size_encode_sint _
      | exact Equiv.CStr.size_encode_uint _) (by decide)
    (by first
      | exact Equiv.Loop.decode_encode_sint (by decide) _
      | exact Equiv.Loop.decode_encode_uint (by decide) _) $hR
  refine Equiv.Sim.step h1 ?_
  sim_norm
  refine Equiv.Sim.step h2 ?_
  sim_norm
  refine Equiv.Sim.step h3 ?_
  sim_norm
  exact Equiv.Sim.leaf ⟨M6, h4, _, rfl, h5⟩))

open Lean in
set_option hygiene false in
/-- A literal's letter at the cursor: the literal `word`, or nothing. -/
macro "val_letter " node:ident hx:ident lit:ident word:ident n:num nz:term:max t:tacticSeq : tactic => `(tactic| (
  val_known $hx
  refine Equiv.Sim.step hT.at_.load ?_
  sim_norm
  refine Equiv.Sim.step (hT.at_.word (l := $word) (k := $n) (($lit).text _
    (hT.at_.grown.statics hr.statics hkeep hrsn)) rfl) ?_
  sim_norm
  rw [Equiv.Read.word_zero, Equiv.Read.port_literal hT.at_.le]
  by_cases hw : Equiv.Moved.ncmpI (s.val.drop p.val) $word $n = 0#i32
  · simp only [hw, and_self, decide_true, ite_true]
    sim_norm
    simp (config := { decide := true, failIfUnchanged := false }) only [false_and, ite_false]
    val_word $n $nz
    ($t)
  simp only [hw, and_false, decide_false, ite_false, Bool.false_eq_true]
  simp (config := { decide := true, failIfUnchanged := false }) only [false_and, ite_false]
  simp only [Aeneas.Std.bind_ok]
  sim_norm
  val_fail $node))

open Lean in
set_option hygiene false in
/-- After the two ends are known: which number it is. -/
macro "val_end " node:ident xi:term:max yf:term:max : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hN.int).2 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hN.flt).2 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.Read.run_live_ge hN.two.at_.text _ _).1 ?_
  sim_norm
  by_cases h_ge : $yf ≤ $xi
  · have h_ge' : ($yf).val ≤ ($xi).val := h_ge
    simp only [show $xi ≥ $yf from h_ge, show p.val + ($xi).val ≥ p.val + ($yf).val by omega,
        decide_true,
      ite_true]
    refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hN.int).2 ?_
    sim_norm
    have hlen : p.val + ($xi).val ≤ s.length := by omega
    obtain ⟨M9, h1, hT3⟩ := hN.two.move hlen
    refine Equiv.Sim.step h1 ?_
    sim_norm
    obtain ⟨q, hq, hqv⟩ := Equiv.Read.port_add hlen
    rw [hq]
    simp only [Aeneas.Std.bind_ok]
    rw [← hqv] at hT3
    rw [Equiv.Read.toS_self]
    val_scalar $node (Achates.SInt.toU 32 (4 : Achates.I32)) ci (⟨yi.value.bv⟩ : Achates.I64) rfl
        (by rw [hRi])
      (fun m p h h0 => ⟨1, trivial, h, h0⟩) with (.Int64 yi.value)
  have hgt : ($xi).val < ($yf).val := Nat.lt_of_not_le h_ge
  have hf0 : $yf > 0#usize := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
  simp only [show ¬ $xi ≥ $yf from h_ge, show ¬ p.val + ($xi).val ≥ p.val + ($yf).val by omega,
    decide_false, Bool.false_eq_true, ite_false, hf0, ite_true]
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hN.flt).2 ?_
  sim_norm
  refine Equiv.Sim.step hN.two.at_.load ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.Read.run_live_ge hN.two.at_.text _ _).2 ?_
  sim_norm
  simp only [show p.val + ($yf).val > p.val by omega, decide_true, Bool.true_and,
    rmpv_misc.clib.isfinite, Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.FloatBits.finite_iff]
  by_cases hfin : (Float.ofBits (UInt64.ofNat yd.bits.val)).isFinite = true
  · have hb : (Achates.SInt.ofBool 32 true != 0) = true := rfl
    simp only [hfin, hb, ite_true]
    refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hN.flt).2 ?_
    sim_norm
    have hlen : p.val + ($yf).val ≤ s.length := by omega
    obtain ⟨M9, h1, hT3⟩ := hN.two.move hlen
    refine Equiv.Sim.step h1 ?_
    sim_norm
    obtain ⟨q, hq, hqv⟩ := Equiv.Read.port_add hlen
    rw [hq]
    simp only [Aeneas.Std.bind_ok]
    rw [← hqv] at hT3
    val_scalar $node (Achates.SInt.toU 32 (5 : Achates.I32))
        (Float.ofBits (UInt64.ofNat yd.bits.val))
      (⟨yd.bits.bv⟩ : Achates.U64) (Equiv.Read.finite_store _ hfin).1 (Equiv.Read.finite_store _
          hfin).2
      (fun m p h h0 => ⟨1, trivial, h, h0⟩) with (.Double yd.bits)
  have hb : (Achates.SInt.ofBool 32 false != 0) = false := rfl
  simp only [Bool.not_eq_true] at hfin
  simp only [hfin, hb, Bool.false_eq_true, ite_false]
  replace hT := hN.two
  val_fail $node))

open Lean in
set_option hygiene false in
/-- `errno = 0; strtod (*src, &nsrcf)`, and `errno` read. -/
macro "val_float " node:ident xi:term:max : tactic => `(tactic| (
  sim_norm
  obtain ⟨M8, h4, hU⟩ := hloc _
  refine Equiv.Sim.step h4 ?_
  sim_norm
  replace hN := hN.calm hU
  obtain ⟨M9, h5, hN1, hz0⟩ := hN.zero
  refine Equiv.Sim.step h5 ?_
  sim_norm
  refine Equiv.Sim.step hN1.two.at_.load ?_
  sim_norm
  obtain ⟨r1, r2, r3, r4, r5, r6, hl⟩ := hN1.ready ht (.inr rfl)
  refine Equiv.Sim.number hflt r1 r2 r3 r4 r5 r6 hz0 ?_
  rintro cf M10 yd hU rfl hcf hF w hw hwz
  clear hN h4 h5
  have hN := hN1.read_flt hU hF
  clear hN1 hU hF
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hw).2 ?_
  sim_norm
  by_cases hw0 : w = 0
  · simp only [hw0, bne_self_eq_false, hwz.mp hw0, Bool.false_eq_true, ite_false,
      Aeneas.Std.bind_ok]
    val_end $node $xi yd.consumed
  · have hwt : yd.erange = true := by
      cases h : yd.erange
      · exact absurd (hwz.mpr h) hw0
      · rfl
    simp only [bne_iff_ne.mpr hw0, hwt, ite_true, Aeneas.Std.bind_ok]
    refine Equiv.Sim.step hN.two.at_.load ?_
    sim_norm
    obtain ⟨M11, h1, hN1⟩ := hN.back_flt
    refine Equiv.Sim.step h1 ?_
    replace hN := hN1
    replace hcf : (0#usize : Aeneas.Std.Usize).val ≤ t.length := Nat.zero_le _
    clear hN1 h1
    val_end $node $xi (0#usize : Aeneas.Std.Usize)))

open Lean in
set_option hygiene false in
/-- `int json_parse(void *ta_parent, struct node *dst, char **src, int
max_depth)`: a value read off the text into a node, a string by its reader
(`hstr`, `hmstr`) and a list by its own at one less depth (`hsub`,
`hmono`); `ws` is the theorem of the function that steps over spaces,
`hloc` that `errno`'s address is known, and `hint` and `hflt` the contracts
of `strtoll` and `strtod`. The names are the C function `f`, the port's
`r`, the list's readers `fs` and `rs`, the tree's relation, the statics and
the bytes of the three literals. -/
macro "sim_read_value " f:ident r:ident fs:ident rs:ident node:ident init:ident lnull:ident
    ltrue:ident lfalse:ident : tactic => do
  let c2 := mkIdent (f.getId ++ `eq_2)
  let r1 := mkIdent (r.getId ++ `eq_1)
  `(tactic| (
  read_enter $init
  have hes : ∀ r ∈ [((.obj be oe : Achates.Ptr), 4)], Equiv.NotStatic $init r.1 := by
    intro r h
    rw [List.mem_singleton.mp h]
    exact he.heap
  have hweak : ∀ m p v, Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x)) m p v →
      Equiv.Tree.Holds ($node (fun _ => True)) m p v := by
    rintro m p v ⟨d, h⟩
    cases d with
    | zero => exact h.elim
    | succ d =>
      obtain ⟨⟨x, rfl⟩, h1, h2⟩ := h
      exact ⟨d + 1, trivial, h1, h2⟩
  refine Equiv.Equal.succ (Equiv.Sim.equal ?_)
  simp (config := { zeta := false }) only [$c2:ident]
  rw [$r1:ident]
  sim_norm
  obtain ⟨M1, hr1, hA1, hl1, hz1, hk1⟩ := hA.alloca (n := 8) (al := 8) (by decide)
  refine Equiv.Sim.step hr1 ?_
  sim_norm
  obtain ⟨M2, hr2, hA2, hl2, hz2, hk2⟩ := hA1.alloca (n := 8) (al := 8) (by decide)
  refine Equiv.Sim.step hr2 ?_
  rw [hz1]
  rw [hz1] at hA2 hl2 hk2
  have hin2 := hrsn
  rw [← hrs] at hin2 hA2
  subst hrs
  have hT : Equiv.Read.Two m bs os bd od b o s [(.obj be oe, 4)] M2 pos.val pos.val :=
    ⟨hA2, Nat.le_refl _, h_slot, hr.dst_src, hr.dst_text, hbs, hbt,
      (Equiv.accessOk_local (hk2 _ (by omega)) _ _ _ _).mpr hl1, hl2⟩
  clear hA hA1 hA2 hl1 hl2 hk1 hk2 hr1 hr2 hz1 hz2
  sim_norm
  refine Equiv.Sim.cut (Q := fun a M' r => ∃ M'', (Achates.Mem.popFrame [.obj m.blocks.size 0,
      .obj (m.blocks.size + 1) 0]).run M' =
    .ok ((), M'') ∧ Equiv.Ret (Equiv.Read.Gives (Equiv.Tree.Holds ($node (fun _ => True))) 16 8 m
        (.obj bd od)
      (.obj bs os) b o s pos [(.obj be oe, 4)]) a M'' r) ?_ (fun a M' h => ?_)
  rotate_left
  · obtain ⟨M'', h1, h2⟩ := h
    exact Equiv.Sim.step h1 (Equiv.Sim.leaf h2)
  by_cases hd : d.toInt = -2 ^ 31
  · obtain ⟨x, h1, h2⟩ := Equiv.Read.depth_min hd
    exact Equiv.Sim.undef (by rw [h1]; rfl) h2
  obtain ⟨d', hd1, hd2, hd3⟩ := Equiv.Read.depth_sub hd
  rw [hd1]
  refine Equiv.Sim.lift_ok rfl ?_
  sim_norm
  sim_port [hd2]
  by_cases hneg : d'.toInt < 0
  · have h1 : decide (d' < (0 : Achates.I32)) = true := decide_eq_true hneg
    simp only [h1, (Equiv.i32_neg_test d').mp h1, ite_true]
    val_fail $node
  have h1 : ¬ decide (d' < (0 : Achates.I32)) = true := fun h => hneg (of_decide_eq_true h)
  simp only [h1, mt (Equiv.i32_neg_test d').mpr h1, ite_false]
  have hd0 : 0 ≤ d'.toInt := by omega
  clear hneg h1
  sim_norm
  refine Equiv.Sim.call_eq (ws M2 _ b o s pos hT.at_.text hT.at_.le (hfits rfl) hT.at_.src)
    (by sim_fuel_mono) rfl ?_
  rintro _ M p hy ⟨hU, hF⟩
  obtain ⟨hp1, hp2⟩ := Equiv.Read.port_ws hy hT.at_.le
  replace hT := hT.eaten hU hF hp1 hp2
  clear hU hF hy
  sim_norm
  refine Equiv.Sim.step hT.at_.load ?_
  sim_norm
  refine Equiv.Sim.step hT.at_.char ?_
  sim_norm
  sim_port [Equiv.Loop.cstr_at_eq]
  have hch : (Equiv.Loop.cI8 (Equiv.Loop.cat s.val p.val) != 0) = (Equiv.Loop.cat s.val p.val !=
      0#u8) := by
    simp only [equiv_loop]
  rw [hch]
  by_cases hz : Equiv.Loop.cat s.val p.val = 0#u8
  · simp only [hz, bne_self_eq_false, Bool.not_false, ite_true]
    val_fail $node
  simp only [bne_iff_ne.mpr hz, hz, Bool.not_true, Bool.false_eq_true, ite_false]
  sim_norm
  simp only [Equiv.Read.char_eq _ 110#u8 110 (by decide) rfl, Equiv.Read.char_eq _ 116#u8 116
      (by decide) rfl,
    Equiv.Read.char_eq _ 102#u8 102 (by decide) rfl, Equiv.Read.char_eq _ 34#u8 34 (by decide) rfl,
    Equiv.Read.char_eq _ 91#u8 91 (by decide) rfl, Equiv.Read.char_eq _ 123#u8 123 (by decide) rfl,
    Equiv.Read.char_eq _ 45#u8 45 (by decide) rfl, Equiv.Read.digit_test]
  by_cases hx : Equiv.Loop.cat s.val p.val = 110#u8
  · val_letter $node hx $lnull Equiv.Read.wordNull 4 Equiv.Read.word_nz.1 (
      obtain ⟨h1, M4, h2, M5, h3, h4⟩ := hT3.bare (R := Equiv.Tree.Holds ($node (fun _ => True)))
        (Achates.SInt.toU 32 (0 : Achates.I32)) (v := .None) (fun m p h => ⟨1, trivial, h, trivial⟩)
      refine Equiv.Sim.step h1 ?_
      sim_norm
      refine Equiv.Sim.step h2 ?_
      sim_norm
      exact Equiv.Sim.leaf ⟨M5, h3, _, rfl, h4⟩)
  by_cases hx1 : Equiv.Loop.cat s.val p.val = 116#u8
  · val_letter $node hx1 $ltrue Equiv.Read.wordTrue 4 Equiv.Read.word_nz.2.1
      (val_scalar $node (Achates.SInt.toU 32 (3 : Achates.I32)) (1 : Achates.I32) (1 : Achates.I32)
          rfl rfl
        (fun m p h h0 => ⟨1, trivial, h, h0⟩) with (.Flag 1#i32))
  by_cases hx2 : Equiv.Loop.cat s.val p.val = 102#u8
  · val_letter $node hx2 $lfalse Equiv.Read.wordFalse 5 Equiv.Read.word_nz.2.2
      (val_scalar $node (Achates.SInt.toU 32 (3 : Achates.I32)) (0 : Achates.I32) (0 : Achates.I32)
          rfl rfl
        (fun m p h h0 => ⟨1, trivial, h, h0⟩) with (.Flag 0#i32))
  simp only [hx, hx1, hx2, decide_false, Bool.false_eq_true, ite_false]
  sim_norm
  by_cases hx3 : Equiv.Loop.cat s.val p.val = 34#u8
  · val_known hx3
    refine Equiv.Sim.last (hstr M _ _ _ _ _ _ _ _ (hT.ready hr hkeep hes) hesc) (hmstr _ _ _)
      fun a M' y hG => ?_
    obtain ⟨M2, h1, h2⟩ := hT.back (fun r h => absurd h List.not_mem_nil)
      (hG.weaken (R' := Equiv.Tree.Holds ($node (fun _ => True))) hweak)
    exact ⟨M2, h1, _, rfl, h2⟩
  by_cases hx4 : Equiv.Loop.cat s.val p.val = 91#u8 ∨ Equiv.Loop.cat s.val p.val = 123#u8
  · have hcall : Equiv.Sim (fun a M' r => ∃ M'', (Achates.Mem.popFrame [.obj m.blocks.size 0,
        .obj (m.blocks.size + 1) 0]).run M' = .ok ((), M'') ∧
        Equiv.Ret (Equiv.Read.Gives (Equiv.Tree.Holds ($node (fun _ => True))) 16 8 m (.obj bd od)
          (.obj bs os) b o s pos [(.obj be oe, 4)]) a M'' r)
        (fun f => $fs f ctx (.obj bd od) (.obj bs os) d') M
        ($rs v s p (Equiv.i32 d')) := by
      refine Equiv.Sim.last (hsub d' hd0 hd3 M _ _ _ _ _ _ _ _ (hT.ready hr hkeep hes) (hT.errno he)
          hesc)
        (hmono _ _ _ _) fun a M' y hG => ?_
      obtain ⟨M2, h1, h2⟩ := hT.back (fun r h => h) hG
      exact ⟨M2, h1, _, rfl, h2⟩
    rcases hx4 with hx4 | hx4
    · val_known hx4
      exact hcall
    · val_known hx4
      exact hcall
  obtain ⟨hx4, hx5⟩ := not_or.mp hx4
  simp only [hx3, hx4, hx5, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
  have hdig : (decide (Equiv.Loop.cat s.val p.val = 45#u8) ||
      decide (Equiv.Loop.cat s.val p.val ≥ 48#u8 ∧ Equiv.Loop.cat s.val p.val ≤ 57#u8)) =
      decide (Equiv.Loop.cat s.val p.val = 45#u8 ∨
        Equiv.Loop.cat s.val p.val ≥ 48#u8 ∧ Equiv.Loop.cat s.val p.val ≤ 57#u8) :=
            (Bool.decide_or _ _).symm
  rw [hdig]
  by_cases hx6 : Equiv.Loop.cat s.val p.val = 45#u8 ∨
      Equiv.Loop.cat s.val p.val ≥ 48#u8 ∧ Equiv.Loop.cat s.val p.val ≤ 57#u8
  rotate_left
  · obtain ⟨hx7, hx8⟩ := not_or.mp hx6
    rw [decide_eq_false hx6]
    simp only [hx7, Equiv.Read.port_literal hT.at_.le, hx, hx1, hx2, false_and, ite_false,
      Bool.false_eq_true, Aeneas.Std.bind_ok, ite_self]
    have hport : ∀ {A B : Aeneas.Std.Result (Aeneas.Std.I32 × rmpv_misc.node.MpvNode ×
        Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize)},
        (if Equiv.Loop.cat s.val p.val ≥ 48#u8 then
          if Equiv.Loop.cat s.val p.val ≤ 57#u8 then A else B else B) = B := by
      intro A B
      by_cases h1 : Equiv.Loop.cat s.val p.val ≥ 48#u8
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hx8 ⟨h1, h2⟩]
      · rw [ite_eq_right h1]
    rw [hport]
    val_fail $node
  have hport : ∀ {A B C : Aeneas.Std.Result (Aeneas.Std.I32 × rmpv_misc.node.MpvNode ×
      Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize)},
      (if Equiv.Loop.cat s.val p.val = 45#u8 then A else if Equiv.Loop.cat s.val p.val ≥ 48#u8 then
        if Equiv.Loop.cat s.val p.val ≤ 57#u8 then A else B else C) = A := by
    intro A B C
    rcases hx6 with h | ⟨h1, h2⟩
    · rw [ite_eq_left h]
    · rw [ite_eq_left h1, ite_eq_left h2, ite_self]
  rw [hport]
  simp only [hx6, decide_true, ite_true]
  clear hport hdig
  obtain ⟨t, ht, hi⟩ := Equiv.Read.port_rest hT.at_.le
  unfold rmpv_misc.json.parse_number
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.result_bind_ok, hi]
  refine Equiv.Sim.step hT.at_.load ?_
  sim_norm
  obtain ⟨M3, h1, h2, M4, h3, hN⟩ := hT.nums h_err he.e_src he.e_text
  refine Equiv.Sim.step h1 ?_
  sim_norm
  refine Equiv.Sim.step h2 ?_
  sim_norm
  refine Equiv.Sim.step h3 ?_
  sim_norm
  obtain ⟨M5, h4, hU⟩ := hloc M4
  refine Equiv.Sim.step h4 ?_
  sim_norm
  replace hN := hN.calm hU
  obtain ⟨M6, h5, hN1, hz0⟩ := hN.zero
  refine Equiv.Sim.step h5 ?_
  sim_norm
  refine Equiv.Sim.step hN1.two.at_.load ?_
  sim_norm
  obtain ⟨r1, r2, r3, r4, r5, r6, hl⟩ := hN1.ready ht (.inl rfl)
  sim_port []
  refine Equiv.Sim.number hint r1 r2 r3 r4 r5 r6 hz0 ?_
  rintro ci M7 yi hU hRi hci hF w hw hwz
  clear hN h1 h2 h3 h4 h5
  have hN := hN1.read_int hU hF
  clear hN1 hU hF
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hw).2 ?_
  sim_norm
  by_cases hw0 : w = 0
  · simp only [hw0, bne_self_eq_false, hwz.mp hw0, Bool.false_eq_true, ite_false,
      Aeneas.Std.bind_ok]
    val_float $node yi.consumed
  · have hwt : yi.erange = true := by
      cases h : yi.erange
      · exact absurd (hwz.mpr h) hw0
      · rfl
    simp only [bne_iff_ne.mpr hw0, hwt, ite_true, Aeneas.Std.bind_ok]
    refine Equiv.Sim.step hN.two.at_.load ?_
    sim_norm
    obtain ⟨M8, h1, hN1⟩ := hN.back_int
    refine Equiv.Sim.step h1 ?_
    replace hN := hN1
    replace hci : (0#usize : Aeneas.Std.Usize).val ≤ t.length := Nat.zero_le _
    clear hN1 h1
    val_float $node (0#usize : Aeneas.Std.Usize)))
