import Equiv.LoopTactic
import Equiv.LoopWalk
import Equiv.SimFrame
import Equiv.SimGrow
import Equiv.SimTactic
import Equiv.SimText
import Equiv.SimView
/-!
Step scripts for a search for a mark in a view, and a loop that checks the
characters before it (`mp_is_url`: letters, digits and three marks before
`://`). The C side keeps the view in a local and reads it with an `int`
index; the port indexes its slice.
-/
open Achates
namespace Equiv

/-- C's test of a byte as an `int` against a character, and the port's of
the byte. -/
theorem scan_ne (x : Aeneas.Std.U8) {c : I32} {u : Aeneas.Std.U8}
    (h : UInt.toS 32 (Loop.cU8 u) = c) : (UInt.toS 32 (Loop.cU8 x) != c) = (x != u) := by
  subst h
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  cases x with | _ x =>
  cases u with | _ u =>
  have h1 : ∀ x u : BitVec 8, x.setWidth 32 = u.setWidth 32 → x = u := fun _ _ h => by bv_omega
  exact congrArg _ (h1 x u (congrArg SInt.bv h))

/-- A character that is in no class and is none of three marks: the port's
tests one after the other. -/
theorem scan_other (b : Bool) (x : Aeneas.Std.U8) {c d e : I32} {u v w : Aeneas.Std.U8}
    (hu : UInt.toS 32 (Loop.cU8 u) = c) (hv : UInt.toS 32 (Loop.cU8 v) = d)
    (hw : UInt.toS 32 (Loop.cU8 w) = e) :
    (if b = true then .ok false
      else if (x != u) = true then
        if (x != v) = true then .ok (x != w) else .ok false
      else .ok false : Aeneas.Std.Result Bool) =
    .ok (!(ofBool b != 0) && UInt.toS 32 (Loop.cU8 x) != c && UInt.toS 32 (Loop.cU8 x) != d &&
      UInt.toS 32 (Loop.cU8 x) != e) := by
  rw [Loop.ofBool_bne0, scan_ne x hu, scan_ne x hv, scan_ne x hw]
  cases b <;> cases (x != u) <;> cases (x != v) <;> rfl

/-- `i == 0` for an `int`. -/
theorem i32_zero_test (a : I32) : (a == (0 : I32)) = true ↔ i32 a = 0#i32 := by
  rw [beq_iff_eq]
  refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
  cases a
  exact congrArg _ (congrArg (fun x : Aeneas.Std.I32 => x.bv) h)

/-- A byte read as a `char` and passed on is the port's byte. -/
theorem char_of_byte (x : Aeneas.Std.U8) : charU8 (UInt.toS 8 (Loop.cU8 x)) = x := by
  cases x
  exact congrArg Aeneas.Std.UScalar.mk (BitVec.setWidth_eq _)

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A round of the loop from the test of the class on: `x` is the byte and
`hn` the class's theorem at it. -/
macro "sim_scan_rest " x:ident hn:ident : tactic => `(tactic| (
  refine Equiv.Sim.assoc ?_
  refine Equiv.Sim.call ($hn _) (by sim_fuel_mono) ?_
  rintro _ M y - ⟨hU, rfl⟩
  replace hS := hS.call hU
  simp only [Equiv.Loop.ofBool_bne0, Equiv.scan_ne $x (c := 46) (u := 46#u8) rfl,
    Equiv.scan_ne $x (c := 45) (u := 45#u8) rfl, Equiv.scan_ne $x (c := 43) (u := 43#u8) rfl]
  generalize ($x != 46#u8) = b1
  generalize ($x != 45#u8) = b2
  generalize ($x != 43#u8) = b3
  cases y <;> cases b1 <;> cases b2 <;> cases b3 <;> first
    | (sim_port []
       sim_steps
       exact Equiv.Round.done ⟨some false, _, rfl, rfl, hS⟩)
    | (refine Equiv.Sim.val ?_
       sim_norm
       refine Equiv.Sim.lift Equiv.sadd_undef (fun k1 hk1 => ?_)
       have hv := (Equiv.sadd_int hk1).1
       sim_port [Equiv.i32_add_lit (u := 1#i32) hk1 rfl]
       exact Equiv.Sim.leaf (Equiv.Round.yield _ rfl ⟨_, rfl, rfl, by
           have : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide
           omega, hS⟩ (by
         have h1 : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide
         have h2 : (Equiv.i32 k1).val = Achates.SInt.toInt k1 := rfl
         have h3 : (Equiv.i32 k).val = Achates.SInt.toInt k := rfl
         have h4 : (Equiv.i32 top).val = Achates.SInt.toInt top := rfl
         omega)))))

open Lean in
set_option hygiene false in
/-- A view searched for a literal, and the characters before the literal
checked one by one: the first is of one class, and each is of another or is
one of the three marks a URL's scheme may have. `h` is the hypothesis of
the view `v` and `s` the port's slice; `hf` is the theorem of the search,
`ha` and `hn` those of the classes. `r` is the port's function and `rl` its
loop, `f0`, `f1` and `fl` the port's search, the search it calls and that
one's loop. The literal is the first of `static_strings`. -/
macro "sim_scan " h:ident v:ident s:ident &" find " hf:ident &" first " ha:ident &" then " hn:ident
    &" port " r:ident &" loop " rl:ident &" search " f0:ident f1:ident fl:ident : tactic => do
  let eq := mkIdent (rl.getId ++ `eq_1)
  let feq := mkIdent (fl.getId ++ `eq_1)
  `(tactic| (
    have h_count (s n : Aeneas.Std.Slice Aeneas.Std.U8) : ∀ (i : Aeneas.Std.I32), 0 ≤ i.val → ∀ p, $fl s n i = .ok p → p.val < s.val.length := by
      rust_count_below (rf := fun i => $fl s n i) (len := s.val.length) (eq := $feq)
    have h_below (s n : Aeneas.Std.Slice Aeneas.Std.U8) (p : Aeneas.Std.I32) (h : $f0 s n = .ok p) : p.val < s.val.length := by
      rust_last_call h [$f0:ident, $f1:ident]
      exact h_count _ _ _ (by decide) _ h
    refine Equiv.Sim.equal ?_
    obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := id $h
    obtain ⟨_, _, rfl⟩ := Equiv.region_obj h_reg
    sim_unfold
    sim_begin
    sim_steps
    sim_port [$r:ident]
    refine Equiv.Sim.call_eq ($hf _ _ _ (hS.bstr $h) _ _ (hS.cstr h_static_0)) (by sim_fuel_mono) rfl ?_
    rintro top M _ hf ⟨hU, rfl⟩
    have htop := h_below _ _ _ hf
    replace hS := hS.call hU
    sim_norm
    sim_if Equiv.i32_lt_test _ _
    · exact Equiv.Sim.leaf (hS.left rfl rfl fun _ hU => ⟨hU, rfl⟩)
    sim_norm
    refine Equiv.Sim.loop_end (rf := fun i => $rl $s (Equiv.i32 top) i)
      (fun b M i => ∃ k, b = (none, k) ∧ i = Equiv.i32 k ∧ 0 ≤ Achates.SInt.toInt k ∧
        Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS $v] M)
      (fun i => ((Equiv.i32 top).val - i.val).toNat)
      (fun b M p => ∃ o k, b = (o, k) ∧ p = .ok (o.getD true) ∧
        Equiv.St (Equiv.Still m 1) m.blocks.size [Equiv.aggS $v] M)
      ⟨_, rfl, rfl, by decide, hS⟩ ?_ ?_
    · rintro _ M _ ⟨k, rfl, rfl, h0, hS⟩
      refine Equiv.Sim.port ($eq _ _ _) ?_
      sim_port []
      sim_if Equiv.i32_not_lt_test _ _
      · sim_steps
        exact Equiv.Round.done ⟨_, _, rfl, rfl, hS⟩
      have hlt : Achates.SInt.toInt k < Achates.SInt.toInt top := hq
      have hin : (Achates.SInt.toInt k).toNat < ($s).val.length := by
        have : Achates.SInt.toInt top < ($s).val.length := htop
        omega
      sim_port [Equiv.index_at (Equiv.hcast_index h0) hin]
      generalize hx : ($s).val[(Achates.SInt.toInt k).toNat] = x
      sim_lines
      sim_norm
      rw [hx]
      have ha := fun M => $ha M (Achates.UInt.toS 8 (Equiv.Loop.cU8 x))
      have hn := fun M => $hn M (Achates.UInt.toS 8 (Equiv.Loop.cU8 x))
      simp only [Equiv.char_of_byte] at ha hn
      sim_if Equiv.i32_zero_test _
      · sim_norm
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.call (ha _) (by sim_fuel_mono) ?_
        rintro _ M y - ⟨hU, rfl⟩
        replace hS := hS.call hU
        simp only [Equiv.Loop.ofBool_bne0]
        cases y
        · sim_port []
          sim_steps
          exact Equiv.Round.done ⟨some false, _, rfl, rfl, hS⟩
        sim_port []
        sim_norm
        sim_scan_rest x hn
      sim_norm
      sim_scan_rest x hn
    · rintro _ M ⟨o, k, rfl, hp, hS⟩
      rw [hp]
      sim_norm
      cases o
      · exact Equiv.Sim.leaf (hS.left rfl rfl fun _ hU => ⟨hU, rfl⟩)
      · exact Equiv.Sim.leaf (hS.left rfl rfl fun _ hU => ⟨hU, rfl⟩)))

end Equiv
