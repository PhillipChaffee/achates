import Equiv.SimSplit
import Equiv.LoopFrame

/-!
# A function that splits its `struct bstr` argument past a character

`bstr_splitchar (str, rest, c)` looks for `c`, or takes the length where
`str` has none, stores the bytes past it at `rest`, and returns those up
to it. Both ways join before the store, which changes 16 bytes of one of
the caller's blocks (`St.wrote_store`, `Equiv/SimSplit.lean`).
-/

namespace Equiv
open Achates

theorem charU8_i32 (c : I8) : Aeneas.Std.IScalar.cast .I32
    (Aeneas.Std.UScalar.hcast .I8 (charU8 c)) = i32 (SInt.toS 32 c) := rfl

section
variable {m mb M' : Mem} {n k : Nat} {rs : List (Ptr × Nat)} {fr : List Slot}

/-- What the function gives back: the view `r` of the bytes up to the
character, and the rest `a` stored at `.obj b o`. -/
theorem split_views {b : Nat} {o : Int} {r a v : Agg}
    {y1 y2 : Aeneas.Std.Slice Aeneas.Std.U8}
    (hF : UnchangedIn m mb [(.obj b o, 16)]) (hU : Unchanged mb M')
    (hr : IsBstr mb r y1) (hacc : AccessOk mb b o 16 8 true) (hby : bytesAt mb b o 16 = a.bytes)
    (ha : IsBstr m a y2) (hab : SameBlock [v] a) (hov : OtherView (.obj b o) v)
    (hsame : ∀ i, i < m.blocks.size → i ≠ b → mb.blocks[i]? = m.blocks[i]?) :
    UnchangedIn m M' [(.obj b o, 16)] ∧ IsBstr M' r y1 ∧ BstrIn M' (.obj b o) y2 ∧
      SlotView M' (.obj b o) [v] := by
  have hoa : OtherView (.obj b o) a := OtherView.same (fun x hx => by
    obtain rfl : x = v := by simpa using hx
    exact hov) hab
  have hB : BstrIn mb (.obj b o) y2 := ⟨b, o, a, rfl, hacc, hby, ha.other hoa hsame, hoa⟩
  have hlt := accessOk_lt hacc
  refine ⟨unchangedIn_unchanged hF hU, hr.still hU, hB.frame (unchanged_frame hU), b, o, rfl,
    Nat.lt_of_lt_of_le hlt hU.1, ?_⟩
  have hbb : bytesAt M' b o 16 = a.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, unchanged_frame hU b hlt]
  rw [hbb]
  exact hab

end

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that cuts its `bstr` argument past the first of a
character: `h` is the argument's hypothesis and `s` the port's slice,
`ho` that the pointer has 16 bytes to write and `hov` that they are in
another block than the argument's bytes; `hf`, `hc` and `hs` are the
theorems of the search, the cut and the splice. `r` is the port's
function. -/
macro "sim_split_char " h:ident s:ident &" out " ho:ident &" other " hov:ident &" find " hf:ident
    &" cut " hc:ident &" splice " hs:ident &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    have hv_size := ($h).1
    have h_len := ($h).2.choose_spec.2.1
    obtain ⟨ob, oo, rfl, hacc⟩ := id $ho
    sim_unfold
    sim_begin
    sim_lines
    sim_port [$r:ident, Equiv.charU8_i32]
    sim_call $hf
    rintro c0 M1 _ - ⟨hU, rfl⟩
    replace hS := hS.call hU
    sim_if (Equiv.i32_neg_test _)
    all_goals
      try rw [← Equiv.Loop.i32_toS_len]
      sim_lines
      refine Equiv.Sim.port (congrArg (· >>= _) (Equiv.i32_add (b := 1) hx)) ?_
      sim_port []
      sim_call $hc
      rintro a M2 y2 - ⟨hU2, ha, hab⟩
      replace hS := hS.call hU2
      replace ha := hS.view ha hab hview
      obtain ⟨M3, hrun, hS, hacc2, hby2, hsame⟩ := Equiv.St.wrote_store hS rfl $ho ha.1
      refine Equiv.Sim.step hrun ?_
      have hview2 := Equiv.IsBstr.other hview $hov hsame
      have hx' := hx
      sim_lines
      cases hx'.symm.trans hx
      sim_call $hs
      rintro r M4 y1 - ⟨hU4, hr, hrb⟩
      replace hS := hS.call hU4
      sim_lines
      exact Equiv.St.left_wrote hS rfl rfl fun M' hF hU' =>
        have ⟨h1, h2, h3, h4⟩ := Equiv.split_views hF hU' (hS.view hr hrb hview2) hacc2 hby2 ha hab
          $hov hsame
        by first
          | exact ⟨h1, h2, hrb, h3, h4⟩
          | exact ⟨h1, h2, h3⟩))

end Equiv
