import Equiv.SimNull
/-!
# A callee that fills two of its caller's locals

`bstr_split_tok (line, ":", &name, &val)` leaves a view of `line` in each
of two locals, and the function reads both (`St.call_out_both`).
-/
namespace Equiv
open Achates

section
variable {W : Mem → Prop} {m M M' : Mem} {k i j : Nat} {fr : List Slot} [Quiet W m]

/-- The state after a callee that left a `struct bstr` in each of the
function's locals `i` and `j` and wrote nothing else: two views of the
caller's bytes, in the block of the argument `a`. -/
theorem St.call_out_both {Q Q' : Array MByte → Prop} {a : Agg}
    {s y z : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hi : fr[i]? = some (slotS 16 8 Q')) (hj : fr[j]? = some (slotS 16 8 Q))
    (hij : i ≠ j) (hU : UnchangedIn M M' [(.obj (k + i) 0, 16), (.obj (k + j) 0, 16)])
    (hB : BstrIn M' (.obj (k + i) 0) y) (hV : SlotView M' (.obj (k + i) 0) [a])
    (hB' : BstrIn M' (.obj (k + j) 0) z) (hV' : SlotView M' (.obj (k + j) 0) [a])
    (ha : IsBstr m a s) :
    ∃ v w, St W k ((fr.set j (aggS w)).set i (aggS v)) M' ∧ IsBstr m v y ∧ SameBlock [a] v ∧
      IsBstr m w z ∧ SameBlock [a] w := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', he, hsz', hU'⟩ := unchangedIn_of_pair hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  have hS1 := hS.update hj (s' := aggS ⟨blk'.data⟩) (f := fun _ => blk')
    (fun b0 h0 => by cases hb.symm.trans h0; exact he) fun _ _ =>
    ⟨(congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
      (congrArg Block.align he).trans hal, hsz', rfl⟩
  obtain ⟨v, hS2, hv, hsv⟩ := hS1.call_out_block (j := i)
    (by rw [List.getElem?_set_ne (Ne.symm hij)]; exact hi) hU' hB hV ha
  have hjl : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk2, hb2, -, -, -, hsz2, hd2⟩ := hS2.slots j (aggS ⟨blk'.data⟩) (by
    rw [List.getElem?_set_ne hij, List.getElem?_set, if_pos rfl, if_pos hjl])
  obtain ⟨b, o, w, hp, -, hby, hw, -⟩ := hB'
  cases hp
  obtain ⟨b, o, hp, -, hsw⟩ := hV'
  cases hp
  have hdata : blk'.data = w.bytes := by
    have hd : blk2.data = blk'.data := hd2
    rw [← hby, ← hd]
    simp only [bytesAt, blockOf, hb2, Option.getD_some]
    exact (extract_all _ _ hsz2).symm
  have hsb : SameBlock [a] w := by
    rw [hby] at hsw
    exact hsw
  refine ⟨v, w, ?_, hv, hsv, hS2.view hw hsb ha, hsb⟩
  rw [show aggS w = aggS ⟨blk'.data⟩ by rw [hdata]]
  exact hS2

end

end Equiv
