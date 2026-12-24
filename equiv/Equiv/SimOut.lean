import Equiv.SimTactic
import Equiv.SlotView

/-!
# A callee that leaves a `struct bstr` in a local of its caller

`bstr_decode_utf8 (s, &s)` leaves the rest of the string in its caller's
local. The callee's theorem says that the bytes there are a view into the
block of one of the `bstr`s it was given (`SlotView`). So the view is one
of the caller's memory at its own call, like every other view the caller
holds (`St.call_out`).
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n j : Nat} {fr : List Slot}

/-- The state after a callee that left a `struct bstr` in the function's
local `j` and wrote nothing else. -/
theorem St.call_out {Q : Array MByte → Prop} {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 16)])
    (hB : BstrIn M' (.obj (m.blocks.size + j) 0) y)
    (hV : SlotView M' (.obj (m.blocks.size + j) 0) [a]) (ha : IsBstr m a s) :
    ∃ v, St (Still m n) m.blocks.size (fr.set j (aggS v)) M' ∧ IsBstr m v y := by
  obtain ⟨h1, h2, h3⟩ := hU
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  have hother : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j →
      M'.blocks[i]? = M.blocks[i]? := by
    intro i hi hne
    obtain ⟨blk', hb', he, -, hd⟩ := h2 i hi
    have hdata : blk'.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q (by
      intro r hr
      obtain rfl : r = _ := by simpa using hr
      exact Or.inl hne)
    rw [hb', Array.getElem?_eq_getElem hi, ← he, ← hdata]
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, hsz', -⟩ := h2 _ hlt
  rw [hblk] at he hsz'
  obtain ⟨b, o, v, hp, -, hby, hv, -⟩ := hB
  cases hp
  obtain ⟨b, o, hp, -, hs⟩ := hV
  cases hp
  have hdata : blk'.data = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, hb', Option.getD_some]
    exact (extract_all _ _ (hsz'.trans hsz)).symm
  have hS' : St (Still m n) m.blocks.size (fr.set j (aggS v)) M' := by
    refine ⟨⟨Nat.le_trans hS.world.size h1, fun i hi => ?_, fun i blk0 hi hb0 => ?_⟩,
      fun i t hi => ?_, fun M0 i g h => hS.keep M0 i g (by simpa using h)⟩
    · have := hS.world.size
      rw [hother i (by omega) (by omega), hS.world.old i hi]
    · by_cases hlt0 : i < M.blocks.size
      · rw [hother i hlt0 (by omega)] at hb0
        exact hS.world.dead i blk0 hi hb0
      · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
        exact h3 i hlt' (by omega)
    · rw [List.getElem?_set] at hi
      by_cases h : j = i
      · subst h
        rw [if_pos rfl, if_pos (List.getElem?_eq_some_iff.mp hj).1] at hi
        cases hi
        refine ⟨blk', hb', ?_, ?_, ?_, hsz'.trans hsz, hdata⟩
        · exact (congrArg Block.live he).trans hl
        · exact (congrArg Block.readonly he).trans hro
        · exact (congrArg Block.align he).trans hal
      · rw [if_neg h] at hi
        obtain ⟨blk0, hb0, hs0⟩ := hS.slots i t hi
        exact ⟨blk0, by rw [hother _ (Array.getElem?_eq_some_iff.mp hb0).1 (by omega)]; exact hb0,
          hs0⟩
  refine ⟨v, hS', hS'.view hv ?_ ha⟩
  rw [hby] at hs
  exact hs

/-- A local of the function, as the place a callee leaves a `struct bstr`
in. -/
theorem St.bstrSlot {Q : Array MByte → Prop} {W : Mem → Prop} {k : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 16 8 Q)) : BstrSlot M (.obj (k + j) 0) :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)⟩

/-- A view of the caller's memory does not point into a local. -/
theorem IsBstr.other_local {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v s) :
    OtherView (.obj (m.blocks.size + j) 0) v := by
  obtain ⟨-, p, hp, -, b, o, blk, rfl, hb, -⟩ := h
  intro b1 o1 b2 o2 h1 h2
  cases h1
  rw [hp] at h2
  cases h2
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

end

macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.bstrSlot $hS rfl)
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.IsBstr.other_local (by assumption))

end Equiv
