import Equiv.SimTactic
import Equiv.SlotView

/-!
# A `struct bstr` behind a pointer

`bstr_decode_utf8 (s, &s)` leaves the rest of the string in its caller's
local. The callee's theorem says that the bytes there are a view into the
block of one of the `bstr`s it was given (`SlotView`). So the view is one
of the caller's memory at its own call, like every other view the caller
holds (`St.call_out`).

A `struct bstr` the function is given by its address is read whole
(`St.load_in`), and one it holds itself is one it can give a callee so
(`St.bstrIn_local`). The rules of `sim_arg` below find these for a
callee's theorem, and the static objects it assumes (`St.statics`).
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

/-- A `struct bstr` of the caller's, read through a pointer. -/
theorem St.load_in (hS : St (Still m n) m.blocks.size fr M) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrIn m p s) :
    ∃ v, (Mem.loadAgg p 16 8).run M = .ok (v, M) ∧ IsBstr m v s := by
  obtain ⟨b, o, v, rfl, ha, hby, hv, -⟩ := h
  have hlt : b < m.blocks.size := accessOk_lt ha
  have hg : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hlt
  have hM : M.blocks[b]? = some m.blocks[b] := (hS.world.old b hlt).trans hg
  unfold AccessOk at ha
  rw [hg] at ha
  obtain ⟨hl, h0, hsz, -, hal⟩ := ha
  have ha' : AccessOk M b o 16 8 false := by
    unfold AccessOk
    rw [hM]
    exact ⟨hl, h0, hsz, fun h => by cases h, hal⟩
  have hd : m.blocks[b].data.extract o.toNat (o.toNat + 16) = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf_eq hg]
  refine ⟨v, ?_, hv⟩
  rw [s_loadAgg ha', blockOf_eq hM]
  exact congrArg (fun d => Except.ok (Agg.mk d, M)) hd

/-- The static objects, inside the function. -/
theorem St.statics (hS : St (Still m n) m.blocks.size fr M) {init : M Unit}
    (h : StaticsReady init m) : StaticsReady init M := h.frame hS.world.old

/-- A `struct bstr` of the caller's behind a pointer, inside the
function. -/
theorem St.bstrIn (hS : St (Still m n) m.blocks.size fr M) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrIn m p s) : BstrIn M p s :=
  h.frame hS.world.old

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

/-- A local that holds a view of the caller's memory, as a `struct bstr` a
callee gets by its address. -/
theorem St.bstrIn_local (hS : St (Still m n) m.blocks.size fr M) {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hj : fr[j]? = some (aggS v)) (hv : IsBstr m v s) :
    BstrIn M (.obj (m.blocks.size + j) 0) s := by
  obtain ⟨blk, hb, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨_, _, v, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), ?_, hS.bstr hv,
    hv.other_local⟩
  simp only [bytesAt, blockOf_eq hb]
  exact (extract_all _ _ hsz).trans hd

end

macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.statics $hS (by assumption))
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.bstrIn $hS (by assumption))
macro_rules | `(tactic| sim_arg $hS) =>
  `(tactic| exact Equiv.St.bstrIn_local $hS rfl (by assumption))
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.bstrSlot $hS rfl)
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.IsBstr.other_local (by assumption))

end Equiv
