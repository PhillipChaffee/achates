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
variable {W : Mem → Prop} {m M M' : Mem} {k j : Nat} {fr : List Slot} [Quiet W m]

/-- A callee that wrote nothing but the function's local `j`: that write,
then a callee that leaves its caller's memory as it is. -/
theorem unchanged_of_in {b : Nat} (hlt : b < M.blocks.size) {sz : Nat}
    (hsz : M.blocks[b].data.size = sz) (hU : UnchangedIn M M' [(.obj b 0, sz)]) :
    ∃ blk', M'.blocks[b]? = some blk' ∧ { blk' with data := M.blocks[b].data } = M.blocks[b] ∧
      blk'.data.size = sz ∧
      Unchanged { M with blocks := M.blocks.modify b fun _ => blk' } M' := by
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨blk', hb', he, hs, -⟩ := h2 b hlt
  refine ⟨blk', hb', he, hs.trans hsz, by simpa only [Array.size_modify] using h1,
    fun i hi => ?_, fun i hi hk => h3 i hi (by simpa only [Array.size_modify] using hk)⟩
  have hi' : i < M.blocks.size := by simpa only [Array.size_modify] using hi
  rw [← Array.getElem?_eq_getElem hi]
  simp only [Array.getElem?_modify]
  by_cases h : b = i
  · subst h
    rw [if_pos rfl, hb', Array.getElem?_eq_getElem hi']
    rfl
  · rw [if_neg h]
    obtain ⟨blk, hb, he, -, hd⟩ := h2 i hi'
    have hdata : blk.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q (by
      intro r hr
      obtain rfl : r = _ := by simpa using hr
      exact Or.inl (Ne.symm h))
    rw [hb, Array.getElem?_eq_getElem hi', ← he, ← hdata]

/-- The state after a callee that left a `struct bstr` in the function's
local `j` and wrote nothing else. -/
theorem St.call_out {Q : Array MByte → Prop} {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)]) (hB : BstrIn M' (.obj (k + j) 0) y)
    (hV : SlotView M' (.obj (k + j) 0) [a]) (ha : IsBstr m a s) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr m v y := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, hsz', hU'⟩ := unchanged_of_in hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  obtain ⟨b, o, v, hp, -, hby, hv, -⟩ := hB
  cases hp
  obtain ⟨b, o, hp, -, hs⟩ := hV
  cases hp
  have hdata : blk'.data = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, hb', Option.getD_some]
    exact (extract_all _ _ hsz').symm
  have hS' : St W k (fr.set j (aggS v)) M' := by
    refine St.call (m := m) (hS.update hj (f := fun _ => blk') fun blk0 hs0 => ?_) hU'
    refine ⟨?_, ?_, ?_, hsz', hdata⟩
    · exact (congrArg Block.live he).trans hl
    · exact (congrArg Block.readonly he).trans hro
    · exact (congrArg Block.align he).trans hal
  refine ⟨v, hS', hS'.view hv ?_ ha⟩
  rw [hby] at hs
  exact hs

/-- A local of the function, as the place a callee leaves a `struct bstr`
in. -/
theorem St.bstrSlot {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 16 8 Q)) : BstrSlot M (.obj (k + j) 0) :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)⟩

/-- A `struct bstr` of the caller's, read through a pointer. -/
theorem St.load_in (hS : St W k fr M) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrIn m p s) :
    ∃ v, (Mem.loadAgg p 16 8).run M = .ok (v, M) ∧ IsBstr m v s := by
  obtain ⟨b, o, v, rfl, ha, hby, hv, -⟩ := h
  have hlt : b < m.blocks.size := accessOk_lt ha
  have hg : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hlt
  have hM : M.blocks[b]? = some m.blocks[b] := (hS.old b hlt).trans hg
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
theorem St.statics (hS : St W k fr M) {init : M Unit}
    (h : StaticsReady init m) : StaticsReady init M := h.frame hS.old

/-- A `struct bstr` of the caller's behind a pointer, inside the
function. -/
theorem St.bstrIn (hS : St W k fr M) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrIn m p s) : BstrIn M p s :=
  h.frame hS.old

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
theorem St.bstrIn_local (hS : St W m.blocks.size fr M) {v : Agg}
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
