import Equiv.SimFrame
import Equiv.SlotView
import Equiv.LoopLibc

/-!
# Views of the caller's bytes inside a function that leaves them alone

The steps of `Equiv/SimFrame.lean` read a function's locals. These read
the caller's memory through a view (`IsBstr`, `Region`), and take what a
callee did with one:

* a byte of a view, a pointer moved inside one, the distance of two
  pointers into one (`St.load_byte`, `St.add_view`, `St.diff_view`);
* a callee given one of the function's locals to leave a `struct bstr` in
  (`St.call_out`): the local then holds a view of the caller's memory,
  because the callee's theorem says it points into the block of one of the
  `bstr`s the callee was given (`SlotView`).

Every fact about a view is a fact about the memory `m` at the function's
call, so it stays as it is while the function runs.
-/

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n j : Nat} {fr : List Slot}

theorem St.load_byte (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Nat} (hi : i < bs.length) :
    (Mem.load U8 (.obj b (o + (i : Int)))).run M = .ok (Loop.cU8 bs[i], M) := by
  have h := Loop.rg_load hr hS.world.old (i : Int) (Int.natCast_nonneg i) (by simpa using hi)
  simpa only [Int.toNat_natCast] using h

/-- `St.load_byte` at the view's first byte. -/
theorem St.load_byte0 (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) (hi : 0 < bs.length) :
    (Mem.load U8 (.obj b o)).run M = .ok (Loop.cU8 bs[0], M) := by
  have h := hS.load_byte hr hi
  simpa only [Int.ofNat_zero, Int.natCast_zero, Int.add_zero] using h

theorem St.add_view (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Int} (h0 : 0 ≤ i)
    (h1 : i ≤ bs.length) : (Ptr.add (.obj b o) 1 i).run M = .ok (.obj b (o + i), M) := by
  have h := Loop.rg_add0 hr hS.world.old 1 i (by omega) (by omega)
  simpa only [Int.natCast_one, Int.mul_one] using h

/-- `p - q` for `p` that is `i` bytes past `q`, inside a view that starts
at `q`. -/
theorem St.diff_view (hS : St (Still m n) m.blocks.size fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hr : Region m (.obj b o) bs) {i : Nat} (hi : i < 2 ^ 63) :
    (Ptr.diff (.obj b (o + (i : Int))) (.obj b o) 1).run M = .ok (SInt.ofInt 64 (i : Int), M) := by
  rw [Loop.run_diff_rg hr hS.world.old i, if_neg (by omega)]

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

end Equiv
