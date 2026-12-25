import Equiv.SimTactic
import Equiv.SlotFacts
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
    rw [ite_eq_left rfl, hb', Array.getElem?_eq_getElem hi']
    rfl
  · rw [ite_eq_right h]
    obtain ⟨blk, hb, he, -, hd⟩ := h2 i hi'
    have hdata : blk.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q (by
      intro r hr
      obtain rfl : r = _ := by simpa using hr
      exact Or.inl (Ne.symm h))
    rw [hb, Array.getElem?_eq_getElem hi', ← he, ← hdata]

/-- `bstrIn_copy_back`, with where the view that was copied back points:
into the block `v0` pointed into. -/
theorem slotView_copy_back {m m2 : Mem} {v0 v : Agg} {ob sb : Nat} {oo so : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hst : ViewStays { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m2 (.obj m.blocks.size 0))
    (hv0 : Agg.get Ptr v0 0 = .ok (.obj sb so))
    (hv : IsBstr m2 v s) (hov : OtherView (.obj m.blocks.size 0) v)
    (hby : bytesAt m2 m.blocks.size 0 16 = v.bytes)
    (hne : ob ≠ sb) (ha : AccessOk m2 ob oo 16 8 true) (hlt : ob < m.blocks.size) :
    SlotView { m2 with blocks := (m2.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat v.bytes }).modify m.blocks.size kill }
      (.obj ob oo) [v0] := by
  have h0 : CVal.decode (α := Ptr) (bytesAt { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m.blocks.size 0 8) =
        .ok (.obj sb so) := by
    simp only [bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some]
    exact hv0
  obtain ⟨qo, hq, -⟩ := hst _ _ _ _ rfl h0
  have e : Agg.get Ptr v 0 = CVal.decode (α := Ptr) (bytesAt m2 m.blocks.size 0 8) := by
    show CVal.decode (v.bytes.extract 0 (0 + 8)) = _
    rw [← hby, extract_bytesAt _ _ _ _ _ _ (le_refl _) (by omega) (by omega)]
    rfl
  obtain ⟨b, o, -, hp, hacc, -⟩ := bstrIn_copy_back hst hv0 hv hov hby hne ha hlt
  cases hp
  refine ⟨ob, oo, rfl, accessOk_lt hacc, v0, List.mem_singleton_self _, sb, so, qo, hv0, ?_⟩
  have hf := accessOk_facts ha
  have hsz := hv.1
  obtain ⟨blk, hb⟩ : ∃ blk, m2.blocks[ob]? = some blk :=
    ⟨_, Array.getElem?_eq_getElem (accessOk_lt ha)⟩
  have hk : ({ m2 with blocks := m2.blocks.modify m.blocks.size kill } : Mem).blocks[ob]? =
      some blk := by
    rw [kill_get_ne m2 (by omega), hb]
  rw [blockOf_eq hb] at hf
  rw [copy_back_eq m2 (by omega) hf.1,
    bytesAt_wr_in _ _ _ _ _ _ hk hf.1 (le_refl _) (by omega) (by omega)]
  simp only [sub_self, Int.toNat_zero, Nat.zero_add]
  rw [← hsz, Array.extract_size]
  exact e.trans hq

/-- The 16 bytes at `p` hold a `bstr` that is the end of the `bstr` `a`: it
points into the block `a` points into, and ends where `a` ends. So its
start is as far into `a` as it is shorter than `a`. -/
def SlotEnds (m : Mem) (p : Ptr) (a : Agg) : Prop :=
  ∃ (b : Nat) (o : Int) (qb : Nat) (qo qo' : Int) (n n' : U64), p = .obj b o ∧ Agg.get Ptr a 0 = .ok (.obj qb qo) ∧
    Agg.get U64 a 8 = .ok n ∧ CVal.decode (α := Ptr) (bytesAt m b o 8) = .ok (.obj qb qo') ∧
    CVal.decode (α := U64) (bytesAt m b (o + 8) 8) = .ok n' ∧
    qo' + (n'.bv.toNat : Int) = qo + (n.bv.toNat : Int)

/-- `bstrIn_copy_back`, with where the view that was copied back ends:
where `v0` ended. -/
theorem slotEnds_copy_back {m m2 : Mem} {v0 v : Agg} {ob sb : Nat} {oo so : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {n0 : U64}
    (hst : ViewStays { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m2 (.obj m.blocks.size 0))
    (hv0 : Agg.get Ptr v0 0 = .ok (.obj sb so)) (hl0 : Agg.get U64 v0 8 = .ok n0)
    (hv : IsBstr m2 v s) (hby : bytesAt m2 m.blocks.size 0 16 = v.bytes)
    (ha : AccessOk m2 ob oo 16 8 true) (hlt : ob < m.blocks.size) :
    SlotEnds { m2 with blocks := (m2.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat v.bytes }).modify m.blocks.size kill }
      (.obj ob oo) v0 := by
  have h0 : CVal.decode (α := Ptr) (bytesAt { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m.blocks.size 0 8) =
        .ok (.obj sb so) := by
    simp only [bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some]
    exact hv0
  have h8 : CVal.decode (α := U64) (bytesAt { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m.blocks.size (0 + 8) 8) =
        .ok n0 := by
    simp only [bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some]
    exact hl0
  obtain ⟨qo, hq, hend⟩ := hst _ _ _ _ rfl h0
  obtain ⟨n', hn', hsum⟩ := hend _ h8
  have hf := accessOk_facts ha
  have hsz := hv.1
  obtain ⟨blk, hb⟩ : ∃ blk, m2.blocks[ob]? = some blk :=
    ⟨_, Array.getElem?_eq_getElem (accessOk_lt ha)⟩
  have hk : ({ m2 with blocks := m2.blocks.modify m.blocks.size kill } : Mem).blocks[ob]? =
      some blk := by
    rw [kill_get_ne m2 (by omega), hb]
  rw [blockOf_eq hb] at hf
  refine ⟨ob, oo, sb, so, qo, _, n', rfl, hv0, hl0, ?_, ?_, hsum⟩
  · rw [copy_back_eq m2 (by omega) hf.1,
      bytesAt_wr_in _ _ _ _ _ _ hk hf.1 (le_refl _) (by omega) (by omega)]
    simp only [sub_self, Int.toNat_zero, Nat.zero_add]
    rw [← hby, extract_bytesAt _ _ _ _ _ _ (le_refl _) (by omega) (by omega)]
    exact hq
  · rw [copy_back_eq m2 (by omega) hf.1,
      bytesAt_wr_in _ _ _ _ _ _ hk hf.1 (by omega) (by omega) (by omega)]
    have h88 : (oo + 8 - oo).toNat = 8 := by omega
    rw [h88, ← hby, extract_bytesAt _ _ _ _ _ _ (le_refl _) (by omega) (by omega)]
    exact hn'

/-- The `bstr` copied back, where the statement also says into which block
its view points. -/
macro_rules
  | `(tactic| copy_back_fact $hys $hv $hov $hby) => `(tactic| (
      refine And.intro ?_ ?_
      · exact Equiv.bstrIn_copy_back $hys (by assumption) $hv $hov $hby (by assumption)
          (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
          (by assumption)
      · exact Equiv.slotView_copy_back $hys (by assumption) $hv $hov $hby (by assumption)
          (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
          (by assumption)))

/-- The same where the statement also says where the view ends. -/
macro_rules
  | `(tactic| copy_back_fact $hys $hv $hov $hby) => `(tactic| (
      refine And.intro ?_ (And.intro ?_ ?_)
      · exact Equiv.bstrIn_copy_back $hys (by assumption) $hv $hov $hby (by assumption)
          (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
          (by assumption)
      · exact Equiv.slotView_copy_back $hys (by assumption) $hv $hov $hby (by assumption)
          (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
          (by assumption)
      · exact Equiv.slotEnds_copy_back $hys (by assumption) (by assumption) $hv $hby
          (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
          (by assumption)))

/-- The state after a callee that left a `struct bstr` in the function's
local `j` and wrote nothing else: a view of the caller's bytes, in the
block of the argument `a`. -/
theorem St.call_out_block {Q : Array MByte → Prop} {a : Agg}
    {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)]) (hB : BstrIn M' (.obj (k + j) 0) y)
    (hV : SlotView M' (.obj (k + j) 0) [a]) (ha : IsBstr m a s) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr m v y ∧ SameBlock [a] v := by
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
    refine St.call (m := m) (hS.update hj (f := fun _ => blk') (fun blk0 hb0 => ?_)
      fun blk0 hs0 => ?_) hU'
    · rw [hb] at hb0
      cases hb0
      exact he
    refine ⟨?_, ?_, ?_, hsz', hdata⟩
    · exact (congrArg Block.live he).trans hl
    · exact (congrArg Block.readonly he).trans hro
    · exact (congrArg Block.align he).trans hal
  have hsb : SameBlock [a] v := by
    rw [hby] at hs
    exact hs
  exact ⟨v, hS', hS'.view hv hsb ha, hsb⟩

/-- The state after a callee that left a `struct bstr` in the function's
local `j` and wrote nothing else. -/
theorem St.call_out {Q : Array MByte → Prop} {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)]) (hB : BstrIn M' (.obj (k + j) 0) y)
    (hV : SlotView M' (.obj (k + j) 0) [a]) (ha : IsBstr m a s) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr m v y := by
  obtain ⟨v, hS', hv, -⟩ := hS.call_out_block hj hU hB hV ha
  exact ⟨v, hS', hv⟩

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
    exact ⟨hl, h0, hsz, nofun, hal⟩
  have hd : m.blocks[b].data.extract o.toNat (o.toNat + 16) = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf_eq hg]
  refine ⟨v, ?_, hv⟩
  rw [s_loadAgg ha', blockOf_eq hM]
  exact congrArg (fun d => Except.ok (Agg.mk d, M)) hd

/-- The static objects, inside the function. -/
theorem St.statics (hS : St W k fr M) {init : Achates.M Unit}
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
macro_rules
  | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.bstrIn_local $hS rfl (by assumption))
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.bstrSlot $hS rfl)
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.IsBstr.other_local (by assumption))

end Equiv
