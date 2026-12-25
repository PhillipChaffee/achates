import Equiv.LoopFrame
import Equiv.SimGrow
import Equiv.SimTextCopy
import Equiv.NullView
import Equiv.LocalSlot

/-!
# A function whose callees allocate, and return what they made

`mp_file_url_to_filename` takes the scheme off a URL, compares it, and
returns a new string that a callee made of the rest. The function's own
memory is its locals; every other block past its caller's is one that a
callee made under the caller's talloc context. So its world is
`World (Kin par)` (`Equiv/SimGrow.lean`) with no buffer: `St.grown` is a
callee that allocates, `St.pop_grown` the function's end.

Two facts the callees' theorems do not say:

* where a new string lies: `NewPtr m r` says that `r` points to a block
  that the memory `m` before the call did not have, so a write through `r`
  is no write to the caller's memory. The allocation tier's leaf proves it
  with the rest (the rule for `alloc_leaf` below).
* where a view lies that a callee left behind a pointer. A local that
  nothing was stored in holds no byte (`Blank`), so no view of a byte lies
  in it, and a store into it keeps every view (`St.fill`).
-/

namespace Equiv
open Achates

/-! ## A new block -/

/-- `r` points to a block that `m` does not have. -/
def NewPtr (m : Mem) (r : Ptr) : Prop := ∃ b o, r = .obj b o ∧ m.blocks.size ≤ b

/-- `NewPtr`, for a function that may return NULL. -/
def NewOrNull (m : Mem) (r : Ptr) : Prop := r = .null ∨ NewPtr m r

macro_rules
  | `(tactic| alloc_leaf) => `(tactic| (
      simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
      refine ⟨?_, ?_, ?_⟩
      · grown_live
      · alloc_cstr
      · refine ⟨_, _, rfl, ?_⟩
        (try simp only [Array.size_modify, Array.size_push])
        omega))

/-! ## A local nothing was stored in -/

/-- Bytes of which none has a value. -/
def Blank (d : Array MByte) : Prop := ∀ (i : Nat) (x : Aeneas.Std.U8), d[i]? ≠ some (byte x)

theorem blank_undef (n : Nat) : Blank (Array.replicate n .undef) := by
  intro i x h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

section
variable {W : Mem → Prop} {par : Option Nat} {m M M' : Mem} {k n j : Nat} {fr : List Slot}

/-- `Begin.alloca`, for a local that is read as one that holds nothing. -/
theorem Begin.blank (h : Begin m fr M) {j : Nat} (hj : fr.length = j) {n al : Nat}
    (hn : n < Mem.allocLimit) :
    ∃ M', (Mem.alloca n al).run M = .ok (.obj (m.blocks.size + j) 0, M') ∧
      Begin m (fr ++ [slotS n al Blank]) M' := by
  subst hj
  refine ⟨_, by rw [s_alloca n al M hn, h.size], ?_, fun i hi => ?_, fun i s hs => ?_⟩
  · simp only [Array.size_push, List.length_append, List.length_singleton, h.size]
    omega
  · simp only [Array.getElem?_push, h.size,
      ite_eq_right (show ¬ i = m.blocks.size + fr.length by omega)]
    exact h.old i hi
  · simp only [Array.getElem?_push, h.size]
    by_cases hi : i < fr.length
    · rw [List.getElem?_append_left hi] at hs
      rw [ite_eq_right (by omega)]
      exact h.slots i s hs
    · have hi' : i = fr.length := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst hi'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hs
      cases hs
      rw [ite_eq_left rfl]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp, blank_undef n⟩

/-- A `struct` stored in a local that holds nothing: every view of the
memory is one still. -/
theorem St.fill {v : Agg} (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Blank))
    (hv : v.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj (k + j) 0) v 8).run M = .ok ((), M') ∧
      St W k (fr.set j (aggS v)) M' ∧ ∀ p bs, Region M p bs → Region M' p bs := by
  refine ⟨_, s_storeBytes (hS.access hj (le_refl _) (by rw [hv]; decide) (Or.inr ⟨rfl, rfl⟩)),
    hS.update hj fun blk hs => ?_, fun p bs h => ?_⟩
  · obtain ⟨hl, hro, hal, hsz, h⟩ := hs
    exact ⟨hl, hro, hal, (size_write _ _ _).trans hsz,
      Loop.write_all _ v.bytes (by rw [hv, hsz])⟩
  · obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
    by_cases hbk : k + j = b
    · subst hbk
      obtain ⟨blk', hb', -, -, -, -, hB⟩ := hS.slots _ _ hj
      obtain rfl : blk' = blk := Option.some.inj (hb'.symm.trans hb)
      have hnil : ¬ 0 < bs.length := fun h1 => hB _ _ (hd 0 h1)
      refine ⟨_, o, { blk' with data := write blk'.data (Int.toNat 0) v.bytes }, rfl, ?_, hl, h0,
        ?_, fun i hi => absurd (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) hnil⟩
      · simp only [Array.getElem?_modify, hb]
        rfl
      · simp only [size_write]
        exact hsz
    · exact ⟨b, o, blk, rfl, by
        simp only [Array.getElem?_modify, ite_eq_right hbk]; exact hb, hl, h0, hsz, hd⟩

theorem IsBstr.of_region {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M v s)
    (hr : ∀ p bs, Region M p bs → Region M' p bs) : IsBstr M' v s := by
  obtain ⟨hsz, p, hp, hl, h⟩ := h
  exact ⟨hsz, p, hp, hl, hr _ _ h⟩

/-- `St.call_out`, for a callee that does not say where the view lies that
it left in the local: the view is one of the memory after the call. -/
theorem St.call_left {m : Mem} [Quiet W m] {Q : Array MByte → Prop}
    {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)]) (hB : BstrIn M' (.obj (k + j) 0) y) :
    ∃ v, St W k (fr.set j (aggS v)) M' ∧ IsBstr M' v y := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, hsz', hU'⟩ := unchanged_of_in hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  obtain ⟨b, o, v, hp, -, hby, hv, -⟩ := hB
  cases hp
  have hdata : blk'.data = v.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, hb', Option.getD_some]
    exact (extract_all _ _ hsz').symm
  refine ⟨v, St.call (m := m) (hS.update hj (f := fun _ => blk') fun blk0 hs0 => ?_) hU', hv⟩
  refine ⟨?_, ?_, ?_, hsz', hdata⟩
  · exact (congrArg Block.live he).trans hl
  · exact (congrArg Block.readonly he).trans hro
  · exact (congrArg Block.align he).trans hal

/-! ## The world of the function -/

/-- The state of a function whose callees may allocate under `par`. -/
theorem St.kin (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (par : Option Nat) : St (World (Kin par) m n) m.blocks.size fr M := by
  have hd : ∀ blk : Block, blk.live = false → Kin par blk := fun _ h h' => by
    rw [h] at h'
    cases h'
  exact ⟨⟨hS.world.size, hS.world.old, fun i blk hi hb => hd _ (hS.world.past i blk hi hb), hd⟩,
    hS.slots, fun _ _ f hj hW => hW.modify (hn ▸ hj) f⟩

/-- A callee that allocated under the caller's context. -/
theorem St.grown {ctx : Ptr} (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hn : fr.length = n) (hc : parentOf ctx = par) (hG : Grown M M' ctx) :
    St (World (Kin par) m n) m.blocks.size fr M' := by
  obtain ⟨h1, h2, h3⟩ := hG
  have hold : ∀ i blk, M.blocks[i]? = some blk → M'.blocks[i]? = some blk := fun i blk hb => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact h2 i hlt
  have hsz := hS.world.size
  refine ⟨⟨by omega, fun i hi => ?_, fun i blk hi hb => ?_, hS.world.dead⟩, fun j s hj => ?_,
    hS.keep⟩
  · have hlt : i < M.blocks.size := by omega
    rw [h2 i hlt, ← hS.world.old i hi, Array.getElem?_eq_getElem hlt]
  · by_cases hlt : i < M.blocks.size
    · refine hS.world.past i blk hi ?_
      rw [Array.getElem?_eq_getElem hlt, ← h2 i hlt, hb]
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact fun hl => hc ▸ h3 i hlt' (by omega) hl
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    exact ⟨blk, hold _ _ hb, hs⟩

/-- The function's locals end: what is left is what its callees made. -/
theorem St.pop_grown {ctx : Ptr} (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hc : parentOf ctx = par) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Grown m M' ctx ∧
      ∀ b o bs, m.blocks.size + n ≤ b → Region M (.obj b o) bs → Region M' (.obj b o) bs := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  refine ⟨M', hrun, ⟨?_, fun i hi => ?_, fun i hi hk hl => ?_⟩, fun b o bs hb h => ?_⟩
  · have := hW.size
    omega
  · rw [hget, ite_eq_right (by omega), hW.old i hi, Array.getElem?_eq_getElem hi]
  · have hg := hget i
    rw [Array.getElem?_eq_getElem hi] at hg
    by_cases h : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [ite_eq_left h] at hg
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hg; cases hg
      | some blk =>
        rw [hM] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg] at hl
        cases hl
    · rw [ite_eq_right h] at hg
      rw [hc]
      exact hW.past i _ (by omega) hg.symm hl
  · refine region_frame_at h fun _ => ?_
    rw [hget, ite_eq_right (by omega)]

/-- The end of the function's body where it returns a string a callee made
(`NewPtr`), or NULL. -/
theorem St.left_grown {ps : List Ptr} {p ctx : Ptr} {M0 : Mem}
    {r : Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))}
    {y : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {R : Ptr → Mem → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Prop}
    (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y) (hc : parentOf ctx = par)
    (h0 : m.blocks.size + n ≤ M0.blocks.size) (hp : NewOrNull M0 p)
    (hy : OptCStr M p (y.map (·.val)))
    (h : ∀ M', Grown m M' ctx → OptCStr M' p (y.map (·.val)) → NewOrNull m p → R p M' y) :
    Left ps R p M r := by
  subst hps
  obtain ⟨M', hrun, hG, hB⟩ := hS.pop_grown hc
  refine ⟨y, hr, M', hrun, h M' hG ?_ ?_⟩
  · cases y with
    | none => exact hy
    | some y =>
      rcases hp with rfl | ⟨b, o, rfl, hb⟩
      · obtain ⟨_, _, _, h, -⟩ := hy
        cases h
      · exact hB _ _ _ (by omega) hy
  · exact hp.imp id fun ⟨b, o, he, hb⟩ => ⟨b, o, he, by omega⟩

/-- `St.call_left`, for a caller that does not read the local after. -/
theorem St.call_raw {m : Mem} [Quiet W m] {Q : Array MByte → Prop}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 16)]) : St W k (fr.set j (rawS 16 8)) M' := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', -, he, hsz', hU'⟩ := unchanged_of_in hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  exact St.call (m := m) (hS.update hj (f := fun _ => blk') fun _ _ =>
    ⟨(congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
      (congrArg Block.align he).trans hal, hsz', trivial⟩) hU'

/-- A local that holds `(bstr){0}`, as a callee gets it by its address. -/
theorem St.nullIn (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS (some .null) (some (UInt.ofNat 64 0))))
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hs : s.val = []) :
    NullBstrIn M (.obj (k + j) 0) s := by
  obtain ⟨blk, hb, -, -, -, hsz, hp, hl⟩ := hS.slots _ _ hj
  refine ⟨_, _, ⟨blk.data⟩, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), ?_,
    hsz, hp _ rfl, hl _ rfl, hs⟩
  simp only [bytesAt, blockOf_eq hb]
  exact extract_all _ _ hsz

/-- The length of a view or of `(bstr){0}`. -/
theorem IsBstrOrNull.len {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstrOrNull M v s) : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.length) := by
  rcases h with ⟨-, _, -, hl, -⟩ | ⟨-, -, hl, hs⟩
  · exact hl
  · rw [hl, Aeneas.Std.Slice.length, hs]
    rfl

end

/-! ## What the port's calls return -/

theorem i32_ne_zero_test (a : I32) : (a != (0 : I32)) = true ↔ (i32 a != 0#i32) = true := by
  rw [bne_iff_ne, bne_iff_ne, not_iff_not]
  constructor
  · rintro rfl
    rfl
  · intro h
    have h1 : (i32 a).bv = (0#i32).bv := congrArg _ h
    exact toInt_ext (congrArg BitVec.toInt h1)

theorem port_from_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s { start := i } =
        .ok y) : y.length ≤ s.length := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp [Aeneas.Std.Slice.length, Aeneas.Std.Slice.drop]
  · simp at h

theorem cut_len {s y : Aeneas.Std.Slice Aeneas.Std.U8} {n : Aeneas.Std.I32}
    (h : rmpv_misc.bstr.bstr_cut s n = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_cut at h
  obtain ⟨n1, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨n2, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  exact port_from_len h

theorem split_tok_len {s t : Aeneas.Std.Slice Aeneas.Std.U8}
    {y : Bool × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.bstr.bstr_split_tok s t = .ok y) : y.2.2.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_split_tok at h
  repeat (first
    | (obtain ⟨_, h1, h⟩ := bind_eq_ok h; have h2 := cut_len h1)
    | (obtain ⟨_, -, h⟩ := bind_eq_ok h))
  cases Aeneas.Std.Result.ok_injective h
  exact h2

theorem split_proto_len {s o : Aeneas.Std.Slice Aeneas.Std.U8}
    {y : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_misc.path_utils.mp_split_proto s o = .ok y) (ho : o.length ≤ s.length) :
    y.2.length ≤ s.length := by
  unfold rmpv_misc.path_utils.mp_split_proto at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨l, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨c, r, u⟩, h1, h⟩ := bind_eq_ok h
    cases Aeneas.Std.Result.ok_injective h
    exact split_tok_len h1
  · obtain ⟨l, -, h⟩ := bind_eq_ok h
    cases Aeneas.Std.Result.ok_injective h
    exact ho
/-! ## A callee that compares `(bstr){0}` with a string -/

theorem zero_eq_len (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    0#usize = Aeneas.Std.Slice.len s ↔ s.length = 0 := by
  constructor
  · intro h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this.symm
  · intro h
    apply Aeneas.Std.UScalar.eq_of_val_eq
    simpa using h.symm

theorem zero_gt_len (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ¬ 0#usize > Aeneas.Std.Slice.len s := by
  intro h
  have : (Aeneas.Std.Slice.len s).val < (0#usize).val := h
  exact absurd this (Nat.not_lt_zero _)

theorem zero_eq_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    (UInt.ofNat 64 0 == UInt.ofNat 64 s.length) = true ↔ s.length = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg UInt.toNat h
    rw [uofNat_toNat_lt (length_lt s)] at this
    exact this.symm
  · intro h
    rw [h]

/-- C's test that a view holds something, and the port's that it is empty. -/
theorem len_ne_zero_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    (UInt.ofNat 64 s.length != (0 : U64)) = true ↔ ¬ s.length = 0 := by
  rw [bne_iff_ne, not_iff_not, ← zero_eq_test s, beq_iff_eq]
  exact eq_comm

open Aeneas.Std in
/-- `&s[s.len()..]`. -/
theorem index_from_end (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ e : Aeneas.Std.Slice Aeneas.Std.U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Aeneas.Std.U8) s { start := Aeneas.Std.Slice.len s } = .ok e ∧ e.val = [] := by
  refine ⟨s.drop (Aeneas.Std.Slice.len s), ?_, ?_⟩
  · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    exact ite_eq_left (Nat.le_of_eq (Loop.slice_len_val s))
  · rw [drop_val]
    show List.drop (Aeneas.Std.Slice.len s).val s.val = []
    rw [Loop.slice_len_val, List.drop_length]

theorem zero_gt_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ¬ decide (UInt.ofNat 64 0 > UInt.ofNat 64 s.length) = true := by
  rw [decide_eq_true_eq]
  intro h
  have : (UInt.ofNat 64 s.length).toNat < (UInt.ofNat 64 0).toNat := h
  exact absurd this (Nat.not_lt_zero _)

theorem IsCStr.whole {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (_ : IsCStr m p s) : ∃ y, rmpv_misc.bstr.bstr0 s = .ok y ∧ y.val = Loop.cnt s.val :=
  bstr0_ok s

open Lean in
set_option hygiene false in
/-- `bstrcasecmp0 (a, str)` where `a` is `(bstr){0}`, which its theorem
does not take: the C side reads no byte of `a`, so it compares the lengths
alone. `h` says that `a` is `(bstr){0}`, `ht` that `str` holds the port's
slice; `r` is the port's function, `whole` the one that makes a slice
of a string and `inner` the one that compares two. -/
macro "sim_compare_none " h:ident &" with " ht:ident &" port " r:ident &" whole " whole:ident
    &" inner " inner:ident : tactic =>
  `(tactic| (
    have h_len : ∀ v : Aeneas.Std.Slice Aeneas.Std.U8, v.val = [] → Aeneas.Std.Slice.len v = 0#usize := fun v h => by
      apply Aeneas.Std.UScalar.eq_of_val_eq
      simp [h]
    refine Equiv.Sim.equal ?_
    sim_unfold
    obtain ⟨hsz, hp, hl, hs⟩ := $h
    sim_begin
    sim_steps
    obtain ⟨t, ht, htv⟩ := Equiv.IsCStr.whole $ht
    sim_port [$r:ident, show @$whole = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl, ht]
    refine Equiv.Sim.call_ok (rc := .ok t) (R := fun r m' y => Equiv.Unchanged M m' ∧ Equiv.IsBstr m' r y) (?_ : Equiv.Equal _ _ _ _) (by sim_fuel_mono) rfl (fun a M' h => ?_)
    · obtain ⟨b, o, hbo⟩ := Equiv.region_obj $ht
      rw [hbo] at $ht:ident ⊢
      replace $ht := hS.cstr $ht
      refine Equiv.Sim.equal ?_
      sim_unfold
      clear hS
      sim_begin
      sim_steps
      · refine Equiv.Sim.step (Equiv.Loop.run_strlen_rg (hS.region $ht) (fun _ _ => rfl)) ?_
        sim_steps
        refine hS.left rfl rfl fun M' hU => ⟨hU, ?_⟩
        refine Equiv.IsBstr.still hU ⟨hv_size, _, hv_ptr, by rw [hv_len, Aeneas.Std.Slice.length, htv], ?_⟩
        exact (Equiv.IsCStr.content $ht ht).region
    obtain ⟨hU, hb⟩ := h
    replace hS := hS.call hU
    refine Equiv.Sim.tail ?_
    sim_norm
    refine Equiv.Sim.call_end (R := fun r m' y => Equiv.Unchanged M' m' ∧ y = Equiv.i32 r) (?_ : Equiv.Equal _ _ _ _) (by sim_fuel_mono) rfl ?_
    · clear hS
      obtain ⟨hbz, q, hbp, hbl, hbr⟩ := hb
      refine Equiv.Sim.equal ?_
      sim_unfold
      sim_begin
      sim_steps
      all_goals
        refine hS.left rfl (?_ : _ = Aeneas.Std.Result.ok (Equiv.i32 _)) fun _ hU => ⟨hU, rfl⟩
        unfold $inner
        simp only [Aeneas.Std.core.slice.Slice.is_empty, h_len _ hs, Aeneas.Std.bind_ok,
          Aeneas.Std.Slice.length, hs, List.length_nil, decide_true, if_true]
        first
        | (rw [if_pos ((Equiv.zero_eq_len t).2 ((Equiv.zero_eq_test t).1 (by assumption)))]; rfl)
        | exact absurd (by assumption) (Equiv.zero_gt_test t)
        | (rw [if_neg (fun h => absurd ((Equiv.zero_eq_test t).2 ((Equiv.zero_eq_len t).1 h)) (by assumption)), if_neg (Equiv.zero_gt_len t)]; rfl)
    · rintro a M1 y - ⟨hU, rfl⟩
      sim_norm
      exact Equiv.Sim.leaf ((hS.call hU).left rfl rfl fun M' hU => ⟨hU, rfl⟩)))

/-! ## The scripts -/

open Lean in
set_option hygiene false in
/-- A URL taken apart at its scheme, which is compared with a literal: NULL
where they differ, and else a copy of the rest, rewritten in place. `h` is
the URL's hypothesis, `s` the port's slice, `hl` that it is short enough to
copy, `hp` that of the talloc parent `ctx`, and `hst` that of the static
objects. `split`, `compare`, `copy` and `rewrite` are the callees'
theorems. The rest are functions of the port: `r` the function itself,
`rsplit`, `cmp` and `again` its callees, `inner` and `whole` those of
`cmp`, and `cstr`, `len` and `cut` those of `again`
(`sim_text_copied`). -/
macro "sim_text_rest " h:ident s:ident &" short " hl:ident &" parent " ctx:ident hp:ident
    &" statics " hst:ident &" split " split:ident rsplit:ident &" compare " compare:ident cmp:ident
    &" whole " whole:ident &" inner " inner:ident &" copy " copy:ident &" rewrite " rewrite:ident
    &" port " r:ident &" again " again:ident &" content " cstr:ident &" length " len:ident
    &" cut " cut:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    have hS := Equiv.Begin.nil m
    refine Equiv.Sim.step_ex (hS.alloca (j := 0) rfl (by decide)) (fun M1 hS => ?_)
    refine Equiv.Sim.step_ex (hS.blank (j := 1) rfl (by decide)) (fun M2 hS => ?_)
    replace hS : Equiv.St (Equiv.World (Equiv.Kin (Equiv.parentOf $ctx)) m 2) m.blocks.size [Equiv.rawS 16 8, Equiv.slotS 16 8 Equiv.Blank] M2 :=
      (hS.st (n := 2) rfl).kin rfl _
    refine Equiv.Sim.body ?_
    have hsz := And.left $h
    sim_steps
    sim_port [$r:ident]
    refine Equiv.Sim.call ($split _ (hS.statics $hst) _ _ (hS.bstr $h) _ _ (hS.bstrIn_local rfl $h) (Equiv.IsBstr.other_local $h)
      (Nat.lt_trans $hl (by decide))) (by sim_fuel_mono) ?_
    rintro t M ⟨proto, rest⟩ hy ⟨hU, hr, hB⟩
    obtain ⟨v, hS, hv⟩ := hS.call_left rfl hU hB
    have hts : t.bytes.size = 16 := hr.elim (·.1) (·.1)
    refine Equiv.Sim.step_ex (hS.fill rfl hts) (fun M3 h => ?_)
    obtain ⟨hS, hF⟩ := h
    replace hr : Equiv.IsBstrOrNull M3 t proto := hr.imp (·.of_region hF) id
    replace hv := hv.of_region hF
    replace hS : Equiv.St (Equiv.World (Equiv.Kin (Equiv.parentOf $ctx)) m 2) m.blocks.size [Equiv.aggS v, Equiv.aggS t] M3 := hS
    replace hv : Equiv.IsBstr M3 v rest := hv
    have hrl : rest.length ≤ ($s).length := by
      rw [show @$rsplit = @rmpv_misc.path_utils.mp_split_proto by with_unfolding_all rfl] at hy
      exact Equiv.split_proto_len hy (Nat.le_refl _)
    sim_steps
    sim_port []
    refine Equiv.Sim.call_eq (R := fun r m' y => Equiv.Unchanged M3 m' ∧ y = Equiv.i32 r) (?_ : Equiv.Equal _ _ _ _) (by sim_fuel_mono) rfl ?_
    · have h_lit := hS.cstr h_static_0
      rcases hr with hr | hr
      · exact $compare _ _ _ hr _ _ h_lit _ (by assumption)
      · clear hS
        sim_compare_none hr with h_lit port $cmp whole $whole inner $inner
    rintro t4 M4 y4 - ⟨hU, rfl⟩
    replace hS := hS.call hU
    replace hv := hv.still hU
    have hsize := hS.world.size
    sim_if Equiv.i32_ne_zero_test _
    · exact Equiv.Sim.leaf (hS.left_grown rfl rfl rfl hsize (.inl rfl) rfl
        (fun _ hG hy hn => by first | exact ⟨hG, hy⟩ | exact ⟨hG, hy, hn⟩))
    sim_steps
    sim_port []
    refine Equiv.Sim.call ($copy _ (hS.statics $hst) _ (hS.tallocParent $hp) _ _ hv (Nat.lt_of_le_of_lt hrl $hl)) (by sim_fuel_mono) ?_
    rintro p M5 y - ⟨hG, hp, hn⟩
    obtain ⟨b, o, rfl, hb⟩ := id hn
    obtain ⟨c, hc, hcv⟩ := Equiv.bstr0_ok y.slice
    have hc' : $cstr y.slice = .ok c := by
      rw [show @$cstr = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
      exact hc
    sim_port [Equiv.vec_deref, $again:ident, hc', Equiv.to_vec_u8, Aeneas.Std.alloc.vec.Vec.deref_mut]
    sim_norm
    refine Equiv.Sim.call_eq ($rewrite _ _ _ (hp.content hc)) (by sim_fuel_mono) rfl ?_
    rintro _ M6 w - ⟨hU6, hw⟩
    obtain ⟨c2, hc2, hcv2⟩ := Equiv.bstr0_ok w
    have hcut := hc2
    simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, Equiv.strlen_cnt, Aeneas.Std.bind_ok] at hcut
    have hlen : ∀ s, $len s = _ := fun s =>
      (show $len s = rmpv_misc.clib.strlen_loop s 0#usize by with_unfolding_all rfl).trans (Equiv.Loop.strlen_loop_cnt s)
    sim_port [hlen, $cut:ident, Equiv.vec_deref_mk, hcut, Equiv.to_vec_u8]
    sim_norm
    exact Equiv.Sim.leaf ((hS.grown rfl rfl (hG.rewritten hU6 hb)).left_grown rfl rfl rfl hsize (.inr hn) (hw.content hc2)
      (fun _ hG hy hn => by first | exact ⟨hG, hy⟩ | exact ⟨hG, hy, hn⟩))))

open Lean in
set_option hygiene false in
/-- A URL taken as a file's name, or copied where it has no scheme. The
arguments are those of `sim_text_rest`, with the view `v` itself; `rest` is
the theorem of the callee for a URL with a scheme and `copy` that of the
copy. -/
macro "sim_text_either " h:ident v:ident s:ident &" short " hl:ident &" parent " ctx:ident hp:ident
    &" statics " hst:ident &" split " split:ident &" rest " rest:ident &" copy " copy:ident
    &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    have hsz := And.left $h
    sim_begin
    replace hS := hS.kin rfl (Equiv.parentOf $ctx)
    sim_steps
    obtain ⟨e, he, hev⟩ := Equiv.index_from_end $s
    sim_port [$r:ident, he]
    refine Equiv.Sim.call ($split _ (hS.statics $hst) _ _ (hS.bstr $h) _ _ (hS.nullIn rfl hev)
      (Equiv.IsBstr.other_local $h) (Nat.lt_trans $hl (by decide))) (by sim_fuel_mono) ?_
    rintro t M2 ⟨proto, rest⟩ - ⟨hU, hr⟩
    replace hS : Equiv.St (Equiv.World (Equiv.Kin (Equiv.parentOf $ctx)) m 2) m.blocks.size [Equiv.aggS $v, Equiv.rawS 16 8] M2 := hS.call_raw rfl hU
    have hrl := hr.len
    have hsize := hS.world.size
    sim_line
    sim_port []
    sim_if Equiv.len_ne_zero_test _
    · sim_steps
      refine Equiv.Sim.call_end ($rest _ (hS.statics $hst) _ (hS.tallocParent $hp) _ _ (hS.bstr $h) $hl _ (by assumption)) (by sim_fuel_mono) rfl ?_
      rintro p M3 y - ⟨hG, hy, hn⟩
      exact Equiv.Sim.leaf ((hS.grown rfl rfl hG).left_grown rfl rfl rfl hsize hn hy
        (fun _ hG hy hn => by first | exact ⟨hG, hy⟩ | exact ⟨hG, hy, hn⟩))
    · sim_steps
      sim_port []
      refine Equiv.Sim.call ($copy _ (hS.statics $hst) _ (hS.tallocParent $hp) _ _ (hS.bstr $h) $hl) (by sim_fuel_mono) ?_
      rintro p M3 y - ⟨hG, hy, hn⟩
      exact Equiv.Sim.leaf ((hS.grown rfl rfl hG).left_grown (y := some y) rfl rfl rfl hsize (.inr hn) hy
        (fun _ hG hy hn => by first | exact ⟨hG, hy⟩ | exact ⟨hG, hy, hn⟩))))

end Equiv
