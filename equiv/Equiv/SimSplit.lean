import Equiv.SimRegrow
import Equiv.SimUtf8
import Equiv.SplitOrNull

/-!
# A function that writes a `struct bstr` through a pointer of its caller's

`bstr_split_utf8 (str, out_next)` decodes the first character of `str`
into a local, stores the rest at `out_next`, and returns the bytes of the
character as a view. Where the bytes decode to no character it returns
`(bstr){0}` and stores nothing.

Up to the store the caller's memory is as it was (`Still`). The store
changes 16 bytes of one of the caller's blocks, so after it the function
is in the world `Wrote m n rs mb`: the caller's blocks are those of `mb`,
which are those of `m` but for the regions `rs`. The world is `Quiet` at
`mb`, as `Regrow` is (`Equiv/SimRegrow.lean`), so every rule for a view of
the caller's bytes and for a callee that leaves its caller's memory as it
is applies after the store as before it. A view of the caller's bytes in
another block than the one written is a view in `mb` too (`IsBstr.other`).
-/

namespace Equiv
open Achates

/-- The world of a function called at `m`, with `n` locals, that has
written the regions `rs` of its caller's blocks and nothing else of them:
the caller's blocks are those of `mb` now. -/
structure Wrote (m : Mem) (n : Nat) (rs : List (Ptr × Nat)) (mb M : Mem) : Prop where
  bsize : mb.blocks.size = m.blocks.size
  frame : UnchangedIn m mb rs
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?
  past : ∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → blk.live = false

section
variable {m mb M M' : Mem} {n k j : Nat} {rs : List (Ptr × Nat)} {fr : List Slot}

theorem Wrote.modify (h : Wrote m n rs mb M) (hj : j < n) (f : Block → Block) :
    Wrote m n rs mb { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine ⟨h.bsize, h.frame, by simpa only [Array.size_modify] using h.size, fun i hi => ?_,
    fun i blk hi hb => ?_⟩
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact h.old i hi
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)] at hb
    exact h.past i blk hi hb

theorem Wrote.call (h : Wrote m n rs mb M) (hU : Unchanged M M') : Wrote m n rs mb M' := by
  have ho := sameOld_of_unchanged hU
  have hsz := h.size
  refine ⟨h.bsize, h.frame, Nat.le_trans hsz hU.1, fun i hi => (ho i (by omega)).trans (h.old i hi),
    fun i blk hi hb => ?_⟩
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  by_cases hM : i < M.blocks.size
  · have e : M'.blocks[i]? = M.blocks[i]? := ho i hM
    rw [Array.getElem?_eq_getElem hlt] at e
    exact h.past i _ hi e.symm
  · exact hU.2.2 i hlt (by omega)

instance : Quiet (Wrote m n rs mb) mb :=
  ⟨fun h => by have := h.size; have := h.bsize; omega,
    fun h i hi => h.old i (by rw [← h.bsize]; exact hi), fun h hU => h.call hU⟩

/-- A view of the caller's bytes in another block than `b`, in a memory
whose other blocks are the caller's. -/
theorem IsBstr.other {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o : Int}
    (h : IsBstr m v s) (ho : OtherView (.obj b o) v)
    (hsame : ∀ i, i < m.blocks.size → i ≠ b → mb.blocks[i]? = m.blocks[i]?) : IsBstr mb v s := by
  obtain ⟨hsz, p, hp, hl, hr⟩ := h
  obtain ⟨vb, vo, rfl⟩ := region_obj hr
  exact ⟨hsz, _, hp, hl, region_frame_at hr fun hlt =>
    hsame vb hlt fun he => ho b o vb vo rfl hp he.symm⟩

/-- The state after a store of the `sz` bytes `bs` at `.obj b o`, in a
block of the caller's: the caller's blocks are as they were but for those
bytes, which are `bs`. -/
theorem St.wrote_bytes {b : Nat} {o : Int} {sz al : Nat} {bs : Array MByte}
    (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hacc : AccessOk m b o sz al true) (hsz : bs.size = sz) :
    ∃ M', (Mem.storeBytes (.obj b o) bs al).run M = .ok ((), M') ∧
      St (Wrote m n [(.obj b o, sz)] (callerOf m.blocks.size M')) m.blocks.size fr M' ∧
      AccessOk (callerOf m.blocks.size M') b o sz al true ∧
      bytesAt (callerOf m.blocks.size M') b o sz = bs ∧
      ∀ i, i < m.blocks.size → i ≠ b → (callerOf m.blocks.size M').blocks[i]? = m.blocks[i]? := by
  have hW := hS.world
  have hszM := hW.size
  have hb : b < m.blocks.size := accessOk_lt hacc
  have hmb : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hb
  have hMb : M.blocks[b]? = some m.blocks[b] := (hW.old b hb).trans hmb
  have haccM : AccessOk M b o bs.size al true := by
    rw [hsz]
    unfold AccessOk at hacc ⊢
    rw [hmb] at hacc
    rw [hMb]
    exact hacc
  unfold AccessOk at hacc
  rw [hmb] at hacc
  obtain ⟨hl, h0, hn', hro, hal⟩ := hacc
  refine ⟨_, s_storeBytes haccM, ?_⟩
  generalize hM' : ({ M with blocks := M.blocks.modify b fun blk =>
    { blk with data := write blk.data o.toNat bs } } : Mem) = M'
  have hget : ∀ i, M'.blocks[i]? = if b = i then (M.blocks[i]?).map (fun blk =>
      { blk with data := write blk.data o.toNat bs }) else M.blocks[i]? := fun i => by
    subst hM'
    simp only [Array.getElem?_modify]
  have hsize : M'.blocks.size = M.blocks.size := by
    subst hM'
    simp only [Array.size_modify]
  have hne : ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hget, if_neg (Ne.symm hi)]
  have hb' : M'.blocks[b]? = some { m.blocks[b] with
      data := write m.blocks[b].data o.toNat bs } := by
    rw [hget, if_pos rfl, hMb]
    rfl
  have hcb := (callerOf_get (M := M') hb).trans hb'
  have hcget : ∀ i, i < m.blocks.size → i ≠ b →
      (callerOf m.blocks.size M').blocks[i]? = m.blocks[i]? := fun i hi hib =>
    (callerOf_get hi).trans ((hne i hib).trans (hW.old i hi))
  have hcsz : (callerOf m.blocks.size M').blocks.size = m.blocks.size := callerOf_size (by omega)
  refine ⟨⟨⟨hcsz, ⟨Nat.le_of_eq hcsz.symm, fun i hi => ?_, fun i hi hk => absurd hi (by omega)⟩,
    by omega, fun i hi => (callerOf_get hi).symm, fun i blk hi hblk => ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, ?_, ?_, hcget⟩
  · by_cases hib : i = b
    · subst hib
      refine ⟨_, hcb, rfl, size_write _ _ _, fun j hj => ?_⟩
      have h1 := hj _ (List.mem_singleton_self _)
      simp only [ApartAt] at h1
      rw [getElem?_write, if_neg (by rw [hsz]; omega)]
    · exact ⟨m.blocks[i], (hcget i hi hib).trans (Array.getElem?_eq_getElem hi), rfl, rfl,
        fun _ _ => rfl⟩
  · rw [hne i (by omega)] at hblk
    exact hW.past i blk hi hblk
  · obtain ⟨blk, hbk, hs⟩ := hS.slots i t hi
    exact ⟨blk, (hne _ (by omega)).trans hbk, hs⟩
  · unfold AccessOk
    rw [hcb]
    exact ⟨hl, h0, by rw [size_write]; exact hn', hro, hal⟩
  · simp only [bytesAt, blockOf_eq hcb]
    exact extract_write_same _ _ _ sz hsz (by omega)

/-- `St.wrote_bytes` of a `struct bstr`. -/
theorem St.wrote_store {b : Nat} {o : Int} {a : Agg}
    (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hp : BstrSlot m (.obj b o)) (hsz : a.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj b o) a 8).run M = .ok ((), M') ∧
      St (Wrote m n [(.obj b o, 16)] (callerOf m.blocks.size M')) m.blocks.size fr M' ∧
      AccessOk (callerOf m.blocks.size M') b o 16 8 true ∧
      bytesAt (callerOf m.blocks.size M') b o 16 = a.bytes ∧
      ∀ i, i < m.blocks.size → i ≠ b →
        (callerOf m.blocks.size M').blocks[i]? = m.blocks[i]? := by
  obtain ⟨_, _, h_pe, hacc⟩ := hp
  cases h_pe
  exact hS.wrote_bytes hn hacc hsz

/-- The end of such a function: its locals end, and the caller's blocks
are those of `mb`. -/
theorem St.pop_wrote (hS : St (Wrote m n rs mb) m.blocks.size fr M) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Unchanged mb M' := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  have hbs := hW.bsize
  refine ⟨M', hrun, ?_, fun i hi => ?_, fun i hi hk => ?_⟩
  · have := hW.size
    omega
  · rw [hget, ite_eq_right (by omega), hW.old i (by omega), Array.getElem?_eq_getElem hi]
  · have hb : M'.blocks[i]? = some M'.blocks[i] := Array.getElem?_eq_getElem hi
    have hg := hget i
    rw [hb] at hg
    by_cases h : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [ite_eq_left h] at hg
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hg; cases hg
      | some blk =>
        rw [hM] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg]
        rfl
    · rw [ite_eq_right h] at hg
      exact hW.past i _ (by omega) hg.symm

/-- The end of the function's body, for `Sim.body`. -/
theorem St.left_wrote {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Wrote m n rs mb) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', UnchangedIn m mb rs → Unchanged mb M' → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hU⟩ := hS.pop_wrote
  exact ⟨y, hr, M', hrun, h M' hS.world.frame hU⟩

end

/-! ## The two ends -/

/-- `s.len - t.len` as an `int`, where `t` is no longer than `s`: C
computes it in `size_t`, the port in `usize`. -/
theorem len_diff_cast {s t : Aeneas.Std.Slice Aeneas.Std.U8} (h : t.length ≤ s.length) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.UScalar.ofNatCore
      ((Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len t).val) (Loop.usize_sub_lt _ _)) =
      i32 (UInt.toS 32 (UInt.ofNat 64 s.length - UInt.ofNat 64 t.length)) := by
  have e : ∀ x y : Aeneas.Std.I32, x.bv = y.bv → x = y := fun x y h => by
    cases x; cases y; cases h; rfl
  apply e
  show (Aeneas.Std.UScalar.ofNatCore ((Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len t).val)
    (Loop.usize_sub_lt _ _)).bv.setWidth 32 =
    (BitVec.ofNat 64 s.length - BitVec.ofNat 64 t.length).setWidth 32
  apply BitVec.eq_of_toNat_eq
  have hv : (Aeneas.Std.UScalar.ofNatCore ((Aeneas.Std.Slice.len s).val -
      (Aeneas.Std.Slice.len t).val) (Loop.usize_sub_lt _ _)).bv.toNat =
      (Aeneas.Std.Slice.len s).val - (Aeneas.Std.Slice.len t).val := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  rw [Loop.slice_len_val, Loop.slice_len_val]
  have h' : t.val.length ≤ s.val.length := h
  show _ = (2 ^ 64 - t.val.length % 2 ^ 64 + s.val.length % 2 ^ 64) % 2 ^ 64 % 2 ^ 32
  omega

/-- The function cut a character off: the view `r` of its bytes, and the
rest `a` stored at `.obj b o`. `mb` is the caller's memory after the
store, and `M` the memory the function leaves. -/
theorem SplitOrNull.view {m mb M : Mem} {b : Nat} {o : Int} {r a v : Agg}
    {y1 y2 s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hF : UnchangedIn m mb [(.obj b o, 16)]) (hU : Unchanged mb M)
    (hr : IsBstr mb r y1) (hacc : AccessOk mb b o 16 8 true) (hby : bytesAt mb b o 16 = a.bytes)
    (ha : IsBstr m a y2) (hab : SameBlock [v] a) (hov : OtherView (.obj b o) v)
    (hsame : ∀ i, i < m.blocks.size → i ≠ b → mb.blocks[i]? = m.blocks[i]?) :
    UnchangedIn m M [(.obj b o, 16)] ∧ SplitOrNull m M (.obj b o) r y1 y2 s := by
  have hoa : OtherView (.obj b o) a := OtherView.same (fun x hx => by
    obtain rfl : x = v := by simpa using hx
    exact hov) hab
  have hB : BstrIn mb (.obj b o) y2 := ⟨b, o, a, rfl, hacc, hby, ha.other hoa hsame, hoa⟩
  exact ⟨unchangedIn_unchanged hF hU, .inl ⟨hr.still hU, hB.frame (unchanged_frame hU)⟩⟩

/-- The function found no character: `(bstr){0}`, and nothing written. -/
theorem SplitOrNull.null {m M : Mem} {p : Ptr} {r : Agg} {rs : List (Ptr × Nat)}
    {y s : Aeneas.Std.Slice Aeneas.Std.U8} (hU : Unchanged m M) (hsz : r.bytes.size = 16)
    (hp : Agg.get Ptr r 0 = .ok .null) (hl : Agg.get U64 r 8 = .ok 0) (hy : y.val = []) :
    UnchangedIn m M rs ∧ SplitOrNull m M p r y s s :=
  ⟨⟨hU.1, fun i hi => ⟨_, hU.2.1 i hi, rfl, rfl, fun _ _ => rfl⟩, hU.2.2⟩,
    .inr ⟨⟨hsz, hp, hl, hy⟩, hU, rfl⟩⟩

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that cuts the first character off its `bstr` argument: it
returns the character's bytes and stores the rest through a pointer, or
returns `(bstr){0}` where the bytes decode to none. `h` is the argument's
hypothesis and `s` the port's slice, `ho` that the pointer has 16 bytes to
write and `hov` that they are in another block than the argument's bytes;
`hd` is the theorem of the decoder, which leaves the rest in a local, and
`hc` that of the cut. `r` is the port's function. -/
macro "sim_split " h:ident s:ident &" out " ho:ident &" other " hov:ident &" decode " hd:ident
    &" cut " hc:ident &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    have hv_size := ($h).1
    have h_len := ($h).2.choose_spec.2.1
    obtain ⟨ob, oo, rfl, hacc⟩ := id $ho
    sim_unfold
    sim_begin
    sim_lines
    sim_port [$r:ident]
    sim_call $hd
    rintro c M1 ⟨c', t'⟩ hdec ⟨hU, hcc, hok, hneg⟩
    obtain rfl : c' = Equiv.i32 c := hcc
    sim_port []
    sim_if (Equiv.i32_neg_test _)
    · -- No character: `(bstr){0}`.
      obtain ⟨hU', ht⟩ := hneg (of_decide_eq_true hc)
      obtain rfl : $s = t' := ht.symm
      replace hS := hS.call hU'
      sim_port [Equiv.index_to_zero]
      sim_lines
      exact hS.left rfl rfl fun M' hU => Equiv.SplitOrNull.null hU hv_size hv_ptr hv_len
        (by simp [List.slice])
    · -- A character: the rest is stored, and the argument cut where it starts.
      have hnonneg : ¬ Achates.SInt.toInt c < 0 := fun h => hc (decide_eq_true h)
      obtain ⟨hB, hV⟩ := hok (by omega)
      obtain ⟨v', hS, hv', hvb⟩ := hS.call_out_block rfl hU hB hV hview
      have hlen := Equiv.decode_utf8_lt hdec (show 0 ≤ Achates.SInt.toInt c by omega)
      simp only [List.set] at hS
      sim_lines
      obtain ⟨M2, hrun, hS, hacc2, hby2, hsame⟩ := Equiv.St.wrote_store hS rfl $ho hv'.1
      refine Equiv.Sim.step hrun ?_
      have hview2 := Equiv.IsBstr.other hview $hov hsame
      have hv_len := hv'.2.choose_spec.2.1
      sim_lines
      have hle : (Aeneas.Std.Slice.len t').val ≤ (Aeneas.Std.Slice.len $s).val := by
        rw [Equiv.Loop.slice_len_val, Equiv.Loop.slice_len_val]
        exact Nat.le_of_lt hlen
      sim_port [Equiv.Loop.usize_sub _ _ hle]
      sim_call $hc
      · exact Equiv.len_diff_cast (Nat.le_of_lt hlen)
      rintro r M3 y - ⟨hU3, hr, hsb⟩
      replace hS := hS.call hU3
      sim_lines
      exact Equiv.St.left_wrote hS rfl rfl fun M' hF hU' =>
        Equiv.SplitOrNull.view hF hU' (hS.view hr hsb hview2) hacc2 hby2 hv' hvb $hov hsame))

end Equiv
