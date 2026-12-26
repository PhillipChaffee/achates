import Equiv.SimGrown

/-!
# Functions called with NULL for an out-pointer

A callee's theorem has its out-pointer hold a `bstr` it may write; a caller
that passes NULL needs the theorem at NULL, and there the function hands
its own callee a local in the pointer's place.
-/

namespace Equiv
open Achates

section
variable {W : Mem → Prop} {m M M' : Mem} {k i j : Nat} {fr : List Slot} [Quiet W m]

/-- A callee that wrote nothing but one region and the local `b`: the write
to the local, then a callee that wrote nothing but the region. -/
theorem unchangedIn_of_pair {b : Nat} {r : Ptr × Nat} (hlt : b < M.blocks.size) {sz : Nat}
    (hsz : M.blocks[b].data.size = sz) (hU : UnchangedIn M M' [r, (.obj b 0, sz)]) :
    ∃ blk', { blk' with data := M.blocks[b].data } = M.blocks[b] ∧ blk'.data.size = sz ∧
      UnchangedIn { M with blocks := M.blocks.modify b fun _ => blk' } M' [r] := by
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨blk', hb', he, hs, -⟩ := h2 b hlt
  refine ⟨blk', he, hs.trans hsz, by simpa only [Array.size_modify] using h1,
    fun i hi => ?_, fun i hi hk => h3 i hi (by simpa only [Array.size_modify] using hk)⟩
  have hi' : i < M.blocks.size := by simpa only [Array.size_modify] using hi
  by_cases h : b = i
  · subst h
    refine ⟨blk', hb', ?_, ?_, fun _ _ => ?_⟩ <;> simp only [Array.getElem_modify, if_true]
  · obtain ⟨blk, hb, he, hz, hd⟩ := h2 i hi'
    refine ⟨blk, hb, ?_, ?_, fun q hq => ?_⟩ <;>
      simp only [Array.getElem_modify, if_neg h]
    · exact he
    · exact hz
    · refine hd q fun r' hr' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hq _ (List.mem_singleton.mpr rfl)
      · exact Or.inl (Ne.symm h)

/-- `St.call_out`, for a callee that wrote a second local besides, whose
bytes the function does not read again. -/
theorem St.call_out_pair {Q Q' : Array MByte → Prop} {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St W k fr M) (hi : fr[i]? = some (slotS 16 8 Q')) (hj : fr[j]? = some (slotS 16 8 Q))
    (hij : i ≠ j) (hU : UnchangedIn M M' [(.obj (k + j) 0, 16), (.obj (k + i) 0, 16)])
    (hB : BstrIn M' (.obj (k + j) 0) y) (hV : SlotView M' (.obj (k + j) 0) [a])
    (ha : IsBstr m a s) :
    ∃ v, St W k ((fr.set i (rawS 16 8)).set j (aggS v)) M' ∧ IsBstr m v y := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hi
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', he, hsz', hU'⟩ := unchangedIn_of_pair hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  have hS1 := hS.update hi (s' := rawS 16 8) (f := fun _ => blk')
    (fun b0 h0 => by cases hb.symm.trans h0; exact he) fun _ _ =>
    ⟨(congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
      (congrArg Block.align he).trans hal, hsz', trivial⟩
  exact hS1.call_out (by rw [List.getElem?_set_ne hij]; exact hj) hU' hB hV ha

theorem index_to_zero_val (s : Aeneas.Std.Slice Aeneas.Std.U8) {h} :
    (Aeneas.Std.Slice.from (s.val.slice 0 0) h).val = [] := by simp [List.slice]

/-- A C string of the caller's memory is not in a local. -/
theorem IsCStr.null_other_local {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) :
    OtherBlock (.obj (m.blocks.size + j) 0) p := by
  obtain ⟨b, o, blk, rfl, hb, -⟩ := h
  intro b1 o1 b2 o2 h1 h2
  cases h1
  cases h2
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

end

open Lean in
set_option hygiene false in
/-- A `bstr` split in two by a callee, unless another callee says that it
is not to be: the second part goes to an out-pointer that is NULL here, so
to a local. `h` is the hypothesis of the `bstr` `v`, `s` the port's slice,
`hl` that its length is an `int`, and `hst` that of the static objects.
`test` and `cut` are the callees' theorems, `r` the port's function. -/
macro "sim_split_null " h:ident v:ident s:ident &" short " hl:ident &" statics " hst:ident
    &" test " test:ident &" cut " cut:ident &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hsz := And.left $h
    sim_unfold
    sim_begin
    sim_steps
    sim_port [$r:ident]
    refine Equiv.Sim.call ($test _ (hS.statics $hst) _ _ (hS.bstr $h)) (by sim_fuel_mono) ?_
    rintro t M y - ⟨hU, rfl⟩
    replace hS := hS.call hU
    sim_steps
    · have hy : y = false := by simpa using hc
      simp only [hy, Bool.false_eq_true, if_false, Equiv.index_to_zero, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
      exact hS.left rfl rfl fun _ hU => ⟨hU, Or.inr ⟨hv_size, hv_ptr, hv_len, Equiv.index_to_zero_val _⟩⟩
    · have hy : y = true := by simpa using hc
      simp only [hy, if_true]
      sim_norm
      refine Equiv.Sim.call ($cut _ _ _ (hS.bstr $h) _ _ (hS.cstr (by assumption)) _ (hS.bstrSlot (j := 1) rfl) _ (hS.bstrSlot (j := 3) rfl)
        (Equiv.IsBstr.other_local $h) (Equiv.IsCStr.null_other_local (by assumption)) (Or.inl (by omega)) (Equiv.IsBstr.other_local $h) (Equiv.IsCStr.null_other_local (by assumption)) $hl) (by sim_fuel_mono) ?_
      rintro r M1 ⟨b, l, u⟩ - ⟨hU, -, hB, hV, -⟩
      obtain ⟨v, hS, hv⟩ := hS.call_out_pair (i := 3) (j := 1) rfl rfl (by decide) hU hB hV $h
      replace hS : Equiv.St (Equiv.Still m 4) m.blocks.size [Equiv.aggS $v, Equiv.aggS v, Equiv.rawS 16 8, Equiv.rawS 16 8] M1 := hS
      sim_steps
      exact hS.left rfl rfl fun _ hU => ⟨hU, Or.inl (hv.still hU)⟩))

end Equiv
