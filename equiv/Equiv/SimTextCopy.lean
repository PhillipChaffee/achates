import Equiv.SimText
import Equiv.SimCStr
import Equiv.Regrow
import Equiv.Printf

/-!
# A new C string rewritten in place

`mp_url_unescape (talloc_ctx, url)` copies its argument to talloc memory
and gives the copy to the function that rewrites a C string in place
(`Equiv/SimText.lean`), whose theorem says that it wrote the copy's bytes
alone. So the caller's memory grew by one allocation (`Grown.rewritten`).
-/

namespace Equiv
open Achates

/-- A block a function made under `ctx`, written since by a callee that
rewrites it in place, is still all that the memory grew by. -/
theorem Grown.rewritten {m M M' : Mem} {ctx : Ptr} {b n : Nat} {o : Int} (h : Grown m M ctx)
    (hU : UnchangedIn M M' [(.obj b o, n)]) (hb : m.blocks.size ≤ b) : Grown m M' ctx := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨u1, u2, u3⟩ := hU
  refine ⟨by omega, fun i hi => ?_, fun i hi hk hl => ?_⟩
  · have hi' : i < M.blocks.size := by omega
    have hg : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi'
    rw [← h2 i hi, hg]
    refine unchangedIn_get ⟨u1, u2, u3⟩ hg fun r hr j => ?_
    obtain rfl : r = _ := by simpa using hr
    exact Or.inl (by omega)
  · by_cases hi' : i < M.blocks.size
    · obtain ⟨blk', hb', he, -, -⟩ := u2 i hi'
      obtain rfl : blk' = M'.blocks[i] :=
        Option.some.inj (hb'.symm.trans (Array.getElem?_eq_getElem hi))
      have h4 := h3 i hi' hk
      rw [← he] at h4
      exact h4 hl
    · rw [u3 i hi (by omega)] at hl
      cases hl

/-- `talloc_strdup` of a C string argument: a copy of its content. -/
theorem strdup_new {m : Mem} {ctx p : Ptr} {s c : Aeneas.Std.Slice Aeneas.Std.U8}
    (hc : TallocParent m ctx) (h : IsCStr m p s) (hs : s.length < allocBound)
    (hv : c.val = Loop.cnt s.val) :
    ∃ M, (Talloc.ta_xstrdup ctx p).run m = .ok (.obj m.blocks.size 0, M) ∧ Grown m M ctx ∧
      IsCStr M (.obj m.blocks.size 0) c := by
  obtain ⟨b, o, rfl⟩ := region_obj h
  obtain ⟨y, hy, hyv⟩ := bstr0_ok s
  obtain rfl : y = c := Aeneas.Std.Slice.ext _ _ (hyv.trans hv.symm)
  have hnz : ∀ x ∈ y.val, x ≠ 0#u8 := by
    intro x hx h0
    rw [hyv] at hx
    exact Loop.cnt_nz s.val x hx (by rw [h0]; exact Loop.toU8_zero)
  have hl : y.val.length < allocBound := by
    rw [hyv]
    exact Nat.lt_of_le_of_lt (Loop.cnt_length_le _) hs
  refine ⟨_, Regrow.run_ta_xstrdup hc (h.content hy) hnz hl, ?_, Regrow.region_new _ _ _ rfl rfl⟩
  exact grown_of_fra (k := 1) (fra_push_owned (fra_refl _ _) _ rfl rfl) rfl

theorem vec_deref (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Aeneas.Std.alloc.vec.Vec.deref v = v.slice := by
  apply Aeneas.Std.Slice.ext
  rw [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  rfl

theorem vec_deref_mk (y : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.alloc.vec.Vec.deref { slice := y } = y := by
  apply Aeneas.Std.Slice.ext
  rw [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  rfl

end Equiv

/-! ## The scripts -/

open Lean in
set_option hygiene false in
/-- A copy of a C string argument, given to a function that rewrites a C
string in place, whose theorem is `hi`. `h` is the argument's hypothesis,
`s` the port's slice, `hl` that it is short enough to copy, `hp` that of
the talloc parent, and `r` the port's function; `cstr`, `len` and `cut`
are the port's content of a C string, its `strlen`, and its vector of the
bytes before an index. -/
macro "sim_text_copied " h:ident s:ident &" short " hl:ident &" parent " hp:ident
    &" rewrite " hi:ident &" port " r:ident &" content " cstr:ident &" length " len:ident
    &" cut " cut:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    obtain ⟨c, hc, hcv⟩ := Equiv.bstr0_ok $s
    have hc' : $cstr $s = .ok c := by
      rw [show @$cstr = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
      exact hc
    have hlen : ∀ s, $len s = _ := fun s =>
      (show $len s = rmpv_misc.clib.strlen_loop s 0#usize by with_unfolding_all rfl).trans (Equiv.Loop.strlen_loop_cnt s)
    sim_unfold
    sim_norm
    refine Equiv.Sim.step_ex (Equiv.strdup_new $hp $h $hl hcv) (fun M hM => ?_)
    sim_port [$r:ident, hc', Equiv.to_vec_u8, Aeneas.Std.alloc.vec.Vec.deref_mut]
    sim_norm
    refine Equiv.Sim.call_eq ($hi _ _ _ hM.2) (by sim_fuel_mono) rfl ?_
    rintro _ M' y - ⟨hU, hy⟩
    obtain ⟨c2, hc2, hcv2⟩ := Equiv.bstr0_ok y
    have hcut := hc2
    simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, Equiv.strlen_cnt, Aeneas.Std.bind_ok] at hcut
    sim_port [hlen, $cut:ident, Equiv.vec_deref_mk, hcut, Equiv.to_vec_u8]
    sim_norm
    exact Equiv.Sim.leaf ⟨_, rfl, hM.1.rewritten hU (Nat.le_refl _), hy.content hc2⟩))
