import CommonEquiv.CodecsAdd
import Equiv.SimNames
import Equiv.InRange

/-!
# The port's side of a list of decoders
-/

open Achates Equiv.Tags Equiv.CommonTags
open Aeneas.Std (Result Usize)
open Aeneas.Std (alloc.vec.Vec.push)
set_option linter.unusedVariables false
namespace Equiv.CommonCodecs

abbrev Vector := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- The port's entry pushed. -/
theorem add_eq {v : Decoders} {c d w1 w2 : Text} {x : Option Text} {y1 y2 : Vector} {y3 : Option Vector}
    (h1 : rmpv_common.rmpv_misc.bstr.bstr0 c = .ok w1) (h2 : rmpv_common.rmpv_misc.bstr.bstrdup0 w1 = .ok y1)
    (h3 : rmpv_common.rmpv_misc.bstr.bstr0 d = .ok w2) (h4 : rmpv_common.rmpv_misc.bstr.bstrdup0 w2 = .ok y2)
    (h5 : (match x with
        | none => Result.ok none
        | some d => do
          let s2 ← rmpv_common.rmpv_misc.bstr.bstr0 d
          let v2 ← rmpv_common.rmpv_misc.bstr.bstrdup0 s2
          Result.ok (some v2)) = .ok y3) (hl : v.entries.val.length < allocBound) :
    ∃ v', rmpv_common.codecs.mp_add_decoder v c d x = .ok v' ∧
      v'.entries.val = v.entries.val ++ [{ codec := y1, decoder := y2, desc := y3 }] := by
  unfold allocBound at hl
  obtain ⟨z, hz, hz'⟩ := fill_push v.entries ({ codec := y1, decoder := y2, desc := y3 } : Entry) (by omega)
  refine ⟨{ entries := z }, ?_, hz'⟩
  unfold rmpv_common.codecs.mp_add_decoder
  exact (port_step h1).trans ((port_step h2).trans ((port_step h3).trans ((port_step h4).trans
    ((port_step h5).trans ((port_step hz).trans rfl)))))

/-- An entry goes in, or nothing. -/
theorem add_len {v y : Decoders} {c d : Text} {x : Option Text} (h : rmpv_common.codecs.mp_add_decoder v c d x = .ok y) :
    y.entries.val.length ≤ v.entries.val.length + 1 := by
  unfold rmpv_common.codecs.mp_add_decoder at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact (push_len hz).le

/-- The description handed on as a slice of all its bytes. -/
theorem desc_eq (o : Option Vector) {β : Type} (k : Option Text → Result β) :
    (do
      let desc ← match o with
        | none => Result.ok none
        | some d => do
          let s ← Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexRangeFullSlice Aeneas.Std.U8) d ()
          Result.ok (some s)
      k desc) = k (o.map view) := by
  cases o with
  | none => exact port_ok _ _
  | some d => exact port_step (a := some (view d)) (port_step (f := fun s => Result.ok (some s)) (a := view d)
      (congrArg Result.ok (Aeneas.Std.Slice.ext _ _ (Aeneas.Std.Slice.from_val _ _).symm)))

/-- `add_new` with an entry and no codec to compare. -/
theorem new_any (v : Decoders) (e : Entry) : rmpv_common.codecs.add_new v (some e) none =
    rmpv_common.codecs.mp_add_decoder v (view e.codec) (view e.decoder) (e.desc.map view) := by
  unfold rmpv_common.codecs.add_new
  exact (port_ok _ _).trans (desc_eq e.desc _)

/-- The same with a codec, by what `strcmp` says of the two. -/
theorem new_some (v : Decoders) (e : Entry) (c : Text) {y : Aeneas.Std.I32}
    (h : rmpv_misc.clib.strcmp (view e.codec) c = .ok y) : rmpv_common.codecs.add_new v (some e) (some c) =
    if y = 0#i32 then rmpv_common.codecs.mp_add_decoder v (view e.codec) (view e.decoder) (e.desc.map view) else .ok v := by
  have h : rmpv_common.rmpv_misc.clib.strcmp (view e.codec) c = .ok y :=
    (show @rmpv_common.rmpv_misc.clib.strcmp = @rmpv_misc.clib.strcmp by with_unfolding_all rfl) ▸ h
  unfold rmpv_common.codecs.add_new
  refine (port_assoc _ _ _).trans ((port_step h).trans ((port_ok _ _).trans ?_))
  by_cases hy : y = 0#i32
  · subst hy
    rw [ite_eq_left rfl]
    exact desc_eq e.desc _
  · rw [ite_eq_right hy]
    simp [hy]

section
variable {v a : Decoders} {n : Usize}

/-- A round of `mp_append_decoders`. -/
theorem append_round (hn : n.val < a.entries.val.length) (hs : a.entries.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ rmpv_common.codecs.mp_append_decoders_loop v a n =
      (rmpv_common.codecs.add_new v (some (a.entries.val[n.val]'hn)) none >>= fun v1 =>
        rmpv_common.codecs.mp_append_decoders_loop v1 a n1) := by
  obtain ⟨n1, h1, h2⟩ := IcyPort.usize_add (x := n) (y := 1#usize) (by unfold allocBound at hs; scalar_tac)
  refine ⟨n1, h2, ?_⟩
  have hlt : n < Aeneas.Std.alloc.vec.Vec.len a.entries := by scalar_tac
  rw [rmpv_common.codecs.mp_append_decoders_loop.eq_def, ite_eq_left hlt, Tree.vec_index_ok a.entries n hn, h1]
  exact (port_ok _ _).trans (congrArg (Bind.bind _) (funext fun c => port_ok _ _))

theorem append_last (hn : n.val = a.entries.val.length) : rmpv_common.codecs.mp_append_decoders_loop v a n = .ok v := by
  rw [rmpv_common.codecs.mp_append_decoders_loop.eq_def, ite_eq_right (by scalar_tac)]

/-- The test of the loop over the other list. -/
theorem last_test {n0 k : I32} (hk : SInt.toInt k = (a.entries.val.length : Int)) (hn : SInt.toInt n0 = (n.val : Int)) :
    (!decide (n0 < k)) = true ↔ ¬ n.val < a.entries.val.length := by
  have : (n0 < k) ↔ n.val < a.entries.val.length := by
    show SInt.toInt n0 < SInt.toInt k ↔ _
    rw [hn, hk]
    omega
  simp [this]
end

end Equiv.CommonCodecs
