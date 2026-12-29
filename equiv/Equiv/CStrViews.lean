import Equiv.Views
/-!
# Where a pointer a function returns lies in its C string argument

The C string version of `TailFrom` (`Equiv/Views.lean`), for a C function
that returns a `const char *` into its C string argument where the port
returns a slice (`path_utils.c`'s `mp_basename`):

* `CTail p s r y`: if `s` is shorter than 2^31 bytes, so that C's `int`
  positions in it are exact, the result `r` points `k` bytes after the
  argument `p`, inside the string or at its end, and the port's `y` is
  the string's content (its bytes before the first NUL, `cnt`) without
  its first `k` bytes. A caller that measures `r - p` gets `k`, which `y`
  alone does not give where it is empty.
* `TailIn a s r y`: the same for a view `r` of a `bstr` argument `a`
  (`mp_basename_bstr`): `Tail` with `k` at most the argument's length.
  `Tail` itself does not say so, because `bstr_splice` does not clamp its
  start.
* `StartsAt p r`: the `bstr` value `r` starts at the pointer `p`, what
  `bstr0 (p)` returns. The generator adds it to the theorem of a callee
  that returns a view of its one C string argument, where the caller's
  result is a `CTail`.

In the caller's proof (`Equiv/SimCStr.lean`) the two compose with the
`TailIn` of the callee that took the view on (`ctail_of_tail`): the view
`bstr0` made starts at `p` and holds the content (`bstr0_cnt`), and the
end of it lies `k` bytes on.
-/
open Achates
namespace Equiv

/-- Where a pointer lies in a C string argument: if `s` is shorter than
2^31 bytes, `r` points `k` bytes after `p`, in `p`'s block and at most at
the string's NUL, and `y` is the content of `s` without its first `k`
bytes. -/
def CTail (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Ptr)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  s.length < 2 ^ 31 → ∃ (b : Nat) (o : Int) (k : Nat), p = .obj b o ∧ r = .obj b (o + k) ∧
    y.val = (Loop.cnt s.val).drop k ∧ k ≤ (Loop.cnt s.val).length

/-- Where a view lies in its `bstr` argument, inside it or at its end:
`Tail` with `k` at most the length of `s`. -/
def TailIn (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  s.length < 2 ^ 31 → ∃ (b : Nat) (o : Int) (k : Nat), Agg.get Ptr a 0 = .ok (.obj b o) ∧
    Agg.get Ptr r 0 = .ok (.obj b (o + k)) ∧ y.val = s.val.drop k ∧ k ≤ s.val.length

/-- The `bstr` value `r` starts at the pointer `p`. -/
def StartsAt (p : Ptr) (r : Agg) : Prop := Agg.get Ptr r 0 = .ok p

/-- The port's `strlen` at a slice: the length of its content. This is
`CStrBack`'s `strlen_loop_cnt`, which this module does not import: the
steps that module adds would take part in the runs of every theorem that
imports this one, and they break `bstrrchr`'s. -/
theorem strlen_cnt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_misc.clib.strlen_loop s 0#usize =
      .ok (Aeneas.Std.UScalar.ofNatCore (Loop.cnt s.val).length
        (Nat.lt_of_le_of_lt (Loop.cnt_length_le s.val) (Loop.length_lt_usize s))) := by
  refine Equiv.strlen_loop_ok s (Loop.cnt s.val) (s.val.dropWhile (fun x => x != 0#u8))
    (Loop.cnt_split s.val) ?hc ?hr _ (Aeneas.Std.UScalar.ofNatCore_val_eq _)
    (Loop.cnt s.val).length 0#usize (by simp)
  case hc =>
    intro x hx h0
    exact Loop.cnt_nz s.val x hx (by rw [h0]; exact Loop.toU8_zero)
  case hr =>
    intro hne
    have := List.head_dropWhile_not (fun x => x != 0#u8) hne
    simpa using this

/-- The port's `bstr0`: the bytes before the first NUL. -/
theorem bstr0_cnt {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : rmpv_misc.bstr.bstr0 s = .ok y) :
    y.val = Loop.cnt s.val := by
  simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen,
    strlen_cnt, Aeneas.Std.bind_ok, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  have hle : (Loop.cnt s.val).length ≤ s.val.length := Loop.cnt_length_le s.val
  rw [if_pos (by rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; exact hle)] at h
  simp only [Aeneas.Std.Result.ok.injEq] at h
  rw [← h, Aeneas.Std.Slice.from_val, Aeneas.Std.UScalar.ofNatCore_val_eq]
  simp only [List.slice, List.drop_zero, Nat.sub_zero]
  have hs := Loop.cnt_split s.val
  generalize Loop.cnt s.val = c at hs ⊢
  rw [hs]
  simp

/-- The pointer a caller returns, read from the start of the view a callee
took on from the view `bstr0` made of the caller's C string argument. -/
theorem ctail_of_tail {p q : Ptr} {s y1 y2 : Aeneas.Std.Slice Aeneas.Std.U8} {t1 t2 : Agg}
    (h1 : StartsAt p t1) (h2 : Agg.get Ptr t2 0 = .ok q) (hy : rmpv_misc.bstr.bstr0 s = .ok y1)
    (ht : TailIn t1 y1 t2 y2) : CTail p s q y2 := by
  intro hs
  have hy1 := bstr0_cnt hy
  have hl : y1.length < 2 ^ 31 := by
    have := Loop.cnt_length_le s.val
    simp only [Aeneas.Std.Slice.length, hy1] at hs ⊢
    omega
  obtain ⟨b, o, k, ha, hr, hyk, hk⟩ := ht hl
  unfold StartsAt at h1
  rw [h1] at ha
  rw [h2] at hr
  injection ha with ha
  injection hr with hr
  exact ⟨b, o, k, ha, hr, by rw [hyk, hy1], by rwa [hy1] at hk⟩

/-- The last two of four facts apart from the first two. -/
theorem and_last22 {a b c d : Prop} (h : a ∧ b) (hc : c) (hd : d) : a ∧ b ∧ c ∧ d :=
  ⟨h.1, h.2, hc, hd⟩

end Equiv

open Lean Elab Tactic Meta in
/-- Succeeds when the goal says where a view starts (`StartsAt`). -/
elab "starts_goal" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.StartsAt)).isSome do
    throwError "starts_goal: the goal has no `StartsAt`"

/-- `StartsAt`: the C side built the result's pointer member from the
pointer argument. -/
macro "starts_at" : tactic => `(tactic| (
    unfold Equiv.StartsAt
    first
      | (with_reducible exact Equiv.get_ptr_app _ _ _)
      | (with_reducible refine Equiv.get_ptr_lit ?_ _ _ _
         first | (simp only [Equiv.size_write, Array.size_replicate]; done) | assumption)))

/-- A leaf of a theorem stated for use as a step of a caller, whose result
starts at its C string argument (`PtrBlock` and `StartsAt`). -/
macro_rules
  | `(tactic| leaf_any) => `(tactic| (
      starts_goal
      simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
        Equiv.drop_val, Equiv.subslice_val]
      refine Equiv.and_last22 ?_ ?blk ?st
      case blk => ptr_block
      case st => starts_at
      first | leaf_same_core | leaf_view_core))
