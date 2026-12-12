import Equiv.Views
/-!
# Where a pointer a function returns lies in its C string argument

The C string version of `TailFrom` (`Equiv/Views.lean`), for a C function
that returns a `const char *` into its C string argument where the port
returns a slice (`path_utils.c`'s `mp_basename`):

* `CTail p s r y`: if `s` is shorter than 2^31 bytes, so that C's `int`
  positions in it are exact, the result `r` points `k` bytes after the
  argument `p`, in its block, and the port's `y` is the string's content
  (its bytes before the first NUL, `cnt`) without its first `k` bytes.
* `StartsAt p r`: the `bstr` value `r` starts at the pointer `p`, what
  `bstr0 (p)` returns. The generator adds it to the theorem of a callee
  that returns a view of its one C string argument, where the caller's
  result is a `CTail`.

At the caller's last leaf the two compose with the `Tail` of the callee
that took the view on (`ctail_of_tail`): the view `bstr0` made starts at
`p` and holds the content (`bstr0_cnt`), and the end of it lies `k` bytes
on.
-/
open Achates
namespace Equiv

/-- Where a pointer lies in a C string argument: if `s` is shorter than
2^31 bytes, `r` points `k` bytes after `p`, in `p`'s block, and `y` is the
content of `s` without its first `k` bytes. -/
def CTail (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Ptr)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  s.length < 2 ^ 31 → ∃ (b : Nat) (o : Int) (k : Nat), p = .obj b o ∧ r = .obj b (o + k) ∧
    y.val = (Loop.cnt s.val).drop k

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
    (ht : Tail t1 y1 t2 y2) : CTail p s q y2 := by
  intro hs
  have hy1 := bstr0_cnt hy
  have hl : y1.length < 2 ^ 31 := by
    have := Loop.cnt_length_le s.val
    simp only [Aeneas.Std.Slice.length, hy1] at hs ⊢
    omega
  obtain ⟨b, o, k, ha, hr, hyk, -⟩ := ht hl
  unfold StartsAt at h1
  rw [h1] at ha
  rw [h2] at hr
  injection ha with ha
  injection hr with hr
  exact ⟨b, o, k, ha, hr, by rw [hyk, hy1]⟩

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

open Lean Elab Tactic Meta in
/-- A callee's result `IsBstr .. ∧ PtrBlock .. ∧ StartsAt ..`: the
`StartsAt` apart as `hstart`, the rest as `hres` for `call_facts`. -/
elab "starts_split" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOf ``Equiv.IsBstr do continue
    let rest := (ty.getArg! 1).consumeMData
    unless rest.isAppOfArity ``And 2 && (rest.getArg! 1).isAppOf ``Equiv.StartsAt do continue
    let a := ty.getArg! 0
    let b := rest.getArg! 0
    let c := rest.getArg! 1
    let h := d.toExpr
    let pr := mkApp3 (mkConst ``And.right) a rest h
    let pab := mkApp4 (mkConst ``And.intro) a b (mkApp3 (mkConst ``And.left) a rest h)
      (mkApp3 (mkConst ``And.left) b c pr)
    let (_, g) ← (← getMainGoal).assertHypotheses
      #[{ userName := `hres, type := mkAnd a b, value := pab },
        { userName := `hstart, type := c, value := mkApp3 (mkConst ``And.right) b c pr }]
    replaceMainGoal [← g.clear d.fvarId]
    return
  throwError "starts_split: no result that says where its view starts"

/-- `call_facts` of a result that also says where its view starts. -/
macro_rules | `(tactic| call_facts) => `(tactic| (starts_split; call_facts))

open Lean Elab Tactic Meta in
/-- The start of a `bstr` value a callee returned (`IsBstr m t y` in the
context), where the run reads it (`Agg.get Ptr t 0`): the pointer the
`IsBstr` names. -/
elab "bstr_start" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := tgt.find? fun e => e.isAppOfArity ``Achates.Agg.get 4 &&
      (e.getArg! 0).isConstOf ``Achates.Ptr && (e.getArg! 2).isFVar
    | throwError "bstr_start: the run reads no start of a `bstr` value"
  let t := e.getArg! 2
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.IsBstr 3 && ty.getArg! 1 == t do continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| (
      obtain ⟨_, hstartp, -⟩ := ($h).2
      rw [hstartp])))
    return
  throwError "bstr_start: no `IsBstr` of the value whose start the run reads"

/-- A step of the run of calls where this module is imported: the start of
a `bstr` value a callee returned (`bstr_start`). -/
macro_rules | `(tactic| sym_step_loop) => `(tactic| bstr_start)

open Lean Elab Tactic Meta in
/-- Succeeds when the goal says where a pointer lies in a C string
(`CTail`). -/
elab "ctail_goal" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.CTail)).isSome do
    throwError "ctail_goal: the goal has no `CTail`"

/-- `call_leaf` for a theorem whose result is a pointer into its C string
argument: the start of the view a callee took on from the view `bstr0`
made of the argument (`ctail_of_tail`). A function with no locals
(`mp_basename`) has its `Unchanged` from the callees' composed. -/
macro_rules | `(tactic| call_leaf) => `(tactic| (
    ctail_goal
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
    refine Equiv.and_of_left ?u ?b
    case u =>
      first
        | assumption
        | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
        | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
        | pop_frame
    case b =>
      intro hUf
      exact Equiv.ctail_of_tail (by assumption) (by assumption) (by assumption) (by assumption)))
