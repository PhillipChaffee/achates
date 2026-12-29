import Equiv.Locals

/-! # C string arguments a function hands to the outside world

The struct tier's steps for a function whose arguments are C strings it
hands to a callee of the outside world, with a local of its own
(`mp_path_exists`: `struct stat st; stat (path, &st)`). `Equiv/Locals.lean`
gives the steps of the local (`local_room`, `local_carry`, `local_post`)
and `host_call` the call; these steps add what a C string argument needs:

* `isCStr_world`: the struct tier's first `simp` takes each `IsCStr`
  hypothesis apart with it (the generator puts it in the theorem's list):
  the bytes with their NUL, a pointer that is not NULL, and the port's
  `cstr` of the bytes, the content `c` before the first NUL, which the
  memory also holds as a C string, with no NUL byte in it. The port's
  `cstr` stays folded, so that the hypothesis rewrites the port's call;
* `local_cstr`: the C string `c` in the memory of the call, past the
  locals the function pushed and wrote since (`region_kept`), as the
  contract asks for it (`IsCStr`);
* `local_unwrap`: the goal without the annotations a step left around it,
  so that `local_assoc` reads the C side's shape;
* `local_map`: a call whose answer the C side maps before the rest
  (`return stat (..) == 0`), as a call and then the rest;
* `local_iff`: the world's truth value that says the C side's answer is 0
  (`stat`'s `y.1.1 = true ↔ r = 0`), put for the test of the answer's
  bits, where the goal compares it with what the C side returns;
* `local_unchanged`: the memory at the end is the caller's (`Unchanged`),
  through the locals pushed, handed to a callee that writes only in them,
  and ended. -/

namespace Equiv
open Achates

/-- A C string argument a function hands to the outside world, taken
apart: the bytes are held with their NUL, the pointer is not NULL, and the
port's `cstr` of them is their content `c` before the first NUL, which the
memory also holds as a C string and which has no NUL byte. -/
theorem isCStr_world {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} :
    IsCStr m p s ↔ Region m p (s.val ++ [⟨0⟩]) ∧ p ≠ .null ∧
      ∃ c : Aeneas.Std.Slice Aeneas.Std.U8, rmpv_misc.clib.cstr s = .ok c ∧
        Region m p (c.val ++ [⟨0⟩]) ∧ ∀ x ∈ c.val, x ≠ ⟨0⟩ := by
  constructor
  · intro h
    obtain ⟨b, o, c, h_obj, h_len, h_cut, -, -, -, h_nul⟩ := IsCStr.elim h
    subst h_obj
    refine ⟨h, by simp, c, ?_, h_nul.1, fun x hx hx0 => h_nul.2 x hx (by subst hx0; rfl)⟩
    simp only [rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, h_len, Aeneas.Std.bind_ok, h_cut]
  · exact fun h => h.1

/-- A map over a step, then the rest: the step, then the rest of the
mapped value. -/
theorem except_map_bind_left {α β γ : Type} (f : α → β) (x : Except Err α)
    (K : β → Except Err γ) : (f <$> x) >>= K = x >>= fun a => K (f a) := by
  cases x <;> rfl

/-- An `int` is 0 exactly where its bits are. -/
theorem sint_eq_zero_iff {w : Nat} (a : SInt w) : a = 0 ↔ a.bv = 0#w := by
  constructor
  · rintro rfl
    simp only [OfNat.ofNat, SInt.ofInt, BitVec.ofInt_ofNat]
    rfl
  · intro h
    exact sint_eq_of_bv (n := 0) (by rw [h])

/-- A world's truth value that says the C side's answer is 0: the test of
the answer's bits. -/
theorem eq_decide_of_iff {w : Nat} {b : Bool} {a : SInt w} (h : b = true ↔ a = 0) :
    b = decide (a.bv = 0#w) := by
  rw [sint_eq_zero_iff] at h
  cases b <;> simp_all

/-- The memory at the end is the caller's, through the blocks the function
made, handed to a callee that writes only in them, and ended. -/
theorem unchanged_of_except {m m' : Mem} (h : UnchangedExcept m m' [] []) : Unchanged m m' := by
  obtain ⟨hs, hk, hd, -⟩ := h
  refine ⟨hs, fun i hi => ?_, fun i hi hi' => hd i hi hi' List.not_mem_nil⟩
  obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
  rw [hb']
  have hdata : blk'.data = m.blocks[i].data :=
    Array.ext_getElem? fun j => hj j (fun r hr => absurd hr List.not_mem_nil)
  rw [← he, ← hdata]

end Equiv

namespace Equiv.CStrWorld
open Lean Elab Tactic Meta

/-- The slice `c` of a region's bytes `c.val ++ [⟨0⟩]`. -/
def contentOf? (bs : Expr) : Option Expr :=
  if bs.isAppOfArity ``HAppend.hAppend 6 then
    let l := bs.getArg! 4
    if l.isAppOfArity ``Aeneas.Std.Slice.val 2 || l.isAppOfArity ``Subtype.val 3 then
      some l.appArg!
    else none
  else none

/-- A C string of the caller's memory handed to the goal's next call of a
callee left a parameter, in the memory of the call: past the function's
locals pushed and written since (`region_kept`), stated as the contract
asks it (`IsCStr`). -/
elab "local_cstr" : tactic => withMainContext do
  let g ← getMainGoal
  let some e := Equiv.Host.extCall? (← instantiateMVars (← g.getType))
    | throwError "local_cstr: no call at a known memory"
  let mem := e.getArg! 4
  let m := Equiv.Locals.baseMem mem
  if m == mem then throwError "local_cstr: no local"
  let args := (e.getArg! 3).getAppArgs
  let mut g := g
  let mut added := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Region 3 && ty.getArg! 0 == m && args.contains (ty.getArg! 1) do
      continue
    let some c := contentOf? (ty.getArg! 2) | continue
    let t := mkApp3 (mkConst ``Equiv.IsCStr) mem (ty.getArg! 1) c
    if (← Equiv.Host.hypOf? t).isSome then continue
    let mv ← mkFreshExprMVar (mkApp2 (mkConst ``Equiv.Kept) m mem)
    let ok ← try
        pure (← Tactic.run mv.mvarId! (evalTactic (← `(tactic| (
          repeat (first | refine Equiv.kept_wr_new ?_ (by omega) _ _ | refine Equiv.kept_push ?_ _)
          exact Equiv.kept_refl _))))).isEmpty
      catch _ => pure false
    unless ok do continue
    let pf ← mkAppM ``Equiv.region_kept #[← instantiateMVars mv, d.toExpr]
    let (_, g') ← (← g.assert `hcstr t pf).intro1P
    g := g'
    added := true
  unless added do throwError "local_cstr: nothing to add"
  replaceMainGoal [g]

/-- The goal at a call of a callee left a parameter, without the
annotations a step left around it, so that the steps that read the C side
by its shape (`local_assoc`) see it. -/
elab "local_unwrap" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isMData do throwError "local_unwrap: nothing to unwrap"
  if (Equiv.Host.extCall? t).isNone then throwError "local_unwrap: no call"
  replaceMainGoal [← g.replaceTargetDefEq t.consumeMData]

/-- A call of a callee left a parameter whose answer the C side maps
before the rest (`(fun p => ..) <$> call >>= ..`, a `return` of a test of
the answer): the call, then the rest of the mapped answer, where
`host_call` takes it. -/
elab "local_map" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "local_map: no agreement"
  let c := (t.getArg! 3).consumeMData
  unless c.isAppOfArity ``Bind.bind 6 do throwError "local_map: no bind"
  let inner := c.getArg! 4
  unless inner.isAppOfArity ``Functor.map 6 && Equiv.Locals.isExtCall (inner.getArg! 5) do
    throwError "local_map: no call under a map"
  evalTactic (← `(tactic| rw [Equiv.except_map_bind_left]))

/-- The world's truth value that says the C side's answer is 0 (`b = true
↔ a = 0`, a contract's fact), in a goal that compares it with what the C
side returns: put for the test of the answer's bits, which the C side's
own test meets. -/
elab "local_iff" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (l, _) := ty.iff? | continue
    let some (_, b, t) := l.eq? | continue
    unless b.isFVar && t.isConstOf ``Bool.true && target.containsFVar b.fvarId! do continue
    let some pf ← observing? (mkAppM ``Equiv.eq_decide_of_iff #[d.toExpr]) | continue
    let g ← getMainGoal
    let (_, g) ← (← g.assert `hdec (← inferType pf) pf).intro1P
    let g ← g.clear d.fvarId
    replaceMainGoal [g]
    evalTactic (← `(tactic| subst $(mkIdent `hdec):ident))
    return
  throwError "local_iff: no truth value of an answer"

end Equiv.CStrWorld

/-- The memory at the end is the caller's: through the blocks the function
made, handed to a callee that writes only in them, and ended. -/
macro "local_unchanged" : tactic => `(tactic| (
  refine Equiv.unchanged_of_except ?_
  repeat (first
    | refine Equiv.except_kill ?_
    | refine Equiv.except_wr_new ?_ (by omega)
    | refine Equiv.except_push _ ?_
    | refine Equiv.except_call ?_ (by assumption) (by simp))
  exact Equiv.except_refl _ _))

macro_rules | `(tactic| struct_step) => `(tactic| local_cstr)
macro_rules | `(tactic| struct_step) => `(tactic| local_unwrap)
macro_rules | `(tactic| struct_step) => `(tactic| local_map)
macro_rules | `(tactic| struct_close) => `(tactic| local_iff)
macro_rules | `(tactic| struct_close) => `(tactic| local_unchanged)
