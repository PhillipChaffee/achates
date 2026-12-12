import Equiv.Views
import Equiv.NullBstr

open Achates
namespace Equiv

open Aeneas.Std in
/-- The port's count-down search (`memrchr_loop`) finds a position below
the count it starts from. -/
theorem memrchr_loop_lt (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    ∀ (i p : Aeneas.Std.Usize), rmpv_misc.clib.memrchr_loop s c i = .ok (some p) → p.val < i.val := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro p hp
    rw [rmpv_misc.clib.memrchr_loop.eq_1] at hp
    split at hp
    · obtain ⟨i1, hi1, hp⟩ := bind_eq_ok hp
      have hv : i1.val + 1 = i.val := by
        have h' := Aeneas.Std.UScalar.sub_equiv i 1#usize
        rw [hi1, Result.match.ok] at h'
        have : (1#usize : Usize).val = 1 := rfl
        omega
      obtain ⟨i2, -, hp⟩ := bind_eq_ok hp
      split at hp
      · simp only [Aeneas.Std.Result.ok.injEq, Option.some.injEq] at hp
        subst hp
        omega
      · have := ih i1.val (by scalar_tac) i1 rfl p hp
        omega
    · simp at hp

open Aeneas.Std in
/-- The port's `bstrrchr` returns less than the length it searched: `-1`,
or a position below it (its cast to `i32` can only make it smaller). -/
theorem bstrrchr_lt {s : Aeneas.Std.Slice Aeneas.Std.U8} {c p : Aeneas.Std.I32} (h : rmpv_misc.bstr.bstrrchr s c = .ok p) :
    p.val < s.val.length := by
  unfold rmpv_misc.bstr.bstrrchr at h
  simp only [Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Aeneas.Std.lift] at h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
    rw [this]
    omega
  · obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
      rw [this]
      omega
    · rename_i pos
      simp only [Aeneas.Std.Result.ok.injEq] at h
      subst h
      have hlt := memrchr_loop_lt s _ _ _ ho
      simp only [Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.length] at hlt
      rw [UScalar.hcast_val_eq, Int.bmod_def]
      simp only [IScalarTy.numBits, Nat.reducePow, Nat.cast_ofNat]
      split <;> omega
/-- A view in the block of a view of `args` is in a block of `args`. -/
theorem SameBlock.trans {args : List Agg} {x r : Agg} (h1 : SameBlock [x] r)
    (h2 : SameBlock args x) : SameBlock args r := by
  obtain ⟨a, ha, b, o, o', h1a, h1r⟩ := h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  obtain ⟨c, hc, b2, o2, o2', h2c, h2x⟩ := h2
  rw [h2x] at h1a
  injection h1a with h
  injection h with hb ho
  subst hb
  exact ⟨c, hc, b2, o2, o', h2c, h1r⟩

/-- Two starts of one `bstr` value are one pointer. -/
theorem start_eq {v : Agg} {b b' : Nat} {o o' : Int} (h : Agg.get Ptr v 0 = .ok (.obj b o))
    (h' : Agg.get Ptr v 0 = .ok (.obj b' o')) : b = b' ∧ o = o' := by
  rw [h] at h'
  injection h' with h'
  injection h' with h1 h2
  exact ⟨h1, h2⟩

/-- `(int)1` as a mathematical integer. -/
theorem sint_toInt_one : Achates.SInt.toInt (1 : Achates.I32) = 1 := by decide

/-- `p - q` where `p` is in the region `q` starts, or one past its end
plus up to `2^63` bytes: the offset between them. -/
theorem run_diff_in {m m' : Mem} {b : Nat} {o o' : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (h0 : o ≤ o') (h1 : o' - o < 9223372036854775808) :
    (Ptr.diff (.obj b o') (.obj b o) 1).run m' = .ok (SInt.ofInt 64 (o' - o), m') := by
  have := Equiv.Loop.run_diff_rg hr hf (o' - o).toNat
  rw [show o + ((o' - o).toNat : Int) = o' by omega] at this
  rw [this]
  simp only [show ¬ (((o' - o).toNat : Int) ≥ 9223372036854775808) by omega, ↓reduceIte]
  congr 3
  omega

theorem i32_val_bv (a : Achates.I32) : (Equiv.i32 a).val = a.bv.toInt := rfl

/-- C's `i < 0`, negated, as the port's test of the same `int`. -/
theorem c_nonneg_test (a : Achates.I32) :
    ((!decide (a < 0)) = true) = ¬ (Equiv.i32 a < 0#i32) := by
  apply propext
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact Iff.rfl

/-- The port's `i < 0` false: `i` as a mathematical integer is not
negative. -/
theorem nonneg_of_not_neg {x : Aeneas.Std.I32} (h : ¬ (x < 0#i32)) : 0 ≤ x.val := by
  simp only [Aeneas.Std.IScalar.lt_equiv] at h
  have : (0#i32 : Aeneas.Std.I32).val = 0 := rfl
  omega

/-- C's `(size_t)i == len - 1` as the port's `i as usize == len.wrapping_sub(1)`,
for an `int` that is not negative and a length below 2^31. -/
theorem c_len_sub_one_test (a : Achates.I32) (n : Nat) (y : Aeneas.Std.Slice Aeneas.Std.U8)
    (ha : ¬ (Equiv.i32 a < 0#i32)) (hn : n = y.val.length) (hy : y.val.length < 2 ^ 31) :
    ((Achates.SInt.toU 64 a == Achates.UInt.ofNat 64 n - Achates.SInt.toU 64 (1 : Achates.I32)) = true) =
      (Aeneas.Std.IScalar.hcast .Usize (Equiv.i32 a) =
        Aeneas.Std.core.num.Usize.wrapping_sub y.len 1#usize) := by
  subst hn
  apply propext
  have ht : 0 ≤ a.bv.toInt := by
    simp only [Aeneas.Std.IScalar.lt_equiv] at ha
    exact Int.not_lt.mp ha
  have ht2 : a.bv.toInt < 2 ^ 31 := a.bv.toInt_lt
  rw [Aeneas.Std.UScalar.eq_equiv]
  simp only [Aeneas.Std.IScalar.hcast_val_eq, Aeneas.Std.core.num.Usize.wrapping_sub_val_eq,
    Aeneas.Std.Slice.len_val, i32_val_bv, Aeneas.Std.UScalar.size, Aeneas.Std.Slice.length]
  simp only [beq_iff_eq, c_ueq, c_stoU, c_uofNat, c_usub, BitVec.toNat_eq, BitVec.signExtend,
    BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have h1 : (1 : Achates.I32).bv.toInt = 1 := by decide
  rw [h1]
  have h2 : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
  rw [h2]
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [Aeneas.Std.UScalarTy.Usize_numBits_eq, h] <;> omega

/-- The same, with the port's cast already in the form `hcast_usize` gives. -/
theorem c_len_sub_one_test' (a : Achates.I32) (n : Nat) (y : Aeneas.Std.Slice Aeneas.Std.U8)
    (ha : ¬ (Equiv.i32 a < 0#i32)) (hn : n = y.val.length) (hy : y.val.length < 2 ^ 31) :
    ((Achates.SInt.toU 64 a == Achates.UInt.ofNat 64 n - Achates.SInt.toU 64 (1 : Achates.I32)) = true) =
      ((Aeneas.Std.UScalar.ofNatCore (Equiv.i32 a).val.toNat (Equiv.Loop.i32_toNat_lt (Equiv.i32 a)) :
          Aeneas.Std.Usize) = Aeneas.Std.core.num.Usize.wrapping_sub y.len 1#usize) := by
  rw [c_len_sub_one_test a n y ha hn hy, Equiv.Loop.hcast_usize]
  simp only [Aeneas.Std.IScalar.lt_equiv] at ha
  exact Int.not_lt.mp ha

end Equiv

open Lean Elab Tactic Meta in
/-- The start of the `bstr` value `v` as a hypothesis
`Agg.get Ptr v 0 = .ok (.obj b o)`, if there is one. -/
def Equiv.Measure.startOf (v : Expr) : TacticM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOfArity ``Achates.Agg.get 4 && rhs.isAppOfArity ``Except.ok 3 do continue
    unless (rhs.getArg! 2).isAppOfArity ``Achates.Ptr.obj 2 do continue
    unless (lhs.getArg! 0).isConstOf ``Achates.Ptr do continue
    if ← withNewMCtxDepth (isDefEq (lhs.getArg! 2) v) then return some d.toExpr
  return none

/-- A position in a view as the facts at hand bound it: the port's `i + 1`
where it does not overflow (`val_succ`), lengths as the lists'. -/
macro "pos_arith" : tactic => `(tactic| (
    try simp only [Equiv.Loop.i32_cI32, Aeneas.Std.Slice.length]
    try rw [Equiv.Loop.val_succ _ (by assumption)]
    omega))

open Lean Elab Tactic Meta in
/-- Opens a relation that says where a view lies, `TailFrom a s r y j`,
whose `s` the facts at hand show shorter than 2^31 bytes, and whose `a`
has a known start: `r`'s start, in that block and `k` bytes on (`htl_r`),
`y` as `s` without its first `k` bytes (`htl_y`, and its length,
`htl_len`), and `k = j` where `j` is a position in `s` (`htl_j`). Once for
each `r`; the relation stays, for the leaves. -/
elab "tail_open" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.TailFrom 5 do continue
    let a := ty.getArg! 0
    let r := ty.getArg! 2
    if (← Equiv.Measure.startOf r).isSome then continue
    let some ha ← Equiv.Measure.startOf a | continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      let ha ← Term.exprToSyntax ha
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        obtain ⟨b, o, k, htl_a, htl_r, htl_y, htl_j⟩ := $h (by
          simp only [Aeneas.Std.Slice.length] at *
          omega)
        obtain ⟨hb, ho⟩ := Equiv.start_eq htl_a $ha
        subst hb ho
        clear htl_a
        have htl_len := (congrArg List.length htl_y).symm
        simp only [List.length_drop] at htl_len
        try (have htl_k := htl_j (by pos_arith) (by pos_arith)
             try simp only [Equiv.Loop.i32_cI32] at htl_k
             try rw [Equiv.Loop.val_succ _ (by assumption)] at htl_k
             clear htl_j))))
      return
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  throwError "tail_open: no relation of a view to open"

open Lean Elab Tactic Meta in
/-- For a hypothesis `bstrrchr s c = .ok p` of the port's, the fact that
`p` is below `s`'s length (`bstrrchr_lt`), once. -/
elab "rrchr_fact" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, _) := ty.eq? | continue
    unless lhs.isAppOfArity ``rmpv_misc.bstr.bstrrchr 2 do continue
    let fact ← inferType (← mkAppM ``Equiv.bstrrchr_lt #[d.toExpr])
    let mut known := false
    for d' in ← getLCtx do
      if (← instantiateMVars d'.type).consumeMData == fact then known := true
    if known then continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| have hrrchr := Equiv.bstrrchr_lt $h))
    return
  throwError "rrchr_fact: no new result of `bstrrchr`"

macro_rules | `(tactic| call_facts) => `(tactic| rrchr_fact)
macro_rules | `(tactic| call_facts) => `(tactic| tail_open)

/-- A `bstr` a callee returned in the block of a view another callee
returned of an argument (`SameBlock.trans`), passed to a callee. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m))
        (Equiv.SameBlock.trans (by assumption) (by assumption)) ?hr ?hargs ?f1 ?f2
      case hr => assumption
      case hargs =>
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
      case f1 => loop_frame
      case f2 => loop_frame))

open Lean Elab Tactic Meta in
/-- A C test and the port's test of the same values, in their two forms
(`c_nonneg_test`, `c_len_sub_one_test`): the C test rewritten as the
port's, and split once for both. `joint_split` splits only a test the two
sides write alike. The equation is stated of the two tests as the goal
has them, so that its proof, not the rewrite, meets their instances and
literals. -/
elab "measure_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "measure_split: not an `Agree` goal"
  let test (e : Expr) : Option Expr :=
    if e.isAppOfArity ``ite 5 then some (e.getArg! 1).consumeMData else none
  let (some pc, some pr) := (test (Equiv.Slot.head (goal.getArg! 3)), test (Equiv.Slot.head (goal.getArg! 4)))
    | throwError "measure_split: no test on each side"
  if pc == pr then throwError "measure_split: the same test, `joint_split`'s"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty == pc || ty == mkNot pc || ty == pr || ty == mkNot pr then
      throwError "measure_split: a hypothesis decides the test, `joint_split`'s"
  let pcs ← Term.exprToSyntax pc
  let prs ← Term.exprToSyntax pr
  -- The same test but for the proofs in its literals (`1#i32`).
  if ← withReducible (isDefEq pc pr) then
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
      by_cases hsplit : $prs <;> simp only [hsplit, ↓reduceIte, not_true_eq_false, not_false_eq_true]))
    return
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| first
    | (have heq : $pcs = ¬ $prs := Equiv.c_nonneg_test _
       simp only [heq]
       clear heq)
    | (have heq : $pcs = $prs := Equiv.c_len_sub_one_test _ _ _ (by assumption) rfl (by omega)
       simp only [heq]
       clear heq)
    | (have heq : $pcs = $prs := Equiv.c_len_sub_one_test' _ _ _ (by assumption) rfl (by omega)
       simp only [heq]
       clear heq)))
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
    by_cases hsplit : $prs <;>
      simp only [hsplit, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;>
      try have hnn := Equiv.nonneg_of_not_neg hsplit))

macro_rules | `(tactic| joint_split) => `(tactic| measure_split)

open Lean Elab Tactic Meta in
/-- A path on which the C side is undefined: it agrees with the port's
whatever the port does (`agree_ub`). -/
elab "c_ub_leaf" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "c_ub_leaf: not an `Agree` goal"
  let c := (goal.getArg! 3).consumeMData
  unless c.isAppOfArity ``Except.error 3 do throwError "c_ub_leaf: the C side does not end in an error"
  evalTactic (← `(tactic| exact Equiv.agree_ub _ _ _))

/-- `p - 1` on a pointer into a view of the caller's region
(`s_sub_in`), and `p - q` where `q` starts the region (`run_diff_in`). -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| first
      | c_ub_leaf
      | (goal_has Achates.Ptr.sub
         try simp only [Equiv.sint_toInt_one]
         rw [Equiv.s_sub_in ?r ?f ?h0 ?hn]
         case r => assumption
         case f => loop_frame
         case h0 => omega
         case hn => omega)
      | (goal_has Achates.Ptr.diff
         rw [Equiv.run_diff_in ?r ?f ?h0 ?h1]
         case r => assumption
         case f => loop_frame
         case h0 => omega
         case h1 => omega))

/-- `(bstr){0}`'s `len`, zeroed: a store of 8 zero bytes. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (
      goal_has Achates.Mem.zero
      simp only [Achates.Mem.zero, Achates.Mem.fill]))

/-- `ev_run`, with a store into the memory a callee left made under the
fuel bound (`store_under`), so that a callee with a loop after it fixes
the bound. -/
syntax "ev_run_store" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| ev_run_store [$xs,*] $n) => `(tactic| (
      ev_intro [$xs,*]
      repeat (ev_steps; first | ev_call $n | ((repeat call_facts); store_under))
      try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))
