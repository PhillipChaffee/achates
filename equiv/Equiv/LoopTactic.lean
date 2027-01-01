import Equiv.Lemmas
import Equiv.Tier2
import Equiv.Tables
import Equiv.Loop
import Equiv.LoopStore
import Equiv.LoopRegion
import Equiv.LoopCStr
import Equiv.LoopLibc
import Equiv.LoopWalk
import Equiv.LoopFacts
import Equiv.LoopFrame
import Equiv.FuelMono
/-!
The loop tier's script: symbolic execution as tier 2 does it, the loop rule
(`Equiv.forIn_agree`) at every C loop with the invariant the generator
gives, and one pass of the body against one unfolding of the Rust loop
function.
-/
open Aeneas.Std
namespace Equiv.Loop

theorem length_lt_usize {α : Type} (s : Slice α) : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
  have h := s.property
  rw [Usize.max_def] at h
  have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
  simp only [Usize.numBits_def] at h
  omega

/-- `i + 1` on `usize` below a bound that is itself a `usize`. -/
theorem usize_succ (i : Usize) (h : i.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    (i + 1#usize : Result Usize) = .ok (UScalar.ofNatCore (i.val + 1) h) := by
  obtain ⟨j, hj, hjv⟩ := succ_ok i (by rw [Usize.max_def, Usize.numBits_def]; omega)
  rw [hj]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hjv, UScalar.ofNatCore_val_eq]

theorem ofNatCore_toNat {ty : UScalarTy} (x : Nat) (h : x < 2 ^ ty.numBits) :
    (UScalar.ofNatCore x h).bv.toNat = x := UScalar.ofNatCore_val_eq h

theorem usize_zero_toNat : (0#usize).bv.toNat = 0 := rfl

theorem usize_pred_lt (i : Usize) : i.val - 1 < 2 ^ UScalarTy.Usize.numBits :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.hBounds

theorem usize_sub_lt (a b : Usize) : a.val - b.val < 2 ^ UScalarTy.Usize.numBits :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.hBounds

/-- `a - b` on `usize` with `b ≤ a`. -/
theorem usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    (a - b : Result Usize) = .ok (UScalar.ofNatCore (a.val - b.val) (usize_sub_lt a b)) := by
  obtain ⟨j, hj, hjv⟩ := spec_exists (UScalar.sub_spec (x := a) (y := b) h)
  rw [hj]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hjv.1, UScalar.ofNatCore_val_eq]

/-- `i - 1` on a `usize` that is not 0. -/
theorem usize_pred (i : Usize) (h : i.val ≠ 0) :
    (i - 1#usize : Result Usize) = .ok (UScalar.ofNatCore (i.val - 1) (usize_pred_lt i)) := by
  obtain ⟨j, hj, hjv⟩ := spec_exists (UScalar.sub_spec (x := i) (y := 1#usize) (by
    have : (1#usize).val = 1 := rfl
    omega))
  rw [hj]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hjv.1, UScalar.ofNatCore_val_eq]
  rfl

/-- C's `n - 1` on a `size_t` that is not 0, as an offset. -/
theorem uint_pred_toInt (n : Nat) (h0 : n ≠ 0) (h1 : n < 18446744073709551616) :
    Achates.UInt.toInt (Achates.UInt.ofNat 64 n - Achates.SInt.toU 64 (1 : Achates.I32)) = ((n - 1 : Nat) : Int) := by
  show (((BitVec.ofNat 64 n - 1#64).toNat : Nat) : Int) = _
  congr 1
  rw [BitVec.toNat_sub]
  simp
  omega

@[equiv_loop] theorem slice_len_val {α} (s : Slice α) : (Slice.len s).val = s.val.length := by simp
@[equiv_loop] theorem slice_len_toNat {α} (s : Slice α) : (Slice.len s).bv.toNat = s.val.length := by simp

@[equiv_loop] theorem toNat_add_cast (a b : Nat) : ((a : Int) + (b : Int)).toNat = a + b := by omega

attribute [equiv_loop] List.getElem_drop

@[equiv_loop] theorem slice_from_val {α} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by
  simp [Slice.from, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

@[equiv_loop] theorem slice_from_length {α} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).length = l.length := by
  rw [Slice.length, slice_from_val]

@[equiv_loop] theorem list_slice_zero {α} (n : Nat) (l : List α) : List.slice 0 n l = l.take n := by
  simp [List.slice]

/-- A Rust `i32` as the C value a local holds. -/
def cI32 (i : I32) : Achates.I32 := ⟨i.bv⟩

@[equiv_loop] theorem i32_cI32 (i : I32) : Equiv.i32 (cI32 i) = i := rfl
@[equiv_loop] theorem toInt_cI32 (i : I32) : Achates.SInt.toInt (cI32 i) = i.val := rfl
@[equiv_loop_nat] theorem cI32_bv (i : I32) : (cI32 i).bv = i.bv := rfl
@[equiv_loop] theorem cI32_lt (i j : I32) : (cI32 i < cI32 j) ↔ (i.val < j.val) := Iff.rfl
theorem i32_zero_val : (0#i32 : I32).val = 0 := rfl
@[equiv_loop] theorem usize_zero_val : (0#usize : Usize).val = 0 := rfl
@[equiv_loop] theorem cI32_zero : cI32 0#i32 = (0 : Achates.I32) := rfl

theorem i32_toNat_lt (i : I32) : i.val.toNat < 2 ^ UScalarTy.Usize.numBits := by
  have h1 := i.hmax
  have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    show 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  simp only [IScalarTy.numBits] at h1
  omega

/-- A non-negative `i32` as a `usize`. -/
theorem hcast_usize (i : I32) (h : 0 ≤ i.val) :
    IScalar.hcast .Usize i = (UScalar.ofNatCore i.val.toNat (i32_toNat_lt i) : Usize) := by
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq, UScalar.ofNatCore_val_eq]
  congr 1
  apply Int.emod_eq_of_lt h
  have := i32_toNat_lt i
  have : ((i.val.toNat : Nat) : Int) < ((2 ^ UScalarTy.Usize.numBits : Nat) : Int) := by exact_mod_cast this
  rw [Int.toNat_of_nonneg h] at this
  simpa using this

/-- C's conversion of a non-negative `int` to `size_t`. -/
theorem toU64_cI32 (i : I32) (h : 0 ≤ i.val) :
    Achates.SInt.toU 64 (cI32 i) = Achates.UInt.ofNat 64 i.val.toNat := by
  show (⟨BitVec.ofInt 64 i.val⟩ : Achates.UInt 64) = ⟨BitVec.ofNat 64 i.val.toNat⟩
  congr 1
  conv => lhs; rw [← Int.toNat_of_nonneg h]
  rfl

/-- The message of C's overflow at `i + 1`. -/
def saddMsg (i : IScalar .I32) : String :=
  s!"signed overflow in addition: {(cI32 i).toInt + (1 : Achates.I32).toInt} does not fit in {32} bits"

/-- `i + 1` on an `i32` where it does not overflow. -/
def isucc (i : IScalar .I32) : IScalar .I32 := ⟨i.bv + (1#i32 : IScalar .I32).bv⟩

/-- C's `i + 1` on an `int`, as the port's. -/
theorem sadd_cI32 (i : IScalar .I32) :
    Achates.SInt.add (cI32 i) 1 =
      if i.bv.saddOverflow (1#i32 : IScalar .I32).bv then .error (.ub (saddMsg i))
      else .ok (cI32 (isucc i)) := c_sadd _ _

theorem iadd_one (i : IScalar .I32) :
    (i + 1#i32 : Result I32) =
      if i.bv.saddOverflow (1#i32 : IScalar .I32).bv then .fail .integerOverflow else .ok (isucc i) :=
  r_iadd _ _

/-- The value of `i + 1` where it does not overflow. -/
theorem val_succ (i : IScalar .I32) (h : ¬ i.bv.saddOverflow (1#i32 : IScalar .I32).bv = true) :
    (isucc i).val = i.val + 1 := by
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq] at h
  show (i.bv + (1#i32 : IScalar .I32).bv).toInt = i.bv.toInt + 1
  rw [BitVec.toInt_add]
  have : (1#i32 : IScalar .I32).bv.toInt = 1 := rfl
  rw [this] at h ⊢
  simp only [IScalarTy.numBits] at h ⊢
  apply Int.bmod_eq_of_le <;> simp only [Nat.reducePow, Nat.cast_ofNat] <;> omega

attribute [equiv_loop] strchr_loop_zero rstrchr_isSome rstrchr_isNone cstrchr_bne c8_cU8
  Aeneas.Std.core.option.Option.is_some Aeneas.Std.core.option.Option.is_none Equiv.once_run
  toU8_hcast ptr_obj_bne_null ptr_null_bne_null midxPtr_some midxPtr_none Option.map_some Option.map_none
  Nat.cast_one Int.mul_one StateT.run_monadLift monadLift_self Equiv.except_bind_error
  Equiv.except_pure Equiv.result_bind_fail Aeneas.Std.bind_fail

/-- A C `char` read from a byte, compared with a character below 128, is
the byte compared with it. -/
theorem char_toNat_eq (x : BitVec 8) (n : Nat) (h : n < 128) :
    (((x.setWidth 8).signExtend 32).toNat = n) = (x.toNat = n) := by
  apply propext
  have := x.isLt
  simp only [BitVec.setWidth_eq, BitVec.toNat_signExtend, BitVec.msb_eq_decide]
  split_ifs <;> simp_all <;> omega

@[equiv_loop] theorem slice_drop_length {α} (s : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize) :
    (s.drop i).length = s.val.length - i.val := by
  simp [Aeneas.Std.Slice.length]

@[equiv_loop] theorem slice_drop_val_length {α} (s : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize) :
    (s.drop i).val.length = s.val.length - i.val := by
  simp

@[equiv_loop] theorem slice_drop_val {α} (s : Aeneas.Std.Slice α) (i : Aeneas.Std.Usize) :
    (s.drop i).val = s.val.drop i.val := by
  simp

open Achates in
theorem unchanged_base (m : Mem) (va : Array VaArgs) (vl : Array VaState) (vc w : Nat) :
    Unchanged m { blocks := m.blocks, vaArgs := va, vaLists := vl, vaCalls := vc, world := w } :=
  ⟨Nat.le_refl _, fun i h => by simp [h], fun i h h' => absurd h (by simp only; omega)⟩

open Achates in
theorem unchanged_push {m : Mem} {bs : Array Block} {b : Block} {va : Array VaArgs}
    {vl : Array VaState} {vc w : Nat}
    (h : Unchanged m { blocks := bs, vaArgs := va, vaLists := vl, vaCalls := vc, world := w })
    (hb : b.live = false) :
    Unchanged m { blocks := bs.push b, vaArgs := va, vaLists := vl, vaCalls := vc, world := w } := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  refine ⟨by simp only [Array.size_push]; omega, ?_, ?_⟩
  · intro i hi
    have hlt : i < bs.size := by omega
    have := h2 i hi
    rw [Array.getElem?_eq_getElem hlt] at this
    simp only [Array.getElem?_push, show i ≠ bs.size by omega, ↓reduceIte,
      Array.getElem?_eq_getElem hlt]
    exact this
  · intro i hi hk
    simp only [Array.size_push] at hi
    simp only
    by_cases hlt : i < bs.size
    · rw [Array.getElem_push_lt hlt]; exact h3 i hlt hk
    · have : i = bs.size := by omega
      subst this
      simpa using hb

attribute [equiv_loop_nat] ofNatCore_toNat usize_zero_toNat Nat.cast_ofNat Int.toNat_natCast
  Int.natCast_nonneg

end Equiv.Loop

/-- Names what an `IsBstr` hypothesis `h` holds: `h_sz`, `h_start`, `h_len`,
`h_reg`, and the block `h_b` and offset `h_o` of its pointer. -/
macro "bstr_cases " h:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (h.getId.toString ++ s))
  `(tactic| (
      unfold Equiv.IsBstr at $h:ident
      obtain ⟨$(mk "_sz"), _, $(mk "_start"), $(mk "_len"), $(mk "_reg")⟩ := $h
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_eq")⟩ := Equiv.region_obj $(mk "_reg")
      subst $(mk "_eq")))

/-- Names what an `IsCStr` hypothesis holds: the pointer's block and offset
(`h_b`, `h_o`) and the region of the slice and its NUL (`h_reg`). -/
macro "cstr_cases" h:ident : tactic => do
  let mk (suffix : String) := Lean.mkIdent (Lean.Name.mkSimple (toString h.getId ++ suffix))
  `(tactic| (
      unfold Equiv.IsCStr at $h:ident
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_eq")⟩ := Equiv.region_obj $h
      subst $(mk "_eq")
      have $(mk "_reg") := $h))

open Lean Elab Tactic Meta in
/-- Adds `s.val.length < 2 ^ usize bits` for every slice `s` in the context. -/
elab "add_usize_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOfArity ``Aeneas.Std.Slice 1 then
      let pf ← mkAppM ``Equiv.Loop.length_lt_usize #[d.toExpr]
      liftMetaTactic fun g => do
        let g ← g.assert `h_ulen (← inferType pf) pf
        let (_, g) ← g.intro1P
        return [g]

/-- Closes an arithmetic side goal: a bound on an index or an offset, from
the path conditions and the invariant. -/
macro "loop_arith" : tactic => `(tactic| first
  | omega
  | (simp only [equiv_nat, equiv_loop_nat] at *; first | omega | bvk)
  | ((try simp only [Equiv.Loop.val_succ _ (by assumption)] at *)
     try simp only [Equiv.Loop.i32_zero_val] at *
     try simp only [equiv_nat, equiv_loop_nat, Equiv.Loop.slice_len_val, Equiv.Loop.slice_drop_length,
        Equiv.Loop.slice_drop_val_length, Equiv.Loop.slice_from_length, Equiv.Loop.slice_from_val,
        Equiv.Loop.list_slice_zero, List.length_take, List.length_drop, Aeneas.Std.Slice.length,
        Equiv.Loop.i32_zero_val] at *
     try simp only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat, Equiv.Loop.slice_len_toNat] at *
     first | done | omega | bvk)
  | ((try simp only [Equiv.Loop.val_succ _ (by assumption)] at *)
     try simp only [Equiv.Loop.i32_zero_val] at *
     try simp only [equiv_nat, equiv_loop_nat, Equiv.Loop.slice_len_val, Equiv.Loop.slice_drop_length,
        Equiv.Loop.slice_drop_val_length, Equiv.Loop.slice_from_length, Equiv.Loop.slice_from_val,
        Equiv.Loop.list_slice_zero, List.length_take, List.length_drop, Aeneas.Std.Slice.length,
        Equiv.Loop.i32_zero_val] at *
     (try simp only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat, Equiv.Loop.slice_len_toNat] at *)
     (try simp only [Aeneas.Std.UScalar.bv_toNat, Aeneas.Std.UScalar.ofNatCore_val_eq] at *)
     first | done | omega)
  -- A count that went up by one, with its bounds as the invariant has them.
  | (simp only [Equiv.Loop.val_succ _ (by assumption)] at *; omega)
  | bvk)

open Lean Elab Tactic Meta in
/-- Closes `Unchanged m₀ m'` with the hypothesis that says so for a memory
`m₀` in normal form (the caller's memory and the function's locals), where
the context also has hypotheses about the memories in between. -/
elab "unchanged_from_start" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let mut found : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    if (ty.getArg! 0).isFVar then continue
    if ← withReducible (isDefEq t ty) then found := some d.toExpr
  match found with
  | some e => g.assign e; replaceMainGoal []
  | none => throwError "unchanged_from_start: no hypothesis"

/-- The caller's blocks in the current memory: by its normal form, or from
`Unchanged`. -/
macro "loop_frame" : tactic => `(tactic| first
  | (exact Equiv.unchanged_frame (by assumption))
  | (frame; done)
  | (refine' Equiv.Loop.frame_unchanged ?hU ?hf
     case hU => unchanged_from_start
     case hf => frame))

open Lean Elab Tactic Meta in
/-- What a callee's theorem says after its call (`hq`): `Unchanged`,
composed with what was known, and the result relation, used as a rewrite
where it is an equation. -/
def Equiv.Loop.callTail : TacticM Unit := do
  evalTactic (← `(tactic| (
    obtain ⟨hU, hres⟩ := hq
    try (have hU' := Equiv.unchanged_trans (by assumption) hU)
    first
      | subst hres
      | (simp only [Equiv.Loop.charU8_inj] at hres; subst hres)
      | skip)))

/-- An argument of a callee is a `bstr`: a local's value, whose bytes are a
region of the caller's memory. -/
syntax "bstr_arg" : tactic

/-- An argument of a callee is a C string of the caller's memory. -/
syntax "cstr_arg" : tactic

/-- A hypothesis of a callee's contract about its arguments
(`Equiv/Contracts.lean`). -/
syntax "contract_arg" : tactic

/-- An argument of a callee is a list of C strings of the caller's memory
(`Equiv/StrListLoop.lean`). -/
syntax "strlist_arg" : tactic

/-- Where a function ends, with any number of locals: the caller's memory
is `Unchanged` from the memory after the pop (`Equiv/CallSteps.lean`). -/
syntax "pop_frame" : tactic

open Lean Meta in
/-- Whether the C function `n`, or one it calls, has a loop: a definition
of the same generated library that it reaches mentions `Fuel.mk`. -/
partial def Equiv.Loop.hasLoop (n : Name) : MetaM Bool := do
  let root := n.getRoot
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some v := (env.find? c).bind (·.value?) | continue
    for u in v.getUsedConstants do
      if u == ``Achates.Fuel.mk then return true
      if u.getRoot == root && !seen.contains u then todo := todo.push u
  return false

open Lean Meta in
/-- Whether `n` is a C function as emitted: it takes the fuel and runs in
the C model's monad. A caller in one selection reaches the first
selection's functions through instance binders given their emitted
definitions (`stream/`'s `mp_split_proto` calls `bstr_split_tok`), and
those are under another root. -/
def Equiv.Loop.isCFun (n : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? n | return false
  let mut t := ci.type
  let mut fuel := false
  while t.isForall do
    if t.bindingName! == `fuel && t.bindingDomain!.isConstOf ``Nat then fuel := true
    t := t.bindingBody!
  return fuel && t.getAppFn.isConstOf ``Achates.M

open Lean Meta in
/-- Fails where the C function `cf` has a loop. A theorem about such a
function holds above a fuel bound only, so `equal_any_fuel`'s
`∀ f g, c f = c g` is false, and `rfl` unfolds the loops before it fails:
`call_step` at `split_ext` passed 3 GB (`mp_strip_ext`). `ev_call` takes
such a call under the fuel bound. -/
def Equiv.Loop.fuelFree (tac : String) (cf : Name) : MetaM Unit := do
  if ← Equiv.Loop.hasLoop cf then
    throwError "{tac}: {cf} has a loop: its C side is not the same at every fuel"

open Lean Elab Tactic Meta in
/-- A step at a call of a function that has a theorem in the context (a
hypothesis `∀ .., Equal ..`), which stays folded on both sides. Where the
Rust side is at the port's call too, both step, and the theorem relates
the results; where the Rust side called it before with the same argument,
the C side steps alone. The memory after is `Unchanged` from the caller's. -/
elab "call_step" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let mut c := goal
  let mut r := goal
  if goal.isAppOfArity ``Equiv.Agree 5 then
    c := goal.getArg! 3
    r := goal.getArg! 4
  else if goal.isAppOfArity ``Equiv.Pass 10 then
    c := goal.getArg! 8
    r := goal.getArg! 9
  else throwError "call_step: not an Agree or Pass goal"
  -- The step each side starts with.
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  let mut tail := true
  for _ in [0:64] do
    if r.isAppOfArity ``Bind.bind 6 then
      r := r.getArg! 4
      tail := false
    else if r.isAppOfArity ``Aeneas.Std.bind 4 then
      r := r.getArg! 2
      tail := false
  unless c.isAppOfArity ``StateT.run 5 do throwError "call_step: no call"
  let some cf := (c.getArg! 3).getAppFn.constName? | throwError "call_step: no call"
  Equiv.Loop.fuelFree "call_step" cf
  let rf := r.getAppFn.constName?
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let n := ty.getForallBinderNames.length
    let body := ty.getForallBody
    unless body.isAppOfArity ``Equiv.Equal 6 do continue
    -- The theorem's C function is the one called here.
    let hc := body.getArg! 3
    unless hc.isLambda && hc.bindingBody!.getAppFn.constName? == some cf do continue
    let both := (body.getArg! 5).getAppFn.constName? == rf && rf.isSome
    let h := mkIdent d.userName
    let holes : Array (TSyntax `term) := Array.replicate n (← `(_))
    -- The theorem's hypotheses about its arguments (`IsBstr`, `IsCStr`)
    -- are goals of their own.
    let props ← forallTelescope ty fun xs _ => xs.mapM fun x => do
      return (← inferType (← inferType x)).isProp
    -- Where the Rust call is the theorem's as written, both step at once.
    let mut direct := false
    if both && !(tail || props.any id) then
      let saved ← saveState
      try
        withoutRecover <| evalTactic (← `(tactic|
          first
            | refine Equiv.pass_bind_eq (Equiv.equal_any_fuel (by intros; rfl) ($h $holes*) _) ?_
            | refine Equiv.agree_bind_eq (Equiv.equal_any_fuel (by intros; rfl) ($h $holes*) _) ?_))
        evalTactic (← `(tactic| intro _ _ _ hreq hq))
        direct := true
      catch e =>
        if e.isRuntime then throw e
        saved.restore
    if direct then
      pure ()
    else if both then
      let mut args : Array (TSyntax `term) := #[]
      let mut names : Array Ident := #[]
      for p in props do
        if p then
          let nm := mkIdent (Name.mkSimple s!"harg{names.size}")
          names := names.push nm
          args := args.push (← `(?$nm))
        else args := args.push (← `(_))
      if tail then
        -- The Rust side ends with the call.
        evalTactic (← `(tactic|
          refine' Equiv.agree_bind_eqr_tail ?he
            (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?hk))
      else
        evalTactic (← `(tactic|
          first
            | refine' Equiv.pass_bind_eqr ?he
                (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?hk
            | refine' Equiv.agree_bind_eqr ?he
                (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?hk))
      -- The Rust call is the theorem's: this fixes the slices.
      evalTactic (← `(tactic|
        case he =>
          try simp only [Equiv.Loop.i32_cI32, Equiv.Loop.i32_toS_len]
          first | done | rfl))
      for nm in names do
        evalTactic (← `(tactic| case $nm:ident => first | assumption | bstr_arg | cstr_arg | contract_arg | strlist_arg))
      evalTactic (← `(tactic| case' hk => intro _ _ _ hreq hq))
    else
      evalTactic (← `(tactic|
        first
          | refine Equiv.pass_call (Equiv.equal_any_fuel (by intros; rfl) ($h $holes*) _)
              (by assumption) ?_
          | refine Equiv.agree_call (Equiv.equal_any_fuel (by intros; rfl) ($h $holes*) _)
              (by assumption) ?_))
      evalTactic (← `(tactic| intro _ _ hq))
    Equiv.Loop.callTail
    return
  throwError "call_step: no theorem in the context applies"

/-- A byte of a C string is below 128: it is in a range every byte of which
passed a test only such bytes pass. -/
macro "ascii_fact" : tactic => `(tactic| (
    refine Equiv.Loop.ascii_of_range (f := ?f) (a := ?a) (e := ?e) ?hf ?hr ?h1 ?h2
    case hr => assumption
    case hf => assumption
    case h1 => omega
    case h2 => omega))

/-- One step on a pointer into a region of the caller's memory, or of the
Rust side's indexing and index arithmetic. -/
macro "sym_step_rg" : tactic => `(tactic| first
  | (rw [Equiv.Loop.walk_load ?r ?f _ ?h]
     case r => assumption
     case f => loop_frame
     case h => loop_arith)
  | (rw [Equiv.Loop.walk_add0 ?r ?f _ ?h]
     case r => assumption
     case f => loop_frame
     case h => loop_arith)
  | (rw [Equiv.Loop.walk_add1 ?r ?f _ ?h]
     case r => assumption
     case f => loop_frame
     case h => loop_arith)
  | (rw [Equiv.Loop.walk_add_idx ?r ?f _ ?h]
     case r => assumption
     case f => loop_frame
     case h => loop_arith)
  | (rw [Equiv.Loop.walk_diff ?r ?f]
     case r => assumption
     case f => loop_frame)
  | (rw [Equiv.Loop.walk_lt ?r ?f]
     case r => assumption
     case f => loop_frame)
  | rw [Equiv.Loop.cstr_at_eq]
  | (rw [Equiv.Loop.rg_load ?r ?f _ ?h0 ?h1]
     case r => assumption
     case f => loop_frame
     case h0 => loop_arith
     case h1 => loop_arith)
  | (rw [Equiv.Loop.rg_load0 ?r ?f ?h1]
     case r => assumption
     case f => loop_frame
     case h1 => loop_arith)
  | (rw [Equiv.Loop.rg_add ?r ?f _ _ _ ?h0 ?h1]
     case r => assumption
     case f => loop_frame
     case h0 => loop_arith
     case h1 => loop_arith)
  | (rw [Equiv.Loop.rg_add0 ?r ?f _ _ ?h0 ?h1]
     case r => assumption
     case f => loop_frame
     case h0 => loop_arith
     case h1 => loop_arith)
  | (rw [Equiv.index_ok]; on_goal 2 => loop_arith)
  | (rw [Equiv.Loop.usize_succ]; on_goal 2 => loop_arith)
  | (rw [Equiv.Loop.usize_pred]; on_goal 2 => loop_arith)
  | (rw [Equiv.Loop.usize_sub _ _ ?h]
     case h => loop_arith)
  | (rw [Equiv.Loop.toS_cI8_lt _ _ ?ha ?hb]
     case ha => ascii_fact
     case hb => ascii_fact)
  | (rw [Equiv.Loop.ofInt64_lt _ _ ?hx0 ?hx1 ?hy0 ?hy1]
     case hx0 => loop_arith
     case hx1 => loop_arith
     case hy0 => loop_arith
     case hy1 => loop_arith)
  | (rw [Equiv.Loop.uint_pred_toInt _ ?h0 ?h1]
     case h0 => loop_arith
     case h1 => loop_arith)
  | (rw [Equiv.Loop.run_strchr ?r ?f]
     case r => assumption
     case f => loop_frame)
  | (rw [Equiv.Loop.hcast_usize _ ?h]
     case h => loop_arith)
  | (rw [Equiv.Loop.toU64_cI32 _ ?h]
     case h => loop_arith)
  | (rw [Equiv.Loop.run_memchr ?r ?f _ _ ?hn]
     case r => assumption
     case f => loop_frame
     case hn => loop_arith)
  | (rw [Equiv.Loop.run_diff_rg ?r ?f]
     case r => assumption
     case f => loop_frame)
  | rw [Equiv.Loop.memchr_loop_zero]
  | rw [Equiv.Loop.sadd_cI32]
  | rw [Equiv.Loop.iadd_one])

open Lean Elab Tactic Meta in
/-- Succeeds when the goal mentions the constant `c`. -/
elab "goal_has" c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverload c
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? (·.isConstOf n)).isSome do throwError "goal_has: no"

open Lean Elab Tactic Meta in
/-- Succeeds when the goal does not mention the constant `c`. -/
elab "goal_lacks" c:ident : tactic => withMainContext do
  let n ← realizeGlobalConstNoOverload c
  let t ← instantiateMVars (← getMainTarget)
  if (t.find? (·.isConstOf n)).isSome then throwError "goal_lacks: no"

open Lean Elab Tactic Meta in
/-- Facts about places in C strings, from what the path tested there: a
byte that passed a test the NUL fails is before the string's end
(`h : f (cat s i) = ok true`, with `f 0 = ok false` in the context), and a
place that passed a test is not a place that failed it. -/
elab "cat_facts" : tactic => withMainContext do
  let mut yes : Array (Ident × Expr) := #[]
  let mut no : Array (Ident × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getArg! 1
    let rhs := ty.getArg! 2
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    unless lhs.isApp && lhs.appArg!.isAppOfArity ``Equiv.Loop.cat 2 do continue
    let v := rhs.getArg! 1
    if v.isConstOf ``Bool.true then yes := yes.push (mkIdent d.userName, d.toExpr)
    else if v.isConstOf ``Bool.false then no := no.push (mkIdent d.userName, d.toExpr)
  let add (stx : TSyntax `term) : TacticM Unit := do
    let saved ← saveState
    try
      let e ← Term.withSynthesize (elabTerm stx none)
      let t ← instantiateMVars (← inferType e)
      if t.hasExprMVar then throwError "cat_facts: not determined"
      for d in ← getLCtx do
        if (← instantiateMVars d.type) == t then throwError "cat_facts: known"
      let g ← getMainGoal
      let g' ← (← g.assert `hcat t e).intro1P
      replaceMainGoal [g'.2]
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  for (_, h) in yes do
    let hs ← Term.exprToSyntax h
    add (← `(Equiv.Loop.cat_lt_of_test (by assumption) $hs))
  for (_, h1) in yes do
    for (_, h2) in no do
      let s1 ← Term.exprToSyntax h1
      let s2 ← Term.exprToSyntax h2
      add (← `(Equiv.Loop.ne_of_test $s1 $s2))

open Lean Elab Tactic Meta in
/-- Splits on the test the C side starts with, and puts its value in place
of the test on both sides. For a pass too large for `split`. -/
elab "head_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let mut c := goal
  if goal.isAppOfArity ``Equiv.Agree 5 then c := goal.getArg! 3
  else if goal.isAppOfArity ``Equiv.Pass 10 then c := goal.getArg! 8
  else throwError "head_split: not an Agree or Pass goal"
  unless c.isAppOfArity ``ite 5 do
    -- The C side ended or is at a step: the test the Rust side starts with,
    -- also when it is the test of a helper whose result the rest binds.
    c := goal.getArg! (if goal.isAppOfArity ``Equiv.Agree 5 then 4 else 9)
    for _ in [0:64] do
      if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
      else if c.isAppOfArity ``Aeneas.Std.bind 4 then c := c.getArg! 2
  unless c.isAppOfArity ``ite 5 do throwError "head_split: no test"
  let cond ← Term.exprToSyntax (c.getArg! 1)
  evalTactic (← `(tactic| (
    by_cases hsplit : $cond
    all_goals (
      try simp only [Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not, Equiv.Loop.toS_cI8_beq_lit,
        Equiv.Loop.u8_eq_ofNat, Nat.reduceLT, gt_iff_lt, Aeneas.Std.UScalar.lt_equiv,
        Aeneas.Std.UScalar.ofNatCore_val_eq, Classical.not_not] at hsplit
      simp only [hsplit, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
        if_false, decide_true, decide_false, Equiv.Loop.toS_cI8_beq_lit, Equiv.Loop.u8_eq_ofNat,
        Nat.reduceLT, gt_iff_lt, Aeneas.Std.UScalar.lt_equiv, Aeneas.Std.UScalar.ofNatCore_val_eq,
        eq_self]
      try (have hlt := Equiv.Loop.cat_lt_of_bne hsplit)
      try (have hlt := Equiv.Loop.cat_lt_of_val hsplit (by decide))
      try cat_inside
      try subst hsplit
      cat_facts))))

/-- One step of the C side on its own memory: a local made, written or
read, in a memory in normal form or one that is `Unchanged` from such a
one; or the simp set that keeps the result in normal form. -/
macro "sym_step_mem" : tactic => `(tactic| first
    | (rw [Equiv.s_alloca]; on_goal 2 => (simp only [Achates.Mem.allocLimit]; decide))
    | (rw [Equiv.s_storeBytes]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.s_add]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.s_load]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.s_loadAgg]; on_goal 2 => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.Loop.u_add ?hU ?ha]
       case hU => unchanged_from_start
       case ha => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.Loop.u_load ?hU ?ha]
       case hU => unchanged_from_start
       case ha => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.Loop.u_loadAgg ?hU ?ha]
       case hU => unchanged_from_start
       case ha => (simp only [equiv_mem, equiv_loop, *] <;> omega))
    | (rw [Equiv.extract_all]; on_goal 2 => (with_reducible assumption))
    | fail_if_no_progress simp only [StateT.run_bind, StateT.run_pure, Equiv.except_bind_ok,
        Array.size_push, equiv_mem, equiv_loop, Equiv.run_ite, Equiv.uofNat_bne_zero,
        Aeneas.Std.core.slice.Slice.is_empty, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
        Aeneas.Std.lift, Equiv.except_pure, Equiv.Loop.decode_ptr_at0, Equiv.Loop.decode_u64_at8,
        Equiv.except_ite_bind, Equiv.result_ite_bind, Int.add_assoc,
        Aeneas.Std.core.slice.index.Slice.index,
        Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index,
        Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index, *])

open Lean Elab Tactic Meta in
/-- Closes the goal when the tests the two sides took so far contradict each
other: the two sides test the same values in their own forms, and a path
that takes one side's test one way and the other's the other way is not a
path. Looks at the tests alone (the `hsplit` hypotheses), so it costs little
at every split, and a pass does not go on down a path that cannot be. -/
elab "split_contra" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut hs : Array Expr := #[]
  let mut props : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← isProp d.type) then
      props := props.push d.fvarId
      if d.userName.eraseMacroScopes == `hsplit then hs := hs.push d.toExpr
  if hs.size < 2 then throwError "split_contra: fewer than two tests"
  let mut ty := mkConst ``False
  for h in hs.reverse do
    ty := mkForall `h .default (← inferType h) ty
  let aux ← mkFreshExprSyntheticOpaqueMVar ty
  let auxGoal ← aux.mvarId!.tryClearMany props
  setGoals [auxGoal]
  evalTactic (← `(tactic| (intros; simp_all [Equiv.Loop.cU8])))
  unless (← getGoals).isEmpty do throwError "split_contra: the tests agree"
  goal.assign (mkAppN aux hs)
  setGoals []

/-- One step of the loop tier's symbolic execution: tier 2's, with stores
to locals kept in normal form (`equiv_loop`) and the region steps. -/
macro "sym_step_loop" : tactic => `(tactic| first
    | ((casesm _ ∨ _) <;> (try casesm* _ ∧ _) <;> subst_vars)
    | call_step
    | (simp only [bind_assoc, Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_assoc]; call_step)
    | sym_step_rg
    | (goal_has Equiv.Loop.midx
       goal_lacks Achates.Libc.memchr
       goal_lacks rmpv_misc.clib.memchr_loop
       try simp only [Equiv.Loop.toU8_hcast]
       generalize hmidx : Equiv.Loop.midx _ _ = om at *
       cases om
       all_goals first | (have hmlt := Equiv.Loop.midx_lt hmidx) | skip)
    | sym_step_mem
    | ((goal_has Equiv.Loop.cat) <;> head_split)
    -- A tuple a helper returned, taken apart (`let (a, b) ← f ..` after
    -- `f` returned `ok (x, y)`).
    | (goal_has Aeneas.Std.uncurry
       simp only [Aeneas.Std.uncurry_apply_pair])
    | (split <;> (rename_i hsplit; (try simp only [equiv_nat, equiv_loop_nat] at hsplit); try subst_var_eq hsplit) <;>
        try (exfalso; first | split_contra | loop_arith)))

/-- The theorem starts as `∃ n, ∀ fuel ≥ n, Agree ..`, both sides unfolded:
for a function that calls one with a loop, whose bound is chosen at the
call (`ev_call`). -/
syntax "ev_intro" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_intro [$xs,*]) => `(tactic| (
      add_len_bounds
      add_usize_bounds
      try simp only [Aeneas.Std.Slice.length, Nat.reducePow] at *
      unfold Equiv.Equal
      simp only [StateT.run_bind, Equiv.except_bind_ok, Achates.Mem.storeAgg, $xs,*]))

/-- The C side's own steps up to its next call, under the fuel bound. -/
macro "ev_steps" : tactic => `(tactic| (
    refine' Equiv.ev_congr (fun $(Lean.mkIdent `fuel) => ?hstep) ?hrest
    case hstep =>
      repeat (first | sym_step_rg | sym_step_mem)
      exact Equiv.hold_rfl _
    -- The Rust side's steps that cannot fail.
    try simp only [bind_assoc, Aeneas.Std.lift, Equiv.result_bind_ok, Aeneas.Std.bind_ok,
      Aeneas.Std.bind_tc_ok]))

open Lean Elab Tactic Meta in
/-- `call_step` under the fuel bound: at a call of a function that has a
theorem in the context. A callee without a loop leaves the goal under the
bound; one with a loop fixes the bound (its own, and `N` for the rest of
the caller) and leaves the rest of the function at a fuel `fuel ≥ N`.
Where another call of a function with a loop follows, of this selection
or of the first one through an instance binder (`isCFun`), the callee's
run is the same at every larger fuel (`fuel_mono`), and the goal stays
under the bound (`ev_bind_mono`). -/
elab "ev_call" n:term : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  -- ∃ n, ∀ fuel, n ≤ fuel → Agree R (C fuel) r
  unless goal.isAppOfArity ``Exists 2 do throwError "ev_call: not under a fuel bound"
  let mut body := goal.getArg! 1
  for _ in [0:3] do
    if body.isLambda || body.isForall then body := body.bindingBody!
  body := body.consumeMData
  unless body.isAppOfArity ``Equiv.Agree 5 do throwError "ev_call: not an Agree goal"
  let mut c := body.getArg! 3
  let r := body.getArg! 4
  let left := !(r.isAppOfArity ``Bind.bind 6 || r.isAppOfArity ``Aeneas.Std.bind 4)
  -- What the C side does after the call.
  let mut rest : Array Expr := #[]
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then
      rest := rest.push (c.getArg! 5)
      c := c.getArg! 4
  unless c.isAppOfArity ``StateT.run 5 do throwError "ev_call: no call"
  let some cf := (c.getArg! 3).getAppFn.constName? | throwError "ev_call: no call"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let stmt := ty.getForallBody
    unless stmt.isAppOfArity ``Equiv.Equal 6 do continue
    let hc := stmt.getArg! 3
    unless hc.isLambda && hc.bindingBody!.getAppFn.constName? == some cf do continue
    let h := mkIdent d.userName
    let props ← forallTelescope ty fun xs _ => xs.mapM fun x => do
      return (← inferType (← inferType x)).isProp
    let mut args : Array (TSyntax `term) := #[]
    let mut names : Array Ident := #[]
    for p in props do
      if p then
        let nm := mkIdent (Name.mkSimple s!"harg{names.size}")
        names := names.push nm
        args := args.push (← `(?$nm))
      else args := args.push (← `(_))
    -- A callee without a loop takes any fuel.
    let any := !(← Equiv.Loop.hasLoop cf)
    -- A callee with a loop that another call with a loop follows leaves
    -- the bound open: its run is the same at every larger fuel.
    let mut mono := false
    if !any then
      for k in rest do
        for u in k.getUsedConstants do
          if !mono && (u.getRoot == cf.getRoot || (← Equiv.Loop.isCFun u)) then
            mono ← Equiv.Loop.hasLoop u
    if mono then
      if left then
        evalTactic (← `(tactic|
          refine' Equiv.ev_bind_mono_left (by fuel_mono) ?he ($h $args*) ?hk))
      else
        evalTactic (← `(tactic|
          refine' Equiv.ev_bind_mono (by fuel_mono) ?he ($h $args*) ?hk))
    else if any then
      if left then
        evalTactic (← `(tactic|
          refine' Equiv.ev_bind_any_left (by intros; rfl) ?he ($h $args*) ?hk))
      else
        evalTactic (← `(tactic|
          refine' Equiv.ev_bind_any (by intros; rfl) ?he ($h $args*) ?hk))
    else
      if left then
        evalTactic (← `(tactic| refine' Equiv.ev_bind_fuel_left $n ?he ($h $args*) ?hk))
      else
        evalTactic (← `(tactic| refine' Equiv.ev_bind_fuel $n ?he ($h $args*) ?hk))
    evalTactic (← `(tactic|
      case he =>
        try simp only [Equiv.Loop.i32_cI32, Equiv.Loop.i32_toS_len]
        first | done | rfl))
    for nm in names do
      evalTactic (← `(tactic| case $nm:ident => first | assumption | bstr_arg | cstr_arg | contract_arg | strlist_arg))
    -- The C result has a name the script can use: `r_<function>`.
    let res := mkIdent (Name.mkSimple s!"r_{cf.getString!}")
    if any || mono then
      evalTactic (← `(tactic| case' hk => intro $res:ident _ _ hreq hq))
    else
      evalTactic (← `(tactic|
        case' hk => intro $(mkIdent `fuel) $(mkIdent `hfuel) $res:ident _ _ hreq hq))
    Equiv.Loop.callTail
    return
  throwError "ev_call: no theorem in the context applies to {cf}: {c}"

/-- The first step of the port's side: what its binds start with. -/
partial def Equiv.Loop.rustHead (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``Bind.bind 6 then Equiv.Loop.rustHead (e.getArg! 4)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then Equiv.Loop.rustHead (e.getArg! 2)
  else e
open Lean Elab Tactic Meta in
/-- A test at the start of both sides under the fuel bound, where a branch
calls a function with a loop: the test is on a `Bool` a callee returned
(`y = true` on the Rust side), and each case of it takes the branch on
both sides, still under the bound, so that `ev_call` can take that call.
A test where no branch calls such a function stays for the steps after
the bound is fixed, as before. -/
elab "ev_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Exists 2 do throwError "ev_split: not under a fuel bound"
  -- ∃ n, ∀ fuel, n ≤ fuel → Agree R (C fuel) r, with `fuel` a variable.
  let found ← lambdaTelescope (goal.getArg! 1) fun _ b => forallTelescope b fun xs body => do
    let body := body.consumeMData
    unless xs.size == 2 && body.isAppOfArity ``Equiv.Agree 5 do return none
    let fuel := xs[0]!
    let c := body.getArg! 3
    let r := Equiv.Loop.rustHead (body.getArg! 4)
    unless c.isAppOfArity ``ite 5 && r.isAppOfArity ``ite 5 do return none
    -- A call at the fuel of a function with a loop, in a branch.
    let mut loops := false
    for e in [c.getArg! 3, c.getArg! 4] do
      for n in e.getUsedConstants do
        if !loops && (e.find? fun x =>
            x.getAppFn.isConstOf n && x.getAppArgs.contains fuel).isSome then
          loops ← Equiv.Loop.hasLoop n
    unless loops do return none
    let p := (r.getArg! 1).consumeMData
    unless p.isAppOfArity ``Eq 3 && (p.getArg! 1).isFVar && (p.getArg! 2).isConstOf ``Bool.true do
      return none
    return some (p.getArg! 1)
  let some y := found
    | throwError "ev_split: no test on a Bool at the start of both sides before a call with a loop"
  let y ← Term.exprToSyntax y
  evalTactic (← `(tactic|
    cases h : $y:term <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte] at h ⊢))

/-- The C `int` `c` (a callee's result, which its theorem relates to the
port's) is from here on written as the Rust `i32` `r` it converts from. -/
macro "rust_i32 " c:ident " as " r:ident : tactic => `(tactic| (
    have hex : ∃ p, $c = Equiv.Loop.cI32 p := ⟨Equiv.i32 $c, rfl⟩
    obtain ⟨$r, hex⟩ := hex
    subst hex
    try simp only [Equiv.Loop.i32_cI32] at *))

/-- The result of a Rust search that counts an `i32` from a non-negative
start by 1 while it is below a length, and returns the count or -1, is
below that length. The goal is
`∀ i, 0 ≤ i.val → ∀ p, rf i = .ok p → p.val < len`; `eq` unfolds `rf` once.
What the loop calls stays folded: nothing is needed of it. -/
syntax "rust_count_below" "(" &"rf" ":=" term ")" "(" &"len" ":=" term ")"
  "(" &"eq" ":=" term ")" : tactic
macro_rules
  | `(tactic| rust_count_below (rf := $rf) (len := $len) (eq := $eq)) => `(tactic| (
      refine Equiv.result_range $rf (fun i => $len - i.val.toNat) (fun i => 0 ≤ i.val) _ ?_
      intro i hi ih p h
      rw [$eq:term] at h
      simp only [Aeneas.Std.lift] at h
      have hc := (Equiv.hcast_usize_val i (by decide)).1 hi
      repeat' first
        | (simp only [Aeneas.Std.bind_ok, Aeneas.Std.Result.ok.injEq] at h; done)
        | (obtain ⟨_, hx, h⟩ := Equiv.bind_eq_ok h)
        | split at h
      all_goals simp only [Aeneas.Std.Result.ok.injEq] at *
      all_goals subst_vars
      all_goals (try have hadd := Equiv.iadd_ok (by assumption))
      all_goals first
        | scalar_tac
        | (have : ((-1)#i32 : Aeneas.Std.I32).val = -1 := by decide
           omega)
        | (refine ih _ ?_ ?_ _ (by assumption) <;> scalar_tac)))

/-- `h : f .. = .ok p`, for a Rust function `f` that ends by calling
another: unfolds the definitions `xs` in `h` and drops the steps before the
last call, so that `h` says the last call returned `p`. -/
syntax "rust_last_call " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rust_last_call $h:ident [$xs,*]) => `(tactic| (
      simp only [$xs,*] at $h:ident
      repeat (obtain ⟨_, _, $h⟩ := Equiv.bind_eq_ok $h)))

/-- A function that calls one with a loop and may have a loop of its own
after it: both sides unfolded, the steps and calls up to and with the
last call of a function with a loop, and from there a fuel `fuel ≥ N`. If
no callee has a loop, the bound is `N`. A test before a later such call
splits both sides under the bound (`ev_split`). -/
syntax "ev_run" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| ev_run [$xs,*] $n) => `(tactic| focus (
      ev_intro [$xs,*]
      repeat' (ev_steps; first | ev_call $n | ev_split)
      all_goals try (refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩)))

/-- One fact of an invariant. -/
syntax "inv_fact" : tactic
macro_rules
  | `(tactic| inv_fact) => `(tactic| first
    | (with_reducible assumption)
    | (refine Or.inl ?_; inv_fact)
    | (refine Or.inr ?_; repeat' (apply And.intro); all_goals inv_fact)
    | (simp only [equiv_mem, equiv_loop, *]; done)
    | (rw [Equiv.Loop.agg_get_write_other]
       on_goal 2 => first | (simp only [equiv_mem, equiv_loop]; done) | (simp only [equiv_mem, equiv_loop]; omega) | omega
       first | (with_reducible assumption) | (simp only [equiv_mem, equiv_loop, *]; done))
    | (simp only [equiv_mem, equiv_loop, Except.ok.injEq, Achates.Ptr.obj.injEq, true_and, *]
       loop_arith)
    | (simp only [Aeneas.Std.UScalar.ofNatCore_val_eq]
       exact Equiv.Loop.range_succ (by assumption) (by assumption))
    | exact Equiv.Loop.range_nil _
    | loop_arith
    | rfl
    | decide)

/-- Proves an invariant, or a loop's result relation, of the form
`∃ d.., m' = (the caller's memory and the locals' blocks) ∧ facts`. -/
macro "inv_close" : tactic => `(tactic| (
    repeat (apply Exists.intro)
    refine ⟨by first | rfl | assumption | exact Equiv.unchanged_refl _, ?_⟩
    repeat' (apply And.intro)
    all_goals inv_fact))

/-- Refutes a leaf whose path conditions contradict each other: the C side
and the Rust side tested the same byte and took different branches. -/
macro "path_contra" : tactic => `(tactic| first
    | (exfalso
       simp_all only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat, Equiv.Loop.char_toNat_eq, Equiv.Loop.toNat_add_cast,
         List.getElem_drop, Nat.reduceLT, ↓reduceIte,
         decide_true, decide_false, true_or, or_true, or_false, false_or, one_ne_zero,
         Nat.one_ne_zero, Nat.reduceEqDiff]
       done)
    | (exfalso; loop_arith))

/-- Closes a leaf of one pass of a loop body. -/
macro "pass_leaf" : tactic => `(tactic| first
    | ((with_reducible refine Equiv.pass_done ?_); inv_close)
    | ((with_reducible refine Equiv.pass_yield _ ?_ ?_)
       · inv_close
       · loop_arith)
    | ((with_reducible refine Equiv.pass_yield2 _ _ ?_ ?_)
       · inv_close
       · loop_arith)
    | ((with_reducible refine Equiv.pass_yield3 _ _ _ ?_ ?_)
       · inv_close
       · loop_arith)
    | ((with_reducible refine Equiv.pass_stop ?_); simp only [Equiv.Stop])
    | ((with_reducible refine Equiv.pass_undef ?_); simp only [Equiv.Undefined])
    | path_contra
    -- The two sides tested the same truth values and took different
    -- branches.
    | (exfalso; simp_all [Equiv.Loop.cU8]; done))

open Lean Elab Tactic Meta in
/-- Succeeds when the goal's C side starts with a loop: the first step of
its chain of binds is `(forIn (Fuel.mk _) _ _).run _`. -/
elab "at_loop" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let mut c := goal
  if goal.isAppOfArity ``Equiv.Agree 5 then c := goal.getArg! 3
  else if goal.isAppOfArity ``Equiv.Pass 10 then c := goal.getArg! 8
  else throwError "at_loop: not an Agree or Pass goal"
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  unless c.isAppOfArity ``StateT.run 5 do throwError "at_loop: no"
  let x := c.getArg! 3
  unless x.isAppOf ``ForIn.forIn do throwError "at_loop: no"
  unless (x.getArg! 1).isConstOf ``Achates.Fuel do throwError "at_loop: no"

/-- `Unchanged`, for a memory in the normal form: the caller's blocks and
the call's, all dead. -/
macro "unchanged_loop" : tactic => `(tactic| (
    repeat (refine Equiv.Loop.unchanged_push ?_ ?_)
    · exact Equiv.Loop.unchanged_base _ _ _ _ _
    all_goals first | rfl | (simp only [Equiv.kill]; done)))

/-- A region of the result's memory, from a region of the caller's. -/
macro "region_close" : tactic => `(tactic| (
    refine Equiv.region_frame (m := $(Lean.mkIdent `m)) ?_ ?_
    · try simp only [Equiv.Loop.slice_drop_val, Equiv.Loop.slice_from_val, Equiv.Loop.list_slice_zero]
      first
      | assumption
      | (refine Equiv.Loop.region_drop ?_ _ ?_ <;> first | assumption | loop_arith)
      | (refine Equiv.Loop.region_take ?_ _
         first
         | assumption
         | (refine Equiv.Loop.region_drop ?_ _ ?_ <;> first | assumption | loop_arith))
    · loop_frame))

/-- A `bstr` result: its members as the locals hold them, its bytes a part
of an argument's region. -/
macro "bstr_result" : tactic => `(tactic| (
    unfold Equiv.IsBstr
    refine ⟨?_, ?_⟩
    · inv_fact
    · apply Exists.intro
      refine ⟨?_, ?_, ?_⟩
      · with_reducible assumption
      · (first | inv_fact | (simp only [equiv_mem, equiv_loop, Except.ok.injEq, *]; congr 1; loop_arith))
      · region_close))

macro_rules
  | `(tactic| bstr_arg) => `(tactic| bstr_result)

macro_rules
  | `(tactic| cstr_arg) => `(tactic| (
      unfold Equiv.IsCStr
      refine Equiv.region_frame (by assumption) ?_
      loop_frame))

/-- Closes a leaf of the whole function: both sides returned, or both stopped. -/
macro "loop_leaf" : tactic => `(tactic| (
    simp only [Equiv.agree_ok_ok, Equiv.agree_ok_fail, Equiv.agree_err_ok,
      Equiv.agree_err_fail, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok, Equiv.Stop,
      Equiv.Undefined]
    first
      | done
      | (refine ⟨?_, ?_⟩
         · first
           | unchanged_loop
           | assumption
           | exact Equiv.unchanged_refl _
           | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
           | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
           | pop_frame
         · first
           | bstr_result
           | (simp only [Equiv.Loop.i32_cI32, Equiv.Loop.i32_toS_ofInt]; done)
           | rfl
           | (simp only [equiv_unfold, Equiv.Loop.cU8]; with_reducible rfl)
           | ((try simp only [Bool.not_eq_true] at *); simp only [*]; first | done | rfl | decide)
           | (simp_all only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat]; done)
           | (simp only [Equiv.Loop.sofBool_bne0]
              simp_all only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat]
              done)
           | loop_arith)
      | path_contra))

/-- Symbolic execution up to the function's end or its next loop. Closes
the branches that ended; the goals left are at a loop. -/
macro "loop_run" : tactic => `(tactic| (
    repeat' (first
      | ((fail_if_success at_loop); sym_step_loop)
      -- At a loop on the C side, with a test the C side took before still
      -- ahead on the Rust side.
      | (at_loop; head_split <;> try (exfalso; loop_arith)))
    all_goals try ((fail_if_success at_loop); first | (goal_has Equiv.Pass; pass_leaf) | (goal_lacks Equiv.Pass; loop_leaf))))

/-- What the loop tier does first: names what the `bstr` hypotheses hold
(`bstr_cases`, by the generator, comes before), adds the length bounds,
takes the fuel bound `n` and unfolds both sides. -/
syntax "loop_intro" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| loop_intro [$xs,*] $n) => `(tactic| (
      add_len_bounds
      add_usize_bounds
      simp only [Aeneas.Std.Slice.length, Nat.reducePow] at *
      refine ⟨$n, fun $(Lean.mkIdent `fuel) $(Lean.mkIdent `hfuel) => ?_⟩
      simp only [StateT.run_bind, Equiv.except_bind_ok, Achates.Mem.storeAgg, $xs,*]))

open Lean Elab Tactic Meta in
/-- Names the parts of a Rust loop state that is a tuple. -/
elab "destruct_prod" x:ident : tactic => withMainContext do
  let mut fv ← getFVarId x
  for _ in [0:8] do
    let ty ← withMainContext do whnfR (← inferType (.fvar fv))
    unless ty.isAppOfArity ``Prod 2 do break
    let g ← getMainGoal
    let alts ← g.cases fv
    let some alt := alts[0]? | throwError "destruct_prod: no case"
    replaceMainGoal [alt.mvarId]
    let fields : Array Expr := alt.fields
    match fields[1]? with
    | some (Expr.fvar f2) => fv := f2
    | _ => break

/-- The loop rule at the loop the goal's C side starts with: `rf` is the
Rust loop function of its state, `inv` relates the C loop state and memory
to that state, `measure` bounds the passes left, `post` relates the two
sides where the loop ends, `start` is the Rust state the loop starts from
and `eq` unfolds `rf` once; `out` names the Rust state the loop ends in. Proves one pass, the invariant at the start and
the fuel bound; leaves the rest of the function, from a state `post`
describes. -/
syntax "loop_rule" "(" &"rf" ":=" term ")" "(" &"inv" ":=" term ")" "(" &"post" ":=" term ")"
  "(" &"measure" ":=" term ")" "(" &"start" ":=" term ")" "(" &"eq" ":=" term ")"
  "(" &"out" ":=" ident ")" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

/-- The loop rule applied, in a function (`Agree`) or inside a pass of an
enclosing loop (`Pass`): leaves the goals `step`, `init`, `fuel`, `rest`. -/
syntax "loop_apply" "(" &"rf" ":=" term ")" "(" &"inv" ":=" term ")" "(" &"post" ":=" term ")"
  "(" &"measure" ":=" term ")" "(" &"start" ":=" term ")" : tactic
macro_rules
  | `(tactic| loop_apply (rf := $rf) (inv := $inv) (post := $post) (measure := $mu)
      (start := $s0)) => `(tactic| (
      try simp only [bind_assoc, Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_assoc]
      first
        | (with_reducible_and_instances
            refine Equiv.agree_bind (Q := $post)
              (Equiv.forIn_agree (rf := $rf) (Inv := $inv) (μ := $mu) _ ?step _ _ _ $s0 ?init ?fuel)
              ?rest)
        | (with_reducible_and_instances
            refine Equiv.agree_bind_left (Q := $post)
              (Equiv.forIn_agree (rf := $rf) (Inv := $inv) (μ := $mu) _ ?step _ _ _ $s0 ?init ?fuel)
              ?rest)
        | (with_reducible_and_instances
            refine Equiv.pass_bind (Q' := $post)
              (Equiv.forIn_agree (rf := $rf) (Inv := $inv) (μ := $mu) _ ?step _ _ _ $s0 ?init ?fuel)
              ?rest)))

/-- One pass of a loop the loop rule takes, from the invariant: `eq`
unfolds the Rust loop once, and `xs` run the pass. -/
syntax "loop_pass" "(" &"eq" ":=" term ")" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| loop_pass (eq := $eq) [$xs,*]) => `(tactic| (
      intro _ _ s hinv
      destruct_prod s
      try simp only [] at hinv
      casesm* ∃ _, _, _ ∧ _
      subst_vars
      rw [$eq:term]
      simp only [StateT.run_bind, Equiv.except_bind_ok, eq_self, ↓reduceIte, $xs,*]
      repeat' sym_step_loop
      all_goals first
        | pass_leaf
        -- The C side left the loop where the Rust side takes one more
        -- turn to return.
        | (rw [$eq:term]
           simp (config := { decide := true }) only [↓reduceIte, $xs,*]
           repeat' sym_step_loop
           all_goals pass_leaf)))

macro_rules
  | `(tactic| loop_rule (rf := $rf) (inv := $inv) (post := $post) (measure := $mu)
      (start := $s0) (eq := $eq) (out := $out) [$xs,*]) => `(tactic| (
      loop_apply (rf := $rf) (inv := $inv) (post := $post) (measure := $mu) (start := $s0)
      case step => loop_pass (eq := $eq) [$xs,*]
      case init => inv_close
      case fuel => loop_arith
      case' rest =>
        intro _ _ $out hpost
        casesm* ∃ _, _, _ ∧ _
        subst_vars
        cat_facts))

/-- The loop rule at a loop whose body has loops of its own: as `loop_rule`,
but one pass is only run up to its first loop (`loop_run`), and the script
goes on there: the goals of the pass come first, then the rest of the
function. `names` are the parts of the Rust state, for the invariants of
the loops inside. -/
syntax "loop_nest" "(" &"rf" ":=" term ")" "(" &"inv" ":=" term ")" "(" &"post" ":=" term ")"
  "(" &"measure" ":=" term ")" "(" &"start" ":=" term ")" "(" &"eq" ":=" term ")"
  "(" &"names" ":=" ident+ ")" "(" &"out" ":=" ident ")" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| loop_nest (rf := $rf) (inv := $inv) (post := $post) (measure := $mu)
      (start := $s0) (eq := $eq) (names := $ns*) (out := $out) [$xs,*]) => do
    let intro ← if ns.size == 1 then `(tactic| intro _ _ $(ns[0]!):ident hinv)
      else `(tactic| (intro _ _ s hinv; obtain ⟨$ns,*⟩ := s))
    `(tactic| (
      loop_apply (rf := $rf) (inv := $inv) (post := $post) (measure := $mu) (start := $s0)
      case init => inv_close
      case fuel => loop_arith
      case' rest =>
        intro _ _ $out hpost
        casesm* ∃ _, _, _ ∧ _
        subst_vars
      case' step =>
        $intro
        try simp only [] at hinv
        casesm* ∃ _, _, _ ∧ _
        subst_vars
        rw [$eq:term]
        simp only [StateT.run_bind, Equiv.except_bind_ok, $xs,*]
        loop_run))

/-- The loop rule under the fuel bound (`ev_run`'s), at a loop of the
function's own that a call of a function with a loop follows: the loop
runs the same at every larger fuel (`fuel_mono`), so the bound stays open
for that call (`ev_bind_loop`); one pass is `loop_rule`'s, and the loop
needs the measure at the start, and one more, as fuel. Leaves the rest of
the function under the bound, from a state `post` describes. -/
syntax "ev_loop" "(" &"rf" ":=" term ")" "(" &"inv" ":=" term ")" "(" &"post" ":=" term ")"
  "(" &"measure" ":=" term ")" "(" &"start" ":=" term ")" "(" &"eq" ":=" term ")"
  "(" &"out" ":=" ident ")" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| ev_loop (rf := $rf) (inv := $inv) (post := $post) (measure := $mu)
      (start := $s0) (eq := $eq) (out := $out) [$xs,*]) => `(tactic| (
      refine' Equiv.ev_bind_loop (Q := $post) ?mono ($mu $s0 + 1) ?loop ?hk
      case mono => fuel_mono
      case loop =>
        intro _ _
        refine Equiv.forIn_agree (rf := $rf) (Inv := $inv) (μ := $mu) _ ?step _ _ _ $s0 ?init ?fuel
        case step => loop_pass (eq := $eq) [$xs,*]
        case init => inv_close
        case fuel => loop_arith
      case' hk =>
        intro _ _ $out _ hpost
        casesm* ∃ _, _, _ ∧ _
        subst_vars
        cat_facts))

open Lean Elab Tactic Meta in
/-- `bstr_cases` on every `IsBstr` hypothesis and `cstr_cases` on every
`IsCStr` hypothesis. -/
elab "loop_cases" : tactic => withMainContext do
  let mut bs : Array Name := #[]
  let mut cs : Array Name := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``Equiv.IsBstr then bs := bs.push d.userName
    if ty.isAppOf ``Equiv.IsCStr then cs := cs.push d.userName
  for n in bs do
    evalTactic (← `(tactic| bstr_cases $(mkIdent n):ident))
  for n in cs do
    evalTactic (← `(tactic| cstr_cases $(mkIdent n):ident))

/-- Tier 3: the loop tier's symbolic execution for a C side without a loop
of its own (`memchr`, `strchr` and pointer difference over regions, against
the port's loops). A theorem with a C loop takes `loop_rule` and an
invariant after `loop_run`. -/
syntax "equiv_tier3" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| equiv_tier3 [$xs,*]) => withMainContext do
    -- The static strings: with `h_statics`, each C object of the unfold
    -- list (a constant of type `Achates.Ptr`) is tried against each Aeneas
    -- slice constant; a pair `static_region` proves gives the region of
    -- the C object, and the slice constant then stays folded.
    let mut ps : Array Ident := #[]
    let mut ss : Array Ident := #[]
    for x in xs.getElems do
      let t := x.raw[2]
      if t.isIdent then
        let n ← realizeGlobalConstNoOverload t
        let ty := (← getConstInfo n).type
        if ty.isConstOf ``Achates.Ptr then ps := ps.push ⟨t⟩
        else if ty.isAppOf ``Aeneas.Std.Slice then ss := ss.push ⟨t⟩
    let mut folded : Array Syntax := #[]
    if let some hd := (← getLCtx).findFromUserName? `h_statics then
      let hty ← whnfR (← instantiateMVars hd.type)
      if hty.isAppOfArity ``Equiv.StaticsReady 2 then
        let m ← Term.exprToSyntax (hty.getArg! 1)
        let h := mkIdent `h_statics
        let mut k := 0
        for p in ps do
          for c in ss do
            let hn := mkIdent (Name.mkSimple s!"h_static_{k}")
            let saved ← saveState
            try
              evalTactic (← `(tactic|
                have $hn : Equiv.IsCStr $m $p $c := by static_region $h))
              evalTactic (← `(tactic| simp only [Equiv.IsCStr, $p:ident] at $hn:ident))
              folded := folded.push c.raw
              k := k + 1
            catch e =>
              if e.isRuntime then throw e
              saved.restore
    let keep := xs.getElems.filter fun x => !folded.contains x.raw[2]
    let kept : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma "," := .ofElems keep
    evalTactic (← `(tactic| (
      loop_cases
      loop_intro [$kept,*] 0
      loop_run)))

/-- Two facts about a test of one byte that a walk of a C string needs,
added where they hold: the terminator fails the test (so a byte that
passes it is inside the string), and a byte that passes it is ASCII (so
its comparison as `char` and as `u8` agree). -/
syntax "byte_test_facts" ident : tactic
macro_rules
  | `(tactic| byte_test_facts $f) => `(tactic| (
      try (
        have h_test_nul : $f 0#u8 = .ok false := by simp [$f:ident])
      try (
        have h_test_ascii : ∀ c, $f c = .ok true → c.val < 128 := by
          intro c h
          simp only [$f:ident] at h
          repeat' (split at h)
          all_goals (try simp at h)
          all_goals (try scalar_tac))))
