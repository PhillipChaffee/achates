import Equiv.LoopTactic
import Equiv.Alloc
/-!
Static objects the C side reads, against what the port reads in their
place.

The generator pairs each static object a theorem's C side reads with the
port's counterpart of the same name, and writes one fact for the pair,
chosen by the two types (`src/equiv/sides/globals.rs`):

* a `char` array and a byte-slice constant: `IsCStr`, the slice's bytes
  and then a NUL;
* an array of integers and an array constant of the same width:
  `IsTable` (`Equiv/Tables.lean`);
* an array of `char *` and a function from an index to a byte slice:
  `StrTable`, here.

`static_global` proves any of them from `StaticsReady`, by following
`Statics.init` on the object's block; nothing is stated by hand for a
table.

The loop tier reads a `StrTable` with `table_step`, a rule of
`sym_step_loop` that only a theorem importing this module has: where the
port reads the table at a count, the slice it gets, and the C side's `p +
i` into the table and load of the `i`th pointer, become what the fact
says. A C `int` that counts as the port's `usize` does is `cI32u` of it.
-/
open Achates
namespace Equiv

/-- The C object `p` is an array of `n` pointers, the `i`th pointing to the
bytes of the slice `f i` and then a NUL: a table of C strings, which the
port reads as the function `f` of the index (`utf_bom[n]` as
`utf_bom(n)`). -/
def StrTable (m : Mem) (p : Ptr) (n : Nat)
    (f : Aeneas.Std.Usize → Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∃ b, p = .obj b 0 ∧ ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.align % 8 = 0 ∧ blk.data.size = 8 * n ∧
    ∀ i : Aeneas.Std.Usize, i.val < n → ∃ s q, f i = .ok s ∧
      CVal.decode (α := Ptr) (blk.data.extract (8 * i.val) (8 * i.val + 8)) = .ok q ∧
      Region m q (s.val ++ [⟨0⟩])

/-- The `i`th pointer of the table at block `b` is `q`: what `StrTable.at`
gives, for `tab_load`. -/
def TabEntry (m : Mem) (b : Nat) (i : Aeneas.Std.Usize) (q : Ptr) : Prop :=
  CVal.decode (α := Ptr) ((blockOf m b).data.extract (8 * i.val) (8 * i.val + 8)) = .ok q

/-- A table of strings in a static block of `m0`, in every memory that
extends `m0`. -/
theorem StrTable.of_block {m0 m : Mem} {b n : Nat} {d al ro kd par dt}
    {f : Aeneas.Std.Usize → Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) (hsz : d.size = 8 * n)
    (he : ∀ i : Aeneas.Std.Usize, i.val < n → ∃ s q, f i = .ok s ∧
      CVal.decode (α := Ptr) (d.extract (8 * i.val) (8 * i.val + 8)) = .ok q ∧
      Region m q (s.val ++ [⟨0⟩])) :
    StrTable m (.obj b 0) n f := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  exact ⟨b, rfl, _, hm, rfl, hal, hsz, he⟩

/-- The entry for the count `i`, below the table's length. -/
theorem StrTable.at {m : Mem} {b n : Nat} {f} (h : StrTable m (.obj b 0) n f)
    (i : Aeneas.Std.Usize) (hi : i.val < n) :
    ∃ s q, f i = .ok s ∧ TabEntry m b i q ∧ Region m q (s.val ++ [⟨0⟩]) := by
  obtain ⟨b', hb', blk, hb, -, -, -, he⟩ := h
  cases hb'
  obtain ⟨s, q, hs, hd, hr⟩ := he i hi
  exact ⟨s, q, hs, by rw [TabEntry, blockOf_eq hb]; exact hd, hr⟩

/-- `p + i` into a table of strings, `i` at most its length, in a memory
that keeps the caller's blocks. -/
theorem tab_add {m m' : Mem} {b n : Nat} {f} (h : StrTable m (.obj b 0) n f)
    (hf : ∀ j, j < m.blocks.size → m'.blocks[j]? = m.blocks[j]?) (i : Int)
    (h0 : 0 ≤ i) (h1 : i ≤ n) :
    (Ptr.add (.obj b 0) 8 i).run m' = .ok (.obj b (0 + i * 8), m') := by
  obtain ⟨b', hb', blk, hb, hl, -, hsz, -⟩ := h
  cases hb'
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hb2 : m'.blocks[b]? = some blk := by rw [hf b hlt, hb]
  exact run_add hb2 hl (by omega) (by rw [hsz]; push_cast; omega)

/-- The load of the `i`th pointer of a table of strings, in a memory that
keeps the caller's blocks: the entry. -/
theorem tab_load {m m' : Mem} {b n : Nat} {f} {i : Aeneas.Std.Usize} {q : Ptr}
    (h : StrTable m (.obj b 0) n f) (he : TabEntry m b i q)
    (hf : ∀ j, j < m.blocks.size → m'.blocks[j]? = m.blocks[j]?) (hi : i.val < n)
    (off : Int) (hoff : off = 0 + (i.val : Int) * 8) :
    (Mem.load Ptr (.obj b off)).run m' = .ok (q, m') := by
  obtain ⟨b', hb', blk, hb, hl, hal, hsz, -⟩ := h
  cases hb'
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hb2 : m'.blocks[b]? = some blk := by rw [hf b hlt, hb]
  subst hoff
  rw [TabEntry, blockOf_eq hb] at he
  refine run_load hb2 hl (by omega) ?_ ?_ ?_
  · show 0 + (i.val : Int) * 8 + 8 ≤ (blk.data.size : Int)
    rw [hsz]; push_cast; omega
  · right
    refine ⟨?_, hal⟩
    show (0 + (i.val : Int) * 8).toNat % 8 = 0
    omega
  · have : (0 + (i.val : Int) * 8).toNat = 8 * i.val := by omega
    show CVal.decode (blk.data.extract (0 + (i.val : Int) * 8).toNat
      ((0 + (i.val : Int) * 8).toNat + 8)) = _
    rw [this]
    exact he

/-! ## A C `int` that counts as a `usize` -/

/-- A Rust `usize` count as the C `int` a local holds. -/
def cI32u (i : Aeneas.Std.Usize) : Achates.I32 := ⟨BitVec.ofNat 32 i.val⟩

theorem toInt_cI32u (i : Aeneas.Std.Usize) (h : i.val < 2 ^ 31) :
    SInt.toInt (cI32u i) = i.val := by
  show (BitVec.ofNat 32 i.val).toInt = i.val
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have : i.val % 2 ^ 32 = i.val := Nat.mod_eq_of_lt (by omega)
  rw [this]
  split <;> omega

theorem cI32u_zero : cI32u 0#usize = (0 : Achates.I32) := rfl

/-- C's test of the count against a bound. -/
theorem cI32u_lt (i : Aeneas.Std.Usize) (k : Achates.I32) (h : i.val < 2 ^ 31) :
    (cI32u i < k) = ((i.val : Int) < k.toInt) := by
  show (SInt.toInt (cI32u i) < k.toInt) = _
  rw [toInt_cI32u i h]

/-- A count below `2^31` is below `usize`'s bound: `usize` has 32 bits at
least. -/
theorem usize_lt_of_lt {x : Nat} (h : x < 2 ^ 31) :
    x < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
  have h2 : 2 ^ 31 ≤ 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    show 31 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  omega

/-- C's `i + 1` on the count, as the port's. -/
theorem sadd_cI32u (i : Aeneas.Std.Usize) (h : i.val + 1 < 2 ^ 31) :
    SInt.add (cI32u i) 1 =
      .ok (cI32u (Aeneas.Std.UScalar.ofNatCore (i.val + 1) (usize_lt_of_lt h))) := by
  unfold SInt.add SInt.checked
  rw [toInt_cI32u i (by omega)]
  have h1 : SInt.toInt (1 : Achates.I32) = 1 := by decide
  rw [h1]
  split
  · show Except.ok (SInt.ofInt 32 ((i.val : Int) + 1)) = _
    congr 1
  · omega

end Equiv

open Lean Elab Tactic Meta in
/-- The table facts (`StrTable`) in the context: each hypothesis, with the
block its object is and the port's function. -/
def Equiv.Glob.tables : TacticM (Array (Expr × Expr × Expr)) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.StrTable 4 do continue
    let p ← whnf (ty.getArg! 1)
    unless p.isAppOfArity ``Achates.Ptr.obj 2 do continue
    out := out.push (d.toExpr, p.getArg! 0, ty.getArg! 3)
  return out

open Lean Elab Tactic Meta in
/-- The port's read of a table at a count, `f x`, where the Rust side's
next step is one: `x`. -/
def Equiv.Glob.rustRead? (r f : Expr) : MetaM (Option Expr) := do
  let mut r := r
  for _ in [0:64] do
    if r.isAppOfArity ``Bind.bind 6 then r := r.getArg! 4
    else if r.isAppOfArity ``Aeneas.Std.bind 4 then r := r.getArg! 2
    else break
  unless r.isApp do return none
  if ← isDefEq r.appFn! f then return some r.appArg! else return none

open Lean Elab Tactic Meta in
/-- The C side and the Rust side of an `Agree` or a `Pass` goal. -/
def Equiv.Glob.both : TacticM (Expr × Expr) := do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  if goal.isAppOfArity ``Equiv.Agree 5 then return (goal.getArg! 3, goal.getArg! 4)
  if goal.isAppOfArity ``Equiv.Pass 10 then return (goal.getArg! 8, goal.getArg! 9)
  throwError "table_step: not an Agree or Pass goal"

open Lean Elab Tactic Meta in
/-- The C side's next step and the Rust side, of an `Agree` or a `Pass`
goal. -/
def Equiv.Glob.sides : TacticM (Expr × Expr) := do
  let (c, r) ← Equiv.Glob.both
  let mut c := c
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  return (c, r)

open Lean Elab Tactic Meta in
/-- A hypothesis already in the context: with `entry`, one that says the
`a`th entry of the table at block `b` is some pointer (`TabEntry`);
otherwise one that says `a`, the port's read of a table at a count,
returns `.ok s` for some `s`. -/
def Equiv.Glob.named? (a b : Expr) (entry : Bool := false) : TacticM (Option Expr) :=
  withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if entry then
        if ty.isAppOfArity ``Equiv.TabEntry 4 then
          if (← isDefEq (ty.getArg! 1) b) && (← isDefEq (ty.getArg! 2) a) then
            return some d.toExpr
      else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isAppOfArity ``Aeneas.Std.Result.ok 2 then
        if ← isDefEq (ty.getArg! 1) a then return some d.toExpr
    return none

open Lean Elab Tactic Meta in
/-- One step at a table of strings (`StrTable`) or at a C `int` count held
as `cI32u`: the port's read of the table at a count, with the entry the
C side's load then finds (`StrTable.at`); the C side's `p + i` into the
table (`tab_add`) and its load of the `i`th pointer (`tab_load`); the
count's value, test and increment. Fails at once where the context has no
table and the goal no count. The port's `i + 1` on the count comes with
C's, as the same `usize`. -/
elab "table_step" : tactic => withMainContext do
  let tabs ← Equiv.Glob.tables
  let (cside, _) ← Equiv.Glob.both
  let count? := cside.find? fun e => e.isAppOfArity ``Equiv.cI32u 1 && !e.hasLooseBVars
  if tabs.isEmpty && count?.isNone then throwError "table_step: no table and no count"
  -- The count: its value, its test, its increment, each where the count
  -- is below 2^31.
  if let some e := count? then
    let xs ← Term.exprToSyntax (e.getArg! 0)
    for t in [← `(tactic| (
                have h31 : ($xs).val + 1 < 2 ^ 31 := by loop_arith
                rw [Equiv.sadd_cI32u $xs h31])),
              ← `(tactic| (
                have h31 : ($xs).val + 1 < 2 ^ 31 := by loop_arith
                rw [Equiv.Loop.usize_succ $xs (Equiv.usize_lt_of_lt h31)])),
              ← `(tactic| (
                have h31 : ($xs).val < 2 ^ 31 := by loop_arith
                fail_if_no_progress simp only [Equiv.toInt_cI32u $xs h31, Equiv.cI32u_lt $xs _ h31]))] do
      let s ← saveState
      try
        Tactic.withoutRecover <| evalTactic t
        return
      catch e =>
        if e.isRuntime then throw e
        s.restore
  if tabs.isEmpty then throwError "table_step: no table"
  let (c, r) ← Equiv.Glob.sides
  for (h, b, f) in tabs do
    let hs ← Term.exprToSyntax h
    -- The port reads the table: the entry at that count, which the C
    -- side's load may have named already.
    if let some x ← Equiv.Glob.rustRead? r f then
      let xs ← Term.exprToSyntax x
      if let some hr ← Equiv.Glob.named? (mkApp f x) b then
        let hrs ← Term.exprToSyntax hr
        evalTactic (← `(tactic| simp only [$hrs:term, Aeneas.Std.bind_ok, Equiv.result_bind_ok]))
        return
      let s ← saveState
      try
        Tactic.withoutRecover <| evalTactic (← `(tactic| (
          obtain ⟨s_tab, q_tab, hs_tab, he_tab, hr_tab⟩ := Equiv.StrTable.at $hs $xs (by loop_arith)
          simp only [hs_tab, Aeneas.Std.bind_ok, Equiv.result_bind_ok])))
        return
      catch e =>
        if e.isRuntime then throw e
        s.restore
  unless c.isAppOfArity ``StateT.run 5 do throwError "table_step: no step"
  let x := c.getArg! 3
  for (h, b, _) in tabs do
    let hs ← Term.exprToSyntax h
    if x.isAppOfArity ``Achates.Ptr.add 3 then
      let p ← whnf (x.getArg! 0)
      unless p.isAppOfArity ``Achates.Ptr.obj 2 do continue
      unless ← isDefEq (p.getArg! 0) b do continue
      evalTactic (← `(tactic| (
        rw [Equiv.tab_add $hs ?hf _ ?h0 ?h1]
        case hf => loop_frame
        case h0 => loop_arith
        case h1 => loop_arith)))
      return
    if x.isAppOfArity ``Achates.Mem.load 3 then
      let p ← whnf (x.getArg! 2)
      unless p.isAppOfArity ``Achates.Ptr.obj 2 do continue
      unless ← isDefEq (p.getArg! 0) b do continue
      -- The C side reads the entry before the port does: name it now, at
      -- the count the offset is of.
      if let some v := (p.getArg! 1).find? (·.isAppOfArity ``Aeneas.Std.UScalar.val 2) then
        let i := v.getArg! 1
        let named ← Equiv.Glob.named? i b (entry := true)
        if named.isNone then
          let is ← Term.exprToSyntax i
          evalTactic (← `(tactic| (
            obtain ⟨s_tab, q_tab, hs_tab, he_tab, hr_tab⟩ :=
              Equiv.StrTable.at $hs $is (by loop_arith))))
      evalTactic (← `(tactic| (
        rw [Equiv.tab_load $hs ?he ?hf ?hi _ ?hoff]
        case he => assumption
        case hf => loop_frame
        case hi => loop_arith
        case hoff => loop_arith)))
      return
  throwError "table_step: no step at a table"

/-- The loop tier's steps, with the tables of strings and the counts held
as `cI32u` in theorems that import this module. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| table_step)

/-- `Region m p bs` for a static object `p` from `h0 : init.run {} = .ok ((), m0)`
and `hx : Extends m0 m`: `static_region` with the initial memory already
named. -/
macro "region_of_init " h0:ident hx:ident : tactic => `(tactic| (
  try unfold Equiv.IsCStr
  refine Equiv.Region.of_block (Equiv.Eff.init (by eff_run) $h0) $hx ?_
  decide +kernel))

namespace Equiv

theorem usize_ofNatCore (i : Aeneas.Std.Usize) :
    ∃ k, ∃ h : k < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits, i = Aeneas.Std.UScalar.ofNatCore k h :=
  ⟨i.val, i.hmax, Aeneas.Std.UScalar.eq_of_val_eq (Aeneas.Std.UScalar.ofNatCore_val_eq _).symm⟩

end Equiv

open Lean Elab Tactic Meta in
/-- The entries of a table of strings, read off `Statics.init`'s writes to
its block (`Mem.storeList` of the pointers, from the block's start): for
each count, the port's slice, the pointer the C side reads and the bytes
it points to. `h0` and `hx` name the initial memory, as in
`region_of_init`. -/
elab "strtable_entries " h0:ident hx:ident : tactic => withMainContext do
  evalTactic (← `(tactic| intro i hi))
  let ty ← instantiateMVars (← getMainTarget)
  let some enc := ty.find? (·.isAppOfArity ``Equiv.encList 3)
    | throwError "strtable_entries: no list of pointers written to the table"
  let some (_, ps) := (enc.getArg! 2).listLit?
    | throwError "strtable_entries: the pointers are not a list literal"
  evalTactic (← `(tactic| (
    obtain ⟨k, hk, hik⟩ := Equiv.usize_ofNatCore i
    subst hik
    rw [Aeneas.Std.UScalar.ofNatCore_val_eq] at hi
    rw [Aeneas.Std.UScalar.ofNatCore_val_eq])))
  for j in [0:ps.length] do
    let some p := ps[j]? | continue
    let ps' ← Term.exprToSyntax p
    let js := Syntax.mkNumLit (toString j)
    evalTactic (← `(tactic| (
      by_cases hj : k = $js
      · subst hj
        refine ⟨_, $ps', rfl, by decide +kernel, ?_⟩
        region_of_init $h0 $hx)))
  evalTactic (← `(tactic| (exfalso; omega)))

/-- Proves `StrTable m p n f` for a static table of strings `p` from
`h : StaticsReady init m`: follows `init` on the table's block
(`eff_run`), and for each count has the kernel compute the port's slice,
the pointer `init` wrote there and the bytes of its string. -/
macro "static_strtable " h:ident : tactic => `(tactic| (
  obtain ⟨m0, h0, hx⟩ := $h
  show Equiv.StrTable _ (Achates.Ptr.obj _ 0) _ _
  refine Equiv.StrTable.of_block (Equiv.Eff.init (by eff_run) h0) hx (by decide +kernel)
    (by decide +kernel) ?_
  strtable_entries h0 hx))

/-- The fact the generator states for a static object and the port's
counterpart, whichever of `StrTable`, `IsTable` and `IsCStr` it is, from
`h : StaticsReady init m`. -/
macro "static_global " h:ident : tactic => `(tactic| first
  | static_strtable $h
  | static_table $h
  | static_region $h)

namespace Equiv

/-- What `OptCStr` says holds in a memory that keeps the blocks. -/
theorem OptCStr.frame {m m' : Mem} {p : Ptr} {s : Option (List Aeneas.Std.U8)}
    (h : OptCStr m p s) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    OptCStr m' p s := by
  cases s with
  | none => exact h
  | some s => exact region_frame h hf

theorem optCStr_none (m : Mem) (p : Ptr) : OptCStr m p none = (p = .null) := rfl

theorem optCStr_some (m : Mem) (p : Ptr) (s : List Aeneas.Std.U8) :
    OptCStr m p (some s) = Region m p (s ++ [⟨0⟩]) := rfl

end Equiv

attribute [equiv_loop] Equiv.optCStr_none Equiv.optCStr_some Option.getD_some Option.getD_none

/-- `Unchanged m m'` at the end of a function, as `loop_leaf` shows it:
the memory the loop started in, less the function's frame. -/
macro "unchanged_leaf" : tactic => `(tactic| first
  | unchanged_loop
  | assumption
  | exact Equiv.unchanged_refl _
  | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
  | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
  | pop_frame)

/-- Closes a leaf whose relation is an optional C string (`OptCStr`): the
memory `Unchanged`, as `loop_leaf` has it, and the string a loop's result
left in the caller's memory, in the memory after, which keeps the
caller's blocks as the memory is `Unchanged`. -/
macro "optcstr_leaf" : tactic => `(tactic| (
    goal_has Equiv.OptCStr
    try subst_vars
    simp only [Equiv.agree_ok_ok, Equiv.agree_ok_fail, Equiv.agree_err_ok,
      Equiv.agree_err_fail, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok, Equiv.Stop,
      Equiv.Undefined]
    first
      | done
      | (refine ⟨?_, ?_⟩
         · unchanged_leaf
         · simp only [Option.getD_some, Option.getD_none, Option.map_some, Option.map_none] at *
           first
           | rfl
           | (simp only [Equiv.optCStr_none]; done)
           | (refine Equiv.OptCStr.frame (by assumption) (Equiv.unchanged_frame ?_)
              unchanged_leaf)
           | (simp only [Equiv.optCStr_some]
              refine Equiv.region_frame (by assumption) (Equiv.unchanged_frame ?_)
              unchanged_leaf))))

/-- `loop_leaf`, with leaves whose result is an optional C string. -/
macro_rules
  | `(tactic| loop_leaf) => `(tactic| optcstr_leaf)
