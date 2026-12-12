import Equiv.CallSteps
/-!
A function whose work is calls of functions that have theorems, with
`bstr` values passed on and returned (`bstr_strip_linebreaks`).

* `static_strings`: the string literals of the C side as C strings of the
  Rust side's literals, from `h_statics`.
* `toS_len_sub`: a length minus a constant passed as an `int`.
* `u_storeBytes`, `store_under`: a store to a local after a call, when the
  memory is known only as `Unchanged` from the one before the call.
* `call_facts`: what a callee's theorem says about a `bstr` it returned.
* `call_leaf`: a returned `bstr` that a callee returned, in the memory the
  caller leaves (`IsBstr.move`).
* `calls_run`: the loop tier's run with these steps.
-/
open Achates
namespace Equiv

theorem unchanged_modify {m₀ m' : Mem} (h : Unchanged m₀ m') {b : Nat}
    (hb : b < m₀.blocks.size) (f : Block → Block) :
    Unchanged { m₀ with blocks := m₀.blocks.modify b f }
      { m' with blocks := m'.blocks.modify b f } := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa only [Array.size_modify] using h1, ?_, ?_⟩
  · intro i hi
    simp only [Array.size_modify] at hi
    have := h2 i hi
    simp only [Array.getElem?_modify, Array.getElem_modify, this, Option.map_some]
    split <;> rfl
  · intro i hi hk
    simp only [Array.size_modify] at hi hk
    have := h3 i hi hk
    show (m'.blocks.modify b f)[i].live = false
    rw [Array.getElem_modify]
    rw [if_neg (by omega)]
    exact this

theorem accessOk_lt {m : Mem} {b : Nat} {off : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b off n al w) : b < m.blocks.size := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact h.elim

/-- A store to a block of `m₀`, in a memory that keeps `m₀`'s blocks: the
memory after keeps the blocks of `m₀` with the same store made. -/
theorem u_storeBytes {m₀ m' : Mem} {b : Nat} {off : Int} {bs : Array MByte} {al : Nat}
    (h : Unchanged m₀ m') (ha : AccessOk m₀ b off bs.size al true) :
    ∃ m2, (Mem.storeBytes (.obj b off) bs al).run m' = .ok ((), m2) ∧
      Unchanged { m₀ with blocks := m₀.blocks.modify b fun blk =>
        { blk with data := write blk.data off.toNat bs } } m2 :=
  ⟨_, s_storeBytes (Loop.unchanged_access h ha), unchanged_modify h (accessOk_lt ha) _⟩

/-- A Rust side that ends with a call, as one that binds the call's result
and returns it: the form `call_step` takes. -/
theorem agree_tail {α β : Type} {R : α → Mem → β → Prop} {x : Except Err (α × Mem)}
    {r : Aeneas.Std.Result β} (h : Agree R x (r >>= fun y => .ok y)) : Agree R x r := by
  rwa [show (r >>= fun y => Aeneas.Std.Result.ok y) = r from bind_pure r] at h

/-- The left fact, and the right one with the left one known. -/
theorem and_of_left {a b : Prop} (ha : a) (hb : a → b) : a ∧ b := ⟨ha, hb ha⟩

theorem sw_sext (x : BitVec 32) : (BitVec.ofInt 64 x.toInt).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  have := x.isLt
  norm_num
  split <;> omega

theorem sw_sub (a b : BitVec 64) : (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  omega

theorem len_sub_aux (N : Nat) (hN : N = 32 ∨ N = 64) (a : BitVec N) (n len : Nat)
    (ha : a.toNat = len) :
    (a - BitVec.ofNat N n).setWidth 32 =
      (BitVec.ofNat 64 len - BitVec.ofInt 64 (BitVec.ofInt 32 (n : Int)).toInt).setWidth 32 := by
  subst ha
  have h5 : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := by simp
  have h3 : ∀ k : Nat, (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := fun k => by simp
  rw [sw_sub, sw_sext, h5, h3]
  rcases hN with rfl | rfl
  · simp only [BitVec.setWidth_eq, BitVec.ofNat_toNat]
  · rw [sw_sub, h3]
    congr 1

theorem hcast_len_sub_nat {α : Type} (s : Aeneas.Std.Slice α) (n : Nat) (h) :
    Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.core.num.Usize.wrapping_sub (Aeneas.Std.Slice.len s) (Aeneas.Std.Usize.ofNat n h)) =
      Equiv.i32 (UInt.toS 32 (UInt.ofNat 64 s.val.length -
        SInt.toU 64 (OfNat.ofNat n : Achates.SInt 32))) := by
  have hlen : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  have hb : (Aeneas.Std.Usize.ofNat n h).bv = BitVec.ofNat System.Platform.numBits n :=
    Aeneas.Std.Usize.ofNat_bv n h
  show (⟨(@HSub.hSub (BitVec System.Platform.numBits) (BitVec System.Platform.numBits) _ _
      (Aeneas.Std.Slice.len s).bv (Aeneas.Std.Usize.ofNat n h).bv).setWidth 32⟩ : Aeneas.Std.I32) =
    ⟨((BitVec.ofNat 64 s.val.length) - BitVec.ofInt 64 (BitVec.ofInt 32 (n : Int)).toInt).setWidth 32⟩
  rw [hb]
  exact congrArg _ (len_sub_aux _ System.Platform.numBits_eq _ n _ hlen)
/-- A slice's length minus a constant, computed as `usize` and passed as an
`i32`: what the C side computes as `size_t` and passes as `int`. The
constant is a numeral on both sides. -/
theorem hcast_len_sub {α : Type} (s : Aeneas.Std.Slice α) (n : Nat) (h) :
    Aeneas.Std.UScalar.hcast .I32
        (Aeneas.Std.core.num.Usize.wrapping_sub (Aeneas.Std.Slice.len s)
          (Aeneas.Std.Usize.ofNat (no_index (@OfNat.ofNat Nat n (instOfNatNat n))) h)) =
      Equiv.i32 (UInt.toS 32 (UInt.ofNat 64 s.val.length -
        SInt.toU 64 (OfNat.ofNat n : Achates.SInt 32))) :=
  hcast_len_sub_nat s n h

end Equiv

open Lean Elab Tactic Meta in
/-- The string literals of the C side as C strings of the Rust side's
literals. From the list: each constant of type `Achates.Ptr` is a C object,
each other constant is a Rust function, whose slice literals
(`Array.to_slice (Array.make ..)`) are tried against each object. A pair
`static_region` proves from `h_statics` becomes a hypothesis
`h_static_<k> : IsCStr m p s`. Each is proved with nothing else in the
context. -/
elab "static_strings" "[" xs:ident,* "]" : tactic => withMainContext do
  let mut ps : Array Ident := #[]
  let mut strs : Array Expr := #[]
  for x in xs.getElems do
    let n ← realizeGlobalConstNoOverload x
    let info ← getConstInfo n
    if info.type.isConstOf ``Achates.Ptr then ps := ps.push x
    else if let some v := info.value? then
      let acc : Array Expr := #[]
      let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
        if e.isAppOf ``Aeneas.Std.Array.to_slice && !e.hasLooseBVars then
          if acc.contains e then acc else acc.push e
        else match e with
          | .app f a => go a (go f acc)
          | .lam _ t b _ => go b (go t acc)
          | .forallE _ t b _ => go b (go t acc)
          | .letE _ t v b _ => go b (go v (go t acc))
          | .mdata _ b => go b acc
          | .proj _ _ b => go b acc
          | _ => acc
      for e in go v acc do
        unless strs.contains e do strs := strs.push e
  let some hd := (← getLCtx).findFromUserName? `h_statics
    | throwError "static_strings: no `h_statics`"
  let hty ← whnfR (← instantiateMVars hd.type)
  unless hty.isAppOfArity ``Equiv.StaticsReady 2 do
    throwError "static_strings: `h_statics` is not `StaticsReady`"
  let m ← Term.exprToSyntax (hty.getArg! 1)
  let h := mkIdent `h_statics
  let mut k := 0
  for p in ps do
    for c in strs do
      let hn := mkIdent (Name.mkSimple s!"h_static_{k}")
      let cs ← Term.exprToSyntax c
      let saved ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $hn : Equiv.IsCStr $m $p $cs := by
            clear * - $h
            static_region $h))
        k := k + 1
      catch e =>
        if e.isRuntime then throw e
        saved.restore

open Lean Elab Tactic Meta in
/-- What a callee's theorem says about a `bstr` it returned (`hres`, left
whole by `call_step`): the `bstr`, its size, its length member, the bound
of the slice's length, and the block it points into, each as a
hypothesis. -/
elab "call_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOf ``Equiv.IsBstr do continue
    let h ← Term.exprToSyntax d.toExpr
    let y ← Term.exprToSyntax ((ty.getArg! 0).getArg! 2)
    evalTactic (← `(tactic| (
      obtain ⟨hbstr, hblock⟩ := $h
      have hsize := hbstr.1
      obtain ⟨-, -, -, hblen, -⟩ := id hbstr
      have hylen := Equiv.length_lt $y
      simp only [Aeneas.Std.Slice.length, Nat.reducePow] at hylen)))
    liftMetaTactic fun g => do return [← g.clear d.fvarId]
    return
  throwError "call_facts: no result of a call to take apart"

open Lean Elab Tactic Meta in
/-- A store to a local in a memory known only as `Unchanged` from one in
normal form (the memory a callee left): the memory after is a new one,
`Unchanged` from the normal form with the store made. -/
elab "store_under" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some st := goal.find? fun e =>
      e.isAppOfArity ``StateT.run 5 && (e.getArg! 3).isAppOfArity ``Achates.Mem.storeBytes 3 &&
      (e.getArg! 4).isFVar && ((e.getArg! 3).getArg! 0).isAppOfArity ``Achates.Ptr.obj 2
    | throwError "store_under: no store in a memory a callee left"
  let call := st.getArg! 3
  let mem := st.getArg! 4
  let ptr := call.getArg! 0
  let mut hyp : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    if (ty.getArg! 0).isFVar then continue
    if ty.getArg! 1 == mem then hyp := some d.toExpr
  let some hU := hyp | throwError "store_under: the memory is not known as `Unchanged`"
  let hU ← Term.exprToSyntax hU
  let b ← Term.exprToSyntax (ptr.getArg! 0)
  let off ← Term.exprToSyntax (ptr.getArg! 1)
  let bs ← Term.exprToSyntax (call.getArg! 1)
  let al ← Term.exprToSyntax (call.getArg! 2)
  evalTactic (← `(tactic| (
    obtain ⟨_, hrun, hU⟩ := Equiv.u_storeBytes (b := $b) (off := $off) (bs := $bs) (al := $al) $hU
      (by simp only [equiv_mem, equiv_loop, *] <;> omega)
    rw [hrun]
    clear hrun
    simp only [equiv_mem, equiv_loop, Array.size_push, *] at hU)))

/-- The first step of a side: what a run of binds starts with. -/
partial def Equiv.Slot.head (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``Bind.bind 6 then head (e.getArg! 4)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then head (e.getArg! 2)
  else e

open Lean Elab Tactic Meta in
/-- A test at the start of a side, kept as written (`hsplit`):
* a test a hypothesis already decides is taken that way, with no split;
* a test both sides make (as C's `x + 1` and the port's checked `x + 1`
  test for overflow) is split once, for both;
* the C side's overflow test is split alone, its hypothesis as written, so
  that the port's same test, met later, is taken by the first rule.
`split` would instead split each side's test apart and rewrite their
hypotheses, leaving a path where both pass on which the run first tries,
at length, to prove the path impossible. -/
elab "joint_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "joint_split: not an `Agree` goal"
  let test (e : Expr) : Option Expr :=
    if e.isAppOfArity ``ite 5 then some (e.getArg! 1).consumeMData else none
  let c := test (Equiv.Slot.head (goal.getArg! 3))
  let r := test (Equiv.Slot.head (goal.getArg! 4))
  for t in [r, c] do
    let some p := t | continue
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty == p || ty == mkNot p then
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| first | simp only [if_pos $h] | simp only [if_neg $h]))
        return
  let some p := c | throwError "joint_split: the C side does not start with a test"
  unless r == some p || (p.find? (·.isConstOf ``BitVec.saddOverflow)).isSome do
    throwError "joint_split: no test to split as written"
  let ps ← Term.exprToSyntax p
  evalTactic (← `(tactic|
    by_cases hsplit : $ps <;> first | simp only [if_pos hsplit] | simp only [if_neg hsplit]))

/-- Closes a leaf of a function that returns a `bstr`: an argument as it
came, or what a callee returned (`IsBstr.move`: it points into an
argument's block, which the caller's memory keeps). For a theorem stated
for use as a step of a caller, also the block the result points into
(`SameBlock`, `PtrBlock`): a callee's (`call_facts`), or an argument's. -/
macro "call_leaf" : tactic => `(tactic| (
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
    refine Equiv.and_of_left ?u ?b
    case u =>
      first
        | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
        | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
        | pop_frame
    case b =>
      intro hUf
      try (
        first | block_leaf | ptr_block_leaf
        with_reducible refine And.intro ?_ ?blk
        case blk => first | (with_reducible assumption) | same_block | ptr_block)
      first
        | bstr_result
        | (refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
           case hr => assumption
           case hs => assumption
           case hargs =>
             intro a ha
             simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
             subst ha
             exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
           case f1 => loop_frame
           case f2 => exact Equiv.unchanged_frame hUf)))

/-- The loop tier's run for a function whose work is calls: its steps, the
facts of a returned `bstr`, an argument that is a length minus a constant,
stores to locals after a call, `x + 1` on an `int` a callee returned, a
`bool` a callee returned tested as an `int` (`sofBool_bne0`, so that the
two sides' tests are one), a call on a literal that only the C side
makes (`lit_call_step`), and the tests of `joint_split` before `split`. -/
macro "calls_run" : tactic => `(tactic| (
    repeat' (first
      | call_facts
      | (simp only [Equiv.hcast_len_sub, Equiv.hcast_zero_sub_len, Equiv.Loop.sofBool_bne0])
      | store_under
      | rw [Equiv.Loop.sadd_one]
      | joint_split
      | ((fail_if_success at_loop); sym_step_loop)
      | (refine Equiv.agree_tail ?_
         first | call_step | (simp only [bind_assoc]; call_step))
      | lit_call_step
      | (simp only [bind_assoc]; lit_call_step)
      | (simp only [Prod.fst, Prod.snd]))
    all_goals try (first | call_leaf | loop_leaf)))
