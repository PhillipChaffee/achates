import Equiv.LoopWalk
/-!
Facts for a loop that counts over a C string with an `int` it keeps in
its state (`col_dup`: `while (src[length] > 31) length++`):

* `walk_add_idx`: `p + i`, the counter added to the string's start.
* `hcast_i8_gt`: the port's test of a byte as `i8` against a literal, as
  the C side's test of the `char` promoted to `int`.
* `cat_inside`: a byte that passed a test the NUL fails is before the
  string's end. `head_split` runs it after each split, for any test of a
  byte; `cat_lt_of_bne` and `cat_lt_of_val` are two shapes of it.
-/
open Achates
namespace Equiv.Loop

/-- `p + i`, for a C string at `p` and an index `i` up to its NUL. -/
theorem walk_add_idx {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) (s ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) (i : Nat) (hi : i ≤ s.length) :
    (Ptr.add (.obj b o) 1 (i : Int)).run m' = .ok (.obj b (o + (i : Int)), m') := by
  obtain ⟨blk, hb, hl, ho, hsz, -⟩ := region_blk hr hf
  simp only [List.length_append, List.length_singleton] at hsz
  rw [run_add hb hl (by omega) (by omega)]
  simp

/-- A byte read as `char` and promoted to `int` has the value the byte has
as `i8`. -/
theorem toS_cI8_toInt (x : Aeneas.Std.U8) : (SInt.toS 32 (cI8 x)).toInt = x.bv.toInt := by
  simp only [SInt.toS, SInt.ofInt, cI8, SInt.toInt, BitVec.toInt_ofInt]
  have := @BitVec.toInt_lt 8 x.bv
  have := @BitVec.le_toInt 8 x.bv
  simp only [Int.bmod]
  omega

/-- The port's `(c as i8) > n`, as the C side's `(int)(char)c > n`. -/
theorem hcast_i8_gt (x : Aeneas.Std.U8) (n : Nat) (h) :
    decide (Aeneas.Std.UScalar.hcast .I8 x > Aeneas.Std.I8.ofInt (no_index (OfNat.ofNat n)) h) =
      decide (SInt.toS 32 (cI8 x) > (no_index (OfNat.ofNat n) : Achates.I32)) := by
  have hn : (n : Int) ≤ 127 := h.2
  have hn0 : (0 : Int) ≤ n := Int.natCast_nonneg n
  apply decide_eq_decide.mpr
  change (Aeneas.Std.I8.ofInt (OfNat.ofNat n) h).val < (Aeneas.Std.UScalar.hcast .I8 x).val ↔
    (SInt.ofInt 32 (n : Int)).toInt < (SInt.toS 32 (cI8 x)).toInt
  rw [toS_cI8_toInt]
  have h2 : (SInt.ofInt 32 (n : Int)).toInt = n := by
    simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
    omega
  rw [h2]
  have h3 : (Aeneas.Std.I8.ofInt (OfNat.ofNat n) h).val = n := by
    simp [Aeneas.Std.I8.ofInt, Aeneas.Std.IScalar.ofInt]
    rfl
  have h4 : (Aeneas.Std.UScalar.hcast .I8 x).val = x.bv.toInt := by
    show (BitVec.zeroExtend 8 x.bv).toInt = x.bv.toInt
    simp only [BitVec.zeroExtend, BitVec.setWidth_eq]
  rw [h3, h4]

/-- A byte that passed a test the NUL fails is before the string's end. -/
theorem cat_lt_of_prop {P : Aeneas.Std.U8 → Prop} {s : List Aeneas.Std.U8} {i : Nat}
    (h : P (cat s i)) (h0 : ¬ P 0#u8) : i < s.length := by
  apply cat_lt_of_ne
  intro hz
  rw [hz] at h
  exact h0 h

end Equiv.Loop

open Lean Elab Tactic Meta in
/-- For each hypothesis `h : P (cat s i)` where `¬ P 0` is decided: adds
`i < s.length`, unless the context has it. Fails if it adds nothing. -/
elab "cat_inside" : tactic => withMainContext do
  let mut added := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless (← isProp ty) do continue
    let some c := ty.find? (·.isAppOfArity ``Equiv.Loop.cat 2) | continue
    let body ← kabstract ty c
    unless body.hasLooseBVars do continue
    let P := Expr.lam `x (mkConst ``Aeneas.Std.U8) body .default
    let s := c.getArg! 0
    let i := c.getArg! 1
    let fact ← mkAppM ``LT.lt #[i, ← mkAppM ``List.length #[s]]
    if (← getLCtx).any (fun e => !e.isImplementationDetail && e.type == fact) then continue
    let zero ← instantiateMVars (← Term.elabTermAndSynthesize (← `((0#u8 : Aeneas.Std.U8))) none)
    let h0ty := mkNot (Expr.headBeta (.app P zero))
    let saved ← saveState
    try
      let g ← mkFreshExprSyntheticOpaqueMVar h0ty
      let gs ← Elab.Tactic.run g.mvarId! (evalTactic (← `(tactic| decide)))
      unless gs.isEmpty do throwError "cat_inside: not decided"
      let pf ← mkAppOptM ``Equiv.Loop.cat_lt_of_prop #[P, s, i, d.toExpr, ← instantiateMVars g]
      let (_, g1) ← (← (← getMainGoal).assert `hlt fact pf).intro1P
      replaceMainGoal [g1]
      added := true
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  unless added do throwError "cat_inside: no test of a byte"
