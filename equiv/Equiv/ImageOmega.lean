import Equiv.Image
import Equiv.LoopTactic
/-!
# Facts of port scalars by `omega`

`img_omega` proves a goal of comparisons on the port's scalars, their casts
and wrapping operations, from those in the context. It says of each scalar
in them what its number is (`UScalar.val`, `IScalar.val`): its bounds, and
for a cast, a wrapping operation or a literal the number by the operands'.
Then `omega` decides. There is no search, and no step on bit vectors.
-/

namespace Equiv.ImageOmega
open Aeneas.Std

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := x.bv.isLt
theorem u64_lt (x : U64) : x.val < 2 ^ 64 := x.bv.isLt
theorem i32_in (x : I32) : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 :=
  ⟨by simpa using x.bv.le_toInt, by simpa using x.bv.toInt_lt⟩
theorem i64_in (x : I64) : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 :=
  ⟨by simpa using x.bv.le_toInt, by simpa using x.bv.toInt_lt⟩

theorem lt_u {ty} (a b : UScalar ty) : (a < b) = (a.val < b.val) := rfl
theorem le_u {ty} (a b : UScalar ty) : (a ≤ b) = (a.val ≤ b.val) := rfl
theorem lt_i {ty} (a b : IScalar ty) : (a < b) = (a.val < b.val) := rfl
theorem le_i {ty} (a b : IScalar ty) : (a ≤ b) = (a.val ≤ b.val) := rfl
theorem eq_u {ty} (a b : UScalar ty) : (a = b) = (a.val = b.val) :=
  propext ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
theorem eq_i {ty} (a b : IScalar ty) : (a = b) = (a.val = b.val) :=
  propext ⟨fun h => h ▸ rfl, fun h => by
    cases a; cases b; congr 1; exact BitVec.eq_of_toInt_eq h⟩

theorem bmod_facts (x : Int) (n : Nat) (h : 0 < n) :
    ∃ k : Int, Int.bmod x n = x + n * k ∧ -n ≤ 2 * Int.bmod x n ∧ 2 * Int.bmod x n < n := by
  refine ⟨if x % n < (n + 1) / 2 then -(x / n) else -(x / n) - 1, ?_, ?_, ?_⟩
  · rw [Int.bmod_def]
    have := Int.emod_add_mul_ediv x n
    split
    · rw [Int.mul_neg]; omega
    · rw [Int.mul_sub, Int.mul_neg]; omega
  · have := Int.le_bmod (x := x) h; omega
  · have := Int.bmod_lt (x := x) h; omega

theorem u32_i32 (x : I32) : (0 ≤ x.val → (IScalar.hcast .U32 x).val = x.val) ∧
    (x.val < 0 → ((IScalar.hcast .U32 x).val : Int) = x.val + 2 ^ 32) := by
  have h : ((IScalar.hcast .U32 x).val : Int) = x.val % 2 ^ 32 := by
    change ((x.bv.signExtend 32).toNat : Int) = x.bv.toInt % 2 ^ 32
    rw [BitVec.signExtend_eq, BitVec.toInt_eq_toNat_bmod]
    have := x.bv.isLt
    simp only [Int.bmod_def]
    split <;> omega
  have := i32_in x
  omega

theorem i32_u32 (x : U32) : (x.val < 2 ^ 31 → (UScalar.hcast .I32 x).val = x.val) ∧
    (2 ^ 31 ≤ x.val → (UScalar.hcast .I32 x).val = x.val - 2 ^ 32) := by
  have h : (UScalar.hcast .I32 x).val = Int.bmod x.val (2 ^ 32) := by
    change (x.bv.setWidth 32).toInt = Int.bmod x.bv.toNat _
    rw [BitVec.setWidth_eq, BitVec.toInt_eq_toNat_bmod]
  rw [h, Int.bmod_def]
  have := u32_lt x
  constructor <;> intro _ <;> split <;> omega

theorem i64_i32 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  change (x.bv.signExtend 64).toInt = x.bv.toInt
  exact BitVec.toInt_signExtend_of_le (by decide)

theorem i64_u32 (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  change (x.bv.setWidth 64).toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, Int.bmod_def]
  have := x.bv.isLt
  split <;> omega

theorem i32_i64 (x : I64) :
    -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 → (IScalar.cast .I32 x).val = x.val := by
  intro h
  change (x.bv.signExtend 32).toInt = x.bv.toInt
  have h' : -2 ^ 31 ≤ x.bv.toInt ∧ x.bv.toInt < 2 ^ 31 := h
  rw [BitVec.toInt_signExtend]
  have := Int.bmod_def x.bv.toInt (2 ^ min 32 64)
  rw [this]
  simp only [show min 32 64 = 32 from rfl]
  split <;> omega

theorem u32_i64 (x : I64) :
    ((IScalar.hcast .U32 x).val : Int) = x.val % 2 ^ 32 := by
  change ((x.bv.signExtend 32).toNat : Int) = x.bv.toInt % 2 ^ 32
  have h : (x.bv.signExtend 32) = x.bv.setWidth 32 := by
    exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)
  rw [h, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  split <;> omega

theorem u64_i32 (x : I32) : (0 ≤ x.val → (IScalar.hcast .U64 x).val = x.val) ∧
    (x.val < 0 → ((IScalar.hcast .U64 x).val : Int) = x.val + 2 ^ 64) := by
  have h : ((IScalar.hcast .U64 x).val : Int) = x.val % 2 ^ 64 := by
    change ((x.bv.signExtend 64).toNat : Int) = x.bv.toInt % 2 ^ 64
    have := BitVec.toInt_eq_toNat_bmod (x.bv.signExtend 64)
    rw [BitVec.toInt_signExtend_of_le (by decide)] at this
    rw [this, Int.bmod_def]
    have := (x.bv.signExtend 64).isLt
    split <;> omega
  have := i32_in x
  omega

theorem u64_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  change (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have := x.bv.isLt
  omega

theorem usize_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  change (x.bv.setWidth System.Platform.numBits).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have := x.bv.isLt
  have h : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_i32 (x : I32) : 0 ≤ x.val → ((IScalar.hcast .Usize x).val : Int) = x.val := by
  intro h
  rw [Equiv.Loop.hcast_usize x h, UScalar.ofNatCore_val_eq]
  omega

theorem wsub32 (a b : U32) : ((core.num.U32.wrapping_sub a b).val : Int) =
    (a.val - b.val) % 2 ^ 32 := by
  change ((a.bv - b.bv).toNat : Int) = _
  rw [BitVec.toNat_sub]
  have h1 : a.val = a.bv.toNat := rfl
  have h2 : b.val = b.bv.toNat := rfl
  have := a.bv.isLt
  have := b.bv.isLt
  omega

theorem wadd32 (a b : U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  change (a.bv + b.bv).toNat = _
  rw [BitVec.toNat_add]
  rfl

theorem and32 (a b : U32) : (a &&& b).val ≤ a.val ∧ (a &&& b).val ≤ b.val := by
  change (a.bv &&& b.bv).toNat ≤ _ ∧ (a.bv &&& b.bv).toNat ≤ _
  rw [BitVec.toNat_and]
  exact ⟨Nat.and_le_left, Nat.and_le_right⟩

/-- A mask below a power of two takes the remainder. -/
theorem and_mask (a b : U32) {k : Nat} (h : b.val + 1 = 2 ^ k) :
    (a &&& b).val = a.val % (b.val + 1) := by
  change (a.bv &&& b.bv).toNat = _
  rw [BitVec.toNat_and]
  have h1 : b.bv.toNat = 2 ^ k - 1 := by have : b.bv.toNat = b.val := rfl; omega
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, h]
  rfl

end Equiv.ImageOmega

namespace Equiv.ImageOmega
open Lean Elab Tactic Meta

/-- Whether a proposition is one of comparisons, of scalars or numbers. -/
partial def arith (t : Expr) : MetaM Bool := do
  let t := t.consumeMData
  match t.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) | (``Iff, #[a, b]) => return (← arith a) && (← arith b)
  | (``Not, #[a]) => arith a
  | (``Eq, #[α, _, _]) | (``Ne, #[α, _, _]) | (``LT.lt, #[α, _, _, _]) | (``LE.le, #[α, _, _, _])
  | (``GT.gt, #[α, _, _, _]) | (``GE.ge, #[α, _, _, _]) =>
    let α ← whnfR α
    return α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOf ``Aeneas.Std.UScalar ||
      α.isAppOf ``Aeneas.Std.IScalar
  | _ =>
    if t.isArrow then return (← arith t.bindingDomain!) && (← arith t.bindingBody!)
    return t.isConstOf ``False || t.isConstOf ``True

/-- The scalars in `e`, inner ones first. -/
partial def scalars (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.hasLooseBVars || acc.contains e then return acc
  let mut acc := acc
  match e with
  | .app .. => for a in e.getAppArgs do acc ← scalars a acc
  | .proj _ _ s => acc ← scalars s acc
  | _ => pure ()
  if e.isApp || e.isFVar || e.isProj then
    let t ← try whnfR (← inferType e) catch _ => return acc
    if t.isAppOfArity ``Aeneas.Std.UScalar 1 || t.isAppOfArity ``Aeneas.Std.IScalar 1 then
      unless acc.contains e do acc := acc.push e
  return acc

/-- What is known of the number of the scalar `e`. -/
def facts (e : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← inferType e)
  let ty := t.getArg! 0
  let mut r := #[]
  let bound := match ty.constName? with
    | some ``Aeneas.Std.UScalarTy.U32 => some ``u32_lt
    | some ``Aeneas.Std.UScalarTy.U64 => some ``u64_lt
    | some ``Aeneas.Std.IScalarTy.I32 => some ``i32_in
    | some ``Aeneas.Std.IScalarTy.I64 => some ``i64_in
    | _ => none
  if let some b := bound then r := r.push (← mkAppM b #[e])
  let args := e.getAppArgs
  let tryAll (ns : List Name) (xs : Array Expr) : MetaM (Array Expr) := do
    let mut out := #[]
    for n in ns do
      try
        let p ← mkAppM n xs
        if ← isDefEq (← scalarOf p) e then out := out.push p
      catch _ => pure ()
    return out
  if e.isAppOf ``Aeneas.Std.IScalar.hcast then
    r := r ++ (← tryAll [``u32_i32, ``u32_i64, ``u64_i32, ``usize_i32] #[args.back!])
  else if e.isAppOf ``Aeneas.Std.UScalar.hcast then
    r := r ++ (← tryAll [``i32_u32, ``i64_u32] #[args.back!])
  else if e.isAppOf ``Aeneas.Std.IScalar.cast then
    r := r ++ (← tryAll [``i64_i32, ``i32_i64] #[args.back!])
  else if e.isAppOf ``Aeneas.Std.UScalar.cast then
    r := r ++ (← tryAll [``u64_u32, ``usize_u32] #[args.back!])
  else if e.isAppOf ``Aeneas.Std.core.num.U32.wrapping_sub then r := r.push (← mkAppM ``wsub32 args)
  else if e.isAppOf ``Aeneas.Std.core.num.U32.wrapping_add then r := r.push (← mkAppM ``wadd32 args)
  else if e.isAppOf ``HAnd.hAnd then r := r ++ (← tryAll [``and32] #[args[4]!, args[5]!])
  return r
where
  /-- The scalar the fact `p` is about: the argument of its first `val`. -/
  scalarOf (p : Expr) : MetaM Expr := do
    let t ← inferType p
    let some v := t.find? fun e => (e.isAppOfArity ``Aeneas.Std.UScalar.val 2 ||
        e.isAppOfArity ``Aeneas.Std.IScalar.val 2) && !(e.getArg! 1).isFVar &&
        ((e.getArg! 1).isAppOf ``Aeneas.Std.IScalar.hcast || (e.getArg! 1).isAppOf ``Aeneas.Std.UScalar.hcast ||
         (e.getArg! 1).isAppOf ``Aeneas.Std.IScalar.cast || (e.getArg! 1).isAppOf ``Aeneas.Std.UScalar.cast ||
         (e.getArg! 1).isAppOf ``HAnd.hAnd)
      | throwError "no scalar"
    return v.getArg! 1

/-- The number a closed term is. -/
def evalNat' (v : Expr) : MetaM Nat := do
  let v ← whnfD v
  match ← Meta.evalNat v with
  | some n => return n
  | none =>
    let some n := v.rawNatLit? | throwError "no literal"
    return n

def evalInt' (v : Expr) : MetaM Int := do
  let v ← whnfD v
  if v.isAppOfArity ``Int.ofNat 1 then return (← evalNat' (v.getArg! 0))
  else if v.isAppOfArity ``Int.negSucc 1 then return Int.negSucc (← evalNat' (v.getArg! 0))
  else throwError "no literal"

/-- The facts of every scalar in the arithmetic of the goal and the context. -/
elab "img_facts" : tactic => do
  withMainContext do
    let mut es := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if ← isProp t then
        if ← arith t then es ← scalars t es
    let t ← instantiateMVars (← getMainTarget)
    if ← arith t then es ← scalars t es
    let mut g ← getMainGoal
    for e in es do
      for p in ← facts e do
        g := (← (← g.assert `h_img (← inferType p) p).intro1P).2
      -- A literal's number.
      if !e.hasFVar && !e.hasMVar then
        let t ← whnfR (← inferType e)
        let val := if t.isAppOf ``Aeneas.Std.UScalar then ``Aeneas.Std.UScalar.val else ``Aeneas.Std.IScalar.val
        let v ← mkAppM val #[e]
        try
          let n ← if val == ``Aeneas.Std.UScalar.val then
              pure (toExpr (← evalNat' v))
            else pure (toExpr (← evalInt' v))
          let ty ← mkEq v n
          let p ← mkDecideProof ty
          g := (← (← g.assert `h_lit ty p).intro1P).2
        catch _ => pure ()
    replaceMainGoal [g]
/-- `omega` on comparisons of the port's scalars. -/
macro "img_omega" : tactic => `(tactic| (
  img_facts
  try simp only [Equiv.ImageOmega.lt_u, Equiv.ImageOmega.le_u, Equiv.ImageOmega.lt_i,
    Equiv.ImageOmega.le_i, Equiv.ImageOmega.eq_u, Equiv.ImageOmega.eq_i, gt_iff_lt, ge_iff_le,
    ne_eq, not_not] at *
  omega))

example (a b : Aeneas.Std.U32) (x : Aeneas.Std.I32) (h : ¬ (Aeneas.Std.IScalar.hcast .U32 x < a))
    (h2 : ¬ Aeneas.Std.IScalar.hcast .U32 x > b) (h3 : b.val < 2 ^ 31) (h4 : x ≠ 0#i32) :
    0 < x.val ∧ Aeneas.Std.core.num.U32.wrapping_sub b (Aeneas.Std.IScalar.hcast .U32 x) ≤ b := by
  img_omega

end Equiv.ImageOmega
