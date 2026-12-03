import Equiv.Simp
/-!
Repairing the `Decidable` instance of an `if` whose condition was rewritten.

`equiv_unfold` rewrites the condition of an `if` by lemmas that hold by
definition (for example `Achates.SInt.toInt k < 0` to `k.bv.toInt < 0`). For
such a rewrite `simp` replaces the condition and keeps the instance argument,
which still mentions the old form. The term is well typed, because the two
forms are equal by definition, but only after unfolding a definition that is
not reducible. Every later step that matches the `if` then fails: the lemmas
that lift an `if` out of a bind do not apply, and `split` cannot rewrite with
its new hypothesis. This happens whenever a primitive's check is on a converted
operand, as in a C shift by a variable `int` amount
(`Achates.UInt.shl x (SInt.toInt k)`).

`Equiv.iteInst` finds such an `if` and replaces the instance by the one
instance search finds for the condition as it is now written. The step is a
definitional equality, which the simproc checks before it rewrites.
-/
namespace Equiv
open Lean Meta

/-- Replace the `Decidable` instance of an `if` by the canonical one when the
instance's type is the condition only up to unfolding. -/
simproc [equiv_unfold] iteInst (ite _ _ _) := fun e => do
  let_expr ite α c inst a b := e | return .continue
  let instTy ← whnfR (← inferType inst)
  let_expr Decidable c' := instTy | return .continue
  -- The usual case: the instance is for the condition as written.
  if ← withReducibleAndInstances (isDefEq c c') then return .continue
  let some inst' ← synthInstance? (mkApp (mkConst ``Decidable) c) | return .continue
  let e' := mkApp5 (mkConst ``ite e.getAppFn.constLevels!) α c inst' a b
  unless ← withDefault (isDefEq e e') do return .continue
  return .visit { expr := e' }

end Equiv
