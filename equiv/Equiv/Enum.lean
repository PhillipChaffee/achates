import Mathlib.Tactic.IntervalCases
import Equiv.Tactic
import Equiv.Lemmas
/-!
The enumeration tier: a function of one 8-bit argument is checked on each
of the 256 values. Both sides are unfolded once, as tier 1 does, and each
value then leaves literals for `simp` to compute. Tier 1 instead splits
every `if` and decides each path's arithmetic for all values at once, which
for a `char` argument (sign-extended on the C side, a byte on the Rust
side) grows past any budget: `hex2dec` took over 3 GB there and takes
seconds here.
-/

namespace Equiv

theorem forall_sint8 (P : Achates.SInt 8 → Prop)
    (h : ∀ n, n < 256 → P ⟨BitVec.ofNat 8 n⟩) : ∀ b, P b := by
  intro ⟨b⟩
  have := h b.toNat b.isLt
  simpa using this

theorem forall_uint8 (P : Achates.UInt 8 → Prop)
    (h : ∀ n, n < 256 → P ⟨BitVec.ofNat 8 n⟩) : ∀ b, P b := by
  intro ⟨b⟩
  have := h b.toNat b.isLt
  simpa using this

end Equiv

open Lean Elab Tactic Meta in
/-- Replaces the goal by one for each value of the 8-bit C integer among
the hypotheses. Fails unless there is exactly one. -/
elab "enum_byte" : tactic => withMainContext do
  let mut found : Array Name := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if (t.isAppOfArity ``Achates.SInt 1 || t.isAppOfArity ``Achates.UInt 1)
        && t.appArg!.nat? == some 8 then
      found := found.push d.userName
  let #[x] := found | throwError "enum_byte: {found.size} 8-bit integers among the hypotheses, not one"
  let x := mkIdent x
  evalTactic (← `(tactic| (
    revert $x:ident
    first | refine Equiv.forall_sint8 _ ?_ | refine Equiv.forall_uint8 _ ?_
    intro enum_value enum_bound
    interval_cases enum_value)))

/-- The enumeration tier. Loop-free functions only: the fuel bound is taken
to be 0. -/
syntax "equiv_enum" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_enum [$xs,*]) => `(tactic| (
      refine ⟨0, fun _ _ => ?_⟩
      simp only [equiv_unfold, $xs,*]
      enum_byte
      all_goals simp +decide [Equiv.unchanged_refl, Equiv.agree_ok_ok]))
