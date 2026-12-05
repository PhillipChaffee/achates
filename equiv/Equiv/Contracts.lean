import Equiv.LoopTactic

/-! # Callees taken as parameters

Achates makes a C callee a parameter of its caller (an instance binder
`[Ext.<name>]`) where the caller's file cannot import its definition. A
generated theorem gives each such binder a value: the callee's own
emitted definition where it can (nothing is then assumed about it), or a
variable and a contract, a hypothesis that relates the variable to the
callee's Rust counterpart. This file holds what both need: the transport
of a theorem to a C side whose binders have values, and the hand-written
contracts of the libc functions the port models. The contract of a
callee of the selection is its own theorem's statement, which the
generator writes into the caller's theorem. -/

namespace Equiv

open Achates

/-- A theorem about the C side `c'` holds for `c` where the two are equal:
how a theorem of another selection proves one whose C side gives its
instance binders values (the two are equal by unfolding). -/
theorem equal_c_congr {α β : Type} {R : α → Mem → β → Prop} {c c' : Nat → M α}
    {m : Mem} {r : Aeneas.Std.Result β} (hc : c = c') (h : Equal R c' m r) :
    Equal R c m r := by
  subst hc
  exact h

namespace Contract

/-- What C's `strncasecmp (p, q, n)` reads at `p`, against the bytes `s`
the port's `strncasecmp` takes there: `p` holds `s`, followed by a NUL
unless `n ≤ s.length`. C reads `p + i` only for `i < n`, and stops at the
first NUL or the first difference; the port reads `s[i]` below the length
and 0 past it (`cstr_at`). So both see the same byte at every index C
reaches. -/
def Upto (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : Nat) : Prop :=
  IsCStr m p s ∨ (n ≤ s.length ∧ Region m p s.val)

/-- The contract of libc's `strncasecmp`, taken as the parameter `f`,
against the port's model of it, `g` (`clib::strncasecmp`): from a memory
where `p` and `q` hold `s` and `t` as `Upto` says, `f p q n` returns what
`g s t k` returns, for the `usize` `k` equal to `n`, and writes nothing.

It claims more than C fixes, which is only the sign of the result. Both
claims are checked against glibc on x86-64 by
`docs/research/contract-check/strncasecmp_check.c`:

* the result is the difference of the first two bytes that differ after
  `tolower`, each read as an `unsigned char`;
* `tolower` changes only `A` to `Z`: true in the C locale and in
  `C.UTF-8`, where the check ran. An 8-bit locale such as ISO-8859-1 also
  maps letters from 0xC0 on, and there the contract does not hold (not
  run: no such locale is installed here). -/
def strncasecmp (f : Ptr → Ptr → U64 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize →
      Aeneas.Std.Result Aeneas.Std.I32) : Prop :=
  ∀ (m : Mem) (p q : Ptr) (n : U64) (k : Aeneas.Std.Usize)
    (s t : Aeneas.Std.Slice Aeneas.Std.U8),
    k.val = n.toNat → Upto m p s k.val → Upto m q t k.val →
    Equal (fun r m' y => Unchanged m m' ∧ y = i32 r) (fun _ => f p q n) m (g s t k)

/-- The contract of libc's `strcasecmp`, taken as the parameter `f`,
against the port's model of it, `g` (`clib::strcasecmp`, which is its
`strncasecmp` with the count `usize::MAX`): from a memory where `p` and
`q` hold the C strings `s` and `t` (`IsCStr`), `f p q` returns what
`g s t` returns, and writes nothing.

As for `strncasecmp`, it claims the value where C fixes only the sign,
and it holds where `tolower` changes only `A` to `Z`: checked against
glibc on x86-64, in the C locale and in `C.UTF-8`, by
`docs/research/contract-check/strcasecmp_check.c`. -/
def strcasecmp (f : Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result Aeneas.Std.I32) : Prop :=
  ∀ (m : Mem) (p q : Ptr) (s t : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → IsCStr m q t →
    Equal (fun r m' y => Unchanged m m' ∧ y = i32 r) (fun _ => f p q) m (g s t)

/-! ## Proofs that use a contract

A proof calls a callee taken as a parameter as it calls a function that
has a theorem (`call_step`, `ev_call`): the contract, unfolded, is a
hypothesis `∀ .., Equal ..` whose C side is the call. The contract's
hypotheses about the arguments are goals of their own (`contract_arg`). -/

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is a hypothesis of a libc contract: an `Upto`,
or a length the port passes equal to C's `size_t`. -/
elab "contract_goal" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``Upto then return
  if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOf ``Achates.UInt.toNat then return
  throwError "contract_goal: not a hypothesis of a contract"

/-- A length or a bound as natural numbers: the port's `min` as a case
split, the C `size_t` as its value modulo `2 ^ 64`, then `omega`. -/
macro "contract_nat" : tactic => `(tactic| (
    (try split) <;> ((try simp only [equiv_nat, Aeneas.Std.Slice.len_val, Achates.UInt.toNat,
      BitVec.toNat_ofNat] at *) <;> omega)))

/-- A hypothesis of a contract at a call: where C reads what the port
reads, a C string of the caller's memory or a region at least as long as
the count; or the count C passes equal to the port's. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (
      contract_goal
      try simp only [Aeneas.Std.core.cmp.impls.OrdUsize.min]
      first
        | (refine Or.inl ?_; cstr_arg)
        | (refine Or.inr ⟨?_, ?_⟩
           · contract_nat
           · refine Equiv.region_frame (by assumption) ?_; loop_frame)
        | contract_nat))

end Contract

/-- What a proof that called a contract's callee leaves: the fuel of the
callee's C side, which a contract's call does not take, so any. -/
macro "contract_fuel" : tactic => `(tactic| all_goals (guard_target =ₛ Nat; exact 0))

end Equiv
