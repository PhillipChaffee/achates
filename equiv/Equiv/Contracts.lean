import Equiv.Basic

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
* `tolower` changes only `A` to `Z`: true in the C locale and in glibc's
  UTF-8 locales, false in an 8-bit locale such as ISO-8859-1. -/
def strncasecmp (f : Ptr → Ptr → U64 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize →
      Aeneas.Std.Result Aeneas.Std.I32) : Prop :=
  ∀ (m : Mem) (p q : Ptr) (n : U64) (k : Aeneas.Std.Usize)
    (s t : Aeneas.Std.Slice Aeneas.Std.U8),
    k.val = n.toNat → Upto m p s k.val → Upto m q t k.val →
    Equal (fun r m' y => Unchanged m m' ∧ y = i32 r) (fun _ => f p q n) m (g s t k)

end Contract

end Equiv
