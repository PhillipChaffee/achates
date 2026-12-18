import Equiv.LoopTactic
import Equiv.Struct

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

/-- What C's `memrchr (p, c, n)` reads at `p`, against the bytes `s` the
port's `memrchr` takes there: `p` holds `s`, and `n` is at most its
length. Unlike `strncasecmp`, `memrchr` does not stop at a NUL, so a C
string is no help. -/
def Within (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : Nat) : Prop :=
  n ≤ s.length ∧ Region m p s.val

/-- The pointer C's `memrchr` returns where the port's `memrchr` returns
`y`: NULL for `none`, and `p` moved by `i` bytes for `some i`. -/
def found (p : Ptr) : Option Aeneas.Std.Usize → Ptr
  | none => .null
  | some i => match p with
    | .obj b o => .obj b (o + i.val)
    | q => q

@[simp, equiv_loop] theorem found_none (p : Ptr) : found p none = .null := rfl

@[simp, equiv_loop] theorem found_some (b : Nat) (o : Int) (i : Aeneas.Std.Usize) :
    found (.obj b o) (some i) = .obj b (o + i.val) := rfl

/-- The contract of libc's `memrchr`, taken as the parameter `f`, against
the port's model of it, `g` (`clib::memrchr`): from a memory where `p`
holds `s` and the count `n` is at most its length (`Within`), `f p c n`
returns the pointer to the last of the first `n` bytes equal to `c`
converted to `unsigned char`, or NULL where none is (`found` of what
`g s b k` returns, for the port's byte `b` and `usize` `k`), and writes
nothing.

This is what POSIX and glibc's manual say of `memrchr`, a GNU extension:
it searches the `n` bytes at `p` backwards for the first byte equal to
`(unsigned char) c`. The port's byte is the C `int` cast as the port casts
it (`c as u8`, the low 8 bits). Checked against glibc on x86-64 by
`docs/research/contract-check/memrchr_check.c`. -/
def memrchr (f : Ptr → I32 → U64 → M Ptr)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U8 → Aeneas.Std.Usize →
      Aeneas.Std.Result (Option Aeneas.Std.Usize)) : Prop :=
  ∀ (m : Mem) (p : Ptr) (c : I32) (n : U64) (k : Aeneas.Std.Usize)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (b : Aeneas.Std.U8),
    k.val = n.toNat → b = Aeneas.Std.IScalar.hcast .U8 (i32 c) → Within m p s k.val →
    Equal (fun r m' y => Unchanged m m' ∧ r = found p y) (fun _ => f p c n) m (g s b k)

/-- A base `strtoll` takes: 0 (read from the prefix) or 2 to 36. -/
def BaseOk (base : I32) : Prop := base.toInt = 0 ∨ (2 ≤ base.toInt ∧ base.toInt ≤ 36)

/-- The contract of libc's `strtoll`, taken as the parameter `f`, against
the port's model of it, `g` (`clib::strtoll`), whose result's value and
count of bytes taken are `value` and `consumed` (the struct `Strtoll` of
each selection's copy of the port): from a memory where `p` holds the C
string `s` and `e` is 8 writable bytes, `f p e base` returns the port's
value, writes no byte but the 8 at `e`, and for a base that `strtoll`
takes (`BaseOk`) leaves there `p` moved by the bytes the number took.

mpv's build calls glibc's `__isoc23_strtoll` (C23's `strtoll`: it also
takes a `0b` prefix), which the port models. C fixes all of this but two
points: what `*endptr` holds for a base it does not take (glibc leaves it
as it was, and the contract says nothing of it), and the `isspace` of the
locale (the port's is the C locale's, and C.UTF-8 has the same). The
`errno` it sets on overflow is not in the model's memory. Checked
against glibc on x86-64 by `docs/research/contract-check/strtoll_check.c`. -/
def strtoll {S : Type} (value : S → Aeneas.Std.I64) (consumed : S → Aeneas.Std.Usize)
    (f : Ptr → Ptr → I32 → M I64)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result S) : Prop :=
  ∀ (m : Mem) (p e : Ptr) (base : I32) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → (∃ b off, e = .obj b off ∧ AccessOk m b off 8 8 true) →
    Equal (fun r m' y => UnchangedIn m m' [(e, 8)] ∧ value y = i64 r ∧
        (BaseOk base → FieldIs m' e 0 Ptr (found p (some (consumed y)))))
      (fun _ => f p e base) m (g s (i32 base))

/-- The contract of FFmpeg's `av_log2`, taken as the parameter `f`,
against the port's `mp_log2`, `g` (mpv's own, which `common/common.c`
defines as `31 - __builtin_clz (v)`, 0 for 0): `f v` returns what `g w`
returns for any `w` with the same floor of the base-2 logarithm (`g` is
that floor), and writes nothing. `PUT_UTF8` of libavutil calls it, the
port calls `mp_log2 (codepoint | 1)`.

FFmpeg documents `av_log2` as the integer base-2 logarithm, and its
`ff_log2_c` returns 0 for 0. Checked against libavutil 58 on every
32-bit value by `docs/research/contract-check/av_log2_check.c`. -/
def avLog2 (f : U32 → M I32) (g : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32) : Prop :=
  ∀ (m : Mem) (v : U32) (w : Aeneas.Std.U32), Nat.log2 w.val = Nat.log2 v.toNat →
    Equal (fun r m' y => Unchanged m m' ∧ y.bv = r.bv) (fun _ => f v) m (g w)

/-- The constructors of the port's printf argument (`cprintf::CArg`, named
`PrintfArg` in the translation of `misc/`), which `vsnprintf`'s contract
takes so that it holds for each crate's copy of the type. `%p` has none:
the port prints an address the C model does not have. -/
structure ArgCtors (A : Type) where
  int : Aeneas.Std.I32 → A
  uint : Aeneas.Std.U32 → A
  long : Aeneas.Std.I64 → A
  ulong : Aeneas.Std.U64 → A
  double : Aeneas.Std.U64 → A
  str : Option (Aeneas.Std.Slice Aeneas.Std.U8) → A

/-- The port's argument `c` for one variadic argument of the C side, as
`vsnprintf` reads it on x86-64: a 32-bit integer as `Int` or `UInt`, a
64-bit one as `Long` or `ULong`, of the same value; a `double` as the
same bits; a pointer as a C string's bytes (NUL-terminated at it) or
NULL. -/
def ArgIs {A : Type} (k : ArgCtors A) (m : Mem) : VArg → A → Prop
  | .sint (w := w) _ v, c =>
    (w = 32 ∧ ∃ x, c = k.int x ∧ SInt.toInt v = x.val) ∨
    (w = 64 ∧ ∃ x, c = k.long x ∧ SInt.toInt v = x.val)
  | .uint (w := w) _ v, c =>
    (w = 32 ∧ ∃ x, c = k.uint x ∧ UInt.toNat v = x.val) ∨
    (w = 64 ∧ ∃ x, c = k.ulong x ∧ UInt.toNat v = x.val)
  | .f64 v, c => ∃ x, c = k.double x ∧ v.toBits.toNat = x.val
  | .ptr _ p, c => (p = .null ∧ c = k.str none) ∨ ∃ s, c = k.str (some s) ∧ IsCStr m p s
  | .agg _ _, _ => False

/-- The variadic arguments, one by one (`ArgIs`). -/
def ArgsAre {A : Type} (k : ArgCtors A) (m : Mem) : List VArg → List A → Prop
  | [], [] => True
  | a :: xs, c :: cs => ArgIs k m a c ∧ ArgsAre k m xs cs
  | _, _ => False

/-- The `va_list` object at `ap` holds a list that is open and unread by a
callee (neither ended nor spent), of a call whose arguments are still
there, and the arguments it has not read yet are `args`. -/
def VaHolds (m : Mem) (ap : Ptr) (args : List VArg) : Prop :=
  ∃ n l a, VaList.peek m ap = some n ∧ m.vaLists[n]? = some l ∧ l.ended = false ∧
    l.spent = false ∧ m.vaArgs[l.args]? = some a ∧ a.live = true ∧
    a.args.toList.drop l.pos = args.map fun x => (x.ty, x.bytes)

/-- What `vsnprintf (buf, size, ..)` leaves where the port formats `y`
and the C call returned `r`. Where the port gives the text: `r` is its
length, and for a `size` above 0 the call wrote only the first
`k + 1` bytes of `buf`, `k` the smaller of the length and `size - 1`,
which hold the first `k` bytes of the text and a NUL; for a `size` of 0
it wrote nothing. Where the port gives the error that glibc gives
(`failed`): `r` is -1, and the call wrote no byte outside the `size`
bytes of `buf`. The port's other errors are what it does not model and
what C leaves undefined: nothing is claimed. -/
def Printed {E : Type} (failed : Aeneas.Std.I32 → E) (m m' : Mem) (buf : Ptr) (size : Nat)
    (r : I32) : Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E → Prop
  | .Ok t =>
    SInt.toInt r = t.length ∧
    (size = 0 → UnchangedIn m m' []) ∧
    (0 < size → UnchangedIn m m' [(buf, min t.length (size - 1) + 1)] ∧
      Region m' buf (t.val.take (size - 1) ++ [⟨0⟩]))
  | .Err e => (∃ c, e = failed c) → SInt.toInt r = -1 ∧ UnchangedIn m m' [(buf, size)]

/-- The contract of libc's `vsnprintf`, taken as the parameter `f`,
against the port's model of it, `g` (`cprintf::vsnprintf`, which
formats as glibc 2.39 does in the C locale and returns the whole text):
from a memory where `fmt` holds the C string `s`, the `va_list` at `ap`
holds the C arguments `args` that the port's `cs` are one by one
(`VaHolds`, `ArgsAre`), and `buf` has `size` writable bytes (or `size` is
0), `f buf size fmt ap` returns and writes what `Printed` says of the
port's result.

`failed` is the port's error `PrintfError::Failed`, where glibc returns
-1 (a format that ends inside a conversion, a width or a length past
`INT_MAX`). The text is the port's: C fixes the conversions, the port
copies glibc's choices where C leaves them open (`%a`, `(null)` for a
NULL `%s`). Checked against glibc 2.39 on x86-64, through a real
`va_list`, by `docs/research/contract-check/vsnprintf_check.rs`. -/
def vsnprintf {A E : Type} (k : ArgCtors A) (failed : Aeneas.Std.I32 → E)
    (f : Ptr → U64 → Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)) :
    Prop :=
  ∀ (m : Mem) (buf : Ptr) (size : U64) (fmt ap : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (args : List VArg) (cs : Aeneas.Std.Slice A),
    IsCStr m fmt s → VaHolds m ap args → ArgsAre k m args cs.val →
    (size.toNat = 0 ∨ ∃ b off, buf = .obj b off ∧ AccessOk m b off size.toNat 1 true) →
    Equal (fun r m' y => Printed failed m m' buf size.toNat r y)
      (fun _ => f buf size fmt ap) m (g s cs)

/-- The clause of `vsnprintf`'s contract on the `va_list`s, about libc's
`f`: where `f buf size fmt ap` returns, the arguments of every variadic
call are still there, every `va_list` but the one it is handed is as it
was, and that one, though its position may move, keeps its owner and is
not ended. glibc's `vsnprintf` reads its arguments through the list it is
handed and touches no other. Checked against glibc on x86-64 by
`docs/research/contract-check/vsnprintf_va_check.c`. -/
def vaKept (f : Ptr → U64 → Ptr → Ptr → M I32) : Prop :=
  ∀ (m : Mem) (buf : Ptr) (size : U64) (fmt ap : Ptr) (x : I32) (m' : Mem),
    (f buf size fmt ap).run m = .ok (x, m') →
    (∀ i, i < m.vaArgs.size → m'.vaArgs[i]? = m.vaArgs[i]?) ∧
    ∀ i l, m.vaLists[i]? = some l → ∃ l', m'.vaLists[i]? = some l' ∧
      l'.owner = l.owner ∧ l'.ended = l.ended ∧ (VaList.peek m ap ≠ some i → l' = l)

/-! ## Proofs that use a contract

A proof calls a callee taken as a parameter as it calls a function that
has a theorem (`call_step`, `ev_call`): the contract, unfolded, is a
hypothesis `∀ .., Equal ..` whose C side is the call. The contract's
hypotheses about the arguments are goals of their own (`contract_arg`). -/

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is a hypothesis of a libc contract: an `Upto`
or a `Within`, a length the port passes equal to C's `size_t`, or the
port's byte equal to C's `int` cast as the port casts it. -/
elab "contract_goal" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  if t.isAppOf ``Upto || t.isAppOf ``Within then return
  if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOf ``Achates.UInt.toNat then return
  if t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOf ``Aeneas.Std.IScalar.hcast then return
  throwError "contract_goal: not a hypothesis of a contract"

/-- A length or a bound as natural numbers: the port's `min` as a case
split, the C `size_t` as its value modulo `2 ^ 64`, then `omega`. -/
macro "contract_nat" : tactic => `(tactic| (
    (try split) <;> ((try simp only [equiv_nat, Aeneas.Std.Slice.len_val, Achates.UInt.toNat,
      BitVec.toNat_ofNat] at *) <;> omega)))

/-- A hypothesis of a contract at a call: where C reads what the port
reads, a C string of the caller's memory or a region at least as long as
the count; the count C passes equal to the port's; or the port's byte the
C `int` the port casts. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (
      contract_goal
      try simp only [Aeneas.Std.core.cmp.impls.OrdUsize.min]
      -- That `simp` closes an equality of the port's byte with itself.
      all_goals first
        | (refine Or.inl ?_; cstr_arg)
        | (refine Or.inr ⟨?_, ?_⟩
           · contract_nat
           · refine Equiv.region_frame (by assumption) ?_; loop_frame)
        | (refine (⟨?_, ?_⟩ : Within _ _ _ _)
           · contract_nat
           · refine Equiv.region_frame (by assumption) ?_; loop_frame)
        | contract_nat
        | rfl))

end Contract

/-- What a proof that called a contract's callee leaves: the fuel of the
callee's C side, which a contract's call does not take, so any. -/
macro "contract_fuel" : tactic => `(tactic| all_goals (guard_target =ₛ Nat; exact 0))

end Equiv
