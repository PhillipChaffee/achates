import Equiv.Env
import Equiv.Entropy
/-!
# `errno`

C keeps `errno` in a word of the thread's own memory, whose address
`__errno_location ()` returns; the port keeps it in its outside world,
which it asks for it (`errno`) and tells it (`set_errno`). A theorem
about a C function that reads or writes `errno` takes the word's address
`e`, and assumes that the program may write the word.

The word is an object of the model's memory in such a theorem, so the
contracts of the world's callees say what each does to it. Those of
`Equiv/Host.lean` and `Equiv/Entropy.lean` say that the callee writes only
the buffers it is handed, which is false of a call that fails and sets
`errno`; the ones here (`WithErrno`) let it write the word as well, and
say that after a call that fails the C side's word holds the number the
world's `errno` gives (`ErrnoIs`). Of a call that succeeds they say
nothing: POSIX leaves `errno` unspecified there, and glibc's `getcwd`
changes it where the path is longer than `PATH_MAX`. `getenv` and
`clock_gettime` never set it; the contract of `getenv` says as well that
its string lies apart from the word.

glibc declares `__errno_location` `const`: the address does not change
while the thread runs. `docs/research/contract-check/errno_check.rs`
checks all of these on glibc and the port's own world.
-/
namespace Equiv.Host
open Achates

/-- The word at `e` holds the number the world's `errno` gives in the
state `h`. -/
def ErrnoIs {H : Type} (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)) (e : Ptr) (m : Mem)
    (h : H) : Prop :=
  ∃ v h', errno h = .ok (v, h') ∧ (Mem.load I32 e).run m = .ok (⟨v.bv⟩, m)

/-- `__errno_location ()` where the port asks its world for `errno`: the C
callee returns the address `e` every time and writes nothing, and the
world's `errno` answers in every state and leaves the world as it was. -/
def errnoLocation {H : Type} (e : Ptr) (f : M Ptr)
    (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  (∀ m, f.run m = .ok (e, m)) ∧ ∀ h, ∃ v, errno h = .ok (v, h)

/-- `__errno_location ()` where the C side writes `errno` and the port
calls its world's `set_errno`: the C callee returns the address `e` every
time and writes nothing, and after the world's `set_errno (v)` its
`errno` gives `v`. -/
def errnoSet {H : Type} (e : Ptr) (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)) (f : M Ptr)
    (set : H → Aeneas.Std.I32 → Aeneas.Std.Result H) : Prop :=
  (∀ m, f.run m = .ok (e, m)) ∧
    ∀ h v, ∃ h' h'', set h v = .ok h' ∧ errno h' = .ok (v, h'')

/-- The path of the working directory, with its NUL, fits in `n` bytes:
the world's `getcwd` does not fail with `ERANGE` (34) for a buffer of
that size or more. -/
def CwdFits {H : Type} (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (g : H → Aeneas.Std.Usize →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) (n : Nat) : Prop :=
  ∀ h k h1 v h2, n ≤ k.val → g h k = .ok (none, h1) → errno h1 = .ok (v, h2) → v ≠ 34#i32

/-- Every string of the environment is shorter than `n` bytes: the world's
`getenv` gives no longer one. -/
def EnvFits {H : Type} (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) (n : Nat) : Prop :=
  ∀ h s v h1, g h s = .ok (some v, h1) → v.val.length < n

/-! ## The world's callees that may set `errno` -/

namespace WithErrno

/-- `getenv (name)` against the world's, as `Host.getenvWorld` says, but
that the string it points to shares no byte with `errno`, so a later call
that sets `errno` leaves the string as it is. -/
def getenv {H : Type} (e : Ptr) (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => (m.blocks.size ≤ m'.blocks.size ∧
          (∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
          ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
            WorldBlock blk ∧ blk.parent = none) ∧
        match y.1 with
        | none => r = .null
        | some v => Region m' r (v.val ++ [⟨0⟩]) ∧ ApartAt e 4 r (v.val.length + 1))
      (fun _ => f p) m (g h s)

/-- `getcwd (buf, n)` against the world's: handed `n` writable bytes at
`buf`, at least one, apart from `errno`, the C callee returns NULL exactly
where the world's `getcwd` gives no path for that size, with the same
`errno`, and otherwise `buf`, where it leaves the world's bytes, fewer
than `n`, and a NUL. It writes no byte of the model's memory but those `n`
and `errno`. -/
def getcwd {H : Type} (e : Ptr) (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (f : Ptr → U64 → M Ptr)
    (g : H → Aeneas.Std.Usize →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr) (n : U64) (k : Aeneas.Std.Usize), k.val = n.toNat →
    0 < n.toNat → Writable m e 4 4 → Writable m buf n.toNat 1 → ApartAt e 4 buf n.toNat →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4), (buf, n.toNat)] ∧
        match y.1 with
        | none => r = .null ∧ ErrnoIs errno e m' y.2
        | some v => r = buf ∧ v.val.length < n.toNat ∧ Region m' buf (v.val ++ [⟨0⟩]))
      (fun _ => f buf n) m (g h k)

/-- `stat (path, st)` against the world's, as `Host.stat` says, but that
the C callee may also write `errno`, which lies apart from `st`, and that
the two sides' `errno` agree after it fails. -/
def stat {H : Type} (e : Ptr) (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (f : Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H)) :
    Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (st : Ptr),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) → Writable m st 144 8 →
    ApartAt e 4 st 144 →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4), (st, 144)] ∧ (y.1.1 = true ↔ r = 0) ∧
        (y.1.1 = false → ErrnoIs errno e m' y.2) ∧
        (y.1.1 = true → FieldIs m' st 0 U64 ⟨y.1.2.2.1.bv⟩ ∧
          FieldIs m' st 8 U64 ⟨y.1.2.2.2.bv⟩ ∧ FieldIs m' st 24 U32 ⟨y.1.2.1.bv⟩))
      (fun _ => f p st) m (g h s)

/-- `open (path, flags, mode)` against the world's: given the C string `s`
at `p` with no NUL byte in it, and a mode of the nine permission bits
(which C's `int` and the port's `u32` both hold), the C callee returns
what the world's `open` returns for the same flags and mode, and writes no
byte of the model's memory but `errno`; the two sides' `errno` agree after
it fails. -/
def «open» {H : Type} (e : Ptr) (errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (f : Ptr → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (flags mode : I32),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    0 ≤ mode.toInt → mode.toInt < 512 →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1 = i32 r ∧
        (y.1.val < 0 → ErrnoIs errno e m' y.2))
      (fun _ => f p flags [.sint "int" mode]) m (g h s (i32 flags) ⟨mode.bv⟩)

/-- `av_random_bytes (buf, 32)` against the world's, as `Host.randomBytes`
says, but that the C callee may also write `errno`, which lies apart from
`buf`. -/
def randomBytes {H : Type} (e : Ptr) (f : Ptr → U64 → M I32)
    (g : H → Aeneas.Std.Result (Option (Aeneas.Std.Array Aeneas.Std.U64 4#usize) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr), Writable m e 4 4 → Writable m buf 32 8 → ApartAt e 4 buf 32 →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4), (buf, 32)] ∧
        match y.1 with
        | none => r ≠ 0
        | some v => r = 0 ∧ FieldIs m' buf 0 U64 ⟨(elt v 0).bv⟩ ∧
            FieldIs m' buf 8 U64 ⟨(elt v 1).bv⟩ ∧ FieldIs m' buf 16 U64 ⟨(elt v 2).bv⟩ ∧
            FieldIs m' buf 24 U64 ⟨(elt v 3).bv⟩)
      (fun _ => f buf (32 : U64)) m (g h)

end WithErrno

/-! ## Reading `errno` -/

/-- The port's question for `errno`, and the C side's read of the word:
the same number, and the world as it was. -/
theorem errno_read {H : Type} {e : Ptr} {f : M Ptr}
    {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {m : Mem} {h : H}
    (hl : errnoLocation e f errno) (he : ErrnoIs errno e m h) :
    ∃ v, errno h = .ok (v, h) ∧ (Mem.load I32 e).run m = .ok (⟨v.bv⟩, m) := by
  obtain ⟨v, h', hv, hm⟩ := he
  obtain ⟨v', hv'⟩ := hl.2 h
  rw [hv] at hv'
  simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hv'
  obtain ⟨-, rfl⟩ := hv'
  exact ⟨v, hv, hm⟩

/-- `errno`'s word through a change of memory that keeps its block. -/
theorem errnoIs_kept {H : Type} {b : Nat} {o : Int}
    {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {m m' : Mem} {h : H}
    (he : ErrnoIs errno (.obj b o) m h) (hk : Kept m m') : ErrnoIs errno (.obj b o) m' h := by
  obtain ⟨v, h', hv, hm⟩ := he
  exact ⟨v, h', hv, load_kept hk hm⟩

end Equiv.Host
