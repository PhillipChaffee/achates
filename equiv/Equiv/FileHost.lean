import Equiv.OpenHost
import Equiv.Contracts
import Equiv.Env

/-!
# What the open of a file asks of the system

`stream_file.c`'s `open_f` finds the scheme in the URL (`strstr`), opens the
file, asks for the text of the error where that fails, looks at the
descriptor's flags (`fcntl`) and makes a cancel object under its `priv`. The
contracts of those calls. `docs/research/contract-check/file_host_check.c`
checks them against glibc and mpv's compiled C.
-/

namespace Equiv
open Achates

/-! ## `strstr` -/

/-- `t` lies in `s` at `i`. -/
def FoundAt (s t : List Aeneas.Std.U8) (i : Nat) : Prop := t <+: s.drop i

/-- What `strstr` returns for the string `s` at `p` and the string `t`: NULL
where `t` lies nowhere in `s`, and else the pointer to the first place. -/
def StrstrIs (s t : List Aeneas.Std.U8) (p r : Ptr) : Prop :=
  (r = .null ∧ ∀ i, ¬ FoundAt s t i) ∨
    ∃ b o i, p = .obj b o ∧ r = .obj b (o + (i : Nat)) ∧ FoundAt s t i ∧ i ≤ s.length ∧ ∀ j < i, ¬ FoundAt s t j

/-- The contract of libc's `strstr`, taken as the parameter `f`: given the C
strings `s` at `p` and `t` at `q`, each up to its first NUL, `f p q` returns
NULL where `t` does not occur in `s`, and else `p` moved to the first place
where it does, and writes nothing (POSIX, and ISO C 7.24.5.7). The port knows
where the scheme's `://` ends and does not search. -/
def Contract.strstr (f : Ptr → Ptr → M Ptr) : Prop :=
  ∀ (m : Mem) (p q : Ptr) (s t : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m p s → IsCStr m q t →
    ∃ r, (f p q).run m = .ok (r, m) ∧
      StrstrIs (s.val.takeWhile fun x => x != 0#u8) (t.val.takeWhile fun x => x != 0#u8) p r

namespace Host

/-! ## `open`, and the `errno` it leaves -/

/-- The blocks of `m` as they were, and none new but blocks of the world's:
what the call of a function that hands out a string or a number of the
world's leaves (`getenvWorld`). -/
def WorldGrown (m m' : Mem) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
    (∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
    ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none

/-- After the call that left `m'`, `__errno_location ()` returns the start of
the world's block `q`, which holds the number `e`, as long as the program
calls nothing that allocates and does not write there. -/
def ErrnoAfter (loc : M Ptr) (m' : Mem) (e : I32) : Prop :=
  ∃ q blk, m'.blocks[q]? = some blk ∧ blk.live = true ∧ WorldBlock blk ∧
    ∀ M : Mem, M.blocks.size = m'.blocks.size → M.blocks[q]? = some blk →
      loc.run M = .ok (.obj q 0, M) ∧ (Mem.load I32 (.obj q 0)).run M = .ok (e, M)

/-- `open (path, flags, mode)` against the world's `open`, for the C string
`s` at `p`: the C callee returns the world's descriptor and changes no block
of the model's memory. Where it returns a negative number it leaves in a
block of the world's the `errno` the world's returns with it, and
`__errno_location ()` (`loc`) returns the start of that block (`ErrnoAfter`): the
C library's `errno` is no object of the program's, and the port's world hands
the number over with the descriptor. -/
def openPath {H : Type} (loc : M Ptr) (f : Ptr → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (flags : I32) (mode : U32),
    IsCStr m p s →
    Equal (fun r m' y => WorldGrown m m' ∧ y.1.1 = i32 r ∧
        (SInt.toInt r < 0 → ∃ e, y.1.2 = i32 e ∧ ErrnoAfter loc m' e))
      (fun _ => f p flags [.uint "int" mode]) m (g h s (i32 flags) ⟨mode.bv⟩)

/-- `__errno_location ()` returns a pointer, and writes nothing. Where the
pointer goes after a failed `open` is what `openPath` says. -/
def errnoReturns {H : Type} (loc : M Ptr)
    (_ : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.U32 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I32) × H)) : Prop :=
  ∀ m : Mem, ∃ r, loc.run m = .ok (r, m)

/-- `mp_strerror_buf (buf, 80, errnum)`, which `mp_strerror` calls with an
array of its own, against the world's `mp_strerror`: given 80 writable bytes,
the C callee returns `buf`, writes only those bytes, and leaves there the
text the world's returns and a NUL. -/
def strerrorBuf {H : Type} (f : Ptr → U64 → I32 → M Ptr)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr) (e : I32), Writable m buf 80 1 →
    Equal (fun r m' y => UnchangedIn m m' [(buf, 80)] ∧ r = buf ∧
        IsCStr m' buf (Aeneas.Std.alloc.vec.Vec.deref y.1))
      (fun _ => f buf (UInt.ofNat 64 80) e) m (g h (i32 e))

/-! ## `fcntl` -/

/-- `fcntl (fd, F_GETFD)` against the world's: the same result, and no byte of
the model's memory written. -/
def fcntlGetfd {H : Type} (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f fd 1 []) m (g h (i32 fd))

/-- `fcntl (fd, F_GETFL)`, in the same way. -/
def fcntlGetfl {H : Type} (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f fd 3 []) m (g h (i32 fd))

/-- `fcntl (fd, F_SETFL, val)`: it returns where the world's returns, and
writes no byte of the model's memory. The C side does not read the result. -/
def fcntlSetfl {H : Type} (f : I32 → I32 → List VArg → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (fd val : I32),
    Equal (fun _ m' _ => Unchanged m m') (fun _ => f fd 4 [.sint "int" val]) m (g h (i32 fd) (i32 val))

/-! ## The cancel object

The port makes it before it asks for the file's size, the C code after: the
two calls that make it return whatever the state of the world, on both sides,
so the order is not seen.

`young p` says that `p` is an object `mp_cancel_new` just returned: never
NULL, not triggered, with no object under it. `mp_cancel_set_parent`
returns for such a one, whatever its parent. For NULL it crashes, and for a
triggered object under itself it never returns. -/

/-- `mp_cancel_new (ta_parent)`, for a parent talloc accepts, against the
world's `mp_cancel_new`: both return, the C callee a pointer that names the
world's new object (`young`), and it writes no byte of the model's memory. -/
def cancelNew {H : Type} (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ h : H, ∃ c h', g h = .ok (c, h') ∧ ∀ (m : Mem) (tp : Ptr), TallocParent m tp →
    ∃ r m', (f tp).run m = .ok (r, m') ∧ Unchanged m m' ∧ KeptPtr r ∧ Named names r c.ptr ∧ young r

/-- `mp_cancel_set_parent (c, parent)` against the world's, for a new object
(`young`) and a parent or NULL: both return, and the C callee writes no byte
of the model's memory. -/
def cancelSetParent {H : Type} (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.cancel.Cancel → Aeneas.Std.Result H) : Prop :=
  ∀ (h : H) (c p : rmpv_stream.cancel.Cancel), ∃ h', g h c p = .ok h' ∧
    ∀ (m : Mem) (cp pp : Ptr), young cp → Named names cp c.ptr → Named names pp p.ptr →
      ∃ m', (f cp pp).run m = .ok ((), m') ∧ Unchanged m m'

end Host

end Equiv
