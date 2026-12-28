import Equiv.Struct
import Equiv.Alloc
import Equiv.LoopFrame
import Equiv.StructFrame
import StreamRec
import MiscRec

/-! # The port's outside world

The port of `stream/` reaches everything outside itself (the logger,
`mp_cancel`, the system calls, libavformat) through one trait, `Host`,
which Aeneas translates as the structure `rmpv_stream.host.Host`: a
function that touches the world takes an instance `inst` and a state `h`
first, and returns the new state after its result. A theorem about such a
function holds for every world: every type of state `H`, every instance
and every state.

The C side calls the same functions as parameters (`[Ext.<name>]`). A
theorem takes, for each one it calls, a contract (a hypothesis) that
relates the C callee to the world's method: both sides talk to the same
outside world. Each contract below states:

* what the two answer: on related arguments, where the C callee returns,
  the world's method returns, and the two results correspond; where the C
  callee stops at `abort`, the method fails. The contract holds for every
  state `h` of the world: the C model keeps no state of the world (a
  callee is a function of its arguments and the memory), so a theorem
  covers every world that answers each call as a function of the call's
  arguments. One call with given arguments can get any answer that way,
  so a function that makes no two calls with the same arguments loses
  nothing.
* what the C callee may write in the model's memory: the buffers it is
  handed, and no other byte. That is what each callee's documentation
  guarantees of the program's objects. The model has no `errno` (Achates
  does not model it), and keeps no state of the world in its memory (the
  kernel's, the logger's, `FFmpeg`'s), as the port keeps it in `h`
  rather than in its values: a write of those is no write of the model's
  memory. A C function that reads `errno` after a call gets no contract
  for `__errno_location`, so it gets no theorem.

The C side's handles of the world's objects (an `AVIOContext *`, a
`struct mp_cancel *`) and the port's (a number) are related by `names`,
which a theorem takes for every naming: `names p n` says the C pointer
`p` and the number `n` name the same object. The C logger (`struct
mp_log *`) and the port's (`MpLog`, a value) are not related: what
`mp_msg` answers is nothing.

`mp_msg`'s variadic arguments are related one by one, not through the
text they print: the C side passes the format and its arguments, the port
passes the same format's bytes and a slice of `CArg`, and the same format
with the same arguments prints the same text. -/

namespace Equiv.Host
open Achates

/-! ## Contracts -/

/-- The port's `CArg` for one variadic argument of the C side: an integer
of the same width and value, the same bits of a `double`, a string's bytes
(`%s`, NUL-terminated at the C pointer) or NULL, or a pointer of any value
(`%p`, which prints an address the port does not have). -/
def ArgIs (m : Mem) : VArg → rmpv_stream.rmpv_misc.cprintf.CArg → Prop
  | .sint (w := w) _ v, .Int x => w = 32 ∧ SInt.toInt v = x.val
  | .uint (w := w) _ v, .UInt x => w = 32 ∧ UInt.toNat v = x.val
  | .sint (w := w) _ v, .Long x => w = 64 ∧ SInt.toInt v = x.val
  | .uint (w := w) _ v, .ULong x => w = 64 ∧ UInt.toNat v = x.val
  | .f64 v, .Double x => v.toBits.toNat = x.val
  | .ptr _ p, .Str none => p = .null
  | .ptr _ p, .Str (some s) => IsCStr m p s
  | .ptr _ _, .Ptr _ => True
  | _, _ => False

/-- The port's type of a printf argument (`cprintf::CArg`): each translation
has its own, with the same constructors. -/
class LogArg (A : Type) where
  arg : A → rmpv_stream.rmpv_misc.cprintf.CArg

instance : LogArg rmpv_stream.rmpv_misc.cprintf.CArg := ⟨fun a => a⟩

instance : LogArg rmpv_misc.cprintf.PrintfArg := ⟨fun
  | .Int x => .Int x
  | .UInt x => .UInt x
  | .Long x => .Long x
  | .ULong x => .ULong x
  | .Double x => .Double x
  | .Str x => .Str x
  | .Ptr x => .Ptr x⟩

/-- The arguments of a variadic call, one by one (`ArgIs`). -/
def ArgsAre {A : Type} [LogArg A] (m : Mem) : List VArg → List A → Prop
  | [], [] => True
  | a :: xs, c :: cs => ArgIs m a (LogArg.arg c) ∧ ArgsAre m xs cs
  | _, _ => False

/-- `mp_msg (log, lev, fmt, ...)` against the world's `mp_msg`: from a
memory where `fmt` holds the format's bytes and the arguments are the
port's (`ArgsAre`), the C callee returns where the world's returns, and
writes no byte of the model's memory. The loggers are not related. -/
def mpMsg {H L A : Type} [LogArg A] (f : Ptr → I32 → Ptr → List VArg → M Unit)
    (g : H → L → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice A → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : L) (lev : I32) (fmt : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (args : List VArg)
    (cs : Aeneas.Std.Slice A),
    IsCStr m fmt s → ArgsAre m args cs.val →
    Equal (fun _ m' _ => Unchanged m m') (fun _ => f log lev fmt args) m (g h lg (i32 lev) s cs)

/-- A C pointer and the port's handle of a possibly NULL object: both
NULL, or `names` relates the pointer and the number. -/
def Named (names : Ptr → Aeneas.Std.U64 → Prop) (p : Ptr) : Option Aeneas.Std.U64 → Prop
  | none => p = .null
  | some n => names p n

/-- `mp_cancel_test (c)` against the world's: the same answer for the
object both name, and no byte of the model's memory written. -/
def cancelTest {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), Named names c k.ptr →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = r) (fun _ => f c) m (g h k)

/-- `n` bytes at `p` that a callee may write: in a live block, writable,
aligned to `al`. -/
def Writable (m : Mem) (p : Ptr) (n al : Nat) : Prop :=
  ∃ b off, p = .obj b off ∧ AccessOk m b off n al true

/-- `fstat (fd, st)` against the world's: given 144 writable bytes at
`st` (a `struct stat` of x86-64 glibc), the C callee returns 0 exactly
where the world's says it succeeded, writes no byte of the model's memory
but those 144, and on success leaves there `st_mode` (a 32-bit member at
byte 24) and `st_size` (a 64-bit member at byte 48) as the world's
returns them. On failure it says nothing of what is in them. -/
def fstat {H : Type} (f : I32 → Ptr → M I32)
    (g : H → Aeneas.Std.I32 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.I64) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (st : Ptr), Writable m st 144 8 →
    Equal (fun r m' y => UnchangedIn m m' [(st, 144)] ∧ (y.1.1 = true ↔ r = 0) ∧
        (y.1.1 = true → FieldIs m' st 24 U32 ⟨y.1.2.1.bv⟩ ∧ FieldIs m' st 48 I64 ⟨y.1.2.2.bv⟩))
      (fun _ => f fd st) m (g h (i32 fd))

/-- `fstatfs (fd, buf)` against the world's `fstatfs_type`: given 120
writable bytes at `buf` (a `struct statfs` of x86-64 glibc), the C callee
returns 0 exactly where the world's says it succeeded, writes no byte of
the model's memory but those 120, and on success leaves there `f_type` (a
64-bit member at byte 0) as the world's returns it. On failure it says
nothing of what is in them. -/
def fstatfs {H : Type} (f : I32 → Ptr → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result ((Bool × Aeneas.Std.I64) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr), Writable m buf 120 8 →
    Equal (fun r m' y => UnchangedIn m m' [(buf, 120)] ∧ (y.1.1 = true ↔ r = 0) ∧
        (y.1.1 = true → FieldIs m' buf 0 I64 ⟨y.1.2.bv⟩))
      (fun _ => f fd buf) m (g h (i32 fd))

/-- `mp_cancel_get_fd (c)` against the world's: the same descriptor for
the object both name, and no byte of the model's memory written (the pipe
it may make is the world's). -/
def cancelGetFd {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), Named names c k.ptr →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f c) m (g h k)

/-- `mp_cancel_wait (c, 0.2)` against the world's for 200 ms: the same
answer for the object both name, and no byte of the model's memory
written. `stream_file.c` waits 0.2 s (`RETRY_TIMEOUT`, the `double`
`0x3fc999999999999a`); the port passes the same time in milliseconds. -/
def cancelWait {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → F64 → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), Named names c k.ptr →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = r) (fun _ => f c (Float.ofBits 0x3fc999999999999a)) m
      (g h k 200#i32)

/-- `getenv (name)` against the world's: given the C string `s` at `p`
with no NUL byte in it (a NUL would end C's name early, where the world
is asked about all of `s`), the C callee returns NULL exactly where the
world's `getenv` finds no variable, and otherwise a pointer to the
world's bytes followed by a NUL. It changes no block of the model's
memory; the string it points to may be in a block the model did not hold
before (the environment is not one of the program's objects).

POSIX fixes this: `getenv` searches the environment for a string
`name=value` and returns a pointer to its value, or NULL. The port's
world compares `name=` with each entry of the environment as glibc does
(rmpv `crates/stream/src/real/os.rs`), which
`docs/research/contract-check/getenv_check.c` checks against glibc. -/
def getenv {H : Type} (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => (m.blocks.size ≤ m'.blocks.size ∧
          ∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
        match y.1 with
        | none => r = .null
        | some v => Region m' r (v.val ++ [⟨0⟩]))
      (fun _ => f p) m (g h s)

/-- `stat (path, st)` against the world's: given the C string `s` at `p`
with no NUL byte in it and 144 writable bytes at `st` (a `struct stat` of
x86-64 glibc), the C callee returns 0 exactly where the world's says it
succeeded, writes no byte of the model's memory but those 144, and on
success leaves there `st_dev` (a 64-bit member at byte 0), `st_ino` (64
bits at byte 8) and `st_mode` (32 bits at byte 24) as the world's returns
them. On failure it says nothing of what is in them. The world of the
misc port (rmpv `crates/misc/src/real/os.rs`) calls `stat` and reads the
three members; `docs/research/contract-check/path_check.c` checks the
layout and the bytes written against glibc. -/
def stat {H : Type} (f : Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.U64 × Aeneas.Std.U64) × H)) :
    Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (st : Ptr),
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) → Writable m st 144 8 →
    Equal (fun r m' y => UnchangedIn m m' [(st, 144)] ∧ (y.1.1 = true ↔ r = 0) ∧
        (y.1.1 = true → FieldIs m' st 0 U64 ⟨y.1.2.2.1.bv⟩ ∧
          FieldIs m' st 8 U64 ⟨y.1.2.2.2.bv⟩ ∧ FieldIs m' st 24 U32 ⟨y.1.2.1.bv⟩))
      (fun _ => f p st) m (g h s)

/-- `mkdir (path, mode)` against the world's: given the C string `s` at
`p` with no NUL byte in it, the C callee returns what the world's `mkdir`
returns for the same mode (0, or -1 on failure), and writes no byte of
the model's memory (the directory is the world's). The world of the misc
port passes only the mode's low 12 bits, which are all the kernel keeps;
`docs/research/contract-check/path_check.c` checks against glibc that
the two make the same directories and that the path is not written. -/
def mkdir {H : Type} (f : Ptr → U32 → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (mode : U32),
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f p mode) m (g h s (u32 mode))

/-- The `poll` of `stream_file.c`'s `fill_buffer` against the world's
`poll_in`: from 16 writable bytes at `fds` that hold two `struct pollfd`
of x86-64 glibc, `{fd, POLLIN, 0}` and `{c, POLLIN, 0}` (`POLLIN` is 1),
`poll (fds, c >= 0 ? 2 : 1, -1)` writes no byte of the model's memory but
those 16, and leaves in the second one's `revents` (16 bits at byte 14) a
value with `POLLIN` set exactly where the world's `poll_in (fd, c)` says
`c` is readable. Its result, which the C side does not read, is not
compared. -/
def poll {H : Type} (f : Ptr → U64 → I32 → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fds : Ptr) (fd c : I32), Writable m fds 16 4 →
    FieldIs m fds 0 I32 fd → FieldIs m fds 4 I16 1 → FieldIs m fds 6 I16 0 →
    FieldIs m fds 8 I32 c → FieldIs m fds 12 I16 1 → FieldIs m fds 14 I16 0 →
    Equal (fun _ m' y => UnchangedIn m m' [(fds, 16)] ∧
        ∃ v : I16, FieldIs m' fds 14 I16 v ∧ (y.1 = true ↔ SInt.band (SInt.toS 32 v) 1 ≠ 0))
      (fun _ => f fds (SInt.toU 64 (if decide (c ≥ (0 : I32)) then (2 : I32) else (1 : I32)))
        (SInt.ofInt 32 (-1)))
      m (g h (i32 fd) (i32 c))

/-- What a call that reads into a buffer leaves, for the count `n` it
returns, the `len` bytes at `buf` it was handed, the port's buffer `s` and
the buffer `s'` the world gives back: the count is at most `len`, `s'` is
as long as `s`, no byte of the model's memory changed but the first `n` at
`buf` (none where `n` is negative), those hold the first `n` bytes of
`s'`, and `s'` past them is `s`. Of the bytes at `buf` before the call it
says nothing: where C has not defined them, as a new ring's past its
`buf_end`, the port's may be any (reason 3 of `docs/equiv-report.md`). -/
def ReadInto (m m' : Mem) (buf : Ptr) (len n : Int) (s s' : List Aeneas.Std.U8) : Prop :=
  n ≤ len ∧ s'.length = s.length ∧ UnchangedIn m m' [(buf, n.toNat)] ∧
    Region m' buf (s'.take n.toNat) ∧ s'.drop n.toNat = s.drop n.toNat

/-- `read (fd, buf, len)` against the world's: from a memory where the
`len` bytes at `buf` are writable and `len` is at least 0 and at most the
length of the port's buffer `s`, the C callee returns what the world's
returns (the C `ssize_t` as the `int` the C side keeps), -1 at least
(POSIX: the number of bytes read, or -1), and the two read
the same bytes (`ReadInto`): the C callee writes the first bytes at `buf`
up to the count, there the world's buffer's first bytes, and no other
byte of the model's memory, and the world's buffer past them is `s`. A
negative `len` is left out: as `size_t` it counts more bytes than any
buffer holds. `docs/research/contract-check/read_prefix_check.c` checks
the C side's part against glibc's `read`. -/
def read {H : Type} (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32),
    Writable m buf (SInt.toInt len).toNat 1 → 0 ≤ SInt.toInt len →
    SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => y.1 = i32 (SInt.toS 32 r) ∧ -1 ≤ SInt.toInt r ∧
        ReadInto m m' buf (SInt.toInt len) (SInt.toInt r) s.val y.2.2.val)
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

/-- `write (fd, buf, len)` against the world's: from a memory where `buf`
holds the bytes of the port's buffer `s` and `len` is at least 0 and at
most their number, the C callee returns what the world's returns (the C
`ssize_t` as the `int` the C side keeps) and writes no byte of the model's
memory. -/
def write {H : Type} (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32),
    Region m buf s.val → 0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 (SInt.toS 32 r))
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

/-- `lseek (fd, off, SEEK_SET)` against the world's `lseek_set`: the same
result, and no byte of the model's memory written. -/
def lseekSet {H : Type} (f : I32 → I64 → I32 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I64 → Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (off : I64),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i64 r) (fun _ => f fd off 0) m (g h (i32 fd) (i64 off))

/-- `lseek (fd, 0, SEEK_END)` against the world's `lseek_end`: the same
result, and no byte of the model's memory written. -/
def lseekEnd {H : Type} (f : I32 → I64 → I32 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i64 r) (fun _ => f fd 0 2) m (g h (i32 fd))

/-- `close (fd)` against the world's: the C callee returns where the
world's returns, and writes no byte of the model's memory. Its result,
which the C side does not read, is not compared. -/
def close {H : Type} (f : I32 → M I32) (g : H → Aeneas.Std.I32 → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32), Equal (fun _ m' _ => Unchanged m m') (fun _ => f fd) m (g h (i32 fd))

/-- The size of an `AVIOContext` (FFmpeg 5 to 8, x86-64). The struct is in
the model's memory where `avio_open2` made it (`Host.avioOpen2`), and
libavformat keeps its state in it: a call on a context may change these
bytes, and mpv reads three of its members. -/
abbrev avioSizeof : Nat := 208

/-- `avio_size (s)` against the world's, for the context both name: the
same result, and no byte of the model's memory written but the context's
own. -/
def avioSize {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I64)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext), names c k.id →
    Equal (fun r m' y => UnchangedIn m m' [(c, avioSizeof)] ∧ y.1 = i64 r) (fun _ => f c) m (g h k)

/-- `avio_seek (s, off, SEEK_SET)` against the world's, for the context
both name: the same result, and no byte of the model's memory written but
the context's own.
`SEEK_SET` is 0 (the port's `avio.SEEK_SET`, which a theorem's unfold list
turns into the literal, as `cancelWait` takes `RETRY_TIMEOUT` as 200). -/
def avioSeek {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → I64 → I32 → M I64)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.I64 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (off : I64), names c k.id →
    Equal (fun r m' y => UnchangedIn m m' [(c, avioSizeof)] ∧ y.1 = i64 r) (fun _ => f c off 0) m
      (g h k (i64 off) 0#i32)

/-- `avio_close (s)` against the world's, for the context both name: the
same result, and no byte of the model's memory written. The real function
frees the context. Here its block stays, live and as it was, and a use of
the context after its close is not undefined: that mpv has none is not
shown (`docs/equiv-report.md`). -/
def avioClose {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext), names c k.id →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f c) m (g h k)

/-- `avio_read_partial (s, buf, size)` against the world's, for the
context both name, as `read` is against the world's `read`, for a buffer
in another block than the context: the call writes the bytes of the context
too, and what it leaves is what a read leaves of a memory `m1` that differs
from the caller's in those alone.
`docs/research/contract-check/read_prefix_check.c` checks the C side's
part against FFmpeg's `avio_read_partial`. -/
def avioReadPartial {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (buf : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32), names c k.id →
    Writable m buf (SInt.toInt len).toNat 1 → 0 ≤ SInt.toInt len →
    SInt.toInt len ≤ (s.length : Int) → (∀ b o b' o', c = .obj b o → buf = .obj b' o' → b ≠ b') →
    Equal (fun r m' y => y.1 = i32 r ∧ ∃ m1, UnchangedIn m m1 [(c, avioSizeof)] ∧
        ReadInto m1 m' buf (SInt.toInt len) (SInt.toInt r) s.val y.2.2.val)
      (fun _ => f c buf len) m (g h k s (i32 len))

/-! ## A client's callbacks

A libmpv client adds a stream protocol (`mpv_stream_cb_add_ro`) with an
open function. To open a stream of it, `stream_cb.c` calls that function,
which fills an `mpv_stream_cb_info`: a cookie and five functions of the
client (`read_fn`, `seek_fn`, `size_fn`, `close_fn`, `cancel_fn`), each
NULL or not. `stream_cb.c` keeps the info at the start of its `priv` and
calls the functions through those pointers, the cookie first. The port
keeps a `StreamCbInfo` instead: the number `id` of the registration the
world made for that open, and for each function whether it is set; it
calls the world's method of the same name with it.

`cbs` relates the two: `cbs k` is what the client's open function put in
the `mpv_stream_cb_info` of the registration the port numbers `k`, as the
C side's pointers. A theorem takes it for every `cbs`, and takes that the
client's functions are its own (`Foreign`): none is a function the model
names `Ptr.fn`, the functions whose address the program takes (in
`stream/`, each a `static` function of mpv's, which a client has no name
for). So no arm that a call through a pointer has for a function of the
selection takes a client's function.
`docs/research/contract-check/client_cb_check.c`
checks the layout and the calls against mpv's compiled C with a scripted
client. -/

/-- What the client's open function put in one `mpv_stream_cb_info`, as
the C side's pointers. -/
structure Callbacks where
  cookie : Ptr
  read : Ptr
  seek : Ptr
  size : Ptr
  close : Ptr
  cancel : Ptr

/-- A pointer of the client's: none of the functions the model names. -/
def Foreign (p : Ptr) : Prop := ∀ n, p ≠ Ptr.fn n

/-- A function the model names is not the client's: the arm a call through
a pointer has for it is not the client's call. -/
@[simp, equiv_unfold] theorem foreign_fn (n : String) : Foreign (Ptr.fn n) ↔ False :=
  ⟨fun h => h n rfl, False.elim⟩

/-- The `mpv_stream_cb_info` at `q` holds the callbacks `cbs` gives the
registration `info.id`: the cookie at byte 0, then `read_fn`, `seek_fn`,
`size_fn`, `close_fn` and `cancel_fn` at bytes 8, 16, 24, 32 and 40; each
function's pointer is NULL exactly where the port's flag says it is not
set, and none is a function the model names (`Foreign`). -/
def CbInfoAt (cbs : Aeneas.Std.U64 → Callbacks) (m : Mem) (q : Ptr)
    (info : rmpv_stream.client.StreamCbInfo) : Prop :=
  FieldIs m q 0 Ptr (cbs info.id).cookie ∧ FieldIs m q 8 Ptr (cbs info.id).read ∧
  FieldIs m q 16 Ptr (cbs info.id).seek ∧ FieldIs m q 24 Ptr (cbs info.id).size ∧
  FieldIs m q 32 Ptr (cbs info.id).close ∧ FieldIs m q 40 Ptr (cbs info.id).cancel ∧
  (info.read_fn = true ↔ (cbs info.id).read ≠ Ptr.null) ∧
  (info.seek_fn = true ↔ (cbs info.id).seek ≠ Ptr.null) ∧
  (info.size_fn = true ↔ (cbs info.id).size ≠ Ptr.null) ∧
  (info.close_fn = true ↔ (cbs info.id).close ≠ Ptr.null) ∧
  (info.cancel_fn = true ↔ (cbs info.id).cancel ≠ Ptr.null) ∧
  Foreign (cbs info.id).read ∧ Foreign (cbs info.id).seek ∧ Foreign (cbs info.id).size ∧
  Foreign (cbs info.id).close ∧ Foreign (cbs info.id).cancel

/-- `read_fn (cookie, buf, nbytes)` through the pointer and with the cookie
of the registration `info.id`, against the world's `read_fn` for it: from
a memory where the `nbytes` bytes at `buf` are writable and the port's
slice `s` has that many, the C call returns what the world's returns, at
most `nbytes` and at least -1 (`stream_cb.h`: the number of bytes read, 0
at the end, -1 on an error), and the two read the same bytes (`ReadInto`):
the client writes the first bytes at `buf` up to the count and no other
byte of the model's memory. -/
def readFn {H : Type} (cbs : Aeneas.Std.U64 → Callbacks) (f : Ptr → Ptr → Ptr → U64 → M I64)
    (g : H → rmpv_stream.client.StreamCbInfo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (info : rmpv_stream.client.StreamCbInfo) (buf : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : U64), Writable m buf n.toNat 1 → n.toNat = s.length →
    Equal (fun r m' y => y.1 = i64 r ∧ -1 ≤ SInt.toInt r ∧
        ReadInto m m' buf n.toNat (SInt.toInt r) s.val y.2.2.val)
      (fun _ => f (cbs info.id).read (cbs info.id).cookie buf n) m (g h info s)

/-- `seek_fn (cookie, offset)` through the pointer and with the cookie of
the registration `info.id`, against the world's `seek_fn` for it: the same
result, and no byte of the model's memory written. -/
def seekFn {H : Type} (cbs : Aeneas.Std.U64 → Callbacks) (f : Ptr → Ptr → I64 → M I64)
    (g : H → rmpv_stream.client.StreamCbInfo → Aeneas.Std.I64 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (info : rmpv_stream.client.StreamCbInfo) (off : I64),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i64 r)
      (fun _ => f (cbs info.id).seek (cbs info.id).cookie off) m (g h info (i64 off))

/-- `size_fn (cookie)` through the pointer and with the cookie of the
registration `info.id`, against the world's `size_fn` for it: the same
result, and no byte of the model's memory written. -/
def sizeFn {H : Type} (cbs : Aeneas.Std.U64 → Callbacks) (f : Ptr → Ptr → M I64)
    (g : H → rmpv_stream.client.StreamCbInfo → Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (info : rmpv_stream.client.StreamCbInfo),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i64 r)
      (fun _ => f (cbs info.id).size (cbs info.id).cookie) m (g h info)

/-- `close_fn (cookie)` through the pointer and with the cookie of the
registration `info.id`, against the world's `close_fn` for it: the C call
returns where the world's returns, and writes no byte of the model's
memory. -/
def closeFn {H : Type} (cbs : Aeneas.Std.U64 → Callbacks) (f : Ptr → Ptr → M Unit)
    (g : H → rmpv_stream.client.StreamCbInfo → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (info : rmpv_stream.client.StreamCbInfo),
    Equal (fun _ m' _ => Unchanged m m')
      (fun _ => f (cbs info.id).close (cbs info.id).cookie) m (g h info)

/-- `stream_cb.c` calls `read_fn`, `seek_fn` and `close_fn` without a test
for NULL. Where the client set none, the call through the NULL pointer is
undefined (the model's `ub`), and its run is that error, which agrees with
whatever the port does. -/
@[equiv_unfold] theorem run_ub {α : Type} (s : String) (m : Mem) :
    (Achates.ub s : M α).run m = .error (.ub s) := rfl

/-! ## Options and loggers

mpv's option system and its loggers are the world's. `mp_get_config_group
(ta_parent, global, group)` gives a copy of an option group, which the C
side reads as memory; the port asks the world for the values
(`get_stream_opts` and the like, one method for each group and member it
reads). Each contract takes the group's object (`conf`, a static of the
emitted C) and the world's names: the C `global` and the port's
`MpvGlobal` must name the same global, whose options both read.
`docs/research/contract-check/config_check.c` checks them against mpv's
compiled C. -/

/-- `m'` keeps every block of `m` as it was; the call made new blocks at
most. -/
def KeptBlocks (m m' : Mem) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧ ∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]

/-- `r` is the start of a talloc allocation the call made under `ctx`: a
block after `m`'s, live, whose parent is `ctx`'s block, with no destructor
and no live block of `m'` under it (what talloc frees with it is the
world's). -/
def NewCopy (m m' : Mem) (ctx r : Ptr) : Prop :=
  ∃ b blk, r = .obj b 0 ∧ m.blocks.size ≤ b ∧ m'.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.kind = .talloc ∧ blk.parent = parentOf ctx ∧ blk.dtor = none ∧
    ∀ i (hi : i < m'.blocks.size), m'.blocks[i].live = true → m'.blocks[i].parent ≠ some b

/-- `r` is the start of a talloc allocation the call made under `ctx`, as
`NewCopy` says, whose members may point to allocations that end with it: the
blocks the call left live are the copy and allocations under it, none with a
destructor. What ends with the copy are the strings of its members, which
mpv frees in the destructors of the option cache, blocks the model does not
hold; it holds the strings, as the copy's children. -/
def NewTree (m m' : Mem) (ctx r : Ptr) : Prop :=
  ∃ b blk, r = .obj b 0 ∧ m.blocks.size ≤ b ∧ m'.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.parent = parentOf ctx ∧
    ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc ∧ blk.dtor = none ∧ (i = b ∨ blk.parent = some b)

/-- `mp_get_config_group (tp, global, &stream_conf)` against the world's
`get_stream_opts`, for a parent talloc accepts (`TallocParent`) and the
global both name: the C callee keeps every
block, and returns a new talloc allocation under `tp` (`NewCopy`) that
holds the world's `buffer_size` (64 bits at byte 0) and
`load_unsafe_playlists` (a `bool` at byte 8). -/
def configStream {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.stream_h.StreamOpts × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewCopy m m' tp r ∧
        FieldIs m' r 0 I64 ⟨y.1.buffer_size.bv⟩ ∧ FieldIs m' r 8 Bool y.1.load_unsafe_playlists)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &demux_conf)` against the world's
`get_access_references`: as `configStream`, with `access_references` (a
`bool` at byte 72 of `struct demux_opts`). -/
def configAccessReferences {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewCopy m m' tp r ∧ FieldIs m' r 72 Bool y.1)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &demux_conf)` against the world's
`get_meta_cp`: as `configStream`, with `meta_cp` (a `char *` at byte 152
of `struct demux_opts`) pointing to the world's bytes and a NUL, in an
allocation the call made, which ends when the copy does (`NewTree`). -/
def configMetaCp {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => KeptBlocks m m' ∧ NewTree m m' tp r ∧
        ∃ q, (∃ c o, q = .obj c o ∧ m.blocks.size ≤ c) ∧ FieldIs m' r 152 Ptr q ∧ Region m' q (y.1.val ++ [⟨0⟩]))
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_log_new (tp, parent, name)` against the world's: given the C
string `s` at `name` (`np`), the C callee returns where the world's returns, and
writes no byte of the model's memory (the log it makes is the world's).
The loggers are not related, as for `mp_msg`. -/
def logNew {H : Type} (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (rmpv_stream.msg.MpLog × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp pl np : Ptr) (lg : rmpv_stream.msg.MpLog)
    (s : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m np s →
    Equal (fun _ m' _ => Unchanged m m') (fun _ => f tp pl np) m (g h lg s)

/-- `mp_msg_set_max_level (log, lev)` against the world's, for the same
level: the C callee returns where the world's returns, and writes no byte
of the model's memory (the level is the log's, which is the world's). -/
def msgSetMaxLevel {H : Type} (f : Ptr → I32 → M Unit)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.I32 →
      Aeneas.Std.Result (H × rmpv_stream.msg.MpLog)) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : rmpv_stream.msg.MpLog) (lev : I32),
    Equal (fun _ m' _ => Unchanged m m') (fun _ => f log lev) m (g h lg (i32 lev))

/-! ## A function of the port that takes the world

The third kind of contract. Where the C side calls a function outside both
selections and the port calls a function of its own that takes the world
(and so cannot be a model of libc, which takes none), the contract relates
the C callee to that port function, applied to the world's instance: a
theorem takes it as `g := <port function> inst`, for every world. The port
parses an option of `m_option_type_byte_size` (`stream_slice.c`'s range) with
its `m_option.parse_byte_size`, which logs through the world; the C side
calls mpv's `m_option_parse` (`options/m_option.c`) with an option whose
`type` is `&m_option_type_byte_size`.
`docs/research/contract-check/option_parse_check.rs` checks the pairing
against mpv's compiled C. -/

/-- The `struct m_option` at `opt` has the type `ty` and none of the members
`m_option_parse` reads besides: `type` (byte 8) is `ty`, `flags` (byte 16) is
0, and `validate` (byte 72) and `help` (byte 80) are NULL. -/
def ByteSizeOption (m : Mem) (opt ty : Ptr) : Prop :=
  FieldIs m opt 8 Ptr ty ∧ FieldIs m opt 16 U64 (UInt.ofNat 64 0) ∧
  FieldIs m opt 72 Ptr Ptr.null ∧ FieldIs m opt 80 Ptr Ptr.null

/-- `m_option_parse (log, opt, name, param, dst)` for an option of the type `ty`
(`&m_option_type_byte_size`) and no other member it reads
(`ByteSizeOption`), against the port's `parse_byte_size (h, log, name,
param, dst)`: from a memory where `name` and `param` are `struct bstr`s that
hold the port's slices and `dst` points to the 8 bytes of an `int64_t` that
holds the port's `dst`, the C call returns what the port returns, writes no
byte of the model's memory but the 8 at `dst`, and leaves there the value
the port returns. The loggers are not related, as for `mp_msg`: the C
call logs through `log`, the port through the world. -/
def optionParseByteSize {H : Type} (ty : Ptr) (f : Ptr → Ptr → Agg → Agg → Ptr → M I32)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I64 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Aeneas.Std.I64) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : rmpv_stream.msg.MpLog) (opt : Ptr) (nm : Agg)
    (sn : Aeneas.Std.Slice Aeneas.Std.U8) (param : Agg) (sp : Aeneas.Std.Slice Aeneas.Std.U8)
    (dst : Ptr) (d : I64),
    ByteSizeOption m opt ty → IsBstr m nm sn → IsBstr m param sp → FieldIs m dst 0 I64 d →
    Equal (fun r m' y => UnchangedIn m m' [(dst, 8)] ∧ y.1.1 = i32 r ∧
        FieldIs m' dst 0 I64 ⟨y.1.2.bv⟩)
      (fun _ => f log opt nm param dst) m (g h lg sn sp (i64 d))

/-! ## A contract as a step -/

/-- What a contract says of one call: the three ways a C call and the
world's method agree (`Agree`), the fuel aside. -/
theorem equal_cases {α β : Type} {R : α → Mem → β → Prop} {c : M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R (fun _ => c) m r) :
    (∃ a m', c.run m = .ok (a, m') ∧ ∃ b, r = .ok b ∧ R a m' b) ∨
    (∃ s, c.run m = .error (.ub s)) ∨
    (∃ e, c.run m = .error e ∧ Stop e ∧ ∃ f, r = .fail f) := by
  obtain ⟨n, hn⟩ := h
  rcases hn n (Nat.le_refl n) with h | ⟨e, he, hu⟩ | h
  · exact .inl h
  · cases e <;> simp only [Undefined] at hu
    exact .inr (.inl ⟨_, he⟩)
  · exact .inr (.inr h)

/-- A C stop at `abort` or a failed `assert` agrees with a Rust failure. -/
theorem agree_stop {α β : Type} {R : α → Mem → β → Prop} {e : Err} {f : Aeneas.Std.Error}
    (h : Stop e) : Agree R (.error e) (.fail f) :=
  .inr (.inr ⟨e, rfl, h, f, rfl⟩)

/-! ## The memory after a call

A callee the contract says writes nothing leaves a memory the proof cannot
name, only that it is `Unchanged` from the one before. What the C side read
before the call it reads again after it: each fact below carries one read
across. -/

theorem unchangedIn_of_unchanged {m m' : Mem} (h : Unchanged m m') (rs : List (Ptr × Nat)) :
    UnchangedIn m m' rs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi => ⟨m.blocks[i], h2 i hi, rfl, rfl, fun _ _ => rfl⟩, h3⟩

theorem addOk_carry {m m' : Mem} (hu : Unchanged m m') {b : Nat} {off : Int} {es : Nat} {i : Int}
    (h : AddOk m b off es i) : AddOk m' b off es i := by
  unfold AddOk at h ⊢
  split at h
  · rename_i blk hb
    rw [Loop.unchanged_get hu hb]
    exact h
  · exact h.elim

theorem accessOk_carry {m m' : Mem} (hu : Unchanged m m') {b : Nat} {off : Int} {n al : Nat}
    {w : Bool} (h : AccessOk m b off n al w) : AccessOk m' b off n al w :=
  Loop.unchanged_access hu h

theorem add_carry {m m' m0 : Mem} (hu : Unchanged m m') {p q : Ptr} {es : Nat} {i : Int}
    (h : (Ptr.add p es i).run m = .ok (q, m0)) : (Ptr.add p es i).run m' = .ok (q, m') := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  exact Loop.u_add hu hok

theorem loadBytes_carry {m m' m0 : Mem} (hu : Unchanged m m') {b : Nat} {off : Int} {n al : Nat}
    {bs : Array MByte} (h : (Mem.loadBytes (.obj b off) n al).run m = .ok (bs, m0)) :
    (Mem.loadBytes (.obj b off) n al).run m' = .ok (bs, m') := by
  rw [run_loadBytes_if] at h
  split at h
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hok' := Loop.unchanged_access hu hok
    simp only [run_loadBytes_if, hok', ite_true, bytesAt, Loop.unchanged_blockOf hu hok]
  · cases h

theorem load_carry {α : Type} [CVal α] {m m' m0 : Mem} (hu : Unchanged m m') {b : Nat}
    {off : Int} {x : α} (h : (Mem.load α (.obj b off)).run m = .ok (x, m0)) :
    (Mem.load α (.obj b off)).run m' = .ok (x, m') := by
  unfold Mem.load at h ⊢
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    have hc := loadBytes_carry hu (show (Mem.loadBytes _ _ _).run m = _ from hb)
    simp only [StateT.run] at hc
    rw [hb] at h
    rw [hc]
    simp only [Except.bind, MonadLift.monadLift, liftM, monadLift] at h ⊢
    revert h
    cases CVal.decode (α := α) bs <;>
      simp (config := { contextual := true }) [StateT.lift, bind, Except.bind, pure, Except.pure]

/-- An action that, where it returns, reads no memory and leaves it as it
was: it returns the same in every memory. -/
def Frozen {α : Type} (act : M α) : Prop :=
  ∀ m v m0, act.run m = .ok (v, m0) → m0 = m ∧ ∀ m', act.run m' = .ok (v, m')

theorem frozen_pure {α : Type} (v : α) : Frozen (pure v : M α) := by
  intro m w m0 h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, fun _ => rfl⟩

theorem frozen_bind {α β : Type} {a : M α} {k : α → M β} (ha : Frozen a)
    (hk : ∀ v, Frozen (k v)) : Frozen (a >>= k) := by
  intro m w m0 h
  rw [StateT.run_bind] at h
  cases hr : a.run m with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨v, m1⟩ := r
    rw [hr] at h
    obtain ⟨hm1, hall⟩ := ha m v m1 hr
    obtain ⟨hm0, hk'⟩ := hk v m1 w m0 h
    refine ⟨hm0.trans hm1, fun m' => ?_⟩
    rw [StateT.run_bind, hall m']
    exact hk' m'

theorem frozen_bitByte (x : MByte) : Frozen (Mem.bitByte x) := by
  cases x with
  | byte v => exact frozen_pure _
  | _ =>
    intro m w m0 h
    simp [Mem.bitByte, unsupported, throw, throwThe, MonadExceptOf.throw, StateT.run,
      StateT.lift, bind, Except.bind] at h

theorem frozen_foldrM {f : MByte → Nat → M Nat} (hf : ∀ x y, Frozen (f x y)) (init : Nat)
    (l : List MByte) : Frozen (l.foldrM f init) := by
  induction l with
  | nil => exact frozen_pure _
  | cons x xs ih =>
    rw [List.foldrM_cons]
    exact frozen_bind ih (fun y => hf x y)

theorem loadBits_carry {m m' m0 : Mem} (hu : Unchanged m m') {b : Nat} {off : Int}
    {shift width n : Nat} (h : (Mem.loadBits (.obj b off) shift width).run m = .ok (n, m0)) :
    (Mem.loadBits (.obj b off) shift width).run m' = .ok (n, m') := by
  have hrest : ∀ bs : Array MByte, Frozen (do
      let n ← bs.foldrM (init := 0) fun b acc => do pure (acc * 256 + (← Mem.bitByte b))
      pure ((n >>> shift) % 2 ^ width) : M Nat) := by
    intro bs
    refine frozen_bind ?_ (fun _ => frozen_pure _)
    rw [← Array.foldrM_toList]
    exact frozen_foldrM (fun x y => frozen_bind (frozen_bitByte x) (fun _ => frozen_pure _)) 0 _
  unfold Mem.loadBits at h ⊢
  rw [StateT.run_bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (Mem.bitBytes shift width) 1).run m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    rw [hb] at h
    rw [loadBytes_carry hu hb]
    exact (hrest bs m1 n m0 h).2 m'

theorem region_carry {m m' : Mem} (hu : Unchanged m m') {p : Ptr}
    {bs : List Aeneas.Std.U8} (h : Region m p bs) : Region m' p bs :=
  region_frame h (fun i hi => hu.2.1 i hi ▸ (Array.getElem?_eq_getElem hi).symm ▸ rfl)

theorem blockOf_carry {m m' : Mem} (hu : Unchanged m m') {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} {k : Nat} (hr : Region m (.obj b o) bs)
    (h : (blockOf m b).data.size = k) : (blockOf m' b).data.size = k := by
  obtain ⟨b', o', blk, he, hb, -⟩ := hr
  simp only [Ptr.obj.injEq] at he
  obtain ⟨rfl, -⟩ := he
  rw [blockOf_eq (Loop.unchanged_get hu hb)]
  rw [blockOf_eq hb] at h
  exact h

theorem isCStr_carry {m m' : Mem} (hu : Unchanged m m') {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) : IsCStr m' p s :=
  region_carry hu h

/-- What the struct tier leaves of an optional C string member, past its
read: NULL, or a region. -/
theorem optRegion_carry {m m' : Mem} (hu : Unchanged m m') {q : Ptr}
    {s : Option (List Aeneas.Std.U8)} (h : OptRegion m q s) : OptRegion m' q s := by
  cases s with
  | none => exact h
  | some s => exact region_carry hu h

/-- What the struct tier leaves of a `bstr` member, past its reads: a NULL
`start` with no bytes, or a region. -/
theorem bstrAt_carry {m m' : Mem} (hu : Unchanged m m') {p : Ptr}
    {s : List Aeneas.Std.U8} (h : BstrAt m p s) : BstrAt m' p s := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (region_carry hu h)

/-! ## The step

`host_call`, a step of the struct tier (`struct_step`): where the C side's
next step is a call of a callee the theorem takes a contract for, at a
known memory, and the Rust side's is a call of the world's, the two go on
from answers the contract relates (`host_step`, or `host_step_last` where
the C side returns the call's answer). The C side's `ub` agrees
with anything, and its stop with the world's failure. The answers are
named and taken apart, and every fact the C side read before the call is
carried to the memory after it, which the contract says is `Unchanged`. -/

theorem host_step {α β γ δ : Type} {R : α → Mem → β → Prop} {Q : γ → Mem → δ → Prop}
    {act : M α} {m0 : Mem} {rc : Aeneas.Std.Result β}
    {K : α × Mem → Except Err (γ × Mem)} {L : β → Aeneas.Std.Result δ}
    (h : Equal R (fun _ => act) m0 rc)
    (hok : ∀ a m1 b, R a m1 b → Agree Q (K (a, m1)) (L b)) :
    Agree Q (act.run m0 >>= K) (rc >>= L) := by
  rcases equal_cases h with ⟨a, m1, hc, b, hr, hR⟩ | ⟨s, hc⟩ | ⟨e, hc, hs, f, hr⟩
  · rw [hc, hr, except_bind_ok, result_bind_ok]
    exact hok a m1 b hR
  · rw [hc, except_bind_error]
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [hc, hr, except_bind_error, result_bind_fail]
    exact .inr (.inr ⟨e, rfl, hs, f, rfl⟩)

/-- `host_step` where the call is the C side's last step, whose answer the
C side returns (`let r ← f ..; return r`, which `simp` leaves as the call
alone). -/
theorem host_step_last {α β δ : Type} {R : α → Mem → β → Prop} {Q : α → Mem → δ → Prop}
    {act : M α} {m0 : Mem} {rc : Aeneas.Std.Result β} {L : β → Aeneas.Std.Result δ}
    (h : Equal R (fun _ => act) m0 rc)
    (hok : ∀ a m1 b, R a m1 b → Agree Q (.ok (a, m1)) (L b)) :
    Agree Q (act.run m0) (rc >>= L) := by
  rcases equal_cases h with ⟨a, m1, hc, b, hr, hR⟩ | ⟨s, hc⟩ | ⟨e, hc, hs, f, hr⟩
  · rw [hc, hr, result_bind_ok]
    exact hok a m1 b hR
  · rw [hc]
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [hc, hr, result_bind_fail]
    exact .inr (.inr ⟨e, rfl, hs, f, rfl⟩)

-- A method that changes the world returns its result and the new world as
-- a pair, which the port's code takes apart with Aeneas's `uncurry`; and a
-- function that ends a backend's handle takes it out of the stream first
-- (`core.mem.replace`, `close_f` of `stream_lavf.c`).
attribute [equiv_unfold] Aeneas.Std.uncurry_apply_pair Aeneas.Std.core.mem.replace

open Lean Elab Tactic Meta

/-- A call in `t` of a callee left a parameter (`<root>.Ext.<name>.call`)
at a memory that is known. -/
def extCall? (t : Expr) : Option Expr :=
  t.find? fun e =>
    e.isAppOfArity ``StateT.run 5 && !e.hasLooseBVars &&
      match (e.getArg! 3).getAppFn with
      | .const n _ => (n matches .str (.str (.str _ "Ext") _) "call")
      | _ => false

/-- A hypothesis of type `ty`. -/
def hypOf? (ty : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withReducible (isDefEq d.type ty) then return some d.toExpr
  return none

end Equiv.Host

/-- The variadic arguments of a call, each the port's (`ArgIs`): equal
integers, one goal for each argument. The port's list may be an array's
(`Array.make`, `to_slice`), as where the port builds it for `MP_DBG`. The
arithmetic, the last resort, runs under the struct tier's budget for it,
150,000 heartbeats (`hb_guard`): it reads every fact of the context. -/
macro "args_are" : tactic => `(tactic| (
  simp only [Equiv.Host.ArgsAre, Equiv.Host.LogArg.arg, Equiv.Host.ArgIs,
    Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.make_val, true_and, and_true]
  all_goals repeat' apply And.intro
  all_goals first | rfl | (simp only [Achates.SInt.toInt, Equiv.i32]; done) |
    hb_guard 150000 bv_close))

/-- The arguments as the port builds them for `MP_DBG`, an array's. -/
example (m : Achates.Mem) (x : BitVec 32) :
    Equiv.Host.ArgsAre (A := rmpv_stream.rmpv_misc.cprintf.CArg) m
      [.sint "int" { bv := x }, .sint "int" { bv := 0#32 }]
      (↑(Aeneas.Std.Array.make (2#usize)
        [rmpv_stream.rmpv_misc.cprintf.CArg.Int (x#iscalar),
          rmpv_stream.rmpv_misc.cprintf.CArg.Int (0#32#iscalar)] (by simp)).to_slice) := by
  args_are

namespace Equiv.Host
open Achates
open Lean Elab Tactic Meta

/-- A premise of a contract that no hypothesis gives, proved at the call:
the bytes of a string literal (`IsCStr` of a static object, as the format
`mp_msg` takes), through the writes since (`static_close`), or the
variadic arguments (`args_are`). None where it is neither, or the proof
fails. -/
def premiseAt? (g : MVarId) (ty : Expr) : TacticM (Option Expr) := g.withContext do
  unless ty.isAppOf ``Equiv.IsCStr || ty.isAppOf ``Equiv.Host.ArgsAre do return none
  let s ← saveState
  try
    let mv ← mkFreshExprMVar ty
    let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| first
      | (unfold Equiv.IsCStr; static_close)
      | args_are)))
    if gs.isEmpty then return some (← instantiateMVars mv)
    s.restore
    return none
  catch _ =>
    s.restore
    return none

/-- `host_step` on `g` with the contract `d`: the step's call (its C side
the goal's next step, its Rust side the goal's) is the contract's, and
the contract's premises that are no value of the call (a region and its
room) are hypotheses, or a literal's bytes or the variadic arguments
(`premiseAt?`). The goal of the answers; throws where `d` is no contract
of the goal's call. -/
def applyContract (g : MVarId) (d : LocalDecl) : TacticM MVarId := do
  let gs ← try g.apply (mkConst ``host_step) catch _ => g.apply (mkConst ``host_step_last)
  let (xs, _, body) ← forallMetaTelescopeReducing d.type
  unless body.isAppOfArity ``Equiv.Equal 6 do throwError "not a contract"
  let some hg ← gs.findM? fun x => return (← x.getType).isAppOf ``Equiv.Equal
    | throwError "no step of the world"
  unless ← isDefEq (← hg.getType) body do throwError "the contract of another call"
  hg.assign (mkAppN d.toExpr xs)
  for x in xs do
    let x ← instantiateMVars x
    unless x.isMVar do continue
    let ty ← instantiateMVars (← inferType x)
    unless ← isProp ty do throwError "a value the call does not give: {ty}"
    let h? ← match ← hypOf? ty with
      | some h => pure (some h)
      | none => premiseAt? g ty
    let some h := h? | throwError "no hypothesis gives {ty}"
    x.mvarId!.assign h
  let rest ← gs.filterM fun x => return !(← x.isAssigned)
  let [ok] := rest | throwError "the step left {rest.length} goals"
  return ok

/-- The parts of a pair `x`, as `cases` gives them, recursively; the
hypothesis `hR` that mentions `x` followed through. -/
partial def splitPairs (g : MVarId) (x hR : FVarId) : MetaM (MVarId × FVarId) :=
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← x.getType))
    unless ty.isAppOfArity ``Prod 2 do return (g, hR)
    let #[sg] ← g.cases x | throwError "no pair"
    let some (Expr.fvar snd) := sg.fields[1]? | throwError "no pair"
    let Expr.fvar hR' := sg.subst.get hR | throwError "the answer is lost"
    splitPairs sg.mvarId snd hR'

/-- Part `i` of `p` where `p` is a pair `(a, b)`. -/
def pairPart? (i : Nat) (p : Expr) : Option Expr :=
  if p.isAppOfArity ``Prod.mk 4 then some (p.getArg! (2 + i)) else none

/-- `e` with its beta-redexes and the parts of its pairs reduced. -/
def reduceAnswer (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce e
  Meta.transform e (post := fun e => do
    let part? : Option Expr :=
      if let .proj ``Prod i p := e then pairPart? i p
      else if e.isAppOfArity ``Prod.fst 3 then pairPart? 0 (e.getArg! 2)
      else if e.isAppOfArity ``Prod.snd 3 then pairPart? 1 (e.getArg! 2)
      else none
    return .done (part?.getD e))

/-- The read (`(act).run m0 = .ok ..`) or block size
(`(blockOf m0 b).data.size = k`) the hypothesis `h` of type `ty` states,
for `m1`, by `hu : Unchanged m0 m1`. -/
def carriedEq? (hu m0 ty h : Expr) : MetaM (Option Expr) := do
  let some (_, l, _) := ty.eq? | return none
  let h ← mkExpectedTypeHint h ty
  if l.isAppOfArity ``StateT.run 5 && l.getArg! 4 == m0 then
    let lem? := match (l.getArg! 3).getAppFn.constName? with
      | some ``Achates.Ptr.add => some ``add_carry
      | some ``Achates.Mem.load => some ``load_carry
      | some ``Achates.Mem.loadBits => some ``loadBits_carry
      | some ``Achates.Mem.loadBytes => some ``loadBytes_carry
      | _ => none
    return ← lem?.mapM fun lem => mkAppM lem #[hu, h]
  -- `(blockOf m0 b).data.size = k`, with a region of the block `b`.
  if l.isAppOfArity ``Array.size 2 then
    let blk := (l.getArg! 1).getAppArgs.back?.getD l
    if blk.isAppOfArity ``Equiv.blockOf 2 && blk.getArg! 0 == m0 then
      for r in ← getLCtx do
        let rt ← instantiateMVars r.type
        if rt.isAppOfArity ``Equiv.Region 3 && rt.getArg! 0 == m0 &&
            (rt.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 &&
            (rt.getArg! 1).getArg! 0 == blk.getArg! 1 then
          return some (← mkAppM ``blockOf_carry #[hu, r.toExpr, h])
  return none

/-- The fact `d` about `m0` for `m1`, by `hu : Unchanged m0 m1`: a read
gives the same (kept out of `simp`'s hypotheses, `Known`, where it was), a
region or an optional C string holds the same bytes, an access or an
addition is still defined, and a memory unchanged up to `m0` is up to
`m1`. -/
def carried? (hu m0 : Expr) (d : LocalDecl) : MetaM (Option Expr) := do
  let ty ← instantiateMVars d.type
  if ty.isAppOfArity ``Equiv.Known 1 then
    let some pf ← carriedEq? hu m0 ty.appArg! d.toExpr | return none
    return some (← mkExpectedTypeHint pf (mkApp (mkConst ``Equiv.Known) (← inferType pf)))
  if ty.isEq then return ← carriedEq? hu m0 ty d.toExpr
  if ty.isAppOfArity ``Equiv.Unchanged 2 && ty.getArg! 1 == m0 then
    return some (← mkAppM ``Equiv.unchanged_trans #[d.toExpr, hu])
  if ty.getAppNumArgs == 0 || ty.getArg! 0 != m0 then return none
  let lem? := match ty.getAppFn.constName? with
    | some ``Equiv.Region => some ``region_carry
    | some ``Equiv.IsCStr => some ``isCStr_carry
    | some ``Equiv.OptRegion => some ``optRegion_carry
    | some ``Equiv.BstrAt => some ``bstrAt_carry
    | some ``Equiv.AccessOk => some ``accessOk_carry
    | some ``Equiv.AddOk => some ``addOk_carry
    | _ => none
  lem?.mapM fun lem => mkAppM lem #[hu, d.toExpr]

/-- Every fact about the memory before the call carried to `m1`, the
memory after it, where the contract says it is `Unchanged`; and, for each
memory `m` it is unchanged from, `∀ rs, UnchangedIn m m1 rs`, which closes
a statement's frame. -/
def carry (g : MVarId) (m1 : Expr) : MetaM MVarId := g.withContext do
  let mut hu? : Option LocalDecl := none
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if !d.isImplementationDetail && ty.isAppOfArity ``Equiv.Unchanged 2 && ty.getArg! 1 == m1 then
      hu? := some d
  let some hu := hu? | return g
  let m0 := (← instantiateMVars hu.type).getArg! 0
  let mut hs : Array Hypothesis := #[]
  let mut frames : Array Expr := #[hu.toExpr]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == hu.fvarId then continue
    let pf? ← try carried? hu.toExpr m0 d catch _ => pure none
    let some pf := pf? | continue
    let ty ← inferType pf
    if ty.isAppOfArity ``Equiv.Unchanged 2 then frames := frames.push pf
    hs := hs.push { userName := ← mkFreshUserName `carried, type := ty, value := pf }
  for u in frames do
    let pf ← mkAppM ``unchangedIn_of_unchanged #[u]
    hs := hs.push { userName := ← mkFreshUserName `frame, type := ← inferType pf, value := pf }
  let (_, g) ← g.assertHypotheses hs
  return g

/-- After `host_step`: the answers named, the world's taken apart where it
is a tuple, what the contract says of them as hypotheses, and the facts
carried to the memory after the call. -/
def hostAfter (g : MVarId) : MetaM MVarId := do
  let (fvs, g) ← g.introN 4
  let #[_, m1, b, hR] := fvs | throwError "the answers"
  let (g, hR) ← splitPairs g b hR
  let g ← g.withContext do
    g.replaceLocalDeclDefEq hR (← reduceAnswer (← instantiateMVars (← hR.getType)))
  carry (← g.casesAnd) (.fvar m1)

/-- A call of the world as a step, with the contract the theorem takes
for its C callee (`host_step`). -/
elab "host_call" : tactic => withMainContext do
  let g ← getMainGoal
  if (extCall? (← instantiateMVars (← g.getType))).isNone then
    throwError "host_call: no call of a callee at a known memory"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).getAppFn.constName?.any (`Equiv.Host).isPrefixOf do
      continue
    let s ← saveState
    try
      let ok ← applyContract g d
      replaceMainGoal [← hostAfter ok]
      return
    catch _ => s.restore
  throwError "host_call: no contract of the theorem's applies to the call"

end Equiv.Host

macro_rules | `(tactic| struct_step) => `(tactic| host_call)
