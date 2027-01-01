import AchatesCheck.Models
import AchatesCheck.Printf
/-!
Models, for the differential check only, of the functions mpv's `common/`
calls in the C library, in pthreads, in libavutil and in talloc's string
helpers. As in `AchatesCheck.Models`, each says where its behaviour is fixed,
and the check's agreement with the compiled C is evidence about it.
-/
namespace AchatesCheck.Outside

open Achates

/-! ## pthreads

The check runs one thread. A `pthread_mutex_t` is its first `int`, which
glibc keeps at 1 while the mutex is locked and which a caller can see in no
other way than through these functions. A condition variable holds nothing
the one thread could see. -/

/-- Locks a mutex. One that is locked would block the only thread there is. -/
def pthread_mutex_lock (m : Ptr) : M I32 := do
  if (← Mem.load I32 m).toInt != 0 then unsupported "a lock of a locked mutex"
  Mem.store m (SInt.ofInt 32 1)
  pure 0

/-- Unlocks a mutex the caller locked; POSIX leaves any other undefined. -/
def pthread_mutex_unlock (m : Ptr) : M I32 := do
  if (← Mem.load I32 m).toInt != 1 then ub "unlock of a mutex that is not locked"
  Mem.store m (SInt.ofInt 32 0)
  pure 0

def pthread_mutex_init (m _attr : Ptr) : M I32 := do
  Mem.store m (SInt.ofInt 32 0)
  pure 0

/-- POSIX leaves destroying a locked mutex undefined. -/
def pthread_mutex_destroy (m : Ptr) : M I32 := do
  if (← Mem.load I32 m).toInt != 0 then ub "destroy of a locked mutex"
  pure 0

/-- The functions that set up or take down an attribute or a condition
variable: the object must be there, and the call succeeds. -/
def done (what : String) (p : Ptr) : M I32 := do
  if p == .null then ub s!"{what} with a null pointer"
  Libc.checkRange what p 1
  pure 0

def pthread_mutexattr_init (a : Ptr) : M I32 := done "pthread_mutexattr_init" a
def pthread_mutexattr_destroy (a : Ptr) : M I32 := done "pthread_mutexattr_destroy" a
def pthread_condattr_init (a : Ptr) : M I32 := done "pthread_condattr_init" a
def pthread_condattr_destroy (a : Ptr) : M I32 := done "pthread_condattr_destroy" a
def pthread_cond_init (c _attr : Ptr) : M I32 := done "pthread_cond_init" c
def pthread_cond_destroy (c : Ptr) : M I32 := done "pthread_cond_destroy" c
def pthread_cond_broadcast (c : Ptr) : M I32 := done "pthread_cond_broadcast" c

/-- The kinds glibc knows are 0 (normal) to 3 (adaptive). -/
def pthread_mutexattr_settype (a : Ptr) (kind : I32) : M I32 := do
  if kind.toInt < 0 ∨ kind.toInt > 3 then unsupported "pthread_mutexattr_settype with no kind of mutex"
  done "pthread_mutexattr_settype" a

/-- glibc takes the realtime and the monotonic clock, 0 and 1. -/
def pthread_condattr_setclock (a : Ptr) (clock : I32) : M I32 := do
  if clock.toInt != 0 ∧ clock.toInt != 1 then unsupported "pthread_condattr_setclock with another clock"
  done "pthread_condattr_setclock" a

/-! ## Surroundings

The function under test runs in one thread for which time stands still, with
no environment variables and `/` as its working directory. The C harness
makes the same true (`src/check/alone.rs`). -/

/-- The clock every thread has of its own. -/
def cpuClock : Int := 6

/-- `clock_gettime`: 2 seconds and 45 nanoseconds of the thread's own clock,
5 seconds and 123 nanoseconds of any other. A `struct timespec` is two
64-bit integers. -/
def clock_gettime (clock : I32) (ts : Ptr) : M I32 := do
  let (s, ns) : Int × Int := if clock.toInt = cpuClock then (2, 45) else (5, 123)
  Mem.store ts (SInt.ofInt 64 s)
  Mem.store (← ts.add 1 8) (SInt.ofInt 64 ns)
  pure 0

/-- `osdep/timer.c`, where nothing called `mp_time_init`. -/
def mp_time_ns : M I64 := pure (SInt.ofInt 64 5000000123)
def mp_time_sec : M Float := pure (5000000123.0 / 1e9)

/-- FFmpeg's `av_random_bytes`, with 3, 10, 17 and so on for the bytes. -/
def av_random_bytes (buf : Ptr) (n : U64) : M I32 := do
  Mem.storeBytes buf (Array.ofFn fun i : Fin n.toNat => .byte (UInt8.ofNat (7 * i + 3)))
  pure 0

def pthread_self : M U64 := pure 7

def pthread_getcpuclockid (_thread : U64) (clock : Ptr) : M I32 := do
  Mem.store clock (SInt.ofInt 32 cpuClock)
  pure 0

/-- glibc: `ERANGE`, 34, for a name of more than 15 bytes. -/
def pthread_setname_np (_thread : U64) (name : Ptr) : M I32 := do
  pure (if (← Libc.cstr name).length > 15 then SInt.ofInt 32 34 else 0)

def getenv (name : Ptr) : M Ptr := do
  discard <| Libc.cstr name
  pure .null

/-- `/` and its terminator; less room sets `errno`, which is not modelled. -/
def getcwd (buf : Ptr) (n : U64) : M Ptr := do
  if buf == .null ∨ n.toNat < 2 then unsupported "getcwd without room for the path"
  Mem.storeBytes buf #[.byte 47, .byte 0]
  pure buf

/-! ## The C library -/

/-- C11 7.22.6.1; the result must fit. -/
def abs (x : I32) : M I32 := do
  if x.toInt = -(2 ^ 31) then ub "abs of INT_MIN"
  pure (SInt.ofInt 32 x.toInt.natAbs)

/-- C11 7.12.7.2. -/
def fabs (x : Float) : M Float := pure x.abs

/-- C11 7.12.9.5 in the default rounding mode: to the nearest integer, a tie
to the even one. What does not fit is unspecified. -/
def llrint (x : Float) : M I64 := do
  if x.isNaN ∨ x ≥ 9223372036854775808.0 ∨ x < -9223372036854775808.0 then
    unsupported "llrint of a value that does not fit"
  let down := x.floor
  let rest := x - down
  let n ← liftExcept (F64.toS 64 down)
  let up : Bool := rest > 0.5 ∨ (rest == 0.5 ∧ n.toInt % 2 != 0)
  pure (SInt.ofInt 64 (if up then n.toInt + 1 else n.toInt))

/-- POSIX `strnlen`: no byte past the terminator or the limit is read. -/
def strnlen (s : Ptr) (n : U64) : M U64 := do
  pure (UInt.ofNat 64 (← Talloc.strnBytes s n.toNat 0 []).length)

/-- C11 7.24.2.4: copies up to the terminator and fills the rest with zeros. -/
def strncpy (dst src : Ptr) (n : U64) : M Ptr := do
  if dst == .null ∨ src == .null then ub "strncpy with a null pointer"
  let bs ← Talloc.strnBytes src n.toNat 0 []
  let over := match dst, src with
    | .obj x o, .obj y o' => x == y && o < o' + bs.length + 1 && o' < o + n.toNat
    | _, _ => false
  if over then ub "strncpy between overlapping objects"
  Mem.storeBytes dst ((bs ++ List.replicate (n.toNat - bs.length) 0).toArray.map .byte)
  pure dst

/-- `strtol`, which for a 64-bit `long` is `strtoll`. -/
def strtol (s endp : Ptr) (base : I32) : M I64 := Models.strtoll s endp base

/-- `snprintf` is `vsnprintf` on its own arguments (C11 7.21.6.5). -/
def snprintf (s : Ptr) (n : U64) (fmt : Ptr) (args : List VArg) : M I32 :=
  Printf.withArgs args (Printf.vsnprintf s n fmt)

/-- The program's messages go through `mp_msg`; a one thread program needs
no lock around what it writes (`osdep/terminal-unix.c`). -/
def terminal_lock_output : M Unit := pure ()
def terminal_unlock_output : M Unit := pure ()

/-- False in a program that did not set up its terminal, like the harness. -/
def terminal_in_background : M Bool := pure false

/-- `osdep/terminal-unix.c` asks the terminal, and leaves the two numbers
alone when there is none, as in the harness. -/
def terminal_get_size (_w _h : Ptr) : M Unit := pure ()

/-- The harness runs with files in place of a terminal. -/
def isatty (_fd : I32) : M I32 := pure 0

/-- `qsort` of `n` elements of `size` bytes, with `cmp` for the comparison
function `f` points to. C gives a result only when the comparison orders the
elements, and says nothing of where equal ones end up. So every pair is
compared, both ways round. Each element goes after the ones it is greater
than, and the places are all different exactly when that is an order. -/
def qsort (cmp : Ptr → Ptr → Ptr → M I32) (base : Ptr) (n size : U64) (f : Ptr) : M Unit := do
  let n := n.toNat
  let size := size.toNat
  let mut sorted : Array (Option Nat) := Array.replicate n none
  for i in List.range n do
    let mut place := 0
    for j in List.range n do
      if i ≠ j then
        let a ← base.add size i
        let b ← base.add size j
        let there := (← cmp f a b).toInt
        let back := (← cmp f b a).toInt
        if there = 0 ∨ there.sign + back.sign ≠ 0 then
          unsupported "qsort with a comparison that does not order the elements"
        if there > 0 then place := place + 1
    sorted := sorted.set! place (some i)
  let old ← Mem.loadBytes base (n * size)
  let mut new := #[]
  for i in sorted do
    let some i := i | unsupported "qsort with a comparison that does not order the elements"
    new := new ++ old.extract (i * size) ((i + 1) * size)
  Mem.storeBytes base new

/-! ## talloc's string helpers (`ta/ta_utils.c`, `ta/ta_talloc.c`)

Each puts a text at the end of an allocation that holds a string, and grows
it when it is too small. Allocation does not fail in the model. -/

/-- The string `str` with room for `n` more bytes and a terminator at `at`. -/
def room (str : Ptr) (at_ n : Nat) : M Ptr := do
  let size ← Talloc.ta_get_size str
  if size.toNat < at_ then throw (.assertFail "ta_get_size(*str) >= at" "ta/ta_utils.c" 0 "")
  if size.toNat < at_ + n + 1 then Talloc.ta_realloc_size .null str (UInt.ofNat 64 (at_ + n + 1))
  else pure str

/-- Where the `_buffer` helpers put the text: at the last byte. -/
def bufferEnd (str : Ptr) : M Nat := do
  pure ((← Talloc.ta_get_size str).toNat - 1)

/-- `strndup_append_at`. The length of the text is taken before the
allocation moves and the text is read after, as in the C, so a text inside
the string that moved is undefined here as it is there. -/
def strndupAt (str : Ptr) (at_ : Nat) (append : Ptr) (limit : Nat) : M Ptr := do
  if str == .null ∧ append == .null then return .null
  let n ← if append == .null then pure 0
    else pure (← Talloc.strnBytes append limit 0 []).length
  let t ← room str at_ n
  if n > 0 then
    discard <| Libc.memcpy (← t.add 1 at_) append (UInt.ofNat 64 n)
  Mem.storeBytes (← t.add 1 (at_ + n)) #[.byte 0]
  pure t

def noLimit : Nat := 2 ^ 64 - 1

def ta_talloc_strdup_append (str append : Ptr) : M Ptr := do
  let at_ ← if str == .null then pure 0 else pure (← Libc.cstr str).length
  strndupAt str at_ append noLimit

def ta_talloc_strdup_append_buffer (str append : Ptr) : M Ptr := do
  strndupAt str (← bufferEnd str) append noLimit

def ta_talloc_strndup_append_buffer (str append : Ptr) (n : U64) : M Ptr := do
  strndupAt str (← bufferEnd str) append n.toNat

/-- `ta_vasprintf_append_at`: the text is made once for its length and once
more into the string, which may have moved in between. -/
def asprintfAt (str : Ptr) (at_ : Nat) (fmt : Ptr) (args : List VArg) : M Ptr := do
  if fmt == .null then ub "vsnprintf with a null format"
  let make := Printf.withArgs args fun ap => do
    pure (← Printf.render (← Libc.cstr fmt) ap).1
  let n := (← make).length
  let t ← room str at_ n
  let p ← t.add 1 at_
  discard <| Printf.withArgs args (Printf.vsnprintf p (UInt.ofNat 64 (n + 1)) fmt)
  pure t

def ta_asprintf (parent fmt : Ptr) (args : List VArg) : M Ptr := do
  let p ← asprintfAt .null 0 fmt args
  Talloc.ta_set_parent p parent
  pure p

def ta_talloc_asprintf_append_buffer (str fmt : Ptr) (args : List VArg) : M Ptr := do
  asprintfAt str (← bufferEnd str) fmt args

/-! ## libavutil -/

/-- `libavutil/intmath.h`: the place of the highest bit, 0 for 0. -/
def av_log2 (v : U32) : M I32 := pure (SInt.ofInt 32 (Nat.log2 v.toNat))

/-- `libavutil/mathematics.c`: with a zero the other argument as it is, else
the divisor without its sign. -/
def gcd (a b : Int) : Int :=
  if a = 0 then b else if b = 0 then a else (Int.gcd a b : Int)

def av_gcd (a b : I64) : M I64 := do
  if a.toInt = -(2 ^ 63) ∨ b.toInt = -(2 ^ 63) then unsupported "av_gcd of INT64_MIN"
  pure (SInt.ofInt 64 (gcd a.toInt b.toInt))

/-- `av_reduce` on numbers: the best fraction with both parts at most `most`,
and whether it is exact. -/
def reduce (num den : Int) (most : Nat) : Int × Nat × Bool :=
  let sign : Int := if (num < 0) != (den < 0) then -1 else 1
  let g := Nat.gcd num.natAbs den.natAbs
  let (n, d) := if g = 0 then (num.natAbs, den.natAbs) else (num.natAbs / g, den.natAbs / g)
  let rec go : Nat → Nat → Nat → Nat × Nat → Nat × Nat → Nat × Nat × Bool
    | 0, _, _, _, a1 => (a1.1, a1.2, false)
    | fuel + 1, n, d, a0, a1 =>
      if d = 0 then (a1.1, a1.2, true)
      else
        let x := n / d
        let a2 := (x * a1.1 + a0.1, x * a1.2 + a0.2)
        if a2.1 > most ∨ a2.2 > most then
          let x := if a1.1 != 0 then (most - a0.1) / a1.1 else x
          let x := if a1.2 != 0 then min x ((most - a0.2) / a1.2) else x
          if d * (2 * x * a1.2 + a0.2) > n * a1.2 then
            (x * a1.1 + a0.1, x * a1.2 + a0.2, false)
          else (a1.1, a1.2, false)
        else go fuel d (n - d * x) a1 a2
  let (rn, rd, exact) := if n ≤ most ∧ d ≤ most then (n, d, true) else go 200 n d (0, 1) (1, 0)
  (sign * rn, rd, exact)

def av_reduce (numAt denAt : Ptr) (num den most : I64) : M I32 := do
  if most.toInt < 0 ∨ most.toInt ≥ 2 ^ 31 then unsupported "av_reduce with a limit that is no int"
  if num.toInt = -(2 ^ 63) ∨ den.toInt = -(2 ^ 63) then unsupported "av_reduce of INT64_MIN"
  let (n, d, exact) := reduce num.toInt den.toInt most.toInt.toNat
  Mem.store numAt (SInt.ofInt 32 n)
  Mem.store denAt (SInt.ofInt 32 d)
  pure (if exact then 1 else 0)

/-- `av_dict_get` (`libavutil/dict.c`) in no dictionary: nothing is found.
The check makes no `AVDictionary`, whose inside belongs to libavutil. -/
def av_dict_get (m _key _prev : Ptr) (_flags : I32) : M Ptr :=
  if m == .null then pure .null else unsupported "av_dict_get in a dictionary"

/-- `av_dict_free` of no dictionary. -/
def av_dict_free (pm : Ptr) : M Unit := do
  if pm == .null then return
  if (← Mem.load Ptr pm) != .null then unsupported "av_dict_free of a dictionary"

/-- Sets the function libavutil logs with. Nothing in the check logs there. -/
def av_log_set_callback (_f : Ptr) : M Unit := pure ()

/-- `libavformat/utils.c`: it succeeds. -/
def avformat_network_init : M I32 := pure 0

end AchatesCheck.Outside
