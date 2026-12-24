import Equiv.Host
import Equiv.ArrayMember
/-!
# Random bytes and the raw clock

`mp_rand_seed` asks the system for the state of its generator where the
caller gives it no seed, and mpv's clock where the system has no random
bytes. The port asks its outside world for the same two things. Each
contract below has the form of those of `Equiv/Host.lean`: the C callee
and the world's method answer the same, and the C callee writes the buffer
it is handed and no other byte of the model's memory.

The two clocks answer in the same unit from two different starts:
`mp_raw_time_ns` reads `CLOCK_MONOTONIC_RAW` and the port's own world reads
the time since 1970 (rmpv `crates/misc/src/host.rs`). A theorem that takes
`rawTime` is about a port whose world is asked the clock mpv reads.
-/
namespace Equiv.Host
open Achates

/-- `av_random_bytes (buf, 32)` against the world's `av_random_bytes`,
which gives four words: handed 32 writable bytes at `buf`, aligned to 8,
the C callee returns 0 exactly where the world has random bytes to give,
writes no byte of the model's memory but those 32, and where it returns 0
leaves the words there, one after the other, each as the C reads a
`uint64_t`. Where it does not return 0 it says nothing of what is in them.

libavutil documents that the call fills the buffer and returns 0, or
returns an error code. `docs/research/random-check/random_check.c` checks
against it the bytes written and the result. -/
def randomBytes {H : Type} (f : Ptr → U64 → M I32)
    (g : H → Aeneas.Std.Result (Option (Aeneas.Std.Array Aeneas.Std.U64 4#usize) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr), Writable m buf 32 8 →
    Equal (fun r m' y => UnchangedIn m m' [(buf, 32)] ∧
        match y.1 with
        | none => r ≠ 0
        | some v => r = 0 ∧ FieldIs m' buf 0 U64 ⟨(elt v 0).bv⟩ ∧ FieldIs m' buf 8 U64 ⟨(elt v 1).bv⟩ ∧
            FieldIs m' buf 16 U64 ⟨(elt v 2).bv⟩ ∧ FieldIs m' buf 24 U64 ⟨(elt v 3).bv⟩)
      (fun _ => f buf (32 : U64)) m (g h)

/-- `mp_raw_time_ns ()` against the world's: the same number of
nanoseconds, and no byte of the model's memory written. -/
def rawTime {H : Type} (f : M U64) (g : H → Aeneas.Std.Result (Aeneas.Std.U64 × H)) : Prop :=
  ∀ (m : Mem) (h : H),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = u64 r) (fun _ => f) m (g h)

end Equiv.Host
