import Equiv.Host
import Equiv.OneMade

/-!
# The world's objects that end with a stream

`stream_create_instance` asks the world for three things and keeps each under
the stream it is making: a copy of the group `stream_conf` of the options, a
copy of `demux_conf`, and a log of the stream's own. Each is one talloc
allocation under the parent it is given, so `talloc_free` of the stream ends
it, and the caller may free it by itself.

`configMade`, `referencesMade` and `logMade` say of the C callees that they
make that one allocation and nothing else that is still live (`OneMade`);
`Host.configStream`, `Host.configAccessReferences` and `Host.logNew` leave open
what else is.
What talloc frees with it (mpv sets a destructor on the copy, for the
option cache, and one on the log, which also has children, its prefixes) is
the world's, and in no block of the model. `docs/research/contract-check/config_check.c`
checks the three against mpv's C.
-/

namespace Equiv
open Achates

/-- The call made one talloc allocation, at `r`, under `ctx`, of at least `k`
bytes that hold `cs`, and left live no other; it wrote no block that was there. -/
def OneUnder (k : Nat) (cs : List Cell) (ctx : Ptr) (m m' : Mem) (r : Ptr) : Prop :=
  ∃ nb n, r = .obj nb 0 ∧ k ≤ n ∧ OneMade (fun _ => False) m m' nb (objS (parentOf ctx) n cs)

namespace Host

/-- `mp_get_config_group (tp, global, &stream_conf)` against the world's
`get_stream_opts`, for a parent talloc accepts (`TallocParent`) and the
global both name: the C callee makes one allocation under `tp`, which holds the
world's `buffer_size` (64 bits at byte 0) and `load_unsafe_playlists` (a
`bool` at byte 8). -/
def configMade {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.Result (rmpv_stream.stream_h.StreamOpts × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => OneUnder 16 [valC 0 (⟨y.1.buffer_size.bv⟩ : I64), valC 8 y.1.load_unsafe_playlists]
        tp m m' r)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_get_config_group (tp, global, &demux_conf)` against the world's
`get_access_references`: as `configMade`, with `access_references` (a `bool`
at byte 72 of `struct demux_opts`). -/
def referencesMade {H : Type} (conf : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp gp : Ptr) (gl : rmpv_stream.global.MpvGlobal),
    TallocParent m tp → names gp gl.id →
    Equal (fun r m' y => OneUnder 73 [valC 72 y.1] tp m m' r)
      (fun _ => f tp gp conf) m (g h gl)

/-- `mp_log_new (tp, parent, name)` against the world's, for a parent that is
not NULL (mpv asserts it, and stops where it is): given the C string `s` at
`name` (`np`), the C callee returns where the world's returns, and makes
one allocation under `tp`, the log. The loggers are not related, as for
`mp_msg`. -/
def logMade {H : Type} (f : Ptr → Ptr → Ptr → M Ptr)
    (g : H → rmpv_stream.msg.MpLog → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (rmpv_stream.msg.MpLog × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp pl np : Ptr) (lg : rmpv_stream.msg.MpLog)
    (s : Aeneas.Std.Slice Aeneas.Std.U8), TallocParent m tp → pl ≠ .null → IsCStr m np s →
    Equal (fun r m' _ => OneUnder 0 [] tp m m' r) (fun _ => f tp pl np) m (g h lg s)

/-- The option `stream-buffer-size` is at least 4 KiB, as mpv's option table
asks, and at most 16 MiB: the C model refuses an allocation of 64 MiB or more, and
the table would take up to 512 MiB. -/
def RingOption {H : Type} (g : H → rmpv_stream.global.MpvGlobal →
    Aeneas.Std.Result (rmpv_stream.stream_h.StreamOpts × H)) : Prop :=
  ∀ h gl y, g h gl = .ok y → 2 ^ 12 ≤ y.1.buffer_size.val ∧ y.1.buffer_size.val ≤ 2 ^ 24

end Host

end Equiv
