import Equiv.Host

/-!
# Calls that change an `AVIOContext`

`avio_write` puts bytes in a context's buffer, and `avio_flush` hands them
to the protocol. A protocol that fails leaves its error in the context's
member `error`, which the caller then reads: the only member of an
`AVIOContext` that the C of `stream/` reads after a call. The port's world
keeps the context, and has the method `avio_error` for that read.

So the contracts here say that the two calls may change the context's own
bytes, and that a flush leaves in `error` the number the world's
`avio_error` gives in the state the world's flush returns. The layout is
that of FFmpeg's public header, `libavformat/avio.h`:
`docs/research/contract-check/avio_write_check.c` checks it, the bytes
written, and the word, against libavformat.
-/

namespace Equiv.Host
open Achates

/-- The size of an `AVIOContext` (FFmpeg 5 to 8, x86-64). -/
abbrev avioSizeof : Nat := 208

/-- `avio_write (s, buf, size)` against the world's, for the context both
name: from a memory where `buf` holds the first `size` bytes of the port's
buffer, `size` being at least 0 and at most their number, the C callee
returns where the world's returns, and writes no byte of the model's memory but the
context's own. -/
def avioWrite {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → M Unit)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (buf : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32), names c k.id →
    Region m buf (s.val.take (SInt.toInt len).toNat) →
    0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun _ m' _ => UnchangedIn m m' [(c, avioSizeof)]) (fun _ => f c buf len) m
      (g h k s (i32 len))

/-- `avio_flush (s)` against the world's, for the context both name: the C
callee returns where the world's returns, writes no byte of the model's
memory but the context's own, and leaves in the context's member `error`
(an `int` at byte 84) what the world's `avio_error` gives in the state the
world's flush returns. -/
def avioFlush {H : Type}
    (error : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Unit) (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext), names c k.id →
    Equal (fun _ m' h' => UnchangedIn m m' [(c, avioSizeof)] ∧
        ∃ (e : I32) (h'' : H), error h' k = .ok (i32 e, h'') ∧ FieldIs m' c 84 I32 e)
      (fun _ => f c) m (g h k)

end Equiv.Host
