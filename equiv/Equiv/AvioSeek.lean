import Equiv.Avio
import Equiv.Struct

/-!
# What `stream_lavf.c`'s `control` asks its `AVIOContext`

* `Host.avioSeekTime`: `avio_seek_time` against the world's.
* `ProtocolAt`: the way from the context's class to the name of the
  protocol, `av_class->child_next (avio, NULL)` and then
  `(*(AVClass **)child)->item_name (child)`, where any of the pointers may
  be NULL and there is no name then.
* `ControlArgAt`: the pointer `arg` of each command.

`docs/research/contract-check/avio_seek_check.c` checks the first two against
libavformat.
-/

namespace Equiv
open Achates

namespace Host

/-- `avio_seek_time (s, stream_index, timestamp, flags)` against the
world's, for the context both name: the same result, and no byte of the
model's memory written but the context's own. -/
def avioSeekTime {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → I32 → I64 → I32 → M I64)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.I32 → Aeneas.Std.I64 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (i : I32) (t : I64) (l : I32),
    names c k.id →
    Equal (fun r m' y => UnchangedIn m m' [(c, avioSizeof)] ∧ y.1 = i64 r) (fun _ => f c i t l) m
      (g h k (i32 i) (i64 t) (i32 l))

end Host

/-- `cl && cl->item_name ? cl->item_name (child) : NULL` is the text `o`:
the call reads only, and what it returns is NULL or a C string. -/
def ItemNameAt (item : Ptr → Ptr → M Ptr) (m : Mem) (child cl : Ptr)
    (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  (cl = .null ∧ o = none) ∨ cl ≠ .null ∧ ∃ f, FieldIs m cl 8 Ptr f ∧
    ((f = .null ∧ o = none) ∨ f ≠ .null ∧ ∃ p, (item f child).run m = .ok (p, m) ∧
      match o with
      | none => p = .null
      | some v => IsCStr m p (Aeneas.Std.alloc.vec.Vec.deref v))

/-- The name of the protocol of the context `c`, whose class is `cls`, is
the text `o`: NULL at any step is no name, and the calls through the two
pointers of the classes read only. -/
def ProtocolAt (next : Ptr → Ptr → Ptr → M Ptr) (item : Ptr → Ptr → M Ptr) (m : Mem) (c cls : Ptr)
    (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  (cls = .null ∧ o = none) ∨ cls ≠ .null ∧ ∃ f, FieldIs m cls 56 Ptr f ∧
    ((f = .null ∧ o = none) ∨ f ≠ .null ∧ ∃ child, (next f c .null).run m = .ok (child, m) ∧
      ((child = .null ∧ o = none) ∨ child ≠ .null ∧ ∃ cl, FieldIs m child 0 Ptr cl ∧
        ItemNameAt item m child cl o))

/-- What `arg` points to for each command of `control`: a `struct
stream_avseek` for `STREAM_CTRL_AVSEEK` (0), a pointer that the function
sets for `STREAM_CTRL_GET_METADATA` (2). The other commands do not ask. -/
def ControlArgAt (m : Mem) (cmd : I32) (arg : Ptr) (v : rmpv_stream.backend.ControlArg) : Prop :=
  (cmd = 0 → ∃ (k : rmpv_stream.stream_h.StreamAvseek) (i : I32) (t : I64) (l : I32),
    v = .Avseek k ∧ FieldIs m arg 0 I32 i ∧ FieldIs m arg 8 I64 t ∧ FieldIs m arg 16 I32 l ∧
      k = ⟨i32 i, i64 t, i32 l⟩) ∧
  (cmd = 2 → (∃ t, v = .Metadata t) ∧ Host.Writable m arg 8 8)

end Equiv
