import Equiv.Avio
import Equiv.SlotView

/-!
# The options of an `AVIOContext`

`stream_lavf.c`'s `read_icy` asks the protocol for two texts with
`av_opt_get`, which returns each in an allocation of its own that the
caller ends with `av_free`, and answers with `av_opt_set`.

* `Host.avOptGet`, `Host.avOptSet`: the two against the world's, for the
  context both name and the flag `AV_OPT_SEARCH_CHILDREN` (1).
* `Host.avFreeText`: `av_free` on what `av_opt_get` returned.

`docs/research/contract-check/av_opt_check.c` checks them against
libavutil.
-/

namespace Equiv
open Achates

/-- The block `b` is an allocation of the C library's, under nothing, that
starts with the bytes of `v` and a NUL. -/
def TextAt (m : Mem) (b : Nat) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  (∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .malloc ∧ blk.parent = none) ∧
    Region m (.obj b 0) (v.val ++ [⟨0⟩])

namespace Host

/-- `av_opt_get (c, name, AV_OPT_SEARCH_CHILDREN, &out)` against the
world's, for the context both name: where the world has the text `v`, the C
callee returns 0 or more and stores at `out` the start of a new allocation
that holds `v` and a NUL (`TextAt`); where it has none the C callee returns
a negative number. It writes no other byte of the model's memory, and
allocates nothing else. -/
def avOptGet {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (p : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (out : Ptr), names c k.id → IsCStr m p s →
    Writable m out 8 8 →
    Equal (fun r m' y => match y.1 with
        | none => SInt.toInt r < 0 ∧ UnchangedIn m m' [(out, 8)]
        | some v => 0 ≤ SInt.toInt r ∧ ∃ b, m.blocks.size ≤ b ∧ TextAt m' b v ∧
            UnchangedInBut m m' [(out, 8)] [b] ∧ FieldIs m' out 0 Ptr (.obj b 0))
      (fun _ => f c p 1 out) m (g h k s)

/-- `av_opt_set (c, name, val, AV_OPT_SEARCH_CHILDREN)` against the
world's, for the context both name: the same result, and no byte of the
model's memory written (the option is the protocol's). -/
def avOptSet {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (p q : Ptr)
    (s v : Aeneas.Std.Slice Aeneas.Std.U8), names c k.id → IsCStr m p s → IsCStr m q v →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 r) (fun _ => f c p q 1) m (g h k s v)

/-- `av_free (p)`, on NULL or the start of a live allocation of the C
library's, as `av_opt_get` returns: what `free` does (the model's
`Libc.free`), which ends the allocation and writes no other byte. -/
def avFreeText (f : Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (p : Ptr), (p = .null ∨ ∃ b blk, p = .obj b 0 ∧ m.blocks[b]? = some blk ∧
      blk.live = true ∧ blk.kind = .malloc) →
    (f p).run m = (Libc.free p).run m

end Host
end Equiv
