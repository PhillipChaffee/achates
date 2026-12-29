import Equiv.Host
import Equiv.Freed

/-!
# The end of an `AVIOContext`

`avio_open2` leaves a context in the model's memory: a block of the world's,
in no talloc tree and with nothing under it (`CtxAt`). `avio_close` frees it.

* `Host.avioClose`: `avio_close` against the world's. The block is gone after
  it, so that a use of the context after its close is undefined, as it is in
  C.
-/

namespace Equiv
open Achates

/-- The block `i` is an open `AVIOContext`: memory of the world's (`avio_open2`
made it), in no talloc tree and with nothing under it. libavformat writes it
in each call on the context. -/
def CtxAt (m : Mem) (i : Nat) : Prop :=
  (∃ blk, m.blocks[i]? = some blk ∧ blk.live = true ∧ WorldBlock blk ∧ blk.parent = none) ∧
  ∀ (j : Nat) (blk : Block), m.blocks[j]? = some blk → blk.live = true → blk.kind = .talloc → blk.parent ≠ some i

theorem CtxAt.lt {m : Mem} {i : Nat} (h : CtxAt m i) : i < m.blocks.size := by
  obtain ⟨⟨blk, h, -⟩, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

/-- Nothing is in the tree of a context but itself. -/
theorem CtxAt.alone {m : Mem} {i r : Nat} (h : CtxAt m r) (hi : InTree m r i) : i = r := by
  induction hi with
  | root => rfl
  | child hb hl hk hp _ ih => exact absurd (ih ▸ hp) (h.2 _ _ hb hl hk)

/-- `avio_close (s)` against the world's, for the open context both name: the
same result, and the context's block is freed. No other byte of the model's
memory is written.
`docs/research/contract-check/avio_context_check.c` checks both on FFmpeg's. -/
def Host.avioClose {H : Type} (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Nat) (k : rmpv_stream.avio.AvioContext), names (.obj c 0) k.id → CtxAt m c →
    Equal (fun r m' y => Freed m m' [c] ∧ y.1 = i32 r) (fun _ => f (.obj c 0)) m (g h k)

end Equiv
