import Equiv.Asprintf

/-!
# `talloc_asprintf_append` and `talloc_asprintf_append_buffer`

mpv's allocator formats more text at the end of a string it made
(`cookies_lavf` builds its header that way). The port appends to a vector.
The contract says what the string holds after the call; the text is what
`Contract.Spelled` says, for a format of plain bytes, `%s` and `%.*s`.
-/

namespace Equiv
open Achates

/-- The memory with its block `b` gone. -/
def dropped (m : Mem) (b : Nat) : Mem :=
  { m with blocks := m.blocks.modify b fun blk => { blk with live := false } }

namespace Contract

/-- The contract of mpv's `ta_talloc_asprintf_append` and
`ta_talloc_asprintf_append_buffer`, taken as the parameter `f`: from a
memory where the block `b` is a talloc allocation that holds just the bytes
`old`, none of them a NUL, and a NUL, and has no child, `fmt` is a C string
and spells, with the arguments, a text `t` that is not empty (`Spelled`), and
neither `fmt` nor an argument points into `b`, `f b fmt args` makes one
allocation that holds just `old`, `t` and a NUL, with the parent and the
destructor `b` had, ends `b`, returns the new allocation's start and writes
nothing else. The string is shorter than the largest allocation the C model
makes.

The code is mpv's own (`ta_vasprintf_append_at` of `ta/ta_utils.c`): it asks
`vsnprintf` for the length, makes the allocation larger with
`ta_realloc_size` (one that moves, in the model) and formats at the string's
end. Checked against that code and glibc by
`docs/research/contract-check/ta_asprintf_append_check.c`. -/
def taAppend (f : Ptr → Ptr → List VArg → M Ptr) : Prop :=
  ∀ (m : Mem) (b : Nat) (blk : Block) (old : List Aeneas.Std.U8) (fmt : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (args : List VArg) (t : List Aeneas.Std.U8),
    m.blocks[b]? = some blk → blk.live = true → blk.kind = .talloc → blk.readonly = false →
    blk.data = (List.map byte (old ++ [⟨0⟩])).toArray → (∀ x ∈ old, x ≠ 0#u8) →
    (∀ (i : Nat) (x : Block), m.blocks[i]? = some x → x.live = true → x.parent ≠ some b) →
    IsCStr (dropped m b) fmt s → Spelled (dropped m b) s.val args t → t ≠ [] →
    (old ++ t).length + 1 < Mem.allocLimit →
    (f (.obj b 0) fmt args).run m =
      .ok (.obj m.blocks.size 0, { dropped m b with blocks := (dropped m b).blocks.push (
        { data := (List.map byte (old ++ t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := blk.parent, dtor := blk.dtor } : Block) })

end Contract

end Equiv
