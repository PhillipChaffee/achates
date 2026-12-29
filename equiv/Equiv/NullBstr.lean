import Equiv.CStr
/-!
# A `bstr` result that may be `(bstr){0}`

Some C functions return `(bstr){0}` where the port returns no bytes
(`path_utils.c`'s `split_ext` when the name has no extension). That value's
`start` is NULL, which `IsBstr` excludes: it needs a live region. The
statement of such a function relates its result by `IsBstrOrNull`, a view
of the port's bytes or `(bstr){0}` with no bytes. The generator states it
for a function that returns such a literal, itself or as the result of a
callee that may (`src/equiv/nullbstr.rs`); other `bstr` results keep
`IsBstr`, whose view their callers need.

`nullBstr_mk` is the literal as the C side leaves it: a NULL `start`, then
8 zero bytes (`Mem.zero` on `len`). `IsBstrOrNull.frame` carries the
relation to a memory that keeps the caller's blocks, as `region_frame`
does `IsBstr`'s region.
-/
open Achates
namespace Equiv

/-- The `bstr` value `(bstr){0}` for the bytes of `s`: 16 bytes, a NULL
`start`, a `len` of 0, and no bytes in `s`. -/
def NullBstr (v : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  v.bytes.size = 16 ∧ Agg.get Ptr v 0 = .ok .null ∧
    Agg.get U64 v 8 = .ok (UInt.ofNat 64 0) ∧ s.val = []

/-- A `bstr` result of a function that may return `(bstr){0}`: a view of
the bytes of `s` (`IsBstr`), or `(bstr){0}` where `s` has none. -/
def IsBstrOrNull (m : Mem) (v : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  IsBstr m v s ∨ NullBstr v s

/-- What `IsBstrOrNull` says holds in a memory that keeps the blocks. -/
theorem IsBstrOrNull.frame {m m' : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstrOrNull m v s) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    IsBstrOrNull m' v s := by
  rcases h with ⟨hs, p, hp, hl, hr⟩ | h
  · exact .inl ⟨hs, p, hp, hl, region_frame hr hf⟩
  · exact .inr h

/-- `(bstr){0}` as a compound literal leaves its 16 bytes: a NULL `start`,
then a `len` of 8 zero bytes. -/
theorem nullBstr_mk {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : s.val = []) :
    NullBstr ⟨CVal.encode Ptr.null ++ Array.replicate 8 (MByte.byte 0)⟩ s :=
  ⟨rfl, rfl, rfl, h⟩

end Equiv
