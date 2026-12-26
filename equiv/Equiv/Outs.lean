import Equiv.TaBuf
/-!
A truth value with a value written through a pointer
(`src/equiv/truthout.rs`): a C function that returns `true` and writes a
`struct bstr` through a pointer, or `false` and leaves it, against the
port's `Option` (`bstr_decode_hex`, `mp_append_escaped_string`), or that
returns a truth value and moves a `struct bstr` through a pointer, against
the port's pair (`mp_parse_escape`). Such a function also allocates under
a talloc parent, or grows a talloc buffer, so its frame names both.

* `GrownIn m m' ctx rs`: `Grown`, but for the bytes of the regions `rs`,
  which the call may write: what it allocates is under `ctx`.
* `TaGrownIn m m' p q rs`: `TaGrown`, but for the bytes of the regions
  `rs` too.
* `TaApartRef m p q r`: the 16 bytes at `r`, the `struct bstr` the C side
  moves, are apart from the `struct bstr` at `p`, in another block than
  its buffer `q`, and the bytes the `struct bstr` at `r` views are in
  another block than both, as Rust's borrow rules make a `&mut Vec<u8>`
  and a `&[u8]`.
* `grownIn_of_grown`, `taGrownIn_of_taGrown`: a call that writes none of
  the regions.
-/
open Achates
namespace Equiv

/-- `m'` is `m` after a call that allocated under `ctx` and wrote the
regions `rs`: every block of `m` is in `m'` with the same size, liveness
and everything but its bytes, and each byte outside the regions as it was;
every block after them that is live is a talloc allocation whose parent is
`ctx`'s block (none for NULL). -/
def GrownIn (m m' : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].parent = parentOf ctx)

/-- `TaGrown m m' p q`, and the call may also write the bytes of the
regions `rs`: every block of `m` but the buffer's is in `m'`, the same but
for the 16 bytes at `p`, the bytes of `rs` and the parents `TaGrown`
allows to change. -/
def TaGrownIn (m m' : Mem) (p q : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), parentOf q ≠ some i → ∃ blk', m'.blocks[i]? = some blk' ∧
    blk'.live = m.blocks[i].live ∧ blk'.readonly = m.blocks[i].readonly ∧
    blk'.align = m.blocks[i].align ∧ blk'.kind = m.blocks[i].kind ∧
    blk'.dtor = m.blocks[i].dtor ∧ blk'.data.size = m.blocks[i].data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 16 → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
      blk'.data[j]? = m.blocks[i].data[j]?) ∧
    (blk'.parent = m.blocks[i].parent ∨
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q ∧ m.blocks[i].live = true) ∨
      ∃ j, m.blocks[i].parent = some j ∧ m.blocks.size ≤ j ∧ m.blocks[i].live = true)) ∧
  (∀ i (h : i < m'.blocks.size), (m.blocks.size ≤ i ∨ parentOf q = some i) →
    m'.blocks[i].live = true → m'.blocks[i].kind = .talloc)

/-- The 16 bytes at `r`, a `struct bstr` the C side moves, are apart from
the 16 bytes at `p`, a `struct bstr` whose talloc buffer is `q`, and in
another block than that buffer; the bytes the `struct bstr` at `r` views in
`m` are in another block than `p`'s and than `q`'s. -/
def TaApartRef (m : Mem) (p q r : Ptr) : Prop :=
  ApartAt p 16 r 16 ∧ OtherBlock q r ∧
    ∀ b o, r = .obj b o → TaApart p q ⟨bytesAt m b o 16⟩

theorem grownIn_of_grown {m m' : Mem} {ctx : Ptr} (rs : List (Ptr × Nat))
    (h : Grown m m' ctx) : GrownIn m m' ctx rs := by
  obtain ⟨hs, hb, hn⟩ := h
  refine ⟨hs, fun i hi => ⟨m.blocks[i], hb i hi, rfl, rfl, fun _ _ => rfl⟩, hn⟩

theorem taGrownIn_of_taGrown {m m' : Mem} {p q : Ptr} (rs : List (Ptr × Nat))
    (h : TaGrown m m' p q) : TaGrownIn m m' p q rs := by
  obtain ⟨hs, hb, hn⟩ := h
  refine ⟨hs, fun i hi hq => ?_, hn⟩
  obtain ⟨blk', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hb i hi hq
  exact ⟨blk', h1, h2, h3, h4, h5, h6, h7, fun j hp _ => h8 j hp, h9⟩

end Equiv
