import Equiv.Alloc
import Equiv.BstrRef
/-!
A talloc buffer that grows, against the port's `Vec<u8>`: `bstr_xappend`
appends to a `struct bstr` whose `start` is NULL or a talloc allocation,
which `talloc_realloc_size` grows to twice its size or more when the
bytes do not fit; the port pushes onto its vector.

The relation (`TaBstr`) relates the bytes the `struct bstr` holds to the
vector's, and says nothing of the allocation's size, the buffer's
capacity, which the port has no counterpart of. Two hypotheses bound what
the C model does with it: the allocation is smaller than `allocBound`
(`TaSmall`), so that the model, which refuses an allocation of 2^26 bytes
or more, can grow it; and the bytes appended are in another block than
the `struct bstr` and its buffer (`TaApart`), as Rust's borrow rules make
a `&mut Vec<u8>` and a `&[u8]`. A third bounds what a C loop may append:
the vector the port gives back holds fewer than 2 MiB (`TaRoom`).

* `run_ta_get_size_null`, `run_ta_get_size_obj`: `talloc_get_size`.
* `run_ta_realloc_null`, `run_ta_realloc_obj`: `talloc_realloc_size` of
  a NULL buffer, which allocates under the parent, and of an allocation,
  which moves it to a new block that keeps its bytes, parent, destructor
  and children.
-/
open Achates
namespace Equiv

/-- `q` starts a talloc buffer whose first bytes are those of `v`: NULL,
when there are none, or the start of a live talloc allocation, which the C
side may write (the C model makes only constant objects read-only). -/
def TaBuf (m : Mem) (q : Ptr) (v : List Aeneas.Std.U8) : Prop :=
  (q = .null ∧ v = []) ∨
    ((∃ b blk, q = .obj b 0 ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧
      blk.kind = .talloc ∧ blk.readonly = false) ∧ Region m q v)

/-- The 16 bytes at `p` are a `struct bstr` the C side may read and write
(`BstrSlot`): its `start` is `q`, a talloc buffer of the bytes of `v` in
another block (`TaBuf`), and its `len` is their number. -/
def TaBstr (m : Mem) (p q : Ptr) (v : List Aeneas.Std.U8) : Prop :=
  BstrSlot m p ∧ FieldIs m p 0 Ptr q ∧ FieldIs m p 8 U64 (UInt.ofNat 64 v.length) ∧
    TaBuf m q v ∧ OtherBlock p q

/-- The talloc allocation at `q`, if any, holds fewer than `allocBound`
bytes (1 MiB). -/
def TaSmall (m : Mem) (q : Ptr) : Prop :=
  ∀ b blk, q = .obj b 0 → m.blocks[b]? = some blk → blk.data.size < allocBound

/-- The port's vector after the call holds fewer than `2 * allocBound`
bytes (2 MiB). A C loop may append any number of times, and the C model
refuses an allocation of 2^26 bytes or more; with this and `TaSmall`,
every size the buffer grows to is below 2^22 bytes. `bstr_xappend`'s own
hypotheses give it already: a buffer of fewer than 1 MiB and fewer than
1 MiB appended. -/
def TaRoom (v : List Aeneas.Std.U8) : Prop := v.length < 2 * allocBound

/-- The bytes of the `bstr` value `a` are in a block other than the
`struct bstr` at `p` and other than its buffer at `q`. -/
def TaApart (p q : Ptr) (a : Agg) : Prop :=
  OtherView p a ∧ OtherView q a

/-- The bytes at `r`, a C string, are in a block other than the `struct
bstr` at `p` and other than its buffer at `q`. -/
def TaApartPtr (p q r : Ptr) : Prop :=
  OtherBlock p r ∧ OtherBlock q r

/-- `m'` is `m` after the talloc buffer at `q` of the `struct bstr` at `p`
grew or took more bytes: every block of `m` but the buffer's is in `m'`,
the same but for the 16 bytes at `p` and, where its parent was the
buffer's block, its parent (talloc's children follow an allocation that
moves); every block after them that is live is a talloc allocation. -/
def TaGrown (m m' : Mem) (p q : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), parentOf q ≠ some i → ∃ blk', m'.blocks[i]? = some blk' ∧
    blk'.live = m.blocks[i].live ∧ blk'.readonly = m.blocks[i].readonly ∧
    blk'.align = m.blocks[i].align ∧ blk'.kind = m.blocks[i].kind ∧
    blk'.dtor = m.blocks[i].dtor ∧ blk'.data.size = m.blocks[i].data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 16 → blk'.data[j]? = m.blocks[i].data[j]?) ∧
    (blk'.parent = m.blocks[i].parent ∨
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q))) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc)

/-! ## `talloc_get_size` -/

theorem run_ta_get_size_null (m : Mem) : (Talloc.ta_get_size .null).run m = .ok (0, m) := rfl

theorem run_ta_get_size_obj {m : Mem} {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hk : blk.kind = .talloc) :
    (Talloc.ta_get_size (.obj b 0)).run m = .ok (UInt.ofNat 64 blk.data.size, m) := by
  have h : TallocParent m (.obj b 0) := .inr ⟨b, blk, rfl, hb, hl, hk⟩
  unfold Talloc.ta_get_size
  simp only [StateT.run_bind, run_block h, except_bind_ok, parentOf]
  simp [hb]
  rfl

/-! ## `talloc_realloc_size` -/

/-- What `talloc_realloc_size` does to a block whose parent was the block
`b` that moved to `n`: its parent is now `n`. -/
def reparent (b n : Nat) (blk : Block) : Block :=
  if blk.parent == some b then { blk with parent := some n } else blk

theorem run_ta_realloc_null {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (size : U64)
    (h0 : size.toNat ≠ 0) (hs : size.toNat < Mem.allocLimit) :
    (Talloc.ta_realloc_size ctx .null size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := Array.replicate size.toNat .undef, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  unfold Talloc.ta_realloc_size
  rw [if_neg (by omega), if_neg h0]
  simp only [StateT.run_bind]
  rw [show (Talloc.block "ta_realloc_size" Ptr.null).run m = .ok (none, m) from rfl]
  simp only [except_bind_ok]
  exact run_ta_alloc_size h size hs

/-- The block `talloc_realloc_size` moves the allocation `old` to, of
`size` bytes: its bytes first and undefined ones after, its parent and
its destructor. -/
def moved (old : Block) (size : Nat) : Block :=
  { data := write (Array.replicate size .undef) 0 (old.data.extract 0 (min old.data.size size)),
    align := 16, kind := .talloc, parent := old.parent, dtor := old.dtor }

/-- The blocks after `talloc_realloc_size` moved the allocation `old` at
block `b` of `bs` to a new block of `size` bytes: the old one is dead, and
its children are the new one's. -/
def regrown (bs : Array Block) (b : Nat) (old : Block) (size : Nat) : Array Block :=
  ((bs.map (reparent b bs.size)).modify b kill).push (reparent b bs.size (moved old size))

theorem run_ta_realloc_obj {m : Mem} {ctx : Ptr} {b : Nat} {old : Block}
    (hb : m.blocks[b]? = some old) (hl : old.live = true) (hk : old.kind = .talloc)
    (size : U64) (h0 : size.toNat ≠ 0) (hs : size.toNat < Mem.allocLimit)
    (hne : old.data.size ≠ size.toNat) :
    (Talloc.ta_realloc_size ctx (.obj b 0) size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := regrown m.blocks b old size.toNat }) := by
  have h : TallocParent m (.obj b 0) := .inr ⟨b, old, rfl, hb, hl, hk⟩
  have hbl : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  unfold Talloc.ta_realloc_size
  rw [if_neg (by omega), if_neg h0]
  simp only [StateT.run_bind, run_block h, except_bind_ok, parentOf]
  simp only [StateT.run_get, except_pure, except_bind_ok, hb]
  rw [if_neg hne]
  simp only [StateT.run_bind, run_alloc _ _ _ _ _ hs, except_bind_ok]
  rw [run_storeBytes (b := m.blocks.size) (off := 0) Array.getElem?_push_size rfl (le_refl _)
    (by simp) rfl (.inl (le_refl _))]
  simp only [except_bind_ok, StateT.run_modify, s_popFrame, List.foldl_cons, List.foldl_nil,
    StateT.run_pure, except_pure]
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and, Mem.mk.injEq, and_true]
  unfold regrown moved reparent
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify, Array.getElem?_map, Array.getElem?_push, Array.size_map,
    Array.size_modify, Array.size_push, Int.toNat_zero]
  by_cases hi : i = m.blocks.size
  · subst hi
    simp [show m.blocks.size ≠ b by omega, show b ≠ m.blocks.size by omega]
  · by_cases hib : b = i
    · subst hib
      simp [hi, hbl, show m.blocks.size ≠ b by omega]
    · simp [hi, hib, Ne.symm hi]

end Equiv
