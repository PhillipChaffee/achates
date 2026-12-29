import Equiv.Alloc
import Equiv.BstrRef
/-!
A talloc buffer that grows, against the port's `Vec<u8>`: `bstr_xappend`
appends to a `struct bstr` whose `start` is NULL or a talloc allocation,
which `talloc_realloc_size` grows to twice its size or more when the
bytes do not fit; the port pushes onto its vector.

The relation (`TaBstr`) relates the bytes the `struct bstr` holds to the
vector's, and says nothing of the allocation's size, the buffer's
capacity, which the port has no counterpart of. Hypotheses bound what the
C model does with it, which refuses an allocation of 2^26 bytes or more:
the allocation holds at most `max(2^20, 2 * len + 1)` bytes (`TaFits`),
a bound `resize_append` keeps, so that a call's result gives the next
call its hypothesis (`docs/research/tabuf-check/bound_check.c` checks it
against mpv's code); the vector holds fewer than 2 MiB before the call
and after it (`TaRoom`); and the bytes appended are in another block than
the `struct bstr` and its buffer (`TaApart`), as Rust's borrow rules make
a `&mut Vec<u8>` and a `&[u8]`. After the call the buffer is the one
before or a block the call made (`TaFresh`).

* `run_ta_get_size_null`, `run_ta_get_size_obj`: `talloc_get_size`.
* `run_ta_realloc_null`, `run_ta_realloc_obj`: `talloc_realloc_size` of
  a NULL buffer, which allocates under the parent, and of an allocation,
  which moves it to a new block that keeps its bytes, parent, destructor
  and children.
* `reparent_data` to `regrown_getElem?`: what a move keeps of each block,
  for the simplifier (`equiv_mem`).
* `s_ta_get_size`, `s_ta_realloc_null`, `s_ta_realloc_obj`,
  `s_ta_dbg_set_loc`, `s_memmove`: the runtime's calls, with conditions
  that the steps of `Equiv/TaGrow.lean` discharge (`TallocOk`,
  `AccessOk`).
* `TaFr` and its lemmas: `TaGrown`, one push, store, move and `kill` at a
  time, as `FrA` gives `Grown` (`Equiv/Alloc.lean`).
* `taGrown_refl`, `taGrown_trans`, `taFits_mono`: a call that changes
  nothing, two calls in a row, and a buffer that took more bytes, for a
  caller that calls again.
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

/-- The talloc allocation at `q`, if any, holds at most `allocBound` bytes
(1 MiB) or twice `n` bytes and one more, whichever is more: `n` is the
number of bytes the buffer holds. `resize_append` keeps the bound: it
grows a buffer only when the bytes do not fit, to `size + max(append_min,
size)`, which is at most twice the new length and one more byte (the one
more where the buffer held nothing). -/
def TaFits (m : Mem) (q : Ptr) (n : Nat) : Prop :=
  ∀ b blk, q = .obj b 0 → m.blocks[b]? = some blk → blk.data.size ≤ max allocBound (2 * n + 1)

/-- A vector of fewer than `2 * allocBound` bytes (2 MiB). A C loop may
append any number of times, and the C model refuses an allocation of 2^26
bytes or more; with this and `TaFits`, every size the buffer grows to is
below 2^24 bytes. -/
def TaRoom (v : List Aeneas.Std.U8) : Prop := v.length < 2 * allocBound

/-- The buffer `q'` after a call is the one before, `q`, or none of the
blocks of `m`, the memory before the call: NULL or a block the call
made. -/
def TaFresh (m : Mem) (q q' : Ptr) : Prop :=
  q' = q ∨ ∀ b o, q' = .obj b o → m.blocks.size ≤ b

/-- The object at `p` is none of the static objects `init` makes: a
local or an allocation, not a file-scope variable or a literal. A caller
that calls a function growing the buffer of the `struct bstr` at `p`
keeps `StaticsReady` past the call by it (`Equiv/TaLoop.lean`). -/
def NotStatic (init : M Unit) (p : Ptr) : Prop :=
  ∀ m0, init.run {} = .ok ((), m0) → ∀ b o, p = .obj b o → m0.blocks.size ≤ b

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
moves), or where its parent was no block of `m`, its parent; every block
after them, and the buffer's, that is live is a talloc allocation. The
third case of a parent lets two such calls in a row chain
(`taGrown_trans`): the second call's buffer may be a block the first
made, whose children the second may move. -/
def TaGrown (m m' : Mem) (p q : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), parentOf q ≠ some i → ∃ blk', m'.blocks[i]? = some blk' ∧
    blk'.live = m.blocks[i].live ∧ blk'.readonly = m.blocks[i].readonly ∧
    blk'.align = m.blocks[i].align ∧ blk'.kind = m.blocks[i].kind ∧
    blk'.dtor = m.blocks[i].dtor ∧ blk'.data.size = m.blocks[i].data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 16 → blk'.data[j]? = m.blocks[i].data[j]?) ∧
    (blk'.parent = m.blocks[i].parent ∨
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q ∧ m.blocks[i].live = true) ∨
      ∃ j, m.blocks[i].parent = some j ∧ m.blocks.size ≤ j ∧ m.blocks[i].live = true)) ∧
  (∀ i (h : i < m'.blocks.size), (m.blocks.size ≤ i ∨ parentOf q = some i) →
    m'.blocks[i].live = true → m'.blocks[i].kind = .talloc)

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

/-- What `talloc_realloc_size` does to a live block whose parent was the
block `b` that moved to `n`: its parent is now `n`. -/
def reparent (b n : Nat) (blk : Block) : Block :=
  if blk.live && blk.parent == some b then { blk with parent := some n } else blk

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


/-! ## What `talloc_realloc_size` keeps of a block -/

@[equiv_mem] theorem reparent_data (b n : Nat) (blk : Block) : (reparent b n blk).data = blk.data := by
  unfold reparent; split <;> rfl
@[equiv_mem] theorem reparent_live (b n : Nat) (blk : Block) : (reparent b n blk).live = blk.live := by
  unfold reparent; split <;> rfl
@[equiv_mem] theorem reparent_readonly (b n : Nat) (blk : Block) :
    (reparent b n blk).readonly = blk.readonly := by
  unfold reparent; split <;> rfl
@[equiv_mem] theorem reparent_align (b n : Nat) (blk : Block) : (reparent b n blk).align = blk.align := by
  unfold reparent; split <;> rfl
@[equiv_mem] theorem reparent_kind (b n : Nat) (blk : Block) : (reparent b n blk).kind = blk.kind := by
  unfold reparent; split <;> rfl
@[equiv_mem] theorem reparent_dtor (b n : Nat) (blk : Block) : (reparent b n blk).dtor = blk.dtor := by
  unfold reparent; split <;> rfl

/-- The move leaves a block that is no child of `b`, and a dead one. -/
theorem reparent_ne {b n : Nat} {blk : Block} (h : blk.live = true → blk.parent ≠ some b) :
    reparent b n blk = blk := by
  unfold reparent
  rw [if_neg]
  rw [Bool.and_eq_true, beq_iff_eq]
  exact fun hc => h hc.1 hc.2

@[equiv_mem] theorem moved_live (old : Block) (size : Nat) : (moved old size).live = true := rfl
@[equiv_mem] theorem moved_kind (old : Block) (size : Nat) : (moved old size).kind = .talloc := rfl
@[equiv_mem] theorem moved_readonly (old : Block) (size : Nat) : (moved old size).readonly = false := rfl
@[equiv_mem] theorem moved_align (old : Block) (size : Nat) : (moved old size).align = 16 := rfl
@[equiv_mem] theorem moved_size (old : Block) (size : Nat) : (moved old size).data.size = size := by
  simp only [moved, Loop.size_write, Array.size_replicate]
@[equiv_mem] theorem kill_live (blk : Block) : (kill blk).live = false := rfl

@[equiv_mem] theorem regrown_size (bs : Array Block) (b : Nat) (old : Block) (size : Nat) :
    (regrown bs b old size).size = bs.size + 1 := by
  simp [regrown]

@[equiv_mem] theorem regrown_getElem? (bs : Array Block) (b : Nat) (old : Block) (size i : Nat) :
    (regrown bs b old size)[i]? =
      if i = bs.size then some (reparent b bs.size (moved old size))
      else if b = i then (bs[i]?).map (fun blk => kill (reparent b bs.size blk))
      else (bs[i]?).map (reparent b bs.size) := by
  unfold regrown
  rw [Array.getElem?_push]
  simp only [Array.size_modify, Array.size_map, Array.getElem?_modify, Array.getElem?_map]
  split_ifs <;> simp [Option.map_map, Function.comp_def]

/-! ## The runtime's talloc calls, in the form the simplifier uses -/

/-- The block `b` of `m` is a live talloc allocation. -/
def TallocOk (m : Mem) (b : Nat) : Prop :=
  match m.blocks[b]? with
  | some blk => blk.live = true ∧ blk.kind = .talloc
  | none => False

theorem s_ta_get_size {m : Mem} {b : Nat} (h : TallocOk m b) :
    (Talloc.ta_get_size (.obj b 0)).run m = .ok (UInt.ofNat 64 (blockOf m b).data.size, m) := by
  unfold TallocOk at h
  split at h
  · rename_i blk hb
    rw [run_ta_get_size_obj hb h.1 h.2, blockOf_eq hb]
  · exact h.elim

theorem ta_xrealloc_eq (parent p : Ptr) (size : U64) :
    Talloc.ta_xrealloc_size parent p size = Talloc.ta_realloc_size parent p size := rfl

theorem s_ta_realloc_obj {m : Mem} {ctx : Ptr} {b : Nat} (h : TallocOk m b) (size : U64)
    (h0 : size.bv.toNat ≠ 0) (hs : size.bv.toNat < Mem.allocLimit)
    (hne : (blockOf m b).data.size ≠ size.bv.toNat) :
    (Talloc.ta_realloc_size ctx (.obj b 0) size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := regrown m.blocks b (blockOf m b) size.bv.toNat }) := by
  unfold TallocOk at h
  split at h
  · rename_i blk hb
    rw [blockOf_eq hb] at hne ⊢
    exact run_ta_realloc_obj hb h.1 h.2 size h0 hs hne
  · exact h.elim

theorem s_ta_realloc_null {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (size : U64)
    (h0 : size.bv.toNat ≠ 0) (hs : size.bv.toNat < Mem.allocLimit) :
    (Talloc.ta_realloc_size ctx .null size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := Array.replicate size.bv.toNat .undef, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) :=
  run_ta_realloc_null h size h0 hs

theorem s_ta_dbg_set_loc {m : Mem} {b : Nat} (h : TallocOk m b) (loc : Ptr) :
    (Talloc.ta_dbg_set_loc (.obj b 0) loc).run m = .ok (.obj b 0, m) := by
  unfold TallocOk at h
  split at h
  · rename_i blk hb
    exact run_ta_dbg_set_loc (.inr ⟨b, blk, rfl, hb, h.1, h.2⟩) loc
  · exact h.elim

/-- `memmove` between two objects: the bytes at the source, stored at the
destination. -/
theorem s_memmove' {m : Mem} {bd bs : Nat} {o1 o2 : Int} {n : U64}
    (h1 : AccessOk m bd o1 n.toNat 1 true) (h2 : AccessOk m bs o2 n.toNat 1 false) :
    (Libc.memmove (.obj bd o1) (.obj bs o2) n).run m =
      .ok (.obj bd o1, { m with blocks := m.blocks.modify bd fun blk =>
        { blk with data := write blk.data o1.toNat (bytesAt m bs o2 n.toNat) } }) := by
  have h1' : AccessOk m bd o1 n.toNat 1 false := by
    unfold AccessOk at h1 ⊢; split at h1
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, (fun h => by cases h), h1.2.2.2.2⟩
    · exact h1.elim
  unfold Libc.memmove Libc.checkRange
  have hn : (Ptr.obj bd o1 == Ptr.null) = false := rfl
  simp only [StateT.run_bind, hn, Bool.false_eq_true, ite_false]
  have hd : (discard (Mem.loadBytes (.obj bd o1) n.toNat)).run m =
      ((Mem.loadBytes (.obj bd o1) n.toNat).run m >>= fun p => pure ((), p.2)) := rfl
  rw [hd, run_loadBytes_if, if_pos h1']
  simp only [except_bind_ok, except_pure]
  rw [run_loadBytes_if, if_pos h2]
  simp only [except_bind_ok]
  rw [s_storeBytes (by rw [size_bytesAt h2]; exact h1)]
  rfl

theorem s_memmove {m : Mem} {bd bs : Nat} {o1 o2 : Int} {n : U64}
    (h1 : AccessOk m bd o1 n.bv.toNat 1 true) (h2 : AccessOk m bs o2 n.bv.toNat 1 false) :
    (Libc.memmove (.obj bd o1) (.obj bs o2) n).run m =
      .ok (.obj bd o1, { m with blocks := m.blocks.modify bd fun blk =>
        { blk with data := write blk.data o1.toNat (bytesAt m bs o2 n.bv.toNat) } }) :=
  s_memmove' h1 h2


/-! ## `TaGrown`, one push, store, move and `kill` at a time -/

/-- What `TaGrown` keeps of the caller's block `blk` at `i` in `blk'`: all
but the bytes of the `struct bstr` at `p`, and the parent where it was the
buffer's block. -/
def TaKeeps (p q : Ptr) (i : Nat) (blk blk' : Block) : Prop :=
  blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
    blk'.kind = blk.kind ∧ blk'.dtor = blk.dtor ∧ blk'.data.size = blk.data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 16 → blk'.data[j]? = blk.data[j]?) ∧
    (blk'.parent = blk.parent ∨
      ((parentOf q).isSome ∧ blk.parent = parentOf q ∧ blk.live = true))

theorem taKeeps_refl (p q : Ptr) (i : Nat) (blk : Block) : TaKeeps p q i blk blk :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl⟩

/-- Block `i` of `bs`, when live, is a talloc allocation. -/
def TaOwned (bs : Array Block) (i : Nat) : Prop :=
  ∀ blk, bs[i]? = some blk → blk.live = true → blk.kind = .talloc

/-- `TaGrown`, for the blocks `bs` that `k` pushes and changes made of the
caller's `bs0`: the caller's blocks as `TaKeeps` says, but the buffer's;
each pushed block that is live numbered in `L` (counting from the first
pushed) or a talloc allocation; and the buffer's block, one of the
caller's, a talloc allocation where it is live. -/
def TaFr (p q : Ptr) (bs0 bs : Array Block) (k : Nat) (L : List Nat) : Prop :=
  bs.size = bs0.size + k ∧
    (∀ i (h : i < bs0.size), parentOf q ≠ some i →
      ∃ blk', bs[i]? = some blk' ∧ TaKeeps p q i bs0[i] blk') ∧
    (∀ i, bs0.size ≤ i → CStr.liveAt bs i = true → (i - bs0.size) ∈ L ∨ TaOwned bs i) ∧
    (∀ i, parentOf q = some i → i < bs0.size ∧ TaOwned bs i)

theorem tafr_refl (p q : Ptr) (bs : Array Block)
    (hq : ∀ i, parentOf q = some i → i < bs.size ∧ TaOwned bs i) : TaFr p q bs bs 0 [] :=
  ⟨rfl, fun i h _ => ⟨bs[i], Array.getElem?_eq_getElem h, taKeeps_refl p q i _⟩,
    fun i hi h => (by rw [CStr.liveAt_ge bs i hi] at h; cases h), hq⟩

/-- The buffer `q` of the caller's memory: NULL, or a block of it that is a
talloc allocation where it is live. -/
theorem taOwned_of_taBuf {m : Mem} {q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf m q v) :
    ∀ i, parentOf q = some i → i < m.blocks.size ∧ TaOwned m.blocks i := by
  intro i hi
  rcases h with ⟨rfl, -⟩ | ⟨⟨b, blk, rfl, hb, -, hk, -⟩, -⟩
  · cases hi
  · cases hi
    refine ⟨(Array.getElem?_eq_some_iff.mp hb).1, fun blk' hb' _ => ?_⟩
    rw [hb] at hb'
    cases hb'
    exact hk

/-- A change to any block that keeps its `live` flag and kind. -/
theorem taOwned_modify {bs : Array Block} {i : Nat} (h : TaOwned bs i) (j : Nat) (f : Block → Block)
    (hf : ∀ b, (f b).live = b.live ∧ (f b).kind = b.kind) : TaOwned (bs.modify j f) i := by
  intro blk hb hl
  rw [Array.getElem?_modify] at hb
  split_ifs at hb with he
  · cases hx : bs[i]? with
    | none => rw [hx] at hb; cases hb
    | some b0 =>
      rw [hx] at hb
      cases hb
      rw [(hf b0).1] at hl
      rw [(hf b0).2]
      exact h b0 hx hl
  · exact h blk hb hl

/-- `kill` of any block. -/
theorem taOwned_kill {bs : Array Block} {i : Nat} (h : TaOwned bs i) (j : Nat) :
    TaOwned (bs.modify j kill) i := by
  intro blk hb hl
  rw [Array.getElem?_modify] at hb
  split_ifs at hb with he
  · cases hx : bs[i]? with
    | none => rw [hx] at hb; cases hb
    | some b0 => rw [hx] at hb; cases hb; cases hl
  · exact h blk hb hl

theorem lt_of_liveAt {bs : Array Block} {i : Nat} (h : CStr.liveAt bs i = true) : i < bs.size := by
  unfold CStr.liveAt at h
  rcases Nat.lt_or_ge i bs.size with h1 | h1
  · exact h1
  · rw [Array.getElem?_eq_none h1] at h; cases h

theorem taOwned_push {bs : Array Block} {i : Nat} (h : TaOwned bs i) (hi : i < bs.size)
    (x : Block) : TaOwned (bs.push x) i := by
  intro blk hb hl
  rw [Array.getElem?_push, if_neg (by omega)] at hb
  exact h blk hb hl

theorem tafr_push {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (x : Block) : TaFr p q bs0 (bs.push x) (k + 1) (k :: L) := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  refine ⟨by rw [Array.size_push, hs]; omega, fun i hi hq => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_push (hb i hi).2 (by have := (hb i hi).1; omega) x⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq
    exact ⟨blk', by rw [Array.getElem?_push, if_neg (by omega)]; exact hb', hkp⟩
  · rw [CStr.liveAt_push] at h
    split_ifs at h with he
    · left
      rw [show i - bs0.size = k by omega]
      exact List.mem_cons_self
    · rcases hl i hi h with h1 | h1
      · exact .inl (List.mem_cons_of_mem _ h1)
      · exact .inr (taOwned_push h1 (lt_of_liveAt h) x)

/-- A push of a talloc allocation. -/
theorem tafr_push_ta {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (x : Block) (hx : x.kind = .talloc) :
    TaFr p q bs0 (bs.push x) (k + 1) L := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  refine ⟨by rw [Array.size_push, hs]; omega, fun i hi hq => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_push (hb i hi).2 (by have := (hb i hi).1; omega) x⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq
    exact ⟨blk', by rw [Array.getElem?_push, if_neg (by omega)]; exact hb', hkp⟩
  · rw [CStr.liveAt_push] at h
    split_ifs at h with he
    · right
      intro blk hb' _
      rw [he, Array.getElem?_push_size] at hb'
      cases hb'
      exact hx
    · rcases hl i hi h with h1 | h1
      · exact .inl h1
      · exact .inr (taOwned_push h1 (lt_of_liveAt h) x)

/-- A change to a block the call pushed that keeps its `live` flag and
kind, as a store does. -/
theorem tafr_modify {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (j : Nat) (f : Block → Block) (hj : bs0.size ≤ j)
    (hf : ∀ b, (f b).live = b.live ∧ (f b).kind = b.kind) : TaFr p q bs0 (bs.modify j f) k L := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  refine ⟨by rw [Array.size_modify, hs], fun i hi hq => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_modify (hb i hi).2 j f hf⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq
    exact ⟨blk', by rw [Array.getElem?_modify, if_neg (by omega)]; exact hb', hkp⟩
  · rw [CStr.liveAt_modify bs j f (fun b => (hf b).1)] at h
    rcases hl i hi h with h1 | h1
    · exact .inl h1
    · exact .inr (taOwned_modify h1 j f hf)

theorem tafr_kill {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (j : Nat) (hj : bs0.size ≤ j) :
    TaFr p q bs0 (bs.modify j kill) k (L.erase (j - bs0.size)) := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  refine ⟨by rw [Array.size_modify, hs], fun i hi hq => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_kill (hb i hi).2 j⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq
    exact ⟨blk', by rw [Array.getElem?_modify, if_neg (by omega)]; exact hb', hkp⟩
  · rw [CStr.liveAt_kill] at h
    split_ifs at h with he
    rcases hl i hi h with h1 | h1
    · exact .inl ((List.mem_erase_of_ne (by omega)).mpr h1)
    · exact .inr (taOwned_kill h1 j)

/-- A store into the 16 bytes of the `struct bstr` at `p`, a caller's block. -/
theorem tafr_slot {q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat} {j : Nat} {o : Int}
    (h : TaFr (.obj j o) q bs0 bs k L) (off : Nat) (ws : Array MByte) (hj : j < bs0.size)
    (h0 : o ≤ off) (h1 : off + ws.size ≤ o + 16) :
    TaFr (.obj j o) q bs0 (bs.modify j fun blk => { blk with data := write blk.data off ws }) k L := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  have hf : ∀ b : Block, ({ b with data := write b.data off ws } : Block).live = b.live ∧
      ({ b with data := write b.data off ws } : Block).kind = b.kind := fun _ => ⟨rfl, rfl⟩
  refine ⟨by rw [Array.size_modify, hs], fun i hi hq => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_modify (hb i hi).2 j _ hf⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq
    rw [Array.getElem?_modify]
    split_ifs with he
    · subst he
      rw [hb']
      refine ⟨_, rfl, ?_⟩
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hkp
      refine ⟨e1, e2, e3, e4, e5, by simp only [Loop.size_write]; exact e6, fun jj hjj => ?_, e8⟩
      show (write blk'.data off ws)[jj]? = _
      rw [Loop.write_get, if_neg ?_]
      · exact e7 jj hjj
      · simp only [ApartAt] at hjj; omega
    · exact ⟨blk', hb', hkp⟩
  · rw [CStr.liveAt_modify bs j (fun blk => { blk with data := write blk.data off ws })
      (fun b => rfl)] at h
    rcases hl i hi h with h1 | h1
    · exact .inl h1
    · exact .inr (taOwned_modify h1 j _ hf)

/-- A change to the buffer's own block that keeps its `live` flag and
kind, as `memmove` into it does. -/
theorem tafr_buf {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (j : Nat) (f : Block → Block) (hq : parentOf q = some j)
    (hj : j < bs0.size) (hf : ∀ b, (f b).live = b.live ∧ (f b).kind = b.kind) :
    TaFr p q bs0 (bs.modify j f) k L := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  refine ⟨by rw [Array.size_modify, hs], fun i hi hq' => ?_, fun i hi h => ?_,
    fun i hi => ⟨(hb i hi).1, taOwned_modify (hb i hi).2 j f hf⟩⟩
  · obtain ⟨blk', hb', hkp⟩ := hk i hi hq'
    have : j ≠ i := fun he => hq' (he ▸ hq)
    exact ⟨blk', by rw [Array.getElem?_modify, if_neg this]; exact hb', hkp⟩
  · rw [CStr.liveAt_modify bs j f (fun b => (hf b).1)] at h
    rcases hl i hi h with h1 | h1
    · exact .inl h1
    · exact .inr (taOwned_modify h1 j f hf)

/-- `talloc_realloc_size` moved the buffer's block `b` to a new one. -/
theorem tafr_regrown {p q : Ptr} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : TaFr p q bs0 bs k L) (b : Nat) (old : Block) (size : Nat) (hq : parentOf q = some b)
    (hb : b < bs0.size) : TaFr p q bs0 (regrown bs b old size) (k + 1) L := by
  obtain ⟨hs, hk, hl, hbuf⟩ := h
  refine ⟨by rw [regrown_size, hs]; omega, fun i hi hq' => ?_, fun i hi h => ?_, fun i hi => ?_⟩
  · obtain ⟨blk', hb', e1, e2, e3, e4, e5, e6, e7, e8⟩ := hk i hi hq'
    have hbi : b ≠ i := fun he => hq' (he ▸ hq)
    refine ⟨reparent b bs.size blk', ?_, ?_⟩
    · rw [regrown_getElem?, if_neg (by omega), if_neg hbi, hb']; rfl
    · refine ⟨by rw [reparent_live]; exact e1, by rw [reparent_readonly]; exact e2,
        by rw [reparent_align]; exact e3, by rw [reparent_kind]; exact e4,
        by rw [reparent_dtor]; exact e5, by rw [reparent_data]; exact e6,
        fun jj hjj => by rw [reparent_data]; exact e7 jj hjj, ?_⟩
      unfold reparent
      split
      · rename_i hp
        rw [Bool.and_eq_true, beq_iff_eq] at hp
        obtain ⟨hlv, hp'⟩ := hp
        right
        rcases e8 with e8 | e8
        · exact ⟨by rw [hq]; rfl, by rw [← e8, hp', hq], e1 ▸ hlv⟩
        · exact e8
      · exact e8
  · have hlt := lt_of_liveAt h
    rw [regrown_size] at hlt
    unfold CStr.liveAt at h
    rw [regrown_getElem?] at h
    split_ifs at h with h1 h2
    · right
      intro blk hb' _
      rw [regrown_getElem?, if_pos h1] at hb'
      cases hb'
      rw [reparent_kind]; rfl
    · omega
    · cases hx : bs[i]? with
      | none => rw [hx] at h; cases h
      | some b0 =>
        rw [hx] at h
        have hl0 : CStr.liveAt bs i = true := by
          unfold CStr.liveAt; rw [hx]; simpa [reparent_live] using h
        rcases hl i hi hl0 with h3 | h3
        · exact .inl h3
        · right
          intro blk hb' hlv
          rw [regrown_getElem?, if_neg h1, if_neg h2, hx] at hb'
          cases hb'
          rw [reparent_kind]
          rw [reparent_live] at hlv
          exact h3 b0 hx hlv
  · -- the buffer's block, which the move kills
    have hib : i = b := by rw [hq] at hi; exact (Option.some.inj hi).symm
    subst hib
    refine ⟨(hbuf i hi).1, fun blk hb' hlv => ?_⟩
    have hlt : i < bs.size := by have := (hbuf i hi).1; omega
    rw [regrown_getElem?, if_neg (by omega), if_pos rfl, Array.getElem?_eq_getElem hlt] at hb'
    cases hb'
    cases hlv

theorem taGrown_of_tafr {m m' : Mem} {p q : Ptr} {k : Nat} {L : List Nat}
    (h : TaFr p q m.blocks m'.blocks k L) (hL : L = []) : TaGrown m m' p q := by
  obtain ⟨hs, hk, hl, hb⟩ := h
  subst hL
  refine ⟨by omega, fun i hi hq => ?_, fun i hi hn hlive => ?_⟩
  · obtain ⟨blk', hb', e1, e2, e3, e4, e5, e6, e7, e8⟩ := hk i hi hq
    exact ⟨blk', hb', e1, e2, e3, e4, e5, e6, e7, e8.imp_right .inl⟩
  · rcases hn with hn | hn
    · have hla : CStr.liveAt m'.blocks i = true := by
        unfold CStr.liveAt; rw [Array.getElem?_eq_getElem hi]; exact hlive
      rcases hl i hn hla with h1 | h1
      · cases h1
      · exact h1 _ (Array.getElem?_eq_getElem hi) hlive
    · exact (hb i hn).2 _ (Array.getElem?_eq_getElem hi) hlive

/-! ## Calls in a row -/

/-- A call that changes nothing, as one that appends no bytes. -/
theorem taGrown_refl {m : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf m q v) :
    TaGrown m m p q := by
  refine ⟨Nat.le_refl _, fun i hi _ => ⟨m.blocks[i], Array.getElem?_eq_getElem hi, rfl, rfl, rfl, rfl,
    rfl, rfl, fun _ _ => rfl, .inl rfl⟩, fun i hi hc hl => ?_⟩
  rcases hc with hc | hc
  · omega
  · exact (taOwned_of_taBuf h i hc).2 _ (Array.getElem?_eq_getElem hi) hl

/-- Two calls in a row on the same `struct bstr`: the second's buffer `q1`
is the first's, `q`, or a block the first made (`TaFresh`). -/
theorem taGrown_trans {m m1 m2 : Mem} {p q q1 : Ptr} (h1 : TaGrown m m1 p q)
    (h2 : TaGrown m1 m2 p q1) (hf : TaFresh m q q1) : TaGrown m m2 p q := by
  obtain ⟨hs1, hk1, hn1⟩ := h1
  obtain ⟨hs2, hk2, hn2⟩ := h2
  -- a fresh buffer's block is none of `m`'s
  have hfr : ∀ j, parentOf q1 = some j → parentOf q = some j ∨ m.blocks.size ≤ j := by
    intro j hj
    rcases hf with rfl | hf
    · exact .inl hj
    · right
      cases q1 with
      | obj b o => cases hj; exact hf _ o rfl
      | null => cases hj
      | fn _ => cases hj
      | addr _ => cases hj
  refine ⟨by omega, fun i hi hq => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨b1, hb1, l1, r1, a1, k1, d1, s1, x1, p1⟩ := hk1 i hi hq
    have hi1 : i < m1.blocks.size := by omega
    have hq1 : parentOf q1 ≠ some i := by
      intro he
      rcases hfr i he with h | h
      · exact hq h
      · omega
    obtain ⟨b2, hb2, l2, r2, a2, k2, d2, s2, x2, p2⟩ := hk2 i hi1 hq1
    have e1 : m1.blocks[i] = b1 := by
      rw [Array.getElem?_eq_getElem hi1] at hb1; exact Option.some.inj hb1
    rw [e1] at l2 r2 a2 k2 d2 s2 x2 p2
    refine ⟨b2, hb2, l2.trans l1, r2.trans r1, a2.trans a1, k2.trans k1, d2.trans d1,
      s2.trans s1, fun j hj => (x2 j hj).trans (x1 j hj), ?_⟩
    rcases p1 with p1 | p1 | p1
    · rcases p2 with p2 | ⟨hsm, p2, hlv⟩ | ⟨j, p2, hj, hlv⟩
      · exact .inl (p2.trans p1)
      · cases hq1' : parentOf q1 with
        | none => rw [hq1'] at hsm; cases hsm
        | some j =>
          rw [hq1'] at p2
          rcases hfr j hq1' with h | h
          · exact .inr (.inl ⟨by rw [h]; rfl, by rw [← p1, p2, h], l1 ▸ hlv⟩)
          · exact .inr (.inr ⟨j, by rw [← p1, p2], h, l1 ▸ hlv⟩)
      · exact .inr (.inr ⟨j, by rw [← p1, p2], by omega, l1 ▸ hlv⟩)
    · exact .inr (.inl p1)
    · exact .inr (.inr p1)
  · by_cases hi1 : m1.blocks.size ≤ i
    · exact hn2 i hi (.inl hi1) hl
    · by_cases hq1 : parentOf q1 = some i
      · exact hn2 i hi (.inr hq1) hl
      · have hi1' : i < m1.blocks.size := by omega
        obtain ⟨b2, hb2, l2, -, -, k2, -⟩ := hk2 i hi1' hq1
        have e2 : m2.blocks[i] = b2 := by
          rw [Array.getElem?_eq_getElem hi] at hb2; exact Option.some.inj hb2
        rw [e2] at hl ⊢
        rw [k2]
        exact hn1 i hi1' hc (by rw [← l2]; exact hl)

/-- The buffer after a call is the one before. -/
theorem taFresh_self (m : Mem) (q : Ptr) : TaFresh m q q := .inl rfl

/-- The buffer after a call is NULL. -/
theorem taFresh_null (m : Mem) (q : Ptr) : TaFresh m q .null := .inr fun _ _ h => by cases h

/-- The buffer after a call is a block the call made. -/
theorem taFresh_new {m : Mem} {k : Nat} (q : Ptr) (h : m.blocks.size ≤ k) : TaFresh m q (.obj k 0) :=
  .inr fun _ _ he => by cases he; exact h

/-- NULL fits any length. -/
theorem taFits_null (m : Mem) (n : Nat) : TaFits m .null n := fun _ _ h => by cases h

/-- `TaFits` of an allocation: its block's size. -/
theorem taFits_obj {m : Mem} {b n : Nat} {blk : Block} (h : TaFits m (.obj b 0) n)
    (hb : m.blocks[b]? = some blk) : blk.data.size ≤ max allocBound (2 * n + 1) := h b blk rfl hb

/-- `TaFits` of a block of the final memory, from its size. -/
theorem taFits_block {M : Mem} {b n : Nat} (hb : b < M.blocks.size)
    (h : (blockOf M b).data.size ≤ max allocBound (2 * n + 1)) : TaFits M (.obj b 0) n := by
  intro b' blk he hg
  cases he
  rw [Array.getElem?_eq_getElem hb] at hg
  cases hg
  simpa [blockOf, Array.getElem?_eq_getElem hb] using h

/-- A buffer that holds more bytes fits the same allocation. -/
theorem taFits_mono {m : Mem} {q : Ptr} {n n' : Nat} (h : TaFits m q n) (hn : n ≤ n') :
    TaFits m q n' := by
  intro b blk hq hb
  have := h b blk hq hb
  omega

end Equiv
