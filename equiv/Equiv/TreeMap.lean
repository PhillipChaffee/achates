import Equiv.TreeGrowAt
import Equiv.FuelMono

/-!
# A map of a tagged tree that takes one more key and element

`node_map_badd` grows both arrays of a map's list by one (`MP_TARRAY_GROW`
on the elements, 16 bytes each, and on the keys, a pointer each), copies
the key into an allocation of its own, has the maker of a node write the
new element, and counts it; the port pushes the key and the node onto its
two vectors.

* `OwnMap R K tag m p xs ks`: the node at `p` is a list node whose list
  owns its array of elements `xs` and its array of keys `ks`.
* `MapGrown`, `MapOut`, `BstrOut`, `NewBlk`: what the call does to the
  memory, and where the bytes of the key may not lie.
* `mapAddC`: the C side, with the copy of the key and the maker of the
  node left open; `equal_mapAdd`: its theorem, and `equal_mapAddReject`
  for a node the C side's assertion refuses.
* `OwnMap.parts`: the tree's relation of a node that owns its arrays.
-/
open Achates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Tree

/-! ## A list that owns its two arrays -/

/-- An array of a list, for a node in block `bp` whose list is block
`bl`: NULL with no element, or the start of a talloc allocation of its
own that holds `xs`, `E` bytes apart, each depending on its `E` bytes and
on no block of `X`. -/
def ArrOf {α : Type} (R : Mem → Ptr → α → Prop) (E : Nat) (X : Nat → Prop) (m : Mem) (bp bl : Nat)
    (q : Ptr) (xs : List α) : Prop :=
  (q = .null ∧ xs = []) ∨ ∃ bv, q = .obj bv 0 ∧ bv ≠ bl ∧ bv ≠ bp ∧ TaBlk m bv ∧
    E * xs.length ≤ (blockOf m bv).data.size ∧
    ∀ i (h : i < xs.length), Apart R E 8 X m (.obj bv ((E * i : Nat) : Int)) xs[i]

/-- The node at `p` is a list node with the tag `tag` whose list owns its
two arrays: the node's union holds the start of a talloc allocation, the
list, in another block than the node; the list holds the count of `xs`,
the array of the elements `xs` and the array of as many keys `ks`, in two
more blocks; no element or key depends on one of the three blocks. -/
def OwnMap {α κ : Type} (R : Mem → Ptr → α → Prop) (K : Mem → Ptr → κ → Prop) (tag : U32) (m : Mem)
    (p : Ptr) (xs : List α) (ks : List κ) : Prop :=
  ∃ bp op bl q k, p = .obj bp op ∧ bp ≠ bl ∧ FieldIs m p 8 U32 tag ∧
    FieldIs m p 0 Ptr (.obj bl 0) ∧ TaBlk m bl ∧
    FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) ∧ xs.length < 2 ^ 31 ∧
    ks.length = xs.length ∧ FieldIs m (.obj bl 0) 8 Ptr q ∧ FieldIs m (.obj bl 0) 16 Ptr k ∧
    (∀ b, parentOf q = some b → parentOf k ≠ some b) ∧
    ArrOf R 16 (fun j => j = bl ∨ parentOf q = some j ∨ parentOf k = some j) m bp bl q xs ∧
    ArrOf K 8 (fun j => j = bl ∨ parentOf q = some j ∨ parentOf k = some j) m bp bl k ks

/-- What a call that adds a key and an element to the map of the node at
`p` does to the memory: every block but the list's and its two arrays' is
kept, but for its talloc parent where that was the block of an array (the
children of an allocation that moves follow it); each block made that is
live is a talloc allocation. -/
def MapGrown (m m' : Mem) (p : Ptr) : Prop :=
  ∀ l q k, FieldIs m p 0 Ptr l → FieldIs m l 8 Ptr q → FieldIs m l 16 Ptr k →
    m.blocks.size ≤ m'.blocks.size ∧
    KeptOut (fun i => parentOf l = some i ∨ parentOf q = some i ∨ parentOf k = some i)
      (fun i => parentOf q = some i ∨ parentOf k = some i) m m' ∧
    (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc)

/-- `s` points into none of the three blocks of the map of the node at
`p`: its list, its array of elements and its array of keys. A call that
grows the map writes the first and may free the other two. -/
def MapOut (m : Mem) (p s : Ptr) : Prop :=
  ∀ l q k b, FieldIs m p 0 Ptr l → FieldIs m l 8 Ptr q → FieldIs m l 16 Ptr k →
    parentOf s = some b → parentOf l ≠ some b ∧ parentOf q ≠ some b ∧ parentOf k ≠ some b

/-- The bytes of the `bstr` value `v` lie in none of the three blocks of
the map of the node at `p` (`MapOut` of its `start`). -/
def BstrOut (m : Mem) (p : Ptr) (v : Agg) : Prop :=
  ∀ s, Agg.get Ptr v 0 = .ok s → MapOut m p s

/-- `r` points into a block that `m` does not have: one a call from `m`
made. -/
def NewBlk (m : Mem) (r : Ptr) : Prop := ∃ b o, r = .obj b o ∧ m.blocks.size ≤ b

/-! ## Steps on blocks -/

theorem wr_other (M : Mem) {b i : Nat} (o : Int) (bs : Array MByte) (h : i ≠ b) :
    (wr M b o bs).blocks[i]? = M.blocks[i]? := by
  rw [wr_getElem?, if_neg (fun e => h e.2.symm)]

/-- A block after a write: all but its bytes is kept, and each byte
outside the range written. -/
theorem wr_block (M : Mem) (b : Nat) {o : Int} (bs : Array MByte) (h0 : 0 ≤ o) {i : Nat}
    {blk : Block} (hb : M.blocks[i]? = some blk) :
    ∃ blk', (wr M b o bs).blocks[i]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size ∧
      ∀ j, (i ≠ b ∨ j < o.toNat ∨ o.toNat + bs.size ≤ j) → blk'.data[j]? = blk.data[j]? := by
  by_cases e : i = b
  · subst e
    refine ⟨{ blk with data := write blk.data o.toNat bs }, ?_, rfl, Loop.size_write _ _ _,
      fun j hj => ?_⟩
    · rw [wr_getElem?, if_pos ⟨h0, rfl⟩, hb]; rfl
    · show (write blk.data o.toNat bs)[j]? = _
      rw [Loop.write_get, if_neg (by omega)]
  · exact ⟨blk, by rw [wr_other M o bs e]; exact hb, rfl, rfl, fun _ _ => rfl⟩

/-- A block of the second memory of a write is one of the first, with
the same liveness and kind. -/
theorem wr_block_inv (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) {i : Nat} {blk' : Block}
    (hb : (wr M b o bs).blocks[i]? = some blk') :
    ∃ blk, M.blocks[i]? = some blk ∧ blk'.live = blk.live ∧ blk'.kind = blk.kind := by
  rw [wr_getElem?] at hb
  split at hb
  · cases hm : M.blocks[i]? with
    | none => rw [hm] at hb; cases hb
    | some blk =>
      rw [hm] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact ⟨blk, rfl, rfl, rfl⟩
  · exact ⟨blk', hb, rfl, rfl⟩

/-- The address of element `i` of an array at the start of a block. -/
theorem run_slot {m : Mem} {b E i : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hsz : E * i ≤ blk.data.size) :
    (Ptr.add (.obj b 0) E (i : Int)).run m = .ok (.obj b ((E * i : Nat) : Int), m) := by
  have e : (0 : Int) + (i : Int) * (E : Int) = ((E * i : Nat) : Int) := by push_cast; ring
  rw [s_add (by
    unfold AddOk
    rw [hb, e]
    exact ⟨hl, Int.natCast_nonneg _, by exact_mod_cast hsz⟩), e]

/-- The static objects are as they were in a memory that keeps every
block but talloc allocations: none of them is one, or has a parent. -/
theorem statics_keptOut {init : M Unit} {X Y : Nat → Prop} {m M : Mem} (hk : Keeps init)
    (hs : StaticsReady init m) (h : KeptOut X Y m M) (hsz : m.blocks.size ≤ M.blocks.size)
    (hX : ∀ i, X i → i < m.blocks.size → TaBlk m i) : StaticsReady init M := by
  obtain ⟨m0, h0, hsz0, hx⟩ := hs
  have hp := plain_init hk h0
  refine ⟨m0, h0, by omega, fun i hi => ?_⟩
  have hi' := hx i hi
  have hnx : ¬ X i := by
    intro hxi
    obtain ⟨blk, hb, -, hkind, -⟩ := hX i hxi (by omega)
    rw [hi'] at hb
    cases hb
    rw [(hp i hi).1] at hkind
    cases hkind
  obtain ⟨blk', h1, -, h2⟩ := h i _ hnx hi'
  rw [h1, h2 (fun j hj => by rw [(hp i hi).2] at hj; cases hj)]

/-! ## The first bytes of an array, where it moved -/

/-- The first `N` bytes of block `b1` of `M` are those the array at `q`
held in `m`. -/
def PreOf (N : Nat) (m : Mem) (q : Ptr) (M : Mem) (b1 : Nat) : Prop :=
  ∀ bv old, q = .obj bv 0 → m.blocks[bv]? = some old → ∀ j, j < N → j < old.data.size →
    (blockOf M b1).data[j]? = old.data[j]?

theorem PreOf.next {N : Nat} {m M M' : Mem} {q : Ptr} {b1 b1' : Nat} (h : PreOf N m q M b1)
    (h2 : ∀ j, j < N → (blockOf M' b1').data[j]? = (blockOf M b1).data[j]?) :
    PreOf N m q M' b1' :=
  fun bv old hq hb j hj hjo => (h2 j hj).trans (h bv old hq hb j hj hjo)

theorem PreOf.base {N : Nat} {m0 m M : Mem} {q : Ptr} {b1 : Nat} (h : PreOf N m q M b1)
    (hd : ∀ bv old, q = .obj bv 0 → m0.blocks[bv]? = some old →
      ∃ old', m.blocks[bv]? = some old' ∧ old'.data = old.data) : PreOf N m0 q M b1 := by
  intro bv old hq hb j hj hjo
  obtain ⟨old', hb', e⟩ := hd bv old hq hb
  rw [← e]
  exact h bv old' hq hb' j hj (by rw [e]; exact hjo)

theorem Grew.pre {m m1 : Mem} {bl : Nat} {off : Int} {E n : Nat} {q : Ptr} {b1 : Nat}
    (h : Grew m m1 bl off E n q b1) : PreOf (E * n) m q m1 b1 := by
  intro bv old hq hb j hj hjo
  rcases h.how with ⟨e1, e2⟩ | ⟨-, e2⟩
  · subst e2
    rw [hq] at e1
    cases e1
    rw [blockOf_eq hb]
  · exact e2 bv old hq hb j hjo hj

/-- A block the caller had that is the array after the growth is the
array before it. -/
theorem Grew.old {m m1 : Mem} {bl : Nat} {off : Int} {E n : Nat} {q : Ptr} {b1 : Nat}
    (h : Grew m m1 bl off E n q b1) (hlt : b1 < m.blocks.size) : q = .obj b1 0 := by
  rcases h.how with ⟨e1, -⟩ | ⟨e1, -⟩
  · exact e1
  · omega

/-- The elements of an array, in a memory that keeps the blocks they
depend on and holds their bytes at the start of block `b1`. -/
theorem arr_moved {α : Type} {R : Mem → Ptr → α → Prop} {E : Nat} {X Y : Nat → Prop} {m M : Mem}
    {bp bl : Nat} {q : Ptr} {xs : List α} {b1 : Nat} (harr : ArrOf R E X m bp bl q xs)
    (hE : E = 8 ∨ E = 16) (hk : KeptBut X m M) (hblk : TaBlk M b1)
    (hroom : E * xs.length ≤ (blockOf M b1).data.size) (hpre : PreOf (E * xs.length) m q M b1)
    (hxy : ∀ j, j < m.blocks.size → Y j → X j) :
    ∀ i (hi : i < xs.length), Apart R E 8 Y M (.obj b1 ((E * i : Nat) : Int)) xs[i] := by
  intro i hi
  rcases harr with ⟨-, rfl⟩ | ⟨bv, rfl, -, -, ⟨old, hob, -⟩, hsz, hel⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · obtain ⟨nb, hnb, hnl, -, -, hnal⟩ := hblk
    rw [blockOf_eq hob] at hsz
    rw [blockOf_eq hnb] at hroom
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine (hel i hi).move hk ?_ hxy
    refine ⟨bv, _, old, b1, _, nb, rfl, hob, Int.natCast_nonneg _, by omega, rfl, hnb, hnl,
      Int.natCast_nonneg _, by omega, ?_, hnal, fun j hj => ?_⟩
    · rw [Int.toNat_natCast]
      rcases hE with rfl | rfl <;> omega
    · rw [Int.toNat_natCast]
      have := hpre bv old rfl hob (E * i + j) (by omega) (by omega)
      rw [blockOf_eq hnb] at this
      exact this

/-- Each element of an array, where it lies. -/
theorem ArrOf.at {α : Type} {R : Mem → Ptr → α → Prop} {E : Nat} {X : Nat → Prop} {m : Mem}
    {bp bl : Nat} {q : Ptr} {xs : List α} (h : ArrOf R E X m bp bl q xs) (hE : E = 8 ∨ E = 16) :
    (q = .null ∧ xs = []) ∨ ElemsAt R m q E xs := by
  rcases h with h | ⟨bv, rfl, -, -, ⟨old, hob, hlive, -, -, hal⟩, hsz, hel⟩
  · exact .inl h
  · rw [blockOf_eq hob] at hsz
    refine .inr (fun i hi => ?_)
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine ⟨.obj bv ((E * i : Nat) : Int), run_slot hob hlive (by omega), ?_⟩
    exact hel i hi m _ (keptBut_refl _ _)
      (sameBytes_refl hob hlive (Int.natCast_nonneg _) (by omega)
        (by rw [Int.toNat_natCast]; rcases hE with rfl | rfl <;> omega) hal)

/-! ## The memory after both arrays grew -/

/-- A member reads the same from a block with the same liveness,
alignment and size that holds the same bytes from the member on. -/
theorem fieldIs_bytes {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o kk : Int} {v : α}
    {blk blk' : Block} (hb : m.blocks[b]? = some blk) (hb' : m'.blocks[b]? = some blk')
    (hl : blk'.live = blk.live) (ha : blk'.align = blk.align)
    (hs : blk'.data.size = blk.data.size)
    (hd : ∀ j, (o + kk).toNat ≤ j → blk'.data[j]? = blk.data[j]?)
    (h : FieldIs m (.obj b o) kk α v) : FieldIs m' (.obj b o) kk α v := by
  obtain ⟨blk0, hb0, h1, h2, h3, h4, h5⟩ := fieldIs_blk.mp h
  rw [hb] at hb0
  cases hb0
  refine fieldIs_blk.mpr ⟨blk', hb', by rw [hl]; exact h1, h2, by rw [hs]; exact h3,
    by rw [ha]; exact h4, ?_⟩
  rw [← h5]
  congr 1
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract]
  by_cases hi : i < CVal.size α
  · rw [if_pos (by omega), if_pos (by omega)]
    exact hd _ (by omega)
  · rw [if_neg (by omega), if_neg (by omega)]

theorem grown_get {m m' : Mem} {ctx : Ptr} {i : Nat} {blk : Block} (h : Grown m m' ctx)
    (hb : m.blocks[i]? = some blk) : m'.blocks[i]? = some blk := by
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hb
  rw [h.2.1 i hlt, heq]

/-- What depends on no block of `X` depends on none of a part of `X`. -/
theorem Apart.mono {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X Y : Nat → Prop}
    {m : Mem} {p : Ptr} {v : α} (h : Apart R n al X m p v) (hyx : ∀ j, Y j → X j) :
    Apart R n al Y m p v :=
  fun m' p' hk hs => h m' p' (fun i blk hx hb => hk i blk (fun hy => hx (hyx i hy)) hb) hs

/-- What holds of each element of a list and of one more holds of each
element of the longer list. -/
theorem snoc_all {α : Type} {P : Nat → α → Prop} {xs : List α} {y : α}
    (h : ∀ i (hi : i < xs.length), P i xs[i]) (hy : P xs.length y) :
    ∀ i (hi : i < (xs ++ [y]).length), P i (xs ++ [y])[i] := by
  intro i hi
  by_cases hi' : i < xs.length
  · rw [List.getElem_append_left hi']
    exact h i hi'
  · have hil : i = xs.length := by simp at hi; omega
    subst hil
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hy

/-- A memory `M` of the call after both arrays grew, from the caller's
`m`: the list in block `bl` holds the elements' array, block `b1`, and
the keys', block `b2`, each with room for one more and starting with the
bytes it had in `m`; the blocks of `m` outside the list's three are kept;
each block made since that is live is a talloc allocation, but for the
local `kb`. -/
structure Later (m M : Mem) (kb bl b1 b2 : Nat) (q k : Ptr) (n : Nat) : Prop where
  hkb : m.blocks.size ≤ kb
  nekb : kb ≠ bl ∧ kb ≠ b1 ∧ kb ≠ b2
  nel1 : b1 ≠ bl
  nel2 : b2 ≠ bl
  ne12 : b1 ≠ b2
  old1 : b1 < m.blocks.size → parentOf q = some b1
  old2 : b2 < m.blocks.size → parentOf k = some b2
  size_le : m.blocks.size ≤ M.blocks.size
  kept : KeptOut (fun i => i = bl ∨ parentOf q = some i ∨ parentOf k = some i)
    (fun i => parentOf q = some i ∨ parentOf k = some i) m M
  fresh : ∀ i blk, m.blocks.size ≤ i → i ≠ kb → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc
  list : TaBlk M bl
  vals : FieldIs M (.obj bl 0) 8 Ptr (.obj b1 0)
  keys : FieldIs M (.obj bl 0) 16 Ptr (.obj b2 0)
  vblk : TaBlk M b1
  kblk : TaBlk M b2
  vroom : 16 * (n + 1) ≤ (blockOf M b1).data.size
  kroom : 8 * (n + 1) ≤ (blockOf M b2).data.size
  vpre : PreOf (16 * n) m q M b1
  kpre : PreOf (8 * n) m k M b2

theorem TaBlk.data {M M' : Mem} {b : Nat} (h : TaBlk M b)
    (hb : ∀ blk, M.blocks[b]? = some blk →
      ∃ blk', M'.blocks[b]? = some blk' ∧ { blk' with data := blk.data } = blk) : TaBlk M' b := by
  obtain ⟨blk, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', h0', e⟩ := hb blk h0
  obtain ⟨e1, e2, e3, e4, -⟩ := block_but_data e
  exact ⟨blk', h0', by rw [e1]; exact h1, by rw [e4]; exact h2, by rw [e2]; exact h3,
    by rw [e3]; exact h4⟩

/-- `Later` after a step that keeps every block but the local's, all but
its bytes, and every byte but the list's first eight (its count) and
those after the elements and after the keys the arrays held. -/
theorem Later.next {m M M' : Mem} {kb bl b1 b2 : Nat} {q k : Ptr} {n : Nat}
    (h : Later m M kb bl b1 b2 q k n) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hblk : ∀ i blk, i ≠ kb → M.blocks[i]? = some blk →
      ∃ blk', M'.blocks[i]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
        blk'.data.size = blk.data.size ∧
        ∀ j, (i = bl → 8 ≤ j) → (i = b1 → j < 16 * n) → (i = b2 → j < 8 * n) →
          blk'.data[j]? = blk.data[j]?)
    (hnew : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc) :
    Later m M' kb bl b1 b2 q k n := by
  obtain ⟨hn1, hn2, hn3⟩ := h.nekb
  obtain ⟨lb, hlb, -⟩ := id h.list
  obtain ⟨vb, hvb, -⟩ := id h.vblk
  obtain ⟨kbk, hkbk, -⟩ := id h.kblk
  have hsame : ∀ i blk, i ≠ kb → i ≠ bl → i ≠ b1 → i ≠ b2 → M.blocks[i]? = some blk →
      M'.blocks[i]? = some blk := by
    intro i blk hi h0 h1 h2 hb
    obtain ⟨blk', hb', e, -, hby⟩ := hblk i blk hi hb
    have hd : blk'.data = blk.data := Array.ext_getElem? (fun j =>
      hby j (fun e => absurd e h0) (fun e => absurd e h1) (fun e => absurd e h2))
    rw [hb', ← e, ← hd]
  have hdata : ∀ i blk, i ≠ kb → M.blocks[i]? = some blk →
      ∃ blk', M'.blocks[i]? = some blk' ∧ { blk' with data := blk.data } = blk :=
    fun i blk hi hb => let ⟨blk', h1, h2, _⟩ := hblk i blk hi hb; ⟨blk', h1, h2⟩
  obtain ⟨lb', hlb', hle, hlsz, hlby⟩ := hblk bl lb (Ne.symm hn1) hlb
  obtain ⟨vb', hvb', hve, hvsz, hvby⟩ := hblk b1 vb (Ne.symm hn2) hvb
  obtain ⟨kbk', hkbk', hke, hksz, hkby⟩ := hblk b2 kbk (Ne.symm hn3) hkbk
  obtain ⟨l1, -, l3, -⟩ := block_but_data hle
  refine
    { hkb := h.hkb, nekb := h.nekb, nel1 := h.nel1, nel2 := h.nel2, ne12 := h.ne12
      old1 := h.old1, old2 := h.old2
      size_le := Nat.le_trans h.size_le hsz
      kept := h.kept.trans (X' := fun i => i = kb ∨ i = bl ∨ i = b1 ∨ i = b2)
        (Y' := fun _ => False) (fun i blk hi hb => ?_) (fun i hi hx => ?_) (fun _ hf => hf.elim)
      fresh := fun i blk' hi hikb hb' hlive => ?_
      list := h.list.data (fun blk hb => hdata bl blk (Ne.symm hn1) hb)
      vals := fieldIs_bytes hlb hlb' l1 l3 hlsz (fun j hj => hlby j (fun _ => by
        simpa using hj) (fun e => absurd e.symm h.nel1) (fun e => absurd e.symm h.nel2)) h.vals
      keys := fieldIs_bytes hlb hlb' l1 l3 hlsz (fun j hj => hlby j (fun _ => by
        have : (16 : Nat) ≤ j := by simpa using hj
        omega) (fun e => absurd e.symm h.nel1) (fun e => absurd e.symm h.nel2)) h.keys
      vblk := h.vblk.data (fun blk hb => hdata b1 blk (Ne.symm hn2) hb)
      kblk := h.kblk.data (fun blk hb => hdata b2 blk (Ne.symm hn3) hb)
      vroom := by rw [blockOf_eq hvb', hvsz, ← blockOf_eq hvb]; exact h.vroom
      kroom := by rw [blockOf_eq hkbk', hksz, ← blockOf_eq hkbk]; exact h.kroom
      vpre := h.vpre.next (fun j hj => by
        rw [blockOf_eq hvb', blockOf_eq hvb]
        exact hvby j (fun e => absurd e h.nel1) (fun _ => hj) (fun e => absurd e h.ne12))
      kpre := h.kpre.next (fun j hj => by
        rw [blockOf_eq hkbk', blockOf_eq hkbk]
        exact hkby j (fun e => absurd e h.nel2) (fun e => absurd e.symm h.ne12) (fun _ => hj)) }
  · exact ⟨blk, hsame i blk (fun e => hi (.inl e)) (fun e => hi (.inr (.inl e)))
      (fun e => hi (.inr (.inr (.inl e)))) (fun e => hi (.inr (.inr (.inr e)))) hb, rfl,
      fun _ => rfl⟩
  · have := h.hkb
    rcases hx with e | e | e | e
    · omega
    · exact .inl e
    · subst e; exact .inr (.inl (h.old1 hi))
    · subst e; exact .inr (.inr (h.old2 hi))
  · by_cases hlt : i < M.blocks.size
    · have hb : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hlt
      obtain ⟨blk'', hb'', e, -⟩ := hblk i _ hikb hb
      rw [hb''] at hb'
      cases hb'
      obtain ⟨e1, -, -, e4, -⟩ := block_but_data e
      rw [e4]
      exact h.fresh i _ hi hikb hb (by rw [← e1]; exact hlive)
    · exact hnew i blk' (by omega) hb' hlive

/-- The node with the lists `xs` and `ks`, from the blocks of its list
and its two arrays. -/
theorem ownMap_of {α κ : Type} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32}
    {M : Mem} {bp bl b1 b2 : Nat} {op : Int} {xs : List α} {ks : List κ}
    (hne : bp ≠ bl) (h1l : b1 ≠ bl) (h2l : b2 ≠ bl) (h12 : b1 ≠ b2) (hbp1 : b1 ≠ bp)
    (hbp2 : b2 ≠ bp) (htag : FieldIs M (.obj bp op) 8 U32 tag)
    (hlist : FieldIs M (.obj bp op) 0 Ptr (.obj bl 0)) (hlb : TaBlk M bl)
    (hnum : FieldIs M (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length)) (hlen : xs.length < 2 ^ 31)
    (hklen : ks.length = xs.length) (hvals : FieldIs M (.obj bl 0) 8 Ptr (.obj b1 0))
    (hkeys : FieldIs M (.obj bl 0) 16 Ptr (.obj b2 0)) (hvb : TaBlk M b1) (hkb : TaBlk M b2)
    (hvroom : 16 * xs.length ≤ (blockOf M b1).data.size)
    (hkroom : 8 * ks.length ≤ (blockOf M b2).data.size)
    (hel : ∀ i (hi : i < xs.length), Apart R 16 8 (fun j => j = bl ∨ j = b1 ∨ j = b2) M
      (.obj b1 ((16 * i : Nat) : Int)) xs[i])
    (hkel : ∀ i (hi : i < ks.length), Apart K 8 8 (fun j => j = bl ∨ j = b1 ∨ j = b2) M
      (.obj b2 ((8 * i : Nat) : Int)) ks[i]) :
    OwnMap R K tag M (.obj bp op) xs ks := by
  have hX : ∀ j, (j = bl ∨ parentOf (Ptr.obj b1 0) = some j ∨ parentOf (Ptr.obj b2 0) = some j) →
      (j = bl ∨ j = b1 ∨ j = b2) := by
    rintro j (e | e | e)
    · exact .inl e
    · rw [parentOf_obj] at e; cases e; exact .inr (.inl rfl)
    · rw [parentOf_obj] at e; cases e; exact .inr (.inr rfl)
  refine ⟨bp, op, bl, .obj b1 0, .obj b2 0, rfl, hne, htag, hlist, hlb, hnum, hlen, hklen, hvals,
    hkeys, ?_, .inr ⟨b1, rfl, h1l, hbp1, hvb, hvroom, fun i hi => (hel i hi).mono hX⟩,
    .inr ⟨b2, rfl, h2l, hbp2, hkb, hkroom, fun i hi => (hkel i hi).mono hX⟩⟩
  intro b e1 e2
  rw [parentOf_obj] at e1 e2
  cases e1
  cases e2
  exact h12 rfl

/-! ## The C side -/

/-- The C side of a function that adds a key and an element to the map of
the node at `dst`: it keeps the key, a `bstr`, in a local, stops at an
`assert` where the key has no bytes, reads the list, stops at an `assert`
unless the node's tag is `tag` and the list no NULL, grows the array of
elements and the array of keys where they are full (`growC`, `growAtC`),
has `cdup` copy the key under the list and stores the copy after the last
key, then has `cinit` make the new element under `dst`, counts it and
returns its address (`tailC`). The strings and the lines are the
`assert`s', `loc` and `lock` the places `talloc` records. -/
def mapAddC (cdup : Nat → Ptr → Agg → M Ptr) (cinit : Nat → Ptr → I32 → Ptr → M Unit) (tag : I32)
    (k1 k2 : Ptr) (kline : I32) (k3 s1 s2 : Ptr) (line : I32) (s3 loc lock : Ptr) (fuel : Nat)
    (dst : Ptr) (key : Agg) (format : I32) : M Ptr := do
  let key_p ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut dst_v : Ptr := dst
    Mem.storeAgg key_p key 8
    let mut format_v : I32 := format
    let t1 : Ptr ← Mem.load Ptr key_p
    let mut t2 : Unit := default
    if (t1 != Ptr.null) then
      t2 := ()
    else
      Libc.«__assert_fail» k1 k2 (SInt.toU 32 kline) k3
      t2 := ()
    let t3 : Ptr ← Mem.load Ptr dst_v
    let mut list_1 : Ptr := t3
    let t4 : Ptr ← Ptr.add dst_v 1 8
    let t5 : U32 ← Mem.load U32 t4
    let mut t7 : Bool := false
    if (t5 == (SInt.toU 32 tag)) then
      let t6 : Ptr ← Mem.load Ptr dst_v
      t7 := (t6 != Ptr.null)
    let mut t8 : Unit := default
    if t7 then
      t8 := ()
    else
      Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3
      t8 := ()
    growC loc fuel list_1
    growAtC 16 8 lock fuel list_1
    let t33 : Ptr ← Ptr.add list_1 1 16
    let t34 : Ptr ← Mem.load Ptr t33
    let t35 : I32 ← Mem.load I32 list_1
    let t36 : Ptr ← Ptr.add t34 8 (SInt.toInt t35)
    let t37 : Agg ← Mem.loadAgg key_p 16 8
    let t38 : Ptr ← cdup fuel list_1 t37
    Mem.store t36 t38
    tailC cinit fuel dst_v list_1 format_v
    : M Ptr)
  Mem.popFrame [key_p]
  pure result

section Runs
variable {cdup : Nat → Ptr → Agg → M Ptr} {cinit : Nat → Ptr → I32 → Ptr → M Unit}
  {m mA mB m1 m2 m3 m4 m5 m6 : Mem} {dst d8 l l16 kq slot kp t1 rr e : Ptr} {key key' : Agg}
  {num tag kline line format : I32} {k1 k2 k3 s1 s2 s3 loc lock : Ptr} {fuel : Nat} {err : Err}

theorem run_mapAddC
    (h0 : (Mem.alloca 16 8).run m = .ok (kp, mA))
    (h1 : (Mem.storeAgg kp key 8).run mA = .ok ((), mB))
    (h2 : (Mem.load Ptr kp).run mB = .ok (t1, mB)) (ht1 : t1 ≠ .null)
    (h3 : (Mem.load Ptr dst).run mB = .ok (l, mB))
    (h4 : (Ptr.add dst 1 8).run mB = .ok (d8, mB))
    (h5 : (Mem.load U32 d8).run mB = .ok (SInt.toU 32 tag, mB)) (hl : l ≠ .null)
    (g1 : (growC loc fuel l).run mB = .ok (PUnit.unit, m1))
    (g2 : (growAtC 16 8 lock fuel l).run m1 = .ok (PUnit.unit, m2))
    (a1 : (Ptr.add l 1 16).run m2 = .ok (l16, m2))
    (a2 : (Mem.load Ptr l16).run m2 = .ok (kq, m2))
    (a3 : (Mem.load I32 l).run m2 = .ok (num, m2))
    (a4 : (Ptr.add kq 8 (SInt.toInt num)).run m2 = .ok (slot, m2))
    (a5 : (Mem.loadAgg kp 16 8).run m2 = .ok (key', m2))
    (hd : (cdup fuel l key').run m2 = .ok (rr, m3))
    (st : (Mem.store slot rr).run m3 = .ok ((), m4))
    (ht : (tailC cinit fuel dst l format).run m4 = .ok (e, m5))
    (hp : (Mem.popFrame [kp]).run m5 = .ok ((), m6)) :
    (mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format).run m =
      .ok (e, m6) := by
  unfold mapAddC
  simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, g1, g2, a1, a2, a3, a4, a5, hd, st, ht, hp,
    except_bind_ok, beq_self_eq_true, ite_true, bne_iff_ne, ne_eq, ht1, hl, not_false_eq_true,
    decide_true, StateT.run_pure, except_pure]

theorem run_mapAddC_dupErr
    (h0 : (Mem.alloca 16 8).run m = .ok (kp, mA))
    (h1 : (Mem.storeAgg kp key 8).run mA = .ok ((), mB))
    (h2 : (Mem.load Ptr kp).run mB = .ok (t1, mB)) (ht1 : t1 ≠ .null)
    (h3 : (Mem.load Ptr dst).run mB = .ok (l, mB))
    (h4 : (Ptr.add dst 1 8).run mB = .ok (d8, mB))
    (h5 : (Mem.load U32 d8).run mB = .ok (SInt.toU 32 tag, mB)) (hl : l ≠ .null)
    (g1 : (growC loc fuel l).run mB = .ok (PUnit.unit, m1))
    (g2 : (growAtC 16 8 lock fuel l).run m1 = .ok (PUnit.unit, m2))
    (a1 : (Ptr.add l 1 16).run m2 = .ok (l16, m2))
    (a2 : (Mem.load Ptr l16).run m2 = .ok (kq, m2))
    (a3 : (Mem.load I32 l).run m2 = .ok (num, m2))
    (a4 : (Ptr.add kq 8 (SInt.toInt num)).run m2 = .ok (slot, m2))
    (a5 : (Mem.loadAgg kp 16 8).run m2 = .ok (key', m2))
    (hd : (cdup fuel l key').run m2 = .error err) :
    (mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format).run m =
      .error err := by
  unfold mapAddC
  simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, g1, g2, a1, a2, a3, a4, a5, hd,
    except_bind_ok, except_bind_error, beq_self_eq_true, ite_true, bne_iff_ne, ne_eq, ht1, hl,
    not_false_eq_true, decide_true, StateT.run_pure, except_pure]

theorem run_mapAddC_initErr
    (h0 : (Mem.alloca 16 8).run m = .ok (kp, mA))
    (h1 : (Mem.storeAgg kp key 8).run mA = .ok ((), mB))
    (h2 : (Mem.load Ptr kp).run mB = .ok (t1, mB)) (ht1 : t1 ≠ .null)
    (h3 : (Mem.load Ptr dst).run mB = .ok (l, mB))
    (h4 : (Ptr.add dst 1 8).run mB = .ok (d8, mB))
    (h5 : (Mem.load U32 d8).run mB = .ok (SInt.toU 32 tag, mB)) (hl : l ≠ .null)
    (g1 : (growC loc fuel l).run mB = .ok (PUnit.unit, m1))
    (g2 : (growAtC 16 8 lock fuel l).run m1 = .ok (PUnit.unit, m2))
    (a1 : (Ptr.add l 1 16).run m2 = .ok (l16, m2))
    (a2 : (Mem.load Ptr l16).run m2 = .ok (kq, m2))
    (a3 : (Mem.load I32 l).run m2 = .ok (num, m2))
    (a4 : (Ptr.add kq 8 (SInt.toInt num)).run m2 = .ok (slot, m2))
    (a5 : (Mem.loadAgg kp 16 8).run m2 = .ok (key', m2))
    (hd : (cdup fuel l key').run m2 = .ok (rr, m3))
    (st : (Mem.store slot rr).run m3 = .ok ((), m4))
    (ht : (tailC cinit fuel dst l format).run m4 = .error err) :
    (mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format).run m =
      .error err := by
  unfold mapAddC
  simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, g1, g2, a1, a2, a3, a4, a5, hd, st, ht,
    except_bind_ok, except_bind_error, beq_self_eq_true, ite_true, bne_iff_ne, ne_eq, ht1, hl,
    not_false_eq_true, decide_true, StateT.run_pure, except_pure]

theorem run_mapAddC_reject {t : U32}
    (h0 : (Mem.alloca 16 8).run m = .ok (kp, mA))
    (h1 : (Mem.storeAgg kp key 8).run mA = .ok ((), mB))
    (h2 : (Mem.load Ptr kp).run mB = .ok (t1, mB)) (ht1 : t1 ≠ .null)
    (h3 : (Mem.load Ptr dst).run mB = .ok (l, mB))
    (h4 : (Ptr.add dst 1 8).run mB = .ok (d8, mB))
    (h5 : (Mem.load U32 d8).run mB = .ok (t, mB)) (ht : t ≠ SInt.toU 32 tag ∨ l = .null)
    (hf : (Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3).run mB = .error err) :
    (mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format).run m =
      .error err := by
  unfold mapAddC
  rcases ht with ht | rfl
  · simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, except_bind_ok, beq_iff_eq, ht, ite_false,
      Bool.false_eq_true, StateT.run_pure, except_pure, hf, except_bind_error, bne_iff_ne, ne_eq,
      ht1, not_false_eq_true, ite_true, decide_true]
  · by_cases ht : t = SInt.toU 32 tag
    · simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, except_bind_ok, beq_iff_eq, ht, ite_true,
        bne_self_eq_false, Bool.false_eq_true, ite_false, StateT.run_pure, except_pure, hf,
        except_bind_error, bne_iff_ne, ne_eq, ht1, not_false_eq_true, decide_true,
        not_true_eq_false]
    · simp only [StateT.run_bind, h0, h1, h2, h3, h4, h5, except_bind_ok, beq_iff_eq, ht, ite_false,
        Bool.false_eq_true, StateT.run_pure, except_pure, hf, except_bind_error, bne_iff_ne, ne_eq,
        ht1, not_false_eq_true, ite_true, decide_true]

end Runs

/-- The local a `bstr` argument is kept in: a block after the caller's
that holds the argument's bytes. -/
theorem local_agg (m : Mem) (key : Agg) (hsz : key.bytes.size = 16) :
    ∃ mA mB, (Mem.alloca 16 8).run m = .ok (.obj m.blocks.size 0, mA) ∧
      (Mem.storeAgg (.obj m.blocks.size 0) key 8).run mA = .ok ((), mB) ∧
      mB.blocks.size = m.blocks.size + 1 ∧
      (∀ i, i < m.blocks.size → mB.blocks[i]? = m.blocks[i]?) ∧
      mB.blocks[m.blocks.size]? = some { data := key.bytes, align := 8, kind := .stack } := by
  have hacc := (accessOk_push_new m
    ({ data := Array.replicate 16 .undef, align := 8, kind := .stack } : Block) 0 key.bytes.size 8
    true).mpr ⟨rfl, Int.le_refl _, by simp [hsz], fun _ => rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨_, _, s_alloca 16 8 m (by decide), s_storeBytes hacc, by simp, fun i hi => ?_, ?_⟩
  · simp only [Array.getElem?_modify, Array.getElem?_push]
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [Array.getElem?_modify, Array.getElem?_push, if_true, Option.map_some]
    rw [show (0 : Int).toNat = 0 from rfl, write_fresh' _ _ 16 hsz]

end Equiv.Tree
