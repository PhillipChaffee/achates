import Equiv.TreeGrowAt
import Equiv.FuelMono

/-!
# A map of a tagged tree that takes one more key and element

`node_map_badd` grows both arrays of a map's list by one (`MP_TARRAY_GROW`
on the elements, 16 bytes each, and on the keys, a pointer each), copies
the key into an allocation of its own, has the maker of a node write the
new element, and counts it; the port pushes the key and the node onto its
two vectors.

* `OwnMap Z R K tag m p xs ks`: the node at `p` is a list node whose list
  owns its array of elements `xs` and its array of keys `ks`, and no
  element or key depends on a block of `Z`.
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
more blocks; no element or key depends on one of the three blocks, or on a
block of `Z`. A caller that keeps a local through the adder's call puts
the local's block in `Z`, so the node is still owned once the local
ends. -/
def OwnMap {α κ : Type} (Z : Nat → Prop) (R : Mem → Ptr → α → Prop) (K : Mem → Ptr → κ → Prop)
    (tag : U32) (m : Mem) (p : Ptr) (xs : List α) (ks : List κ) : Prop :=
  ∃ bp op bl q k, p = .obj bp op ∧ bp ≠ bl ∧ FieldIs m p 8 U32 tag ∧
    FieldIs m p 0 Ptr (.obj bl 0) ∧ TaBlk m bl ∧
    FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) ∧ xs.length < 2 ^ 31 ∧
    ks.length = xs.length ∧ FieldIs m (.obj bl 0) 8 Ptr q ∧ FieldIs m (.obj bl 0) 16 Ptr k ∧
    (∀ b, parentOf q = some b → parentOf k ≠ some b) ∧
    ArrOf R 16 (fun j => Z j ∨ j = bl ∨ parentOf q = some j ∨ parentOf k = some j) m bp bl q xs ∧
    ArrOf K 8 (fun j => Z j ∨ j = bl ∨ parentOf q = some j ∨ parentOf k = some j) m bp bl k ks

/-- What a call that adds a key and an element to the map of the node at
`p` does to the memory: every block but the list's and its two arrays' is
kept, but for its talloc parent where that was the block of an array (the
children of an allocation that moves follow it); each block made that is
live is a talloc allocation; each array is afterwards in the block it was
in or in one the call made. -/
def MapGrown (m m' : Mem) (p : Ptr) : Prop :=
  ∀ l q k, FieldIs m p 0 Ptr l → FieldIs m l 8 Ptr q → FieldIs m l 16 Ptr k →
    m.blocks.size ≤ m'.blocks.size ∧
    KeptOut (fun i => parentOf l = some i ∨ parentOf q = some i ∨ parentOf k = some i)
      (fun i => parentOf q = some i ∨ parentOf k = some i) m m' ∧
    (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc) ∧
    (∀ l' q' k' b, FieldIs m' p 0 Ptr l' → FieldIs m' l' 8 Ptr q' → FieldIs m' l' 16 Ptr k' →
      b < m.blocks.size → (parentOf q' = some b → parentOf q = some b) ∧
        (parentOf k' = some b → parentOf k = some b))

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

/-- A memory that keeps the blocks outside `X` keeps those outside a
larger set. -/
theorem KeptBut.or {X : Nat → Prop} {m m' : Mem} (h : KeptBut X m m') (Z : Nat → Prop) :
    KeptBut (fun j => Z j ∨ X j) m m' :=
  fun i blk hi hb => h i blk (fun hx => hi (.inr hx)) hb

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
  rcases harr with ⟨-, rfl⟩ | ⟨bv, rfl, -, -, ⟨old, hob, -⟩, hsz, helm⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · obtain ⟨nb, hnb, hnl, -, -, hnal⟩ := hblk
    rw [blockOf_eq hob] at hsz
    rw [blockOf_eq hnb] at hroom
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine (helm i hi).move hk ?_ hxy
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
  rcases h with h | ⟨bv, rfl, -, -, ⟨old, hob, hlive, -, -, hal⟩, hsz, helm⟩
  · exact .inl h
  · rw [blockOf_eq hob] at hsz
    refine .inr (fun i hi => ?_)
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine ⟨.obj bv ((E * i : Nat) : Int), run_slot hob hlive (by omega), ?_⟩
    exact helm i hi m _ (keptBut_refl _ _)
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
  obtain ⟨vb', hvb', hvx, hvsz, hvby⟩ := hblk b1 vb (Ne.symm hn2) hvb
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
theorem ownMap_of {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop}
    {tag : U32} {M : Mem} {bp bl b1 b2 : Nat} {op : Int} {xs : List α} {ks : List κ}
    (hne : bp ≠ bl) (h1l : b1 ≠ bl) (h2l : b2 ≠ bl) (h12 : b1 ≠ b2) (hbp1 : b1 ≠ bp)
    (hbp2 : b2 ≠ bp) (htag : FieldIs M (.obj bp op) 8 U32 tag)
    (hlist : FieldIs M (.obj bp op) 0 Ptr (.obj bl 0)) (hlb : TaBlk M bl)
    (hnum : FieldIs M (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length)) (hlen : xs.length < 2 ^ 31)
    (hklen : ks.length = xs.length) (hvals : FieldIs M (.obj bl 0) 8 Ptr (.obj b1 0))
    (hkeys : FieldIs M (.obj bl 0) 16 Ptr (.obj b2 0)) (hvb : TaBlk M b1) (hkb : TaBlk M b2)
    (hvroom : 16 * xs.length ≤ (blockOf M b1).data.size)
    (hkroom : 8 * ks.length ≤ (blockOf M b2).data.size)
    (helm : ∀ i (hi : i < xs.length), Apart R 16 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) M
      (.obj b1 ((16 * i : Nat) : Int)) xs[i])
    (hkel : ∀ i (hi : i < ks.length), Apart K 8 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) M
      (.obj b2 ((8 * i : Nat) : Int)) ks[i]) :
    OwnMap Z R K tag M (.obj bp op) xs ks := by
  have hX : ∀ j, (Z j ∨ j = bl ∨ parentOf (Ptr.obj b1 0) = some j ∨
      parentOf (Ptr.obj b2 0) = some j) → (Z j ∨ j = bl ∨ j = b1 ∨ j = b2) := by
    rintro j (e | e | e | e)
    · exact .inl e
    · exact .inr (.inl e)
    · rw [parentOf_obj] at e; cases e; exact .inr (.inr (.inl rfl))
    · rw [parentOf_obj] at e; cases e; exact .inr (.inr (.inr rfl))
  refine ⟨bp, op, bl, .obj b1 0, .obj b2 0, rfl, hne, htag, hlist, hlb, hnum, hlen, hklen, hvals,
    hkeys, ?_, .inr ⟨b1, rfl, h1l, hbp1, hvb, hvroom, fun i hi => (helm i hi).mono hX⟩,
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

/-! ## The theorem of a function that adds a key and an element -/

theorem extract_all (a : Array MByte) (n : Nat) (h : a.size = n) : a.extract 0 n = a :=
  Array.extract_eq_self_of_le (by omega)

/-- `Later` right after both arrays grew, from the memory `mB` that holds
the caller's blocks and the local. -/
theorem later_grown {m mB m1 m2 : Mem} {bl b1 b2 : Nat} {q k : Ptr} {n : Nat}
    (hBsz : mB.blocks.size = m.blocks.size + 1)
    (hBold : ∀ i, i < m.blocks.size → mB.blocks[i]? = m.blocks[i]?) (hbl : bl < m.blocks.size)
    (hqpar : ∀ i, parentOf q = some i → i < m.blocks.size ∧ q = .obj i 0)
    (hkpar : ∀ i, parentOf k = some i → i < m.blocks.size ∧ i ≠ bl ∧ k = .obj i 0)
    (hdist : ∀ b, parentOf q = some b → parentOf k ≠ some b)
    (G1 : Grew mB m1 bl 8 16 n q b1) (G2 : Grew m1 m2 bl 16 8 n k b2) :
    Later m m2 m.blocks.size bl b1 b2 q k n := by
  obtain ⟨vb1, hvb1, -⟩ := id G1.blk
  have hb1lt : b1 < m1.blocks.size := (Array.getElem?_eq_some_iff.mp hvb1).1
  have h1sz := G1.size_le
  have h2sz := G2.size_le
  have ho1 : b1 < m.blocks.size → parentOf q = some b1 := fun h => by
    rw [G1.old (by omega)]; rfl
  have ho2 : b2 < m.blocks.size → parentOf k = some b2 := fun h => by
    rw [G2.old (by omega)]; rfl
  have hb1kb : b1 ≠ m.blocks.size := by
    intro e
    have hq := G1.old (by omega)
    have := (hqpar b1 (by rw [hq]; rfl)).1
    omega
  have hb2kb : b2 ≠ m.blocks.size := by
    intro e
    have hk' := G2.old (by omega)
    have := (hkpar b2 (by rw [hk']; rfl)).1
    omega
  have hb12 : b1 ≠ b2 := by
    intro e
    by_cases h : b2 < m1.blocks.size
    · have hk' := G2.old h
      have hlt := (hkpar b2 (by rw [hk']; rfl)).1
      have hq := G1.old (by omega : b1 < mB.blocks.size)
      exact hdist b1 (by rw [hq]; rfl) (by rw [hk', e]; rfl)
    · omega
  have hnX2 : ¬ (b1 = bl ∨ parentOf k = some b1) := by
    rintro (e | e)
    · exact G1.nebl e
    · obtain ⟨hlt, -, -⟩ := hkpar b1 e
      have hq := G1.old (by omega : b1 < mB.blocks.size)
      exact hdist b1 (by rw [hq]; rfl) e
  refine
    { hkb := Nat.le_refl _
      nekb := ⟨by omega, Ne.symm hb1kb, Ne.symm hb2kb⟩
      nel1 := G1.nebl, nel2 := G2.nebl, ne12 := hb12, old1 := ho1, old2 := ho2
      size_le := by omega
      kept := ((keptOut_of_kept hBold).trans G1.kept (fun i _ hx => ?_)
        (fun j hy => .inl hy)).trans G2.kept (fun i _ hx => ?_) (fun j hy => .inr hy)
      fresh := fun i blk hi hikb hb hlive => ?_
      list := G2.list
      vals := G2.flds Ptr 8 _ (.inl (by simp [CVal.size])) G1.ptr
      keys := G2.ptr
      vblk := taBlk_keptBut G2.kept.keptBut hnX2 G1.blk
      kblk := G2.blk
      vroom := by
        rw [blockOf_keptBut G2.kept.keptBut hnX2 hvb1, ← blockOf_eq hvb1]
        exact G1.room
      kroom := G2.room
      vpre := (G1.pre.base (fun bv old hq hb =>
        ⟨old, by rw [hBold bv (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl⟩)).next
          (fun j hj => by rw [blockOf_keptBut G2.kept.keptBut hnX2 hvb1, blockOf_eq hvb1])
      kpre := G2.pre.base (fun bk old hk' hb => ?_) }
  · rcases hx with e | e
    · exact .inl e
    · exact .inr (.inl e)
  · rcases hx with e | e
    · exact .inl e
    · exact .inr (.inr e)
  · by_cases h2 : m1.blocks.size ≤ i
    · exact G2.fresh i blk h2 hb hlive
    · have hb1 : m1.blocks[i]? = some m1.blocks[i] := Array.getElem?_eq_getElem (by omega)
      have hiX : ¬ (i = bl ∨ parentOf k = some i) := by
        rintro (e | e)
        · omega
        · have := (hkpar i e).1; omega
      obtain ⟨blk', hb', e, -⟩ := G2.kept i _ hiX hb1
      rw [hb'] at hb
      cases hb
      obtain ⟨-, e2, -, -, e5, -⟩ := block_but_parent e
      rw [e5]
      by_cases h1 : mB.blocks.size ≤ i
      · exact G1.fresh i _ h1 hb1 (by rw [← e2]; exact hlive)
      · omega
  · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    have hbB : mB.blocks[bk]? = some old := by rw [hBold bk hlt]; exact hb
    have hnX1 : ¬ (bk = bl ∨ parentOf q = some bk) := by
      rintro (e | e)
      · exact (hkpar bk (by rw [hk']; rfl)).2.1 e
      · exact hdist bk e (by rw [hk']; rfl)
    obtain ⟨old', hb', e, -⟩ := G1.kept bk old hnX1 hbB
    exact ⟨old', hb', (block_but_parent e).1⟩

/-- A function that adds a key and an element to the map of a node
(`mapAddC`), on a node that owns its arrays of fewer than `addBound`
elements, with a key whose bytes lie in none of the map's blocks, against
a port `r` that makes the new node by `rnew`, copies the key by `rdup`
and then cannot fail. The C side grows both arrays where they are full,
has `cdup` copy the key, whose theorem is `hdup` (the copy is in a block
it made, `NewBlk`; it runs the same at every greater fuel, `hmono`), and
calls the maker `cinit` on the next element, whose theorem is `hinit`.
`hKd` turns what `hdup` says of the copy into the key's relation `K` at
any place that holds the copy's address. `hok` is the port's side: what
it returns from the node and the key, related by `Q` to the address of
the new element and the memory, of which the theorem says that the node
owns the longer lists there. The blocks of `Z`, which no element or key
depends on, are ones the memory had before the call (`hZ`), so the new
element and the new key depend on none of them either. -/
theorem equal_mapAdd {α κ β : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K Kd : Mem → Ptr → κ → Prop} {Q : Ptr → Mem → β → Prop} {init : M Unit} {cdup : Nat → Ptr → Agg → M Ptr}
    {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem} {dst : Ptr} {key : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {xs : List α} {ks : List κ}
    {tag line kline format : I32} {tagU : U32} {k1 k2 k3 s1 s2 s3 loc lock : Ptr}
    {rnew : Aeneas.Std.Result α} {rdup : Aeneas.Std.Result κ} {r : Aeneas.Std.Result β}
    (hk : Keeps init) (hs : StaticsReady init m) (htagU : SInt.toU 32 tag = tagU)
    (hZ : ∀ j, Z j → j < m.blocks.size) (hown : OwnMap Z R K tagU m dst xs ks) (hroom : xs.length < addBound)
    (hkey : IsBstr m key s) (hout : BstrOut m dst key)
    (hmono : ∀ l, FuelMono (fun fuel => cdup fuel l key))
    (hdup : ∀ m1 l, StaticsReady init m1 → TallocParent m1 l → IsBstr m1 key s →
      Equal (fun r m' y => Grown m1 m' l ∧ Kd m' r y ∧ NewBlk m1 r)
        (fun fuel => cdup fuel l key) m1 rdup)
    (hdupok : ∃ v, rdup = .ok v)
    (hKd : ∀ M r y c, Kd M r y → parentOf r = some c →
      ∀ M' e, KeptBut (fun j => j ≠ c) M M' → FieldIs M' e 0 Ptr r → K M' e y)
    (hinit : ∀ m1 e, StaticsReady init m1 → Host.Writable m1 e 16 8 →
      OwnMap Z R K tagU m1 dst xs ks →
      Equal (fun (_ : Unit) m' y => MadeUnder m1 m' dst [(e, 16)] ∧ R m' e y ∧
        Apart R 16 8 (fun j => j < m1.blocks.size) m' e y)
        (fun fuel => cinit fuel e format dst) m1 rnew)
    (hok : ∀ rp m' y v, rnew = .ok y → rdup = .ok v → StaticsReady init m' →
      MapGrown m m' dst → OwnMap Z R K tagU m' dst (xs ++ [y]) (ks ++ [v]) →
      ElemAt m' dst rp xs.length → ∃ z, r = .ok z ∧ Q rp m' z)
    (hfail : ∀ f, rnew = .fail f → ∃ f', r = .fail f') :
    Equal Q (fun fuel =>
      mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format) m r := by
  subst htagU
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen31, hklen, hvals, hkeys, hdist,
    hv, hkv⟩ := hown
  obtain ⟨hksz, kp, hkp, hklen', hkreg⟩ := id hkey
  obtain ⟨cb, co, cblk, rfl, hcb, -⟩ := id hkreg
  obtain ⟨hco1, hco2, hco3⟩ := hout _ hkp _ _ _ cb hlist hvals hkeys rfl
  have hlen : xs.length + 1 < 2 ^ 31 := by unfold addBound at hroom; omega
  obtain ⟨lblk, hlb, hll, hlk, hlro, hlal⟩ := id hbl
  have hbl_lt : bl < m.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  have hbp_lt : bp < m.blocks.size := by
    obtain ⟨pb, hpb, -⟩ := fieldIs_blk.mp htag
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  have hsz24 : 24 ≤ lblk.data.size := by
    obtain ⟨kb', hkb', -, -, hk3, -, -⟩ := fieldIs_blk.mp hkeys
    rw [hlb] at hkb'
    cases hkb'
    simp only [CVal.size] at hk3
    omega
  -- the blocks of the two arrays
  have hqpar : ∀ i, parentOf q = some i → i < m.blocks.size ∧ i ≠ bl ∧ i ≠ bp ∧ q = .obj i 0 ∧
      TaBlk m i := by
    intro i hi
    rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, h1, h2, h3, -⟩
    · cases hi
    · rw [parentOf_obj] at hi
      cases hi
      obtain ⟨vb, hvb, -⟩ := id h3
      exact ⟨(Array.getElem?_eq_some_iff.mp hvb).1, h1, h2, rfl, h3⟩
  have hkpar : ∀ i, parentOf k = some i → i < m.blocks.size ∧ i ≠ bl ∧ i ≠ bp ∧ k = .obj i 0 ∧
      TaBlk m i := by
    intro i hi
    rcases hkv with ⟨rfl, -⟩ | ⟨bv, rfl, h1, h2, h3, -⟩
    · cases hi
    · rw [parentOf_obj] at hi
      cases hi
      obtain ⟨vb, hvb, -⟩ := id h3
      exact ⟨(Array.getElem?_eq_some_iff.mp hvb).1, h1, h2, rfl, h3⟩
  have hXta : ∀ i, (i = bl ∨ parentOf q = some i ∨ parentOf k = some i) → i < m.blocks.size →
      TaBlk m i := by
    rintro i (rfl | h | h) -
    · exact hbl
    · exact (hqpar i h).2.2.2.2
    · exact (hkpar i h).2.2.2.2
  have hbpX : ¬ (bp = bl ∨ parentOf q = some bp ∨ parentOf k = some bp) := by
    rintro (e | e | e)
    · exact hne e
    · exact (hqpar bp e).2.2.1 rfl
    · exact (hkpar bp e).2.2.1 rfl
  have hcbX : ¬ (cb = bl ∨ parentOf q = some cb ∨ parentOf k = some cb) := by
    rintro (e | e | e)
    · exact hco1 (by rw [e]; rfl)
    · exact hco2 e
    · exact hco3 e
  -- the local that holds the key
  obtain ⟨mA, mB, hal, hst, hBsz, hBold, hBkb⟩ := local_agg m key hksz
  have hld : (Mem.load Ptr (.obj m.blocks.size 0)).run mB = .ok (.obj cb co, mB) :=
    run_load hBkb rfl (Int.le_refl _) (by simp [CVal.size, hksz]) (.inr ⟨rfl, by simp [CVal.align]⟩) hkp
  have ht1 : Ptr.obj cb co ≠ .null := fun e => by cases e
  have hlB : mB.blocks[bl]? = some lblk := by rw [hBold bl hbl_lt]; exact hlb
  have hblB : TaBlk mB bl := ⟨lblk, hlB, hll, hlk, hlro, hlal⟩
  have htagB := kept_fieldIs (m' := mB) hBold htag
  have hlistB := kept_fieldIs (m' := mB) hBold hlist
  have hnumB := kept_fieldIs (m' := mB) hBold hnum
  have hvalsB := kept_fieldIs (m' := mB) hBold hvals
  have hkeysB := kept_fieldIs (m' := mB) hBold hkeys
  have c3 : (Mem.load Ptr (.obj bp op)).run mB = .ok (.obj bl 0, mB) := by
    have := (FieldIs.runs hlistB).2; rwa [Int.add_zero] at this
  have c4 : (Ptr.add (.obj bp op) 1 8).run mB = .ok (.obj bp (op + 8), mB) :=
    (FieldIs.runs htagB).1
  have c5 : (Mem.load U32 (.obj bp (op + 8))).run mB = .ok (SInt.toU 32 tag, mB) :=
    (FieldIs.runs htagB).2
  have hl : Ptr.obj bl 0 ≠ .null := fun e => by cases e
  -- the elements' array grows
  have hqB : q = .null ∨ ∃ bv, q = .obj bv 0 ∧ bv ≠ bl ∧ TaBlk mB bv := by
    rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, h1, -, ⟨vb, hvb, hr⟩, -⟩
    · exact .inl rfl
    · exact .inr ⟨bv, rfl, h1, vb,
        by rw [hBold bv (Array.getElem?_eq_some_iff.mp hvb).1]; exact hvb, hr⟩
  obtain ⟨m1, b1, G1, hg1⟩ := growAt_run (es := 16) loc (.inl rfl)
    (rfl : (16 : U64).toNat = 16) (.inr rfl) hblB (by rw [blockOf_eq hlB]; exact hsz24) hnumB
    hvalsB hqB hroom
  have hnum1 : FieldIs m1 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    G1.flds I32 0 _ (.inl (by simp [CVal.size])) hnumB
  have hkeys1 : FieldIs m1 (.obj bl 0) 16 Ptr k := G1.flds Ptr 16 _ (.inr (by decide)) hkeysB
  -- the keys' array grows
  have hkB : k = .null ∨ ∃ bk, k = .obj bk 0 ∧ bk ≠ bl ∧ TaBlk m1 bk := by
    rcases hkv with ⟨rfl, -⟩ | ⟨bk, rfl, h1, -, ⟨vb, hvb, hr⟩, -⟩
    · exact .inl rfl
    · refine .inr ⟨bk, rfl, h1, taBlk_keptBut G1.kept.keptBut ?_ ⟨vb,
        by rw [hBold bk (Array.getElem?_eq_some_iff.mp hvb).1]; exact hvb, hr⟩⟩
      rintro (e | e)
      · exact h1 e
      · exact hdist bk e rfl
  obtain ⟨m2, b2, G2, hg2⟩ := growAt_run (es := 8) lock (.inr rfl)
    (rfl : (8 : U64).toNat = 8) (.inl rfl) G1.list
    (by rw [G1.size, blockOf_eq hlB]; exact hsz24) hnum1 hkeys1 hkB hroom
  have L2 : Later m m2 m.blocks.size bl b1 b2 q k xs.length :=
    later_grown hBsz hBold hbl_lt (fun i hi => ⟨(hqpar i hi).1, (hqpar i hi).2.2.2.1⟩)
      (fun i hi => ⟨(hkpar i hi).1, (hkpar i hi).2.1, (hkpar i hi).2.2.2.1⟩) hdist G1 G2
  have hnum2 : FieldIs m2 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    G2.flds I32 0 _ (.inl (by simp [CVal.size])) hnum1
  have hstat : ∀ M, Later m M m.blocks.size bl b1 b2 q k xs.length → StaticsReady init M :=
    fun M L => statics_keptOut hk hs L.kept L.size_le hXta
  have hb1bp : b1 ≠ bp := by
    intro e
    exact (hqpar b1 (L2.old1 (by omega))).2.2.1 e
  have hb2bp : b2 ≠ bp := by
    intro e
    exact (hkpar b2 (L2.old2 (by omega))).2.2.1 e
  have hxy : ∀ j, j < m.blocks.size → (Z j ∨ j = bl ∨ j = b1 ∨ j = b2) →
      (Z j ∨ j = bl ∨ parentOf q = some j ∨ parentOf k = some j) := by
    rintro j hj (e | e | e | e)
    · exact .inl e
    · exact .inr (.inl e)
    · subst e; exact .inr (.inr (.inl (L2.old1 hj)))
    · subst e; exact .inr (.inr (.inr (L2.old2 hj)))
  -- the local is as it was
  have hkb2 : m2.blocks[m.blocks.size]? =
      some { data := key.bytes, align := 8, kind := .stack } := by
    obtain ⟨blk1, hb1, -, e1⟩ := G1.kept m.blocks.size _ (by
      rintro (e | e)
      · omega
      · have := (hqpar _ e).1; omega) hBkb
    rw [e1 (fun j hj => by cases hj)] at hb1
    obtain ⟨blk2, hb2, -, e2⟩ := G2.kept m.blocks.size _ (by
      rintro (e | e)
      · omega
      · have := (hkpar _ e).1; omega) hb1
    rw [e2 (fun j hj => by cases hj)] at hb2
    exact hb2
  have hkblt : m.blocks.size < m2.blocks.size := (Array.getElem?_eq_some_iff.mp hkb2).1
  have hkey2 : IsBstr m2 key s :=
    ⟨hksz, _, hkp, hklen', region_keptBut L2.kept.keptBut hcbX hkreg⟩
  -- the place of the new key
  obtain ⟨lb2, hlb2, hll2, hlk2, -⟩ := id L2.list
  obtain ⟨kbk2, hkbk2, hkl2, -⟩ := id L2.kblk
  have hkroom2 := L2.kroom
  rw [blockOf_eq hkbk2] at hkroom2
  have a1 : (Ptr.add (.obj bl 0) 1 16).run m2 = .ok (.obj bl 16, m2) := by
    have := (FieldIs.runs L2.keys).1; rwa [Int.zero_add] at this
  have a2 : (Mem.load Ptr (.obj bl 16)).run m2 = .ok (.obj b2 0, m2) := by
    have := (FieldIs.runs L2.keys).2; rwa [Int.zero_add] at this
  have a3 : (Mem.load I32 (.obj bl 0)).run m2 = .ok (SInt.ofInt 32 xs.length, m2) := by
    have := (FieldIs.runs hnum2).2; rwa [Int.zero_add] at this
  have a4 : (Ptr.add (.obj b2 0) 8 (SInt.toInt (SInt.ofInt 32 (xs.length : Int)))).run m2 =
      .ok (.obj b2 ((8 * xs.length : Nat) : Int), m2) := by
    rw [toInt_ofInt32 _ (by omega)]
    exact run_slot hkbk2 hkl2 (by omega)
  have a5 : (Mem.loadAgg (.obj m.blocks.size 0) 16 8).run m2 = .ok (key, m2) := by
    rw [s_loadAgg (by
      unfold AccessOk
      rw [hkb2]
      exact ⟨rfl, Int.le_refl _, by simp [hksz], (fun h => by cases h), .inr ⟨rfl, by simp⟩⟩),
      blockOf_eq hkb2]
    show Except.ok ((⟨key.bytes.extract 0 (0 + 16)⟩ : Agg), m2) = _
    rw [Nat.zero_add, extract_all _ _ hksz]
  -- the copy of the key
  obtain ⟨n1, hn1⟩ := hdup m2 (.obj bl 0) (hstat m2 L2) (.inr ⟨bl, lb2, rfl, hlb2, hll2, hlk2⟩)
    hkey2
  have hx : (cdup n1 (.obj bl 0) key).run m2 ≠ .error .outOfFuel := by
    intro hx
    rcases hn1 n1 (Nat.le_refl _) with ⟨_, _, h1, _⟩ | ⟨_, h1, hu⟩ | ⟨_, h1, hs', _⟩ <;>
      rw [hx] at h1 <;> cases h1
    · exact hu
    · exact hs'
  have hsame : ∀ fuel, n1 ≤ fuel →
      (cdup fuel (.obj bl 0) key).run m2 = (cdup n1 (.obj bl 0) key).run m2 :=
    fun fuel hf => (hmono (.obj bl 0)).run_eq hf hx
  have g1 : ∀ kk, (growC loc (kk + 1) (.obj bl 0)).run mB = .ok (PUnit.unit, m1) := hg1
  rcases hn1 n1 (Nat.le_refl _) with ⟨rr, m3, hd, v, hv', hG, hKd', ⟨c, o, rfl, hc⟩⟩ |
    ⟨e', hd, hu⟩ | ⟨e', hd, -, f, hf'⟩
  rotate_left
  · refine ⟨n1 + 1, fun fuel hf => ?_⟩
    obtain ⟨kk, rfl⟩ : ∃ kk, fuel = kk + 1 := ⟨fuel - 1, by omega⟩
    show Agree Q ((mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock (kk + 1)
      (.obj bp op) key format).run m) r
    rw [run_mapAddC_dupErr hal hst hld ht1 c3 c4 c5 hl (g1 kk) (hg2 kk) a1 a2 a3 a4 a5
      (by rw [hsame _ (by omega)]; exact hd)]
    exact .inr (.inl ⟨e', rfl, hu⟩)
  · obtain ⟨v, hv'⟩ := hdupok
    rw [hv'] at hf'
    exact absurd hf' Aeneas.Std.ok_not_fail
  -- the copy is stored after the last key
  have L3 : Later m m3 m.blocks.size bl b1 b2 q k xs.length :=
    L2.next hG.1 (fun i blk _ hb => ⟨blk, grown_get hG hb, rfl, rfl, fun _ _ _ _ => rfl⟩)
      (fun i blk hi hb hlive => by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hb
        have := (hG.2.2 i hlt hi (by rw [heq]; exact hlive)).1
        rwa [heq] at this)
  have hnum3 : FieldIs m3 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    fieldIs_block (fun blk hb => grown_get hG hb) hnum2
  obtain ⟨kbk3, hkbk3, hkl3, -, hkro3, hkal3⟩ := id L3.kblk
  have hkroom3 := L3.kroom
  rw [blockOf_eq hkbk3] at hkroom3
  have hc2 : m2.blocks.size ≤ c := hc
  have hb2lt : b2 < m2.blocks.size := (Array.getElem?_eq_some_iff.mp hkbk2).1
  have hb1lt : b1 < m2.blocks.size := by
    obtain ⟨vb, hvb, -⟩ := id L2.vblk
    exact (Array.getElem?_eq_some_iff.mp hvb).1
  have hm2 := L2.size_le
  have hesz : (CVal.encode (Ptr.obj c o)).size = 8 := Equiv.Loop.size_encode_ptr _
  have hacc8 : AccessOk m3 b2 ((8 * xs.length : Nat) : Int) 8 8 true := by
    unfold AccessOk
    rw [hkbk3]
    exact ⟨hkl3, Int.natCast_nonneg _, by omega, fun _ => hkro3,
      .inr ⟨by rw [Int.toNat_natCast]; omega, hkal3⟩⟩
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = wr m3 b2 ((8 * xs.length : Nat) : Int)
      (CVal.encode (Ptr.obj c o)) := ⟨_, rfl⟩
  have st : (Mem.store (.obj b2 ((8 * xs.length : Nat) : Int)) (Ptr.obj c o)).run m3 =
      .ok ((), m4) := by
    rw [run_store_if m3 b2 _ _ rfl, if_pos (by rw [hesz]; exact hacc8), hm4]
  have hslot4 : FieldIs m4 (.obj b2 ((8 * xs.length : Nat) : Int)) 0 Ptr (.obj c o) := by
    rw [hm4]
    exact fieldIs_wr_encode (n := 8) (al := 8) hacc8 rfl (by omega) (Int.le_refl _)
      (by simp [CVal.size]) (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
      (by simp [CVal.encode, CVal.size]) (Equiv.Loop.decode_encode_obj _ _)
  have hget4 : ∀ i, i ≠ b2 → m4.blocks[i]? = m3.blocks[i]? :=
    fun i hi => by rw [hm4]; exact wr_other m3 _ _ hi
  have L4 : Later m m4 m.blocks.size bl b1 b2 q k xs.length :=
    L3.next (by rw [hm4]; simp only [wr_size]; exact Nat.le_refl _)
      (fun i blk _ hb => by
        obtain ⟨blk', h1, h2, h3, h4⟩ :=
          wr_block m3 b2 (CVal.encode (Ptr.obj c o)) (Int.natCast_nonneg (8 * xs.length)) hb
        rw [← hm4] at h1
        exact ⟨blk', h1, h2, h3, fun j _ _ hj3 => h4 j (by
          by_cases e : i = b2
          · right; left; rw [Int.toNat_natCast]; exact hj3 e
          · exact .inl e)⟩)
      (fun i blk hi hb hlive => by
        have := (Array.getElem?_eq_some_iff.mp hb).1
        rw [hm4, wr_size] at this
        omega)
  have hnum4 : FieldIs m4 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    fieldIs_block (fun blk hb => by rw [hget4 bl (Ne.symm L3.nel2)]; exact hb) hnum3
  have htag4 := fieldIs_keptBut L4.kept.keptBut hbpX htag
  have hlist4 := fieldIs_keptBut L4.kept.keptBut hbpX hlist
  have hown4 : OwnMap Z R K (SInt.toU 32 tag) m4 (.obj bp op) xs ks :=
    ownMap_of hne L4.nel1 L4.nel2 L4.ne12 hb1bp hb2bp htag4 hlist4 L4.list hnum4 hlen31 hklen
      L4.vals L4.keys L4.vblk L4.kblk (by have := L4.vroom; omega)
      (by have := L4.kroom; omega)
      (arr_moved hv (.inr rfl) (L4.kept.keptBut.or Z) L4.vblk (by have := L4.vroom; omega) L4.vpre hxy)
      (arr_moved hkv (.inl rfl) (L4.kept.keptBut.or Z) L4.kblk (by have := L4.kroom; omega)
        (by rw [hklen]; exact L4.kpre) hxy)
  obtain ⟨vb4, hvb4, hvl4, -, hvro4, hval4⟩ := id L4.vblk
  have hvroom4 := L4.vroom
  rw [blockOf_eq hvb4] at hvroom4
  have hw : Host.Writable m4 (.obj b1 ((16 * xs.length : Nat) : Int)) 16 8 :=
    ⟨b1, _, rfl, by
      unfold AccessOk
      rw [hvb4]
      exact ⟨hvl4, Int.natCast_nonneg _, by omega, fun _ => hvro4,
        .inr ⟨by rw [Int.toNat_natCast]; omega, hval4⟩⟩⟩
  obtain ⟨n2, hn2⟩ := hinit m4 _ (hstat m4 L4) hw hown4
  refine ⟨max n1 n2 + 1, fun fuel hf => ?_⟩
  obtain ⟨kk, rfl⟩ : ∃ kk, fuel = kk + 1 := ⟨fuel - 1, by omega⟩
  have hd' : (cdup (kk + 1) (.obj bl 0) key).run m2 = .ok (.obj c o, m3) := by
    rw [hsame _ (by omega)]; exact hd
  have t1 : (Ptr.add (.obj bl 0) 1 8).run m4 = .ok (.obj bl 8, m4) := by
    have := (FieldIs.runs L4.vals).1; rwa [Int.zero_add] at this
  have t2 : (Mem.load Ptr (.obj bl 8)).run m4 = .ok (.obj b1 0, m4) := by
    have := (FieldIs.runs L4.vals).2; rwa [Int.zero_add] at this
  have t3 : (Mem.load I32 (.obj bl 0)).run m4 = .ok (SInt.ofInt 32 xs.length, m4) := by
    have := (FieldIs.runs hnum4).2; rwa [Int.zero_add] at this
  have t4 : (Ptr.add (.obj b1 0) 16 (SInt.toInt (SInt.ofInt 32 (xs.length : Int)))).run m4 =
      .ok (.obj b1 ((16 * xs.length : Nat) : Int), m4) := by
    rw [toInt_ofInt32 _ (by omega)]
    exact run_slot hvb4 hvl4 (by omega)
  show Agree Q ((mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock (kk + 1)
    (.obj bp op) key format).run m) r
  rcases hn2 (kk + 1) (by omega) with ⟨a, m5, hcin, y, hy, ⟨ctx, -, hg⟩, hR, hap⟩ |
    ⟨e', hcin, hu⟩ | ⟨e', hcin, hstop, f, hf'⟩
  rotate_left
  · rw [run_mapAddC_initErr hal hst hld ht1 c3 c4 c5 hl (g1 kk) (hg2 kk) a1 a2 a3 a4 a5 hd' st
      (run_tailC_err t1 t2 t3 t4 hcin)]
    exact .inr (.inl ⟨e', rfl, hu⟩)
  · rw [run_mapAddC_initErr hal hst hld ht1 c3 c4 c5 hl (g1 kk) (hg2 kk) a1 a2 a3 a4 a5 hd' st
      (run_tailC_err t1 t2 t3 t4 hcin)]
    obtain ⟨f', hf''⟩ := hfail f hf'
    exact .inr (.inr ⟨e', rfl, hstop, f', hf''⟩)
  -- the new element is made
  have L5 : Later m m5 m.blocks.size bl b1 b2 q k xs.length :=
    L4.next hg.1 (fun i blk _ hb => by
        obtain ⟨blk', h1, h2, h3, h4⟩ := grownIn_block hg hb
        exact ⟨blk', h1, h2, h3, fun j _ hj2 _ => h4 j (by
          by_cases e : i = b1
          · right; left; have := hj2 e; omega
          · exact .inl e)⟩)
      (fun i blk hi hb hlive => by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hb
        have := (hg.2.2 i hlt hi (by rw [heq]; exact hlive)).1
        rwa [heq] at this)
  have hoth5 : ∀ i blk, i ≠ b1 → m4.blocks[i]? = some blk → m5.blocks[i]? = some blk :=
    fun i blk hi hb => grownIn_other hg hb hi
  have hnum5 : FieldIs m5 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    fieldIs_block (fun blk hb => hoth5 bl blk (Ne.symm L4.nel1) hb) hnum4
  -- and counted
  obtain ⟨lb5, hlb5, hll5, hlk5, hlro5, hlal5⟩ := id L5.list
  have hl24 : 24 ≤ lb5.data.size := by
    obtain ⟨kb', hkb', -, -, hk3, -, -⟩ := fieldIs_blk.mp L5.keys
    rw [hlb5] at hkb'
    cases hkb'
    simp only [CVal.size] at hk3
    omega
  have hI32 : CVal.noBytes (SInt.ofInt 32 ((xs.length : Int) + 1)) = none := rfl
  have hesz4 : (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))).size = 4 :=
    Equiv.Loop.size_encode_sint _
  have hacc : AccessOk m5 bl 0 24 8 true := by
    unfold AccessOk
    rw [hlb5]
    exact ⟨hll5, Int.le_refl _, by omega, fun _ => hlro5, .inr ⟨rfl, hlal5⟩⟩
  have hacc4 : AccessOk m5 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))).size
      (CVal.align I32) true := by
    unfold AccessOk
    rw [hlb5, hesz4]
    exact ⟨hll5, Int.le_refl _, by omega, fun _ => hlro5, .inr ⟨rfl, by
      have : CVal.align I32 = 4 := rfl
      rw [this]; omega⟩⟩
  obtain ⟨m6, hm6⟩ : ∃ m6, m6 = wr m5 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))) :=
    ⟨_, rfl⟩
  have u1 : (Mem.store (.obj bl 0) (SInt.ofInt 32 ((xs.length : Int) + 1))).run m5 =
      .ok ((), m6) := by
    rw [run_store_if m5 bl 0 _ hI32, if_pos hacc4, hm6]
  have hget6 : ∀ i, i ≠ bl → m6.blocks[i]? = m5.blocks[i]? :=
    fun i hi => by rw [hm6]; exact wr_other m5 _ _ hi
  have L6 : Later m m6 m.blocks.size bl b1 b2 q k xs.length :=
    L5.next (by rw [hm6]; simp only [wr_size]; exact Nat.le_refl _)
      (fun i blk _ hb => by
        obtain ⟨blk', h1, h2, h3, h4⟩ :=
          wr_block m5 bl (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))) (Int.le_refl 0) hb
        rw [← hm6] at h1
        exact ⟨blk', h1, h2, h3, fun j hj1 _ _ => h4 j (by
          by_cases e : i = bl
          · right; right; rw [hesz4]; have := hj1 e; simp only [Int.toNat_zero]; omega
          · exact .inl e)⟩)
      (fun i blk hi hb hlive => by
        have := (Array.getElem?_eq_some_iff.mp hb).1
        rw [hm6, wr_size] at this
        omega)
  have hnum6 : FieldIs m6 (.obj bl 0) 0 I32 (SInt.ofInt 32 ((xs.length : Int) + 1)) := by
    rw [hm6]
    exact fieldIs_wr_encode (n := 24) (al := 8) hacc rfl (by omega) (by omega)
      (by simp [CVal.size]) (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
      (Equiv.Loop.size_encode_sint _) (Equiv.Loop.decode_encode_sint (by decide) _)
  -- the local ends
  obtain ⟨m7, hm7⟩ : ∃ m7 : Mem, m7 = { m6 with blocks := m6.blocks.modify m.blocks.size kill } :=
    ⟨_, rfl⟩
  have hp : (Mem.popFrame [Ptr.obj m.blocks.size 0]).run m6 = .ok ((), m7) := by
    rw [s_popFrame, hm7]; rfl
  have hget7 : ∀ i, i ≠ m.blocks.size → m7.blocks[i]? = m6.blocks[i]? :=
    fun i hi => by rw [hm7]; exact kill_get_ne m6 (fun e => hi e.symm)
  have hsz7 : m7.blocks.size = m6.blocks.size := by rw [hm7]; simp
  have L7 : Later m m7 m.blocks.size bl b1 b2 q k xs.length :=
    L6.next (by omega)
      (fun i blk hi hb => ⟨blk, by rw [hget7 i hi]; exact hb, rfl, rfl, fun _ _ _ _ => rfl⟩)
      (fun i blk hi hb _ => by
        have := (Array.getElem?_eq_some_iff.mp hb).1
        omega)
  -- the C side's run
  obtain ⟨vb6, hvb6, hvl6, -, hvro6, hval6⟩ := id L6.vblk
  have hvroom6 := L6.vroom
  rw [blockOf_eq hvb6] at hvroom6
  have h6 : (Ptr.add (.obj bl 0) 1 8).run m5 = .ok (.obj bl 8, m5) := by
    have := (FieldIs.runs L5.vals).1; rwa [Int.zero_add] at this
  have h7 : (Mem.load Ptr (.obj bl 8)).run m5 = .ok (.obj b1 0, m5) := by
    have := (FieldIs.runs L5.vals).2; rwa [Int.zero_add] at this
  have h8 : (Mem.load I32 (.obj bl 0)).run m5 = .ok (SInt.ofInt 32 xs.length, m5) := by
    have := (FieldIs.runs hnum5).2; rwa [Int.zero_add] at this
  have h11 : (Ptr.add (.obj b1 0) 16 (SInt.toInt (SInt.ofInt 32 (xs.length : Int)))).run m6 =
      .ok (.obj b1 ((16 * xs.length : Nat) : Int), m6) := by
    rw [toInt_ofInt32 _ (by omega)]
    exact run_slot hvb6 hvl6 (by omega)
  rw [run_mapAddC hal hst hld ht1 c3 c4 c5 hl (g1 kk) (hg2 kk) a1 a2 a3 a4 a5 hd' st
    (run_tailC t1 t2 t3 t4 hcin h6 h7 h8 (sadd_one _ hlen) u1 h11) hp]
  -- the node owns the longer lists
  have hkbl : bl ≠ m.blocks.size := by omega
  obtain ⟨vb5, hvb5, -⟩ := id L5.vblk
  have hvb6' : m6.blocks[b1]? = some vb5 := by rw [hget6 b1 L5.nel1]; exact hvb5
  rw [hvb6] at hvb6'
  cases hvb6'
  have hvb7 : m7.blocks[b1]? = some vb6 := by
    rw [hget7 b1 (Ne.symm L6.nekb.2.1)]; exact hvb6
  have h57 : ∀ i blk, i ≠ bl → i ≠ m.blocks.size → m5.blocks[i]? = some blk →
      m7.blocks[i]? = some blk :=
    fun i blk h1 h2 hb => by rw [hget7 i h2, hget6 i h1]; exact hb
  have hy7 : Apart R 16 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) m7
      (.obj b1 ((16 * xs.length : Nat) : Int)) y := by
    have h4sz : m4.blocks.size = m3.blocks.size := by rw [hm4]; simp only [wr_size]
    have h3sz := hG.1
    refine hap.move (fun j blk hj hb => ⟨blk, h57 j blk (by omega) (by omega) hb, rfl⟩) ?_
      (fun j _ hY => ?_)
    · exact ⟨b1, _, vb6, b1, _, vb6, rfl, hvb5, Int.natCast_nonneg _, by omega, rfl, hvb7, hvl6,
        Int.natCast_nonneg _, by omega, by rw [Int.toNat_natCast]; omega, hval6, fun _ _ => rfl⟩
    · rcases hY with e | rfl | rfl | rfl
      · have := hZ j e; omega
      all_goals omega
  have hslot7 : FieldIs m7 (.obj b2 ((8 * xs.length : Nat) : Int)) 0 Ptr (.obj c o) :=
    fieldIs_block (fun blk hb => h57 b2 blk L5.nel2 (Ne.symm L5.nekb.2.2)
      (hoth5 b2 blk (Ne.symm L4.ne12) hb)) hslot4
  have hv7 : Apart K 8 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) m7
      (.obj b2 ((8 * xs.length : Nat) : Int)) v := by
    intro M' p' hk' hs'
    refine hKd m3 (.obj c o) v c hKd' rfl M' p' (fun j blk hj hb => ?_)
      (fieldIs_same hs' hslot7 (Int.le_refl _) (by simp [CVal.size])
        (.inr ⟨by decide, by decide⟩))
    have hjc : j = c := by
      by_contra hne'
      exact hj hne'
    subst hjc
    have hb4 : m4.blocks[j]? = some blk := by rw [hget4 j (by omega)]; exact hb
    have hb7 := h57 j blk (by omega) (by omega) (hoth5 j blk (by omega) hb4)
    exact hk' j blk (by
      rintro (e | e | e | e)
      · have := hZ j e; omega
      all_goals omega) hb7
  have htag7 := fieldIs_keptBut L7.kept.keptBut hbpX htag
  have hlist7 := fieldIs_keptBut L7.kept.keptBut hbpX hlist
  have hnum7 : FieldIs m7 (.obj bl 0) 0 I32 (SInt.ofInt 32 ((xs.length : Int) + 1)) :=
    fieldIs_block (fun blk hb => by rw [hget7 bl hkbl]; exact hb) hnum6
  have hown7 : OwnMap Z R K (SInt.toU 32 tag) m7 (.obj bp op) (xs ++ [y]) (ks ++ [v]) := by
    refine ownMap_of hne L7.nel1 L7.nel2 L7.ne12 hb1bp hb2bp htag7 hlist7 L7.list
      (by
        have e : (((xs ++ [y]).length : Nat) : Int) = (xs.length : Int) + 1 := by simp
        rw [e]; exact hnum7)
      (by simp only [List.length_append, List.length_singleton]; exact hlen)
      (by simp only [List.length_append, List.length_singleton, hklen])
      L7.vals L7.keys L7.vblk L7.kblk
      (by simp only [List.length_append, List.length_singleton]; exact L7.vroom)
      (by simp only [List.length_append, List.length_singleton, hklen]; exact L7.kroom)
      (snoc_all (P := fun i x => Apart R 16 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) m7
          (.obj b1 ((16 * i : Nat) : Int)) x)
        (arr_moved hv (.inr rfl) (L7.kept.keptBut.or Z) L7.vblk (by have := L7.vroom; omega) L7.vpre hxy)
        hy7)
      (snoc_all (P := fun i x => Apart K 8 8 (fun j => Z j ∨ j = bl ∨ j = b1 ∨ j = b2) m7
          (.obj b2 ((8 * i : Nat) : Int)) x)
        (arr_moved hkv (.inl rfl) (L7.kept.keptBut.or Z) L7.kblk (by have := L7.kroom; omega)
          (by rw [hklen]; exact L7.kpre) hxy)
        (by rw [hklen]; exact hv7))
  have hgrown7 : MapGrown m m7 (.obj bp op) := by
    intro l' q' k' hl' hq' hk'
    obtain rfl := fieldIs_inj hlist hl'
    obtain rfl := fieldIs_inj hvals hq'
    obtain rfl := fieldIs_inj hkeys hk'
    refine ⟨L7.size_le, L7.kept.mono (fun i _ hx => ?_) (fun _ hy => hy), fun i blk hi hb hlive => ?_,
      fun l2 q2 k2 b hl2 hq2 hk2 hb => ?_⟩
    rotate_left 2
    · obtain rfl := fieldIs_inj hlist7 hl2
      obtain rfl := fieldIs_inj L7.vals hq2
      obtain rfl := fieldIs_inj L7.keys hk2
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [parentOf_obj] at e
        cases e
        exact L7.old1 hb
      · rw [parentOf_obj] at e
        cases e
        exact L7.old2 hb
    · rcases hx with e | e | e
      · exact .inl (by rw [e]; rfl)
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · by_cases hikb : i = m.blocks.size
      · subst hikb
        rw [hm7] at hb
        simp only [Array.getElem?_modify, if_true] at hb
        cases h6b : m6.blocks[m.blocks.size]? with
        | none => rw [h6b] at hb; cases hb
        | some b6 =>
          rw [h6b] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          cases hlive
      · exact L7.fresh i blk hi hikb hb hlive
  obtain ⟨vb7, hvb7', hvl7, -⟩ := id L7.vblk
  obtain ⟨z, hz, hQ⟩ := hok _ m7 y v hy hv' (hstat m7 L7) hgrown7 hown7
    ⟨_, _, hlist7, L7.vals, run_slot hvb7 hvl6 (by omega)⟩
  exact .inl ⟨_, m7, rfl, z, hz, hQ⟩

/-- A function that adds a key and an element to a node's map, on a
node with another tag or with no list: the C side's assertion stops it,
and the port fails. The key has bytes, so the assertion on the key
passes. -/
theorem equal_mapAddReject {β : Type} {Q : Ptr → Mem → β → Prop} {init : M Unit}
    {cdup : Nat → Ptr → Agg → M Ptr} {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem}
    {dst l : Ptr} {key : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {t : U32}
    {tag line kline format : I32} {k1 k2 k3 s1 s2 s3 loc lock : Ptr} {b1 b2 b3 : Nat}
    {r : Aeneas.Std.Result β}
    (hs : StaticsReady init m) (h1 : StaticStr init b1) (h2 : StaticStr init b2)
    (h3 : StaticStr init b3) (e1 : s1 = .obj b1 0) (e2 : s2 = .obj b2 0) (e3 : s3 = .obj b3 0)
    (ht : FieldIs m dst 8 U32 t) (hl : FieldIs m dst 0 Ptr l) (hkey : IsBstr m key s)
    (hbad : t ≠ SInt.toU 32 tag ∨ l = .null) (hr : ∃ f, r = .fail f) :
    Equal Q (fun fuel =>
      mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel dst key format) m r := by
  obtain ⟨b, o, rfl⟩ : ∃ b o, dst = .obj b o := by
    obtain ⟨q, hq, -⟩ := ht
    obtain ⟨b, off, rfl, -⟩ := run_add_ok_obj hq
    exact ⟨b, off, rfl⟩
  obtain ⟨hksz, kp, hkp, -, hkreg⟩ := hkey
  obtain ⟨cb, co, cblk, rfl, -⟩ := hkreg
  obtain ⟨mA, mB, hal, hst, hBsz, hBold, hBkb⟩ := local_agg m key hksz
  have hsB : StaticsReady init mB := by
    obtain ⟨m0, h0, hsz0, hx⟩ := hs
    exact ⟨m0, h0, by omega, fun i hi => by rw [hBold i (by omega)]; exact hx i hi⟩
  obtain ⟨x, y, z, hf⟩ := run_assert_fail (SInt.toU 32 line) e1 e2 e3 (h1.at hsB) (h2.at hsB)
    (h3.at hsB)
  have hld : (Mem.load Ptr (.obj m.blocks.size 0)).run mB = .ok (.obj cb co, mB) :=
    run_load hBkb rfl (Int.le_refl _) (by simp [CVal.size, hksz]) (.inr ⟨rfl, by simp [CVal.align]⟩)
      hkp
  have htB := kept_fieldIs (m' := mB) hBold ht
  have hlB := kept_fieldIs (m' := mB) hBold hl
  refine ⟨0, fun fuel _ => ?_⟩
  have a1 : (Mem.load Ptr (.obj b o)).run mB = .ok (l, mB) := by
    have := (FieldIs.runs hlB).2; rwa [Int.add_zero] at this
  show Agree Q ((mapAddC cdup cinit tag k1 k2 kline k3 s1 s2 line s3 loc lock fuel (.obj b o) key
    format).run m) r
  rw [run_mapAddC_reject hal hst hld (fun e => by cases e) a1 (FieldIs.runs htB).1
    (FieldIs.runs htB).2 hbad hf]
  exact .inr (.inr ⟨_, rfl, trivial, hr⟩)

/-! ## From a map that owns its arrays to the tree's relation -/

/-- What a node that owns its two arrays reads as: its tag, its list,
the count, the elements at one depth of the tree's relation, and the
keys. -/
theorem OwnMap.parts {α κ : Type} {Z : Nat → Prop} {R : Nat → Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop}
    (mono : ∀ d d' m p v, d ≤ d' → R d m p v → R d' m p v) {tag : U32} {m : Mem} {p : Ptr}
    {xs : List α} {ks : List κ} (h : OwnMap Z (Holds R) K tag m p xs ks) :
    ∃ d l q k, FieldIs m p 8 U32 tag ∧ FieldIs m p 0 Ptr l ∧
      FieldIs m l 0 I32 (SInt.ofInt 32 xs.length) ∧ xs.length < 2 ^ 31 ∧ FieldIs m l 8 Ptr q ∧
      ArrayAt (R d) m q 16 xs.length xs ∧ FieldIs m l 16 Ptr k ∧
      ArrayAt K m k 8 xs.length ks := by
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen, hklen, hvals, hkeys, -, hv,
    hkv⟩ := h
  have hK : ArrayAt K m k 8 xs.length ks := by
    rcases hkv.at (.inl rfl) with h | h
    · exact .inl h
    · exact .inr ⟨hklen, h⟩
  rcases hv with ⟨rfl, rfl⟩ | ⟨bv, rfl, -, -, ⟨vb, hvb, hlive, -, -, hal⟩, hsz, he⟩
  · exact ⟨0, _, _, _, htag, hlist, hnum, hlen, hvals, .inl ⟨rfl, rfl⟩, hkeys, hK⟩
  · rw [blockOf_eq hvb] at hsz
    have hat : ∀ i (hi : i < xs.length), Holds R m (.obj bv ((16 * i : Nat) : Int)) xs[i] :=
      fun i hi => he i hi m _ (keptBut_refl _ _)
        (sameBytes_refl hvb hlive (Int.natCast_nonneg _) (by omega)
          (by rw [Int.toNat_natCast]; omega) hal)
    obtain ⟨D, hD⟩ := holds_uniform mono (fun i => .obj bv ((16 * i : Nat) : Int)) xs hat
    exact ⟨D, _, _, _, htag, hlist, hnum, hlen, hvals,
      .inr ⟨rfl, fun i hi => ⟨_, run_slot hvb hlive (by omega), hD i hi⟩⟩, hkeys, hK⟩

end Equiv.Tree
