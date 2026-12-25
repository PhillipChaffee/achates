import Equiv.TreeBuild
import Equiv.TaLoop
import Equiv.Assert

/-!
# A list of a tagged tree that takes one more element

`node_array_add` grows the `values` array of a list node by one element
(`MP_TARRAY_GROW`, a `talloc_realloc_size` that moves the array when it
is full), has the maker of a node write the new element, and counts it;
the port pushes the new node onto its vector.

The relation of a tree (`Rel_<tag>`, generated) says what each node reads
as, not where it lies. A call that moves the array needs more: that an
element is still related once its 16 bytes are at another address, which
holds where what the element points to lies in other blocks than the two
the call changes.

* `SameBytes n al m p m' p'`: the `n` bytes `m'` holds at `p'` are those
  `m` holds at `p`, in a live block, aligned to `al`.
* `KeptBut X m m'`: `m'` keeps every block of `m` outside `X`, but for
  its talloc parent (a move gives the children of the block moved a new
  parent).
* `Apart R n al X m p v`: `v` at `p` by `R` depends on the `n` bytes at
  `p` and on no block of `X`.
* `OwnArr R tag m p xs`: the node at `p` is a list node whose list owns
  its array of elements `xs`.
* `ListGrown`, `ElemAt`: what a call that adds an element does to the
  memory, and the address of an element.
* `addC`: the C side of a function that adds an element, with the maker
  of the node left open; `equal_arrayAdd`: its theorem.
-/
open Achates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Tree

/-! ## Bytes moved, blocks kept -/

/-- The `n` bytes `m'` holds at `p'` are those `m` holds at `p`; they are
in a live block, at an offset and in a block aligned to `al`. -/
def SameBytes (n al : Nat) (m : Mem) (p : Ptr) (m' : Mem) (p' : Ptr) : Prop :=
  ∃ b o blk b' o' blk', p = .obj b o ∧ m.blocks[b]? = some blk ∧ 0 ≤ o ∧ o + n ≤ blk.data.size ∧
    p' = .obj b' o' ∧ m'.blocks[b']? = some blk' ∧ blk'.live = true ∧ 0 ≤ o' ∧
    o' + n ≤ blk'.data.size ∧ o'.toNat % al = 0 ∧ blk'.align % al = 0 ∧
    ∀ k, k < n → blk'.data[o'.toNat + k]? = blk.data[o.toNat + k]?

/-- `m'` keeps every block of `m` that is not in `X`, but for its talloc
parent. -/
def KeptBut (X : Nat → Prop) (m m' : Mem) : Prop :=
  ∀ i blk, ¬ X i → m.blocks[i]? = some blk →
    ∃ blk', m'.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk

/-- `v` at `p` by `R` depends on the `n` bytes at `p` and on no block of
`X`: it holds at any address of any memory that holds those bytes there
and keeps every other block. -/
def Apart {α : Type} (R : Mem → Ptr → α → Prop) (n al : Nat) (X : Nat → Prop) (m : Mem) (p : Ptr)
    (v : α) : Prop :=
  ∀ m' p', KeptBut X m m' → SameBytes n al m p m' p' → R m' p' v

/-- What two blocks that differ in their parent alone share. -/
theorem block_but_parent {blk blk' : Block} (e : { blk' with parent := blk.parent } = blk) :
    blk'.data = blk.data ∧ blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧
      blk'.align = blk.align ∧ blk'.kind = blk.kind ∧ blk'.dtor = blk.dtor := by
  rw [← e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keptBut_refl (X : Nat → Prop) (m : Mem) : KeptBut X m m :=
  fun i blk _ hb => ⟨blk, hb, rfl⟩

theorem KeptBut.trans {X Y : Nat → Prop} {m m1 m2 : Mem} (h1 : KeptBut X m m1)
    (h2 : KeptBut Y m1 m2) (hxy : ∀ i, i < m.blocks.size → Y i → X i) : KeptBut X m m2 := by
  intro i blk hx hb
  obtain ⟨b1, hb1, e1⟩ := h1 i blk hx hb
  have hi : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b2, hb2, e2⟩ := h2 i b1 (fun hy => hx (hxy i hi hy)) hb1
  refine ⟨b2, hb2, ?_⟩
  cases b1; cases b2; cases blk
  simp only [Block.mk.injEq] at e1 e2 ⊢
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e2
  simp

theorem SameBytes.trans {n al al' : Nat} {m m1 m2 : Mem} {p p1 p2 : Ptr}
    (h1 : SameBytes n al m p m1 p1) (h2 : SameBytes n al' m1 p1 m2 p2) :
    SameBytes n al' m p m2 p2 := by
  obtain ⟨b, o, blk, b1, o1, blk1, rfl, hb, h0, hn, rfl, hb1, -, -, -, -, -, he1⟩ := h1
  obtain ⟨b1', o1', blk1', b2, o2, blk2, hp, hb1', -, -, rfl, hb2, hl2, h02, hn2, ha2, hal2, he2⟩ := h2
  cases hp
  rw [hb1] at hb1'
  cases hb1'
  exact ⟨b, o, blk, b2, o2, blk2, rfl, hb, h0, hn, rfl, hb2, hl2, h02, hn2, ha2, hal2,
    fun k hk => (he2 k hk).trans (he1 k hk)⟩

/-- A range of a live, aligned block holds its own bytes. -/
theorem sameBytes_refl {n al : Nat} {m : Mem} {b : Nat} {o : Int} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ o)
    (hn : o + n ≤ blk.data.size) (ha : o.toNat % al = 0) (hal : blk.align % al = 0) :
    SameBytes n al m (.obj b o) m (.obj b o) :=
  ⟨b, o, blk, b, o, blk, rfl, hb, h0, hn, rfl, hb, hl, h0, hn, ha, hal, fun _ _ => rfl⟩

/-- What depends on no block of `X` depends on none of `Y`, where the
bytes are moved to a memory that keeps the blocks outside `X` and every
block of the first memory that is in `Y` is in `X`. -/
theorem Apart.move {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X Y : Nat → Prop}
    {m m1 : Mem} {p p1 : Ptr} {v : α} (h : Apart R n al X m p v) (hk : KeptBut X m m1)
    (hs : SameBytes n al m p m1 p1) (hxy : ∀ i, i < m.blocks.size → Y i → X i) :
    Apart R n al Y m1 p1 v :=
  fun m' p' hk' hs' => h m' p' (hk.trans hk' hxy) (hs.trans hs')

/-! ## A member's read, block by block -/

/-- A member of an object, as its block holds it. -/
theorem fieldIs_blk {α : Type} [CVal α] {m : Mem} {b : Nat} {o k : Int} {v : α} :
    FieldIs m (.obj b o) k α v ↔ ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ o + k ∧
      o + k + CVal.size α ≤ blk.data.size ∧
      (CVal.align α ≤ 1 ∨ ((o + k).toNat % CVal.align α = 0 ∧ blk.align % CVal.align α = 0)) ∧
      CVal.decode (α := α) (blk.data.extract (o + k).toNat ((o + k).toNat + CVal.size α)) =
        .ok v := by
  rw [fieldIs_obj_iff]
  constructor
  · rintro ⟨-, hl⟩
    rw [run_load_if] at hl
    split at hl
    · rename_i hok
      unfold AccessOk at hok
      split at hok
      · rename_i blk hb
        obtain ⟨h1, h2, h3, -, h5⟩ := hok
        refine ⟨blk, hb, h1, h2, h3, h5, ?_⟩
        simp only [bytesAt, blockOf_eq hb] at hl
        split at hl
        · rename_i v' hd
          simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at hl
          rw [hd, hl]
        · cases hl
      · exact hok.elim
    · cases hl
  · rintro ⟨blk, hb, hl, h0, hn, hal, hd⟩
    refine ⟨?_, run_load hb hl h0 hn hal hd⟩
    unfold AddOk
    rw [hb]
    simp only [Nat.cast_one, Int.mul_one]
    have := CVal.size α
    exact ⟨hl, h0, by omega⟩

/-- A member of a struct whose bytes are at another address reads the
same there. -/
theorem fieldIs_same {α : Type} [CVal α] {n al : Nat} {m m' : Mem} {p p' : Ptr} {k : Int} {v : α}
    (hs : SameBytes n al m p m' p') (h : FieldIs m p k α v) (hk0 : 0 ≤ k)
    (hkn : k + CVal.size α ≤ n)
    (hal : CVal.align α ≤ 1 ∨ (al % CVal.align α = 0 ∧ k.toNat % CVal.align α = 0)) :
    FieldIs m' p' k α v := by
  obtain ⟨b, o, blk, b', o', blk', rfl, hb, h0, hn, rfl, hb', hl', h0', hn', ha', hal', he⟩ := hs
  obtain ⟨blk0, hb0, -, -, -, -, hd⟩ := fieldIs_blk.mp h
  rw [hb] at hb0
  cases hb0
  refine fieldIs_blk.mpr ⟨blk', hb', hl', by omega, by omega, ?_, ?_⟩
  · rcases hal with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · right
      have d1 : CVal.align α ∣ al := Nat.dvd_of_mod_eq_zero h1
      have d2 : CVal.align α ∣ o'.toNat := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero ha')
      have d3 : CVal.align α ∣ k.toNat := Nat.dvd_of_mod_eq_zero h2
      have d4 : CVal.align α ∣ blk'.align := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero hal')
      have e : (o' + k).toNat = o'.toNat + k.toNat := by omega
      exact ⟨by rw [e]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add d2 d3),
        Nat.mod_eq_zero_of_dvd d4⟩
  · rw [← hd]
    congr 1
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_extract]
    have e1 : (o' + k).toNat = o'.toNat + k.toNat := by omega
    have e2 : (o + k).toNat = o.toNat + k.toNat := by omega
    by_cases hi : i < CVal.size α
    · have hki : k.toNat + i < n := by omega
      have := he (k.toNat + i) hki
      rw [if_pos (by omega), if_pos (by omega), e1, e2]
      rw [Nat.add_assoc, Nat.add_assoc]
      exact this
    · rw [if_neg (by omega), if_neg (by omega)]

/-- A member of an object in a block that is kept reads the same. -/
theorem fieldIs_keptBut {α : Type} [CVal α] {X : Nat → Prop} {m m' : Mem} {b : Nat} {o k : Int}
    {v : α} (hk : KeptBut X m m') (hx : ¬ X b) (h : FieldIs m (.obj b o) k α v) :
    FieldIs m' (.obj b o) k α v := by
  obtain ⟨blk, hb, hl, h0, hn, hal, hd⟩ := fieldIs_blk.mp h
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  obtain ⟨e1, e2, -, e4, -⟩ := block_but_parent e
  refine fieldIs_blk.mpr ⟨blk', hb', ?_⟩
  rw [e1, e2, e4]
  exact ⟨hl, h0, hn, hal, hd⟩

/-! ## A list that owns its array -/

/-- The most elements a list may hold when it takes one more: the C side
asks for an array of twice the count and two more, 16 bytes each, and the
C model refuses an allocation of 2^26 bytes. -/
def addBound : Nat := 2 ^ 21 - 1

/-- The block `b` of `m` is a live talloc allocation that may be written,
aligned for a pointer. -/
def TaBlk (m : Mem) (b : Nat) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.readonly = false ∧ blk.align % 8 = 0

/-- The array of a list's elements `xs`, for a node in block `bp` whose
list is block `bl`: NULL with no element, or the start of a talloc
allocation of its own that holds them 16 bytes apart, each depending on
its 16 bytes and on neither the list's block nor the array's. -/
def ValsAt {α : Type} (R : Mem → Ptr → α → Prop) (m : Mem) (bp bl : Nat) (q : Ptr)
    (xs : List α) : Prop :=
  (q = .null ∧ xs = []) ∨ ∃ bv, q = .obj bv 0 ∧ bv ≠ bl ∧ bv ≠ bp ∧ TaBlk m bv ∧
    16 * xs.length ≤ (blockOf m bv).data.size ∧
    ∀ i (h : i < xs.length),
      Apart R 16 8 (fun j => j = bl ∨ j = bv) m (.obj bv (16 * (i : Int))) xs[i]

/-- The node at `p` is a list node with the tag `tag` whose list owns its
array: the node's union holds the start of a talloc allocation, the list,
in another block than the node; the list holds the count of `xs`, the
array of `xs` (`ValsAt`) and no keys. -/
def OwnArr {α : Type} (R : Mem → Ptr → α → Prop) (tag : U32) (m : Mem) (p : Ptr)
    (xs : List α) : Prop :=
  ∃ bp op bl q, p = .obj bp op ∧ bp ≠ bl ∧ FieldIs m p 8 U32 tag ∧
    FieldIs m p 0 Ptr (.obj bl 0) ∧ TaBlk m bl ∧
    FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) ∧ xs.length < 2 ^ 31 ∧
    FieldIs m (.obj bl 0) 8 Ptr q ∧ FieldIs m (.obj bl 0) 16 Ptr .null ∧ ValsAt R m bp bl q xs

/-- What a call that adds an element to the list of the node at `p` does
to the memory: every block but the list's and its array's is kept, but
for its talloc parent where that was the array's block (the children of
an allocation that moves follow it); each block made that is live is a
talloc allocation. -/
def ListGrown (m m' : Mem) (p : Ptr) : Prop :=
  ∀ l q, FieldIs m p 0 Ptr l → FieldIs m l 8 Ptr q →
    m.blocks.size ≤ m'.blocks.size ∧
    (∀ i blk, parentOf l ≠ some i → parentOf q ≠ some i → m.blocks[i]? = some blk →
      ∃ blk', m'.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk ∧
        ((∀ j, parentOf q = some j → blk.parent ≠ some j) → blk' = blk)) ∧
    (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc)

/-- `r` is the address of element `i` of the list of the node at `p`. -/
def ElemAt (m : Mem) (p r : Ptr) (i : Nat) : Prop :=
  ∃ l q, FieldIs m p 0 Ptr l ∧ FieldIs m l 8 Ptr q ∧ (Ptr.add q 16 (i : Int)).run m = .ok (r, m)

theorem fieldIs_inj {α : Type} [CVal α] {m : Mem} {p : Ptr} {k : Int} {x y : α}
    (h1 : FieldIs m p k α x) (h2 : FieldIs m p k α y) : x = y := by
  obtain ⟨q1, a1, l1⟩ := h1
  obtain ⟨q2, a2, l2⟩ := h2
  rw [a1] at a2
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at a2
  subst a2
  rw [l1] at l2
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at l2
  exact l2

/-- A member reads the same from a block with the same bytes, liveness
and alignment. -/
theorem fieldIs_congr {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o k : Int} {v : α}
    {blk blk' : Block} (hb : m.blocks[b]? = some blk) (hb' : m'.blocks[b]? = some blk')
    (hd : blk'.data = blk.data) (hl : blk'.live = blk.live) (ha : blk'.align = blk.align)
    (h : FieldIs m (.obj b o) k α v) : FieldIs m' (.obj b o) k α v := by
  obtain ⟨blk0, hb0, h1, h2, h3, h4, h5⟩ := fieldIs_blk.mp h
  rw [hb] at hb0
  cases hb0
  exact fieldIs_blk.mpr ⟨blk', hb', by rw [hl]; exact h1, h2, by rw [hd]; exact h3,
    by rw [ha]; exact h4, by rw [hd]; exact h5⟩

/-- The two steps the C side reads a member with. -/
theorem FieldIs.runs {α : Type} [CVal α] {m : Mem} {b : Nat} {o k : Int} {v : α}
    (h : FieldIs m (.obj b o) k α v) :
    (Ptr.add (.obj b o) 1 k).run m = .ok (.obj b (o + k), m) ∧
      (Mem.load α (.obj b (o + k))).run m = .ok (v, m) := by
  obtain ⟨ha, hl⟩ := (fieldIs_obj_iff m b o k v).mp h
  refine ⟨?_, hl⟩
  rw [s_add ha]
  simp

theorem TaBlk.congr {m m' : Mem} {b : Nat} (h : TaBlk m b)
    (hb : ∀ blk, m.blocks[b]? = some blk → ∃ blk', m'.blocks[b]? = some blk' ∧
      blk'.live = blk.live ∧ blk'.kind = blk.kind ∧ blk'.readonly = blk.readonly ∧
      blk'.align = blk.align) : TaBlk m' b := by
  obtain ⟨blk, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', h0', e1, e2, e3, e4⟩ := hb blk h0
  exact ⟨blk', h0', by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3,
    by rw [e4]; exact h4⟩

/-! ## The C side -/

/-- `MP_TARRAY_GROW` on the array of elements of the list at `list_1`:
where the count is no less than the elements the allocation holds, the
array moves to an allocation of twice the count and two more. -/
def growC (loc : Ptr) (fuel : Nat) (list_1 : Ptr) : M PUnit :=
  forIn (Fuel.mk fuel) PUnit.unit fun _ _ => do
    forIn Once.mk PUnit.unit fun _ _ => do
      let t7 : I32 ← Mem.load I32 list_1
      have nextidx__2 : U64 := (SInt.toU 64 t7)
      let t8 : Ptr ← Ptr.add list_1 1 8
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : U64 ← Talloc.ta_get_size t9
      let t11 : U64 ← UInt.div t10 (16 : U64)
      if (decide (nextidx__2 ≥ t11)) then do
        forIn (Fuel.mk fuel) PUnit.unit fun _ _ => do
          forIn Once.mk PUnit.unit fun _ _ => do
            let t12 : Ptr ← Ptr.add list_1 1 8
            let t13 : Ptr ← Ptr.add list_1 1 8
            let t14 : Ptr ← Mem.load Ptr t13
            let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__2
            let t16 : U64 ← Talloc.ta_calc_array_size (16 : U64) t15
            let t17 : Ptr ← Talloc.ta_xrealloc_size list_1 t14 t16
            let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 loc
            Mem.store t12 t18
            pure (ForInStep.yield PUnit.unit)
          if !((0 : I32) != 0) then pure (ForInStep.done PUnit.unit)
          else pure (ForInStep.yield PUnit.unit)
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)
    if !((0 : I32) != 0) then pure (ForInStep.done PUnit.unit)
    else pure (ForInStep.yield PUnit.unit)

/-- The end of a function that adds an element: `cinit` makes the element
after the last, the count goes up by one, and the element's address is
the result. -/
def tailC (cinit : Nat → Ptr → I32 → Ptr → M Unit) (fuel : Nat) (dst_v list_1 : Ptr)
    (format_v : I32) : M Ptr := do
  let t19 : Ptr ← Ptr.add list_1 1 8
  let t20 : Ptr ← Mem.load Ptr t19
  let t21 : I32 ← Mem.load I32 list_1
  let t22 : Ptr ← Ptr.add t20 16 (SInt.toInt t21)
  cinit fuel t22 format_v dst_v
  let t23 : Ptr ← Ptr.add list_1 1 8
  let t24 : Ptr ← Mem.load Ptr t23
  let t25 : I32 ← Mem.load I32 list_1
  let t26 : I32 ← SInt.add t25 1
  Mem.store list_1 t26
  let t27 : Ptr ← Ptr.add t24 16 (SInt.toInt t25)
  return t27

/-- The C side of a function that adds an element to the list of the node
at `dst`: it reads the list, stops at an `assert` unless the node's tag
is `tag` and the list no NULL, grows the array of elements where it is
full (`growC`), has `cinit` make the new element under `dst`, counts it
and returns its address (`tailC`). The three strings and the line are the
`assert`'s, `loc` the place `talloc` records. -/
def addC (cinit : Nat → Ptr → I32 → Ptr → M Unit) (tag : I32) (s1 s2 : Ptr) (line : I32)
    (s3 loc : Ptr) (fuel : Nat) (dst : Ptr) (format : I32) : M Ptr := do
  let mut dst_v : Ptr := dst
  let mut format_v : I32 := format
  let t1 : Ptr ← Mem.load Ptr dst_v
  let mut list_1 : Ptr := t1
  let t2 : Ptr ← Ptr.add dst_v 1 8
  let t3 : U32 ← Mem.load U32 t2
  let mut t5 : Bool := false
  if (t3 == (SInt.toU 32 tag)) then
    let t4 : Ptr ← Mem.load Ptr dst_v
    t5 := (t4 != Ptr.null)
  let mut t6 : Unit := default
  if t5 then
    t6 := ()
  else
    Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3
    t6 := ()
  growC loc fuel list_1
  tailC cinit fuel dst_v list_1 format_v

/-! ## The C side, run from each step's equation -/

theorem run_liftM_ok {α : Type} {e : Except Err α} {a : α} (h : e = .ok a) (m : Mem) :
    (liftM e : M α).run m = .ok (a, m) := by
  subst h; rfl

/-- One pass of a C loop that has fuel left. -/
theorem fuel_succ {β : Type} (n : Nat) (b : β) (f : Unit → β → M (ForInStep β)) :
    forIn (Fuel.mk (n + 1)) b f = (f () b >>= fun r => match r with
      | .done b => pure b
      | .yield b => forIn (Fuel.mk n) b f) := rfl

theorem zero_ne_zero_i32 : ((0 : I32) != 0) = false := by decide

theorem udiv16 (sz : U64) : UInt.div sz (16 : U64) = .ok (UInt.ofNat 64 (sz.toNat / 16)) := by
  unfold UInt.div
  have : (16 : U64).toNat = 16 := rfl
  rw [this]
  rfl

theorem run_growC_keep {m : Mem} {l l8 q : Ptr} {num : I32} {loc : Ptr} {k : Nat} {sz : U64}
    (h1 : (Mem.load I32 l).run m = .ok (num, m))
    (h2 : (Ptr.add l 1 8).run m = .ok (l8, m))
    (h3 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h4 : (Talloc.ta_get_size q).run m = .ok (sz, m))
    (h5 : ¬ (SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / 16))) :
    (growC loc (k + 1) l).run m = .ok (PUnit.unit, m) := by
  unfold growC
  simp only [fuel_succ, once_forIn, StateT.run_bind, h1, h2, h3, h4, except_bind_ok,
    run_liftM_ok (udiv16 sz), h5, decide_false, Bool.false_eq_true, ite_false, StateT.run_pure,
    except_pure, zero_ne_zero_i32, Bool.not_false, ite_true]

theorem run_growC_move {m m' m'' : Mem} {l l8 q q' : Ptr} {num : I32} {loc : Ptr} {k : Nat}
    {sz n1 n2 : U64}
    (h1 : (Mem.load I32 l).run m = .ok (num, m))
    (h2 : (Ptr.add l 1 8).run m = .ok (l8, m))
    (h3 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h4 : (Talloc.ta_get_size q).run m = .ok (sz, m))
    (h5 : SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / 16))
    (h6 : (Talloc.ta_calc_prealloc_elems (SInt.toU 64 num)).run m = .ok (n1, m))
    (h7 : (Talloc.ta_calc_array_size 16 n1).run m = .ok (n2, m))
    (h8 : (Talloc.ta_realloc_size l q n2).run m = .ok (q', m'))
    (h9 : (Talloc.ta_dbg_set_loc q' loc).run m' = .ok (q', m'))
    (h10 : (Mem.store l8 q').run m' = .ok ((), m'')) :
    (growC loc (k + 1) l).run m = .ok (PUnit.unit, m'') := by
  unfold growC
  simp only [fuel_succ, once_forIn, StateT.run_bind, h1, h2, h3, h4, except_bind_ok,
    run_liftM_ok (udiv16 sz), h5, decide_true, ite_true, StateT.run_pure,
    except_pure, zero_ne_zero_i32, Bool.not_false, h6, h7, ta_xrealloc_eq, h8, h9, h10]

theorem run_tailC {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m m2 m3 : Mem} {dst l l8 q e : Ptr}
    {num num' format : I32} {fuel : Nat}
    (h1 : (Ptr.add l 1 8).run m = .ok (l8, m))
    (h2 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h3 : (Mem.load I32 l).run m = .ok (num, m))
    (h4 : (Ptr.add q 16 (SInt.toInt num)).run m = .ok (e, m))
    (h5 : (cinit fuel e format dst).run m = .ok ((), m2))
    (h6 : (Ptr.add l 1 8).run m2 = .ok (l8, m2))
    (h7 : (Mem.load Ptr l8).run m2 = .ok (q, m2))
    (h8 : (Mem.load I32 l).run m2 = .ok (num, m2))
    (h9 : SInt.add num 1 = .ok num')
    (h10 : (Mem.store l num').run m2 = .ok ((), m3))
    (h11 : (Ptr.add q 16 (SInt.toInt num)).run m3 = .ok (e, m3)) :
    (tailC cinit fuel dst l format).run m = .ok (e, m3) := by
  unfold tailC
  simp only [StateT.run_bind, h1, h2, h3, h4, h5, h6, h7, h8, run_liftM_ok h9, h10, h11,
    except_bind_ok, StateT.run_pure, except_pure]

theorem run_tailC_err {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem} {dst l l8 q e : Ptr}
    {num format : I32} {fuel : Nat} {err : Err}
    (h1 : (Ptr.add l 1 8).run m = .ok (l8, m))
    (h2 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h3 : (Mem.load I32 l).run m = .ok (num, m))
    (h4 : (Ptr.add q 16 (SInt.toInt num)).run m = .ok (e, m))
    (h5 : (cinit fuel e format dst).run m = .error err) :
    (tailC cinit fuel dst l format).run m = .error err := by
  unfold tailC
  simp only [StateT.run_bind, h1, h2, h3, h4, h5, except_bind_ok, except_bind_error]

theorem run_addC {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem} {dst d8 l s1 s2 s3 loc : Ptr}
    {tag line format : I32} {fuel : Nat}
    (h1 : (Mem.load Ptr dst).run m = .ok (l, m))
    (h2 : (Ptr.add dst 1 8).run m = .ok (d8, m))
    (h3 : (Mem.load U32 d8).run m = .ok (SInt.toU 32 tag, m)) (hl : l ≠ .null) :
    (addC cinit tag s1 s2 line s3 loc fuel dst format).run m =
      ((growC loc fuel l).run m >>= fun p => (tailC cinit fuel dst l format).run p.2) := by
  unfold addC
  simp only [StateT.run_bind, h1, h2, h3, except_bind_ok, beq_self_eq_true, ite_true, bne_iff_ne,
    ne_eq, hl, not_false_eq_true, decide_true, StateT.run_pure, except_pure]

theorem run_addC_reject {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem}
    {dst d8 l s1 s2 s3 loc : Ptr} {tag line format : I32} {fuel : Nat} {t : U32} {err : Err}
    (h1 : (Mem.load Ptr dst).run m = .ok (l, m))
    (h2 : (Ptr.add dst 1 8).run m = .ok (d8, m))
    (h3 : (Mem.load U32 d8).run m = .ok (t, m)) (ht : t ≠ SInt.toU 32 tag ∨ l = .null)
    (hf : (Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3).run m = .error err) :
    (addC cinit tag s1 s2 line s3 loc fuel dst format).run m = .error err := by
  unfold addC
  rcases ht with ht | rfl
  · simp only [StateT.run_bind, h1, h2, h3, except_bind_ok, beq_iff_eq, ht, ite_false,
      Bool.false_eq_true, StateT.run_pure, except_pure, hf, except_bind_error]
  · by_cases ht : t = SInt.toU 32 tag
    · simp only [StateT.run_bind, h1, h2, h3, except_bind_ok, beq_iff_eq, ht, ite_true,
        bne_self_eq_false, Bool.false_eq_true, ite_false, StateT.run_pure, except_pure, hf,
        except_bind_error]
    · simp only [StateT.run_bind, h1, h2, h3, except_bind_ok, beq_iff_eq, ht, ite_false,
        Bool.false_eq_true, StateT.run_pure, except_pure, hf, except_bind_error]

/-! ## After the array grew -/

/-- The memory `m1` after `growC` ran from `m` on the list in block `bl`
of a node in block `bp`, whose array was at `q`: the list's array is now
the block `bv1`, with room for one more element. -/
structure Mid {α : Type} (R : Mem → Ptr → α → Prop) (m m1 : Mem) (bp bl : Nat) (q : Ptr)
    (xs : List α) (bv1 : Nat) : Prop where
  size_le : m.blocks.size ≤ m1.blocks.size
  kept : ∀ i blk, i ≠ bl → parentOf q ≠ some i → m.blocks[i]? = some blk →
    ∃ blk', m1.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk ∧
      ((∀ j, parentOf q = some j → blk.parent ≠ some j) → blk' = blk)
  fresh : ∀ i blk, m.blocks.size ≤ i → m1.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc
  list : TaBlk m1 bl
  num : FieldIs m1 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length)
  vals : FieldIs m1 (.obj bl 0) 8 Ptr (.obj bv1 0)
  keys : FieldIs m1 (.obj bl 0) 16 Ptr .null
  nebl : bv1 ≠ bl
  nebp : bv1 ≠ bp
  blk : TaBlk m1 bv1
  room : 16 * (xs.length + 1) ≤ (blockOf m1 bv1).data.size
  old : bv1 < m.blocks.size → parentOf q = some bv1
  elems : ∀ i (h : i < xs.length),
    Apart R 16 8 (fun j => j = bl ∨ j = bv1) m1 (.obj bv1 (16 * (i : Int))) xs[i]

/-- The array had room: nothing moved. -/
theorem mid_keep {α : Type} {R : Mem → Ptr → α → Prop} {m : Mem} {bp bl bv : Nat} {xs : List α}
    (hbl : TaBlk m bl) (hnum : FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length))
    (hvals : FieldIs m (.obj bl 0) 8 Ptr (.obj bv 0)) (hkeys : FieldIs m (.obj bl 0) 16 Ptr .null)
    (h1 : bv ≠ bl) (h2 : bv ≠ bp) (h3 : TaBlk m bv)
    (h4 : 16 * (xs.length + 1) ≤ (blockOf m bv).data.size)
    (h5 : ∀ i (h : i < xs.length),
      Apart R 16 8 (fun j => j = bl ∨ j = bv) m (.obj bv (16 * (i : Int))) xs[i]) :
    Mid R m m bp bl (.obj bv 0) xs bv :=
  { size_le := Nat.le_refl _
    kept := fun i blk _ _ hb => ⟨blk, hb, rfl, fun _ => rfl⟩
    fresh := fun i blk hi hb _ => absurd (Array.getElem?_eq_some_iff.mp hb).1 (by omega)
    list := hbl, num := hnum, vals := hvals, keys := hkeys, nebl := h1, nebp := h2, blk := h3
    room := h4, old := fun _ => rfl, elems := h5 }

/-- The array moved to a block `nb` pushed on a memory `M` that keeps the
caller's blocks, and the list's pointer to it was stored: what `M` must
say for `Mid` to hold after the store. -/
theorem mid_store {α : Type} {R : Mem → Ptr → α → Prop} {m M : Mem} {bp bl : Nat} {q : Ptr}
    {xs : List α} {nb : Block}
    (hbl : TaBlk m bl) (hnum : FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length))
    (hkeys : FieldIs m (.obj bl 0) 16 Ptr .null) (hbp : bp < m.blocks.size)
    (hsz : M.blocks.size = m.blocks.size + 1)
    (hkept : ∀ i blk, parentOf q ≠ some i → m.blocks[i]? = some blk →
      ∃ blk', M.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk ∧
        ((∀ j, parentOf q = some j → blk.parent ≠ some j) → blk' = blk))
    (hqbl : parentOf q ≠ some bl)
    (hnb : M.blocks[m.blocks.size]? = some nb) (hl : nb.live = true) (hk : nb.kind = .talloc)
    (hro : nb.readonly = false) (hal : nb.align % 8 = 0)
    (hroom : 16 * (xs.length + 1) ≤ nb.data.size)
    (hbytes : ∀ i (h : i < xs.length), ∃ bv old, q = .obj bv 0 ∧ m.blocks[bv]? = some old ∧
      16 * xs.length ≤ old.data.size ∧
      (∀ k, k < 16 → nb.data[16 * i + k]? = old.data[16 * i + k]?) ∧
      Apart R 16 8 (fun j => j = bl ∨ j = bv) m (.obj bv (16 * (i : Int))) xs[i]) :
    Mid R m (wr M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0))) bp bl q xs m.blocks.size := by
  obtain ⟨lblk, hlb, hll, hlk, hlro, hlal⟩ := hbl
  have hbl_lt : bl < m.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  obtain ⟨lblk', hlb', hle, -⟩ := hkept bl lblk hqbl hlb
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := block_but_parent hle
  have hnumM : FieldIs M (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    fieldIs_congr hlb hlb' e1 e2 e4 hnum
  have hkeysM : FieldIs M (.obj bl 0) 16 Ptr .null := fieldIs_congr hlb hlb' e1 e2 e4 hkeys
  obtain ⟨kb, hkb, -, -, hk3, -, -⟩ := fieldIs_blk.mp hkeys
  rw [hlb] at hkb
  cases hkb
  have hsz24 : (0 : Int) + 24 ≤ lblk'.data.size := by
    rw [e1]; simp only [CVal.size] at hk3; omega
  have hacc : AccessOk M bl 0 24 8 true := by
    unfold AccessOk
    rw [hlb']
    exact ⟨by rw [e2]; exact hll, le_refl _, hsz24, fun _ => by rw [e3]; exact hlro,
      .inr ⟨rfl, by rw [e4]; exact hlal⟩⟩
  have hget : ∀ i, i ≠ bl → (wr M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[i]? =
      M.blocks[i]? := by
    intro i hi
    rw [wr_getElem?, if_neg (by omega)]
  have hgetl : (wr M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[bl]? =
      some { lblk' with data := write lblk'.data 8 (CVal.encode (Ptr.obj m.blocks.size 0)) } := by
    rw [wr_getElem?, if_pos ⟨by decide, rfl⟩, hlb']
    rfl
  refine
    { size_le := by simp only [wr_size]; omega
      kept := fun i blk hi hq hb => ?_
      fresh := fun i blk hi hb hlive => ?_
      list := ⟨_, hgetl, by simp only; rw [e2]; exact hll, by simp only; rw [e5]; exact hlk,
        by simp only; rw [e3]; exact hlro, by simp only; rw [e4]; exact hlal⟩
      num := fieldIs_wr_apart hnumM (.inr (.inl (by simp [CVal.size])))
      vals := fieldIs_wr_encode (n := 24) (al := 8) hacc rfl (by omega) (by omega)
        (by simp [CVal.size]) (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
        (by simp [CVal.encode, CVal.size]) (Equiv.Loop.decode_encode_obj _ _)
      keys := fieldIs_wr_apart hkeysM (.inr (.inr (by simp [CVal.encode])))
      nebl := by omega
      nebp := by omega
      blk := ⟨nb, by rw [hget _ (by omega)]; exact hnb, hl, hk, hro, hal⟩
      room := by rw [blockOf_eq (by rw [hget _ (by omega)]; exact hnb)]; exact hroom
      old := fun h => absurd h (Nat.lt_irrefl _)
      elems := fun i hi => ?_ }
  · rw [hget i hi]
    exact hkept i blk hq hb
  · rw [hget i (by omega)] at hb
    have hi' : i = m.blocks.size := by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega
    subst hi'
    rw [hnb] at hb
    cases hb
    exact hk
  · obtain ⟨bv, old, rfl, hob, hosz, hby, hap⟩ := hbytes i hi
    have hbvl : bv < m.blocks.size := (Array.getElem?_eq_some_iff.mp hob).1
    have hbvbl : bv ≠ bl := fun e => hqbl (by rw [e]; rfl)
    refine hap.move (fun j blk hj hb => ?_) ?_ (fun j hj hY => ?_)
    · have hjbl : j ≠ bl := fun e => hj (.inl e)
      have hjbv : j ≠ bv := fun e => hj (.inr e)
      rw [hget j hjbl]
      obtain ⟨blk', h1, h2, -⟩ := hkept j blk (by simp [parentOf]; omega) hb
      exact ⟨blk', h1, h2⟩
    · refine ⟨bv, 16 * (i : Int), old, m.blocks.size, 16 * (i : Int), nb, rfl, hob, by omega,
        by omega, rfl, by rw [hget _ (by omega)]; exact hnb, hl, by omega, by omega, by omega, hal,
        fun k hk => ?_⟩
      have e : (16 * (i : Int)).toNat = 16 * i := by omega
      rw [e]
      exact hby k hk
    · rcases hY with rfl | rfl
      · exact .inl rfl
      · exact absurd hj (Nat.lt_irrefl _)

/-! ## The sizes the C side computes -/

theorem toInt_ofInt32 (n : Nat) (h : n < 2 ^ 31) : (SInt.ofInt 32 (n : Int)).toInt = n :=
  bv_toInt_small n (by omega) (by omega)

theorem toU64_ofInt32 (n : Nat) (h : n < 2 ^ 31) :
    SInt.toU 64 (SInt.ofInt 32 (n : Int)) = UInt.ofNat 64 n := by
  unfold SInt.toU
  rw [toInt_ofInt32 n h]
  simp [UInt.ofInt, UInt.ofNat, BitVec.ofInt_natCast]

theorem toNat_ofNat64 (n : Nat) : (UInt.ofNat 64 n).toNat = n % 2 ^ 64 := by
  simp [UInt.toNat, UInt.ofNat]

theorem run_prealloc (n : Nat) (h : n < 2 ^ 21) (m : Mem) :
    (Talloc.ta_calc_prealloc_elems (UInt.ofNat 64 n)).run m =
      .ok ((UInt.ofNat 64 n + 1) * 2, m) := by
  unfold Talloc.ta_calc_prealloc_elems
  rw [if_neg (by rw [toNat_ofNat64]; omega)]
  rfl

theorem grow_size (n : Nat) (h : n < 2 ^ 21) :
    ((16 : U64) * ((UInt.ofNat 64 n + 1) * 2)).toNat = 32 * (n + 1) := by
  show (BitVec.ofNat 64 16 * ((BitVec.ofNat 64 n + BitVec.ofNat 64 1) * BitVec.ofNat 64 2)).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem prealloc_size (n : Nat) (h : n < 2 ^ 21) :
    ((UInt.ofNat 64 n + 1) * 2 : U64).toNat = 2 * (n + 1) := by
  show ((BitVec.ofNat 64 n + BitVec.ofNat 64 1) * BitVec.ofNat 64 2).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem run_array_size (n : Nat) (h : n < 2 ^ 21) (m : Mem) :
    (Talloc.ta_calc_array_size 16 ((UInt.ofNat 64 n + 1) * 2)).run m =
      .ok ((16 : U64) * ((UInt.ofNat 64 n + 1) * 2), m) := by
  unfold Talloc.ta_calc_array_size
  have h16 : (16 : U64).toNat = 16 := rfl
  simp only [h16, prealloc_size n h]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

/-! ## The array grows -/

theorem reparent_but_parent (b n : Nat) (blk : Block) :
    { reparent b n blk with parent := blk.parent } = blk := by
  unfold reparent
  split <;> rfl

theorem reparent_other (b n : Nat) (blk : Block) (h : blk.parent ≠ some b) :
    reparent b n blk = blk := by
  unfold reparent
  rw [if_neg (by simpa using h)]

/-- `growC` on the list of an owned array with fewer than `addBound`
elements returns, and leaves the list with room for one more (`Mid`). -/
theorem grow_run {α : Type} {R : Mem → Ptr → α → Prop} {m : Mem} {bp bl : Nat} {q : Ptr}
    {xs : List α} (loc : Ptr) (hbp : bp < m.blocks.size) (hbl : TaBlk m bl)
    (hnum : FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length))
    (hvals : FieldIs m (.obj bl 0) 8 Ptr q) (hkeys : FieldIs m (.obj bl 0) 16 Ptr .null)
    (hv : ValsAt R m bp bl q xs) (hroom : xs.length < addBound) :
    ∃ m1 bv1, Mid R m m1 bp bl q xs bv1 ∧
      ∀ k, (growC loc (k + 1) (.obj bl 0)).run m = .ok (PUnit.unit, m1) := by
  have hlen : xs.length < 2 ^ 21 := by unfold addBound at hroom; omega
  have hlen1 : xs.length + 1 < 2 ^ 21 := by unfold addBound at hroom; omega
  have r1 : (Mem.load I32 (.obj bl 0)).run m = .ok (SInt.ofInt 32 xs.length, m) := by
    have := (FieldIs.runs hnum).2; rwa [Int.zero_add] at this
  have r2 : (Ptr.add (.obj bl 0) 1 8).run m = .ok (.obj bl 8, m) := by
    have := (FieldIs.runs hvals).1; rwa [Int.zero_add] at this
  have r3 : (Mem.load Ptr (.obj bl 8)).run m = .ok (q, m) := by
    have := (FieldIs.runs hvals).2; rwa [Int.zero_add] at this
  have hnumU := toU64_ofInt32 xs.length (by omega)
  have r6 := run_prealloc xs.length hlen m
  have r7 := run_array_size xs.length hlen m
  have hS := grow_size xs.length hlen
  have hS' : ((16 : U64) * ((UInt.ofNat 64 xs.length + 1) * 2)).bv.toNat = 32 * (xs.length + 1) := hS
  obtain ⟨lblk, hlb, hll, hlk, hlro, hlal⟩ := id hbl
  have hbl_lt : bl < m.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  obtain ⟨kb, hkb, -, -, hk3, -, -⟩ := fieldIs_blk.mp hkeys
  rw [hlb] at hkb
  cases hkb
  simp only [CVal.size] at hk3
  have hPtr : CVal.noBytes (Ptr.obj m.blocks.size 0) = none := rfl
  have hesz : (CVal.encode (Ptr.obj m.blocks.size 0)).size = 8 := by simp [CVal.encode]
  rcases hv with ⟨rfl, rfl⟩ | ⟨bv, rfl, hvl, hvp, hvb, hvsz, hve⟩
  · -- no array yet
    have r4 : (Talloc.ta_get_size .null).run m = .ok (0, m) := run_ta_get_size_null m
    have r5 : SInt.toU 64 (SInt.ofInt 32 (([] : List α).length : Int)) ≥
        UInt.ofNat 64 ((0 : U64).toNat / 16) := by
      rw [hnumU]
      show (UInt.ofNat 64 ((0 : U64).toNat / 16)).toNat ≤ _
      have : (0 : U64).toNat = 0 := rfl
      rw [this, toNat_ofNat64]
      omega
    have hpar : TallocParent m (.obj bl 0) := .inr ⟨bl, lblk, rfl, hlb, hll, hlk⟩
    have r8 := s_ta_realloc_null hpar ((16 : U64) * ((UInt.ofNat 64 ([] : List α).length + 1) * 2))
      (by rw [hS']; omega) (by rw [hS']; simp [Mem.allocLimit])
    rw [hS'] at r8
    obtain ⟨nbk, hnbk⟩ : ∃ nbk : Block, nbk =
        { data := Array.replicate (32 * (([] : List α).length + 1)) .undef, align := 16,
          kind := .talloc, parent := parentOf (Ptr.obj bl 0) } := ⟨_, rfl⟩
    rw [← hnbk] at r8
    obtain ⟨M, hM⟩ : ∃ M : Mem, M = { m with blocks := m.blocks.push nbk } := ⟨_, rfl⟩
    rw [← hM] at r8
    have hMnew : M.blocks[m.blocks.size]? = some nbk := by
      rw [hM]; exact push_get_new m _
    have hMold : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]? := by
      intro i hi; rw [hM]; exact push_get_lt m _ hi
    have r9 : (Talloc.ta_dbg_set_loc (.obj m.blocks.size 0) loc).run M =
        .ok (.obj m.blocks.size 0, M) :=
      s_ta_dbg_set_loc (by unfold TallocOk; rw [hMnew, hnbk]; exact ⟨rfl, rfl⟩) loc
    have hacc : AccessOk M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0)).size (CVal.align Ptr)
        true := by
      unfold AccessOk
      rw [hMold bl hbl_lt, hlb, hesz]
      exact ⟨hll, by omega, by omega, fun _ => hlro, .inr ⟨rfl, hlal⟩⟩
    have r10 : (Mem.store (.obj bl 8) (Ptr.obj m.blocks.size 0)).run M =
        .ok ((), wr M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0))) := by
      rw [run_store_if M bl 8 _ hPtr, if_pos hacc]
    refine ⟨_, m.blocks.size, ?_,
      fun k => run_growC_move r1 r2 r3 r4 r5 (by rw [hnumU]; exact r6) r7 r8 r9 r10⟩
    refine mid_store hbl hnum hkeys hbp (by rw [hM]; simp) (fun i blk _ hb => ?_) (by simp [parentOf])
        hMnew (by rw [hnbk]) (by rw [hnbk]) (by rw [hnbk]) (by rw [hnbk]; simp) (by rw [hnbk]; simp)
        (fun i hi => absurd hi (by simp))
    exact ⟨blk, by rw [hMold i (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl, fun _ => rfl⟩
  · obtain ⟨old, hob, hol, hok, horo, hoal⟩ := id hvb
    have hbv_lt : bv < m.blocks.size := (Array.getElem?_eq_some_iff.mp hob).1
    have hta : TallocOk m bv := by unfold TallocOk; rw [hob]; exact ⟨hol, hok⟩
    have r4 := s_ta_get_size hta
    rw [blockOf_eq hob] at r4 hvsz
    by_cases r5 : SInt.toU 64 (SInt.ofInt 32 (xs.length : Int)) ≥
        UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 16)
    · have r5' : (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 16)).toNat ≤
          (UInt.ofNat 64 xs.length).toNat := by rw [← hnumU]; exact r5
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64] at r5'
      have r8 := s_ta_realloc_obj (ctx := .obj bl 0) hta
        ((16 : U64) * ((UInt.ofNat 64 xs.length + 1) * 2))
        (by rw [hS']; omega) (by rw [hS']; simp [Mem.allocLimit]; omega)
        (by rw [hS', blockOf_eq hob]; omega)
      rw [hS', blockOf_eq hob] at r8
      obtain ⟨M, hM⟩ : ∃ M : Mem, M =
          { m with blocks := regrown m.blocks bv old (32 * (xs.length + 1)) } := ⟨_, rfl⟩
      rw [← hM] at r8
      have hMget : ∀ i, M.blocks[i]? =
          if i = m.blocks.size then some (reparent bv m.blocks.size (moved old (32 * (xs.length + 1))))
          else if bv = i then (m.blocks[i]?).map (fun blk => kill (reparent bv m.blocks.size blk))
          else (m.blocks[i]?).map (reparent bv m.blocks.size) := by
        intro i; rw [hM]; exact regrown_getElem? _ _ _ _ _
      have hMnew : M.blocks[m.blocks.size]? =
          some (reparent bv m.blocks.size (moved old (32 * (xs.length + 1)))) := by
        rw [hMget, if_pos rfl]
      have r9 : (Talloc.ta_dbg_set_loc (.obj m.blocks.size 0) loc).run M =
          .ok (.obj m.blocks.size 0, M) :=
        s_ta_dbg_set_loc (by
          unfold TallocOk; rw [hMnew]
          exact ⟨by rw [reparent_live, moved_live], by rw [reparent_kind, moved_kind]⟩) loc
      have hMl : M.blocks[bl]? = some (reparent bv m.blocks.size lblk) := by
        rw [hMget, if_neg (by omega), if_neg hvl, hlb]; rfl
      have hacc : AccessOk M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0)).size (CVal.align Ptr)
          true := by
        unfold AccessOk
        rw [hMl, hesz]
        exact ⟨by rw [reparent_live]; exact hll, by omega, by rw [reparent_data]; omega,
          fun _ => by rw [reparent_readonly]; exact hlro,
          .inr ⟨rfl, by rw [reparent_align]; exact hlal⟩⟩
      have r10 : (Mem.store (.obj bl 8) (Ptr.obj m.blocks.size 0)).run M =
          .ok ((), wr M bl 8 (CVal.encode (Ptr.obj m.blocks.size 0))) := by
        rw [run_store_if M bl 8 _ hPtr, if_pos hacc]
      refine ⟨_, m.blocks.size, ?_,
        fun k => run_growC_move r1 r2 r3 r4 r5 (by rw [hnumU]; exact r6) r7 r8 r9 r10⟩
      refine mid_store hbl hnum hkeys hbp (by rw [hM]; simp [regrown_size])
          (fun i blk hq hb => ?_) (by simp [parentOf]; omega) hMnew
          (by rw [reparent_live, moved_live]) (by rw [reparent_kind, moved_kind])
          (by rw [reparent_readonly, moved_readonly]) (by rw [reparent_align, moved_align])
          (by rw [reparent_data, moved_size]; omega) (fun i hi => ?_)
      · have hi : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
        have hib : bv ≠ i := fun e => hq (by rw [e]; rfl)
        refine ⟨reparent bv m.blocks.size blk, ?_, reparent_but_parent _ _ _, fun hj => ?_⟩
        · rw [hMget, if_neg (by omega), if_neg hib, hb]; rfl
        · exact reparent_other _ _ _ (hj bv rfl)
      · refine ⟨bv, old, rfl, hob, hvsz, fun k hk => ?_, hve i hi⟩
        rw [reparent_data]
        simp only [moved]
        rw [Loop.write_get]
        simp only [Array.size_extract, Array.size_replicate]
        rw [if_pos (by omega), Array.getElem?_extract, if_pos (by omega)]
        simp
    · have r5' : ¬ (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 16)).toNat ≤
          (UInt.ofNat 64 xs.length).toNat := by rw [← hnumU]; exact r5
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64] at r5'
      exact ⟨m, bv, mid_keep hbl hnum hvals hkeys hvl hvp hvb (by rw [blockOf_eq hob]; omega) hve,
        fun k => run_growC_keep r1 r2 r3 r4 r5⟩

/-! ## The new element is made and counted -/

/-- What two blocks that differ in their bytes alone share. -/
theorem block_but_data {blk blk' : Block} {d : Array MByte} (e : { blk' with data := d } = blk) :
    blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
      blk'.kind = blk.kind ∧ blk'.parent = blk.parent ∧ blk'.dtor = blk.dtor := by
  rw [← e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A block of the memory a callee was given, after it wrote one region. -/
theorem grownIn_block {m m' : Mem} {ctx : Ptr} {bv : Nat} {o' : Int} {n b : Nat} {blk : Block}
    (hg : GrownIn m m' ctx [(.obj bv o', n)]) (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size ∧
      ∀ j : Nat, (b ≠ bv ∨ (j : Int) + 1 ≤ o' ∨ o' + n ≤ j) → blk'.data[j]? = blk.data[j]? := by
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', h1, h2, h3, h4⟩ := hg.2.1 b hlt
  rw [heq] at h2 h3 h4
  refine ⟨blk', h1, h2, h3, fun j hj => h4 j (fun r hr => ?_)⟩
  simp only [List.mem_singleton] at hr
  subst hr
  show b ≠ bv ∨ (j : Int) + ((1 : Nat) : Int) ≤ o' ∨ o' + (n : Int) ≤ (j : Int)
  omega

/-- A block other than the one a callee wrote in is as it was. -/
theorem grownIn_other {m m' : Mem} {ctx : Ptr} {bv : Nat} {o' : Int} {n b : Nat} {blk : Block}
    (hg : GrownIn m m' ctx [(.obj bv o', n)]) (hb : m.blocks[b]? = some blk) (hne : b ≠ bv) :
    m'.blocks[b]? = some blk := by
  obtain ⟨blk', h1, h2, h3, h4⟩ := grownIn_block hg hb
  have hd : blk'.data = blk.data := Array.ext_getElem? (fun j => h4 j (.inl hne))
  rw [h1, ← h2, ← hd]

/-- A member reads the same in a memory with the same block. -/
theorem fieldIs_block {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o k : Int} {v : α}
    (hb : ∀ blk, m.blocks[b]? = some blk → m'.blocks[b]? = some blk)
    (h : FieldIs m (.obj b o) k α v) : FieldIs m' (.obj b o) k α v := by
  obtain ⟨blk, hblk, -⟩ := fieldIs_blk.mp h
  exact fieldIs_congr hblk (hb blk hblk) rfl rfl rfl h

/-- The node, after its list's array grew: it still owns it. -/
theorem Mid.own {α : Type} {R : Mem → Ptr → α → Prop} {m m1 : Mem} {bp bl : Nat} {op : Int}
    {q : Ptr} {xs : List α} {bv1 : Nat} {tag : U32} (h : Mid R m m1 bp bl q xs bv1)
    (hne : bp ≠ bl) (hq : parentOf q ≠ some bp) (htag : FieldIs m (.obj bp op) 8 U32 tag)
    (hlist : FieldIs m (.obj bp op) 0 Ptr (.obj bl 0)) (hlen : xs.length < 2 ^ 31) :
    OwnArr R tag m1 (.obj bp op) xs := by
  obtain ⟨pb, hpb, -⟩ := fieldIs_blk.mp htag
  obtain ⟨pb', hpb', e, -⟩ := h.kept bp pb hne hq hpb
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := block_but_parent e
  exact ⟨bp, op, bl, .obj bv1 0, rfl, hne, fieldIs_congr hpb hpb' e1 e2 e4 htag,
    fieldIs_congr hpb hpb' e1 e2 e4 hlist, h.list, h.num, hlen, h.vals, h.keys,
    .inr ⟨bv1, rfl, h.nebl, h.nebp, h.blk, by have := h.room; omega, h.elems⟩⟩

/-- The static objects are as they were after the array grew: none is a
talloc allocation or has a parent. -/
theorem Mid.statics {α : Type} {R : Mem → Ptr → α → Prop} {m m1 : Mem} {bp bl : Nat}
    {q : Ptr} {xs : List α} {bv1 : Nat} {init : M Unit} (h : Mid R m m1 bp bl q xs bv1)
    (hk : Keeps init) (hs : StaticsReady init m) (hbl : TaBlk m bl)
    (hq : ∀ bv, parentOf q = some bv → TaBlk m bv) : StaticsReady init m1 := by
  obtain ⟨m0, h0, hsz, hx⟩ := hs
  have hp := plain_init hk h0
  refine ⟨m0, h0, by have := h.size_le; omega, fun i hi => ?_⟩
  have hi := hx i hi
  have hstat : ∀ j, TaBlk m j → j ≠ i := by
    rintro j ⟨blk, hb, -, hkind, -⟩ rfl
    rw [hi] at hb
    cases hb
    rw [(hp j ‹_›).1] at hkind
    cases hkind
  obtain ⟨blk', h1, -, h2⟩ := h.kept i _ (fun e => hstat bl hbl e.symm)
    (fun e => hstat i (hq i e) rfl) hi
  rw [h1, h2 (fun j _ => by rw [(hp i ‹_›).2]; exact fun e => by cases e)]

/-- The memory after the new element was made in `m2` and the count
stored: what the C side's last steps read, and the node with one more
element. -/
theorem tail_done {α : Type} {R : Mem → Ptr → α → Prop} {m m1 m2 : Mem} {bp bl : Nat} {op : Int}
    {q ctx : Ptr} {xs : List α} {bv1 : Nat} {y : α} {tag : U32}
    (hmid : Mid R m m1 bp bl q xs bv1) (hne : bp ≠ bl)
    (htag : FieldIs m1 (.obj bp op) 8 U32 tag) (hlist : FieldIs m1 (.obj bp op) 0 Ptr (.obj bl 0))
    (hlen : xs.length + 1 < 2 ^ 31)
    (hg : GrownIn m1 m2 ctx [(.obj bv1 (16 * (xs.length : Int)), 16)])
    (hap : Apart R 16 8 (fun j => j < m1.blocks.size) m2 (.obj bv1 (16 * (xs.length : Int))) y) :
    ∃ m3, (Mem.store (.obj bl 0) (SInt.ofInt 32 ((xs.length : Int) + 1))).run m2 = .ok ((), m3) ∧
      (Mem.load I32 (.obj bl 0)).run m2 = .ok (SInt.ofInt 32 xs.length, m2) ∧
      (Ptr.add (.obj bl 0) 1 8).run m2 = .ok (.obj bl 8, m2) ∧
      (Mem.load Ptr (.obj bl 8)).run m2 = .ok (.obj bv1 0, m2) ∧
      (Ptr.add (.obj bv1 0) 16 (xs.length : Int)).run m3 =
        .ok (.obj bv1 (16 * (xs.length : Int)), m3) ∧
      OwnArr R tag m3 (.obj bp op) (xs ++ [y]) ∧
      FieldIs m3 (.obj bp op) 0 Ptr (.obj bl 0) ∧ FieldIs m3 (.obj bl 0) 8 Ptr (.obj bv1 0) ∧
      TaBlk m3 bv1 ∧ m1.blocks.size ≤ m3.blocks.size ∧
      (∀ i blk, i ≠ bl → i ≠ bv1 → m1.blocks[i]? = some blk → m3.blocks[i]? = some blk) ∧
      (∀ i blk, m1.blocks.size ≤ i → m3.blocks[i]? = some blk → blk.live = true →
        blk.kind = .talloc) := by
  obtain ⟨lb, hlb, hll, hlk, hlro, hlal⟩ := hmid.list
  obtain ⟨vb, hvb, hvl, hvk, hvro, hval⟩ := hmid.blk
  have hroom := hmid.room
  rw [blockOf_eq hvb] at hroom
  have hbl1 : bl < m1.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  have hbv1 : bv1 < m1.blocks.size := (Array.getElem?_eq_some_iff.mp hvb).1
  have hnebl := hmid.nebl
  have hnebp := hmid.nebp
  -- the list's block and the node's are as they were
  have hlb2 : m2.blocks[bl]? = some lb := grownIn_other hg hlb (fun e => hnebl e.symm)
  have hoth : ∀ i blk, i ≠ bv1 → m1.blocks[i]? = some blk → m2.blocks[i]? = some blk :=
    fun i blk hi hb => grownIn_other hg hb hi
  have hnum2 : FieldIs m2 (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) :=
    fieldIs_block (fun blk hb => hoth bl blk (fun e => hnebl e.symm) hb) hmid.num
  have hvals2 : FieldIs m2 (.obj bl 0) 8 Ptr (.obj bv1 0) :=
    fieldIs_block (fun blk hb => hoth bl blk (fun e => hnebl e.symm) hb) hmid.vals
  have hkeys2 : FieldIs m2 (.obj bl 0) 16 Ptr .null :=
    fieldIs_block (fun blk hb => hoth bl blk (fun e => hnebl e.symm) hb) hmid.keys
  -- the array's block keeps all but the new element's bytes
  obtain ⟨vb2, hvb2, hve, hvsz, hvby⟩ := grownIn_block hg hvb
  obtain ⟨v1, v2, v3, v4, v5, -⟩ := block_but_data hve
  obtain ⟨kb, hkb, -, -, hk3, -, -⟩ := fieldIs_blk.mp hkeys2
  rw [hlb2] at hkb
  cases hkb
  simp only [CVal.size] at hk3
  have hI32 : CVal.noBytes (SInt.ofInt 32 ((xs.length : Int) + 1)) = none := rfl
  have hesz : (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))).size = 4 :=
    Equiv.Loop.size_encode_sint _
  have hacc : AccessOk m2 bl 0 24 8 true := by
    unfold AccessOk
    rw [hlb2]
    exact ⟨hll, le_refl _, by omega, fun _ => hlro, .inr ⟨rfl, hlal⟩⟩
  have hacc4 : AccessOk m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))).size
      (CVal.align I32) true := by
    unfold AccessOk
    rw [hlb2, hesz]
    exact ⟨hll, le_refl _, by omega, fun _ => hlro, .inr ⟨rfl, by
      have : CVal.align I32 = 4 := rfl
      rw [this]; omega⟩⟩
  have hget : ∀ i, i ≠ bl →
      (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1)))).blocks[i]? =
        m2.blocks[i]? := by
    intro i hi
    rw [wr_getElem?, if_neg (by omega)]
  have hgetl : (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1)))).blocks[bl]? =
      some { lb with data := write lb.data 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))) } := by
    rw [wr_getElem?, if_pos ⟨by decide, rfl⟩, hlb2]
    rfl
  have hvb3 : (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1)))).blocks[bv1]? =
      some vb2 := by rw [hget _ hnebl]; exact hvb2
  have hta3 : TaBlk (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1)))) bv1 :=
    ⟨vb2, hvb3, by rw [v1]; exact hvl, by rw [v4]; exact hvk, by rw [v2]; exact hvro,
      by rw [v3]; exact hval⟩
  have hlist3 : FieldIs (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))))
      (.obj bp op) 0 Ptr (.obj bl 0) :=
    fieldIs_wr_apart (fieldIs_block (fun blk hb => hoth bp blk (fun e => hnebp e.symm) hb)
      hlist) (.inl (fun e => hne e.symm))
  have hvals3 : FieldIs (wr m2 bl 0 (CVal.encode (SInt.ofInt 32 ((xs.length : Int) + 1))))
      (.obj bl 0) 8 Ptr (.obj bv1 0) :=
    fieldIs_wr_apart hvals2 (.inr (.inr (by rw [hesz]; simp)))
  refine ⟨_, by rw [run_store_if m2 bl 0 _ hI32, if_pos hacc4], ?_, ?_, ?_, ?_, ?_, hlist3, hvals3,
    hta3, ?_, ?_, ?_⟩
  · have := (FieldIs.runs hnum2).2; rwa [Int.zero_add] at this
  · have := (FieldIs.runs hvals2).1; rwa [Int.zero_add] at this
  · have := (FieldIs.runs hvals2).2; rwa [Int.zero_add] at this
  · rw [s_add (by
      unfold AddOk
      rw [hvb3]
      exact ⟨by rw [v1]; exact hvl, by omega, by rw [hvsz]; omega⟩)]
    have e : (0 : Int) + (xs.length : Int) * ((16 : Nat) : Int) = 16 * (xs.length : Int) := by
      push_cast; omega
    rw [e]
  · refine ⟨bp, op, bl, .obj bv1 0, rfl, hne, ?_, ?_, ?_, ?_,
      by simp only [List.length_append, List.length_singleton]; exact hlen, ?_, ?_,
      .inr ⟨bv1, rfl, hnebl, hnebp, hta3, ?_, fun i hi => ?_⟩⟩
    · exact fieldIs_wr_apart (fieldIs_block (fun blk hb => hoth bp blk (fun e => hnebp e.symm) hb)
        htag) (.inl (fun e => hne e.symm))
    · exact hlist3
    · exact ⟨_, hgetl, hll, hlk, hlro, hlal⟩
    · have e : (((xs ++ [y]).length : Nat) : Int) = (xs.length : Int) + 1 := by simp
      rw [e]
      exact fieldIs_wr_encode (n := 24) (al := 8) hacc rfl (by omega) (by omega)
        (by simp [CVal.size]) (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
        (Equiv.Loop.size_encode_sint _) (Equiv.Loop.decode_encode_sint (by decide) _)
    · exact hvals3
    · exact fieldIs_wr_apart hkeys2 (.inr (.inr (by rw [hesz]; simp)))
    · rw [blockOf_eq hvb3, hvsz]
      simp only [List.length_append, List.length_singleton]
      exact hroom
    · by_cases hi' : i < xs.length
      · rw [List.getElem_append_left hi']
        refine (hmid.elems i hi').move (fun j blk hj hb => ?_) ?_ (fun j _ hY => hY)
        · have hjbl : j ≠ bl := fun e => hj (.inl e)
          have hjbv : j ≠ bv1 := fun e => hj (.inr e)
          exact ⟨blk, by rw [hget j hjbl]; exact hoth j blk hjbv hb, rfl⟩
        · refine ⟨bv1, 16 * (i : Int), vb, bv1, 16 * (i : Int), vb2, rfl, hvb, by omega, by omega,
            rfl, hvb3, by rw [v1]; exact hvl, by omega, by rw [hvsz]; omega, by omega,
            by rw [v3]; exact hval, fun k hk => ?_⟩
          exact hvby _ (.inr (.inl (by omega)))
      · have hil : i = xs.length := by simp at hi; omega
        subst hil
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        refine hap.move (fun j blk hj hb => ?_) ?_ (fun j _ hY => ?_)
        · exact ⟨blk, by
            rw [hget j (fun e => hj (by rw [e]; exact hbl1))]; exact hb, rfl⟩
        · exact ⟨bv1, 16 * (xs.length : Int), vb2, bv1, 16 * (xs.length : Int), vb2, rfl, hvb2,
            by omega, by rw [hvsz]; omega, rfl, hvb3, by rw [v1]; exact hvl, by omega,
            by rw [hvsz]; omega, by omega, by rw [v3]; exact hval, fun _ _ => rfl⟩
        · rcases hY with rfl | rfl
          · exact hbl1
          · exact hbv1
  · simp only [wr_size]; exact hg.1
  · intro i blk hi hiv hb
    rw [hget i hi]
    exact hoth i blk hiv hb
  · intro i blk hi hb hlive
    rw [hget i (by omega)] at hb
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hb
    have := (hg.2.2 i hlt hi (by rw [heq]; exact hlive)).1
    rwa [heq] at this

/-! ## The theorem of a function that adds an element -/

theorem parentOf_obj (b : Nat) (o : Int) : parentOf (.obj b o) = some b := rfl
theorem parentOf_null : parentOf .null = none := rfl

theorem sadd_one (n : Nat) (h : n + 1 < 2 ^ 31) :
    SInt.add (SInt.ofInt 32 (n : Int)) 1 = .ok (SInt.ofInt 32 ((n : Int) + 1)) := by
  unfold SInt.add SInt.checked
  have e1 : (1 : I32).toInt = 1 := by decide
  rw [toInt_ofInt32 n (by omega), e1, if_pos (by constructor <;> simp <;> omega)]
  rfl

/-- The node keeps its members when its list's array grows. -/
theorem Mid.node {α β : Type} [CVal β] {R : Mem → Ptr → α → Prop} {m m1 : Mem} {bp bl : Nat}
    {op k : Int} {q : Ptr} {xs : List α} {bv1 : Nat} {v : β} (h : Mid R m m1 bp bl q xs bv1)
    (hne : bp ≠ bl) (hq : parentOf q ≠ some bp) (hf : FieldIs m (.obj bp op) k β v) :
    FieldIs m1 (.obj bp op) k β v := by
  obtain ⟨pb, hpb, -⟩ := fieldIs_blk.mp hf
  obtain ⟨pb', hpb', e, -⟩ := h.kept bp pb hne hq hpb
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := block_but_parent e
  exact fieldIs_congr hpb hpb' e1 e2 e4 hf

/-- A function that adds an element to the list of a node (`addC`), on a
node that owns its array of fewer than `addBound` elements, against a
port `r` that makes the new node by `rnew` and then cannot fail: the C
side grows the array where it is full, calls the maker `cinit` on the
next element, whose theorem is `hinit`, and counts it. `hok` is the
port's side: what it returns from the node `rnew` made, related by `Q`
to the address of the new element and the memory, of which the theorem
says that the node owns the longer list there. -/
theorem equal_arrayAdd {α β : Type} {R : Mem → Ptr → α → Prop} {Q : Ptr → Mem → β → Prop}
    {init : M Unit} {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem} {dst : Ptr} {xs : List α}
    {tag line format : I32} {tagU : U32} {s1 s2 s3 loc : Ptr} {rnew : Aeneas.Std.Result α}
    {r : Aeneas.Std.Result β}
    (hk : Keeps init) (hs : StaticsReady init m) (htagU : SInt.toU 32 tag = tagU)
    (hown : OwnArr R tagU m dst xs) (hroom : xs.length < addBound)
    (hinit : ∀ m1 e, StaticsReady init m1 → Host.Writable m1 e 16 8 → OwnArr R tagU m1 dst xs →
      Equal (fun (_ : Unit) m' y => MadeUnder m1 m' dst [(e, 16)] ∧ R m' e y ∧
        Apart R 16 8 (fun j => j < m1.blocks.size) m' e y)
        (fun fuel => cinit fuel e format dst) m1 rnew)
    (hok : ∀ rp m' y, rnew = .ok y → StaticsReady init m' → ListGrown m m' dst →
      OwnArr R tagU m' dst (xs ++ [y]) → ElemAt m' dst rp xs.length → ∃ z, r = .ok z ∧ Q rp m' z)
    (hfail : ∀ f, rnew = .fail f → ∃ f', r = .fail f') :
    Equal Q (fun fuel => addC cinit tag s1 s2 line s3 loc fuel dst format) m r := by
  subst htagU
  obtain ⟨bp, op, bl, q, rfl, hne, htag, hlist, hbl, hnum, hlen31, hvals, hkeys, hv⟩ := hown
  have hbp : bp < m.blocks.size := by
    obtain ⟨pb, hpb, -⟩ := fieldIs_blk.mp htag
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  have hqbp : parentOf q ≠ some bp := by
    rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, -, hvp, -⟩
    · rw [parentOf_null]; exact fun e => by cases e
    · rw [parentOf_obj]; exact fun e => hvp (Option.some.inj e)
  have hqta : ∀ bv, parentOf q = some bv → TaBlk m bv := by
    rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, -, -, hvb, -⟩
    · intro bv h; rw [parentOf_null] at h; cases h
    · intro bv' h; rw [parentOf_obj] at h; cases h; exact hvb
  obtain ⟨m1, bv1, hmid, hgrow⟩ := grow_run loc hbp hbl hnum hvals hkeys hv hroom
  have hs1 := hmid.statics hk hs hbl hqta
  have hown1 := hmid.own hne hqbp htag hlist hlen31
  have htag1 := hmid.node hne hqbp htag
  have hlist1 := hmid.node hne hqbp hlist
  have hlen : xs.length + 1 < 2 ^ 31 := by unfold addBound at hroom; omega
  obtain ⟨vb, hvb, hvl, hvk, hvro, hval⟩ := hmid.blk
  have hroom1 := hmid.room
  rw [blockOf_eq hvb] at hroom1
  have hw : Host.Writable m1 (.obj bv1 (16 * (xs.length : Int))) 16 8 :=
    ⟨bv1, _, rfl, by
      unfold AccessOk
      rw [hvb]
      exact ⟨hvl, by omega, by omega, fun _ => hvro, .inr ⟨by omega, hval⟩⟩⟩
  obtain ⟨n, hn⟩ := hinit m1 _ hs1 hw hown1
  refine ⟨n + 1, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have a1 : (Mem.load Ptr (.obj bp op)).run m = .ok (.obj bl 0, m) := by
    have := (FieldIs.runs hlist).2; rwa [Int.add_zero] at this
  have a2 : (Ptr.add (.obj bp op) 1 8).run m = .ok (.obj bp (op + 8), m) := (FieldIs.runs htag).1
  have a3 : (Mem.load U32 (.obj bp (op + 8))).run m = .ok (SInt.toU 32 tag, m) :=
    (FieldIs.runs htag).2
  show Agree Q ((addC cinit tag s1 s2 line s3 loc (k + 1) (.obj bp op) format).run m) r
  rw [run_addC a1 a2 a3 (fun e => by cases e), hgrow k]
  simp only [except_bind_ok]
  have t1 : (Ptr.add (.obj bl 0) 1 8).run m1 = .ok (.obj bl 8, m1) := by
    have := (FieldIs.runs hmid.vals).1; rwa [Int.zero_add] at this
  have t2 : (Mem.load Ptr (.obj bl 8)).run m1 = .ok (.obj bv1 0, m1) := by
    have := (FieldIs.runs hmid.vals).2; rwa [Int.zero_add] at this
  have t3 : (Mem.load I32 (.obj bl 0)).run m1 = .ok (SInt.ofInt 32 xs.length, m1) := by
    have := (FieldIs.runs hmid.num).2; rwa [Int.zero_add] at this
  have t4 : (Ptr.add (.obj bv1 0) 16 (SInt.toInt (SInt.ofInt 32 (xs.length : Int)))).run m1 =
      .ok (.obj bv1 (16 * (xs.length : Int)), m1) := by
    rw [toInt_ofInt32 _ (by omega), s_add (by
      unfold AddOk
      rw [hvb]
      exact ⟨hvl, by omega, by omega⟩)]
    have e : (0 : Int) + (xs.length : Int) * ((16 : Nat) : Int) = 16 * (xs.length : Int) := by
      push_cast; omega
    rw [e]
  rcases hn (k + 1) (by omega) with ⟨a, m2, hc, y, hy, ⟨ctx, -, hg⟩, hR, hap⟩ |
    ⟨e', hc, hu⟩ | ⟨e', hc, hstop, f, hf'⟩
  · obtain ⟨m3, u1, u2, u3, u4, u5, hown3, hlist3, hvals3, hta3, hsz3, hoth3, hnew3⟩ :=
      tail_done hmid hne htag1 hlist1 hlen hg hap
    have u5' : (Ptr.add (.obj bv1 0) 16 (SInt.toInt (SInt.ofInt 32 (xs.length : Int)))).run m3 =
        .ok (.obj bv1 (16 * (xs.length : Int)), m3) := by
      rw [toInt_ofInt32 _ (by omega)]; exact u5
    rw [run_tailC t1 t2 t3 t4 hc u3 u4 u2 (sadd_one _ hlen) u1 u5']
    have hlb1 : bl < m.blocks.size := by
      obtain ⟨lb, hlb, -⟩ := hbl
      exact (Array.getElem?_eq_some_iff.mp hlb).1
    have hstat3 : StaticsReady init m3 := by
      obtain ⟨m0, h0, hsz0, hx⟩ := hs1
      have hp := plain_init hk h0
      refine ⟨m0, h0, by omega, fun i hi => ?_⟩
      have hi1 := hx i hi
      have hstat : ∀ j, TaBlk m1 j → i ≠ j := by
        rintro j ⟨blk, hb, -, hkind, -⟩ rfl
        rw [hi1] at hb
        cases hb
        rw [(hp i hi).1] at hkind
        cases hkind
      exact hoth3 i _ (hstat bl hmid.list) (hstat bv1 hmid.blk) hi1
    have hgrown3 : ListGrown m m3 (.obj bp op) := by
      intro l' q' hl' hq'
      obtain rfl := fieldIs_inj hlist hl'
      obtain rfl := fieldIs_inj hvals hq'
      refine ⟨by have := hmid.size_le; omega, fun i blk hil hiq hb => ?_, fun i blk hi hb hlive => ?_⟩
      · have hibl : i ≠ bl := fun e => hil (by rw [e, parentOf_obj])
        obtain ⟨blk', h1, h2, h3⟩ := hmid.kept i blk hibl hiq hb
        have hibv : i ≠ bv1 := by
          rintro rfl
          exact hiq (hmid.old (Array.getElem?_eq_some_iff.mp hb).1)
        exact ⟨blk', hoth3 i blk' hibl hibv h1, h2, h3⟩
      · by_cases hi1 : i < m1.blocks.size
        · by_cases hiv : i = bv1
          · subst hiv
            obtain ⟨b3, hb3, -, hk3, -⟩ := hta3
            rw [hb3] at hb
            cases hb
            exact hk3
          · have h1 : m1.blocks[i]? = some m1.blocks[i] := Array.getElem?_eq_getElem hi1
            have h3 := hoth3 i _ (by omega) hiv h1
            rw [h3] at hb
            cases hb
            exact hmid.fresh i _ hi h1 hlive
        · exact hnew3 i blk (by omega) hb hlive
    obtain ⟨z, hz, hQ⟩ := hok _ m3 y hy hstat3 hgrown3 hown3 ⟨_, _, hlist3, hvals3, u5⟩
    exact .inl ⟨_, m3, rfl, z, hz, hQ⟩
  · rw [run_tailC_err t1 t2 t3 t4 hc]
    exact .inr (.inl ⟨e', rfl, hu⟩)
  · rw [run_tailC_err t1 t2 t3 t4 hc]
    obtain ⟨f', hf''⟩ := hfail f hf'
    exact .inr (.inr ⟨e', rfl, hstop, f', hf''⟩)

/-- A function that adds an element to the list of a node (`addC`), on a
node with another tag or with no list: the C side's assertion stops
it, and the port fails. -/
theorem equal_addReject {β : Type} {Q : Ptr → Mem → β → Prop} {init : M Unit}
    {cinit : Nat → Ptr → I32 → Ptr → M Unit} {m : Mem} {dst l : Ptr} {t : U32}
    {tag line format : I32} {s1 s2 s3 loc : Ptr} {b1 b2 b3 : Nat} {r : Aeneas.Std.Result β}
    (hs : StaticsReady init m) (h1 : StaticStr init b1) (h2 : StaticStr init b2)
    (h3 : StaticStr init b3) (e1 : s1 = .obj b1 0) (e2 : s2 = .obj b2 0) (e3 : s3 = .obj b3 0)
    (ht : FieldIs m dst 8 U32 t) (hl : FieldIs m dst 0 Ptr l)
    (hbad : t ≠ SInt.toU 32 tag ∨ l = .null) (hr : ∃ f, r = .fail f) :
    Equal Q (fun fuel => addC cinit tag s1 s2 line s3 loc fuel dst format) m r := by
  obtain ⟨b, o, rfl⟩ : ∃ b o, dst = .obj b o := by
    obtain ⟨q, hq, -⟩ := ht
    obtain ⟨b, off, rfl, -⟩ := run_add_ok_obj hq
    exact ⟨b, off, rfl⟩
  obtain ⟨x, y, z, hf⟩ := run_assert_fail (SInt.toU 32 line) e1 e2 e3 (h1.at hs) (h2.at hs)
    (h3.at hs)
  refine ⟨0, fun fuel _ => ?_⟩
  have a1 : (Mem.load Ptr (.obj b o)).run m = .ok (l, m) := by
    have := (FieldIs.runs hl).2; rwa [Int.add_zero] at this
  show Agree Q ((addC cinit tag s1 s2 line s3 loc fuel (.obj b o) format).run m) r
  rw [run_addC_reject a1 (FieldIs.runs ht).1 (FieldIs.runs ht).2 hbad hf]
  exact .inr (.inr ⟨_, rfl, trivial, hr⟩)

end Equiv.Tree
