import Equiv.TreeGrow

/-!
# One array of a list grows, whatever the list holds beside it

`MP_TARRAY_GROW` on a member of a list (`Equiv/TreeGrow.lean` has it for
the elements of a list with no keys). A map's list holds two arrays, the
elements at byte 8 and the keys at byte 16, and each grows the same way
with its own element size. The statement here is about the memory alone:
which blocks the growth keeps, where the array is afterwards and what
bytes it holds. What the elements are is the caller's, by `Apart`.

* `KeptOut X Y m m'`: `m'` keeps every block of `m` outside `X`, but for
  the talloc parent of a block whose parent is in `Y`.
* `growAtC off es`: the C side, for the member at byte `off` and elements
  of `es` bytes; `growC` is `growAtC 8 16`.
* `Grew`, `growAt_run`: the memory after it.
-/
open Achates
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Tree

/-! ## Blocks kept, with the parents that may change -/

/-- `m'` keeps every block of `m` that is not in `X`: all of it where its
talloc parent is no block of `Y`, and all but the parent otherwise (the
children of an allocation that moves follow it). -/
def KeptOut (X Y : Nat → Prop) (m m' : Mem) : Prop :=
  ∀ i blk, ¬ X i → m.blocks[i]? = some blk →
    ∃ blk', m'.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk ∧
      ((∀ j, blk.parent = some j → ¬ Y j) → blk' = blk)

theorem keptOut_refl (X Y : Nat → Prop) (m : Mem) : KeptOut X Y m m :=
  fun i blk _ hb => ⟨blk, hb, rfl, fun _ => rfl⟩

theorem KeptOut.keptBut {X Y : Nat → Prop} {m m' : Mem} (h : KeptOut X Y m m') :
    KeptBut X m m' := by
  intro i blk hx hb
  obtain ⟨blk', h1, h2, -⟩ := h i blk hx hb
  exact ⟨blk', h1, h2⟩

theorem KeptOut.mono {X Y X' Y' : Nat → Prop} {m m' : Mem} (h : KeptOut X Y m m')
    (hx : ∀ i, i < m.blocks.size → X i → X' i) (hy : ∀ j, Y j → Y' j) : KeptOut X' Y' m m' := by
  intro i blk hi hb
  have hlt : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨blk', h1, h2, h3⟩ := h i blk (fun hX => hi (hx i hlt hX)) hb
  exact ⟨blk', h1, h2, fun hp => h3 (fun j hj hY => hp j hj (hy j hY))⟩

theorem KeptOut.trans {X Y X' Y' : Nat → Prop} {m m1 m2 : Mem} (h1 : KeptOut X Y m m1)
    (h2 : KeptOut X' Y' m1 m2) (hx : ∀ i, i < m.blocks.size → X' i → X i)
    (hy : ∀ j, Y' j → Y j) : KeptOut X Y m m2 := by
  intro i blk hi hb
  have hlt : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b1, hb1, e1, x1⟩ := h1 i blk hi hb
  obtain ⟨b2, hb2, e2, x2⟩ := h2 i b1 (fun h => hi (hx i hlt h)) hb1
  refine ⟨b2, hb2, ?_, fun hp => ?_⟩
  · cases b1; cases b2; cases blk
    simp only [Block.mk.injEq] at e1 e2 ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e1
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := e2
    simp
  · have e := x1 hp
    subst e
    exact x2 (fun j hj hY => hp j hj (hy j hY))

/-- Every block of the first memory is in the second as it was. -/
theorem keptOut_of_kept {X Y : Nat → Prop} {m m' : Mem} (h : CStr.Kept m.blocks m'.blocks) :
    KeptOut X Y m m' := by
  intro i blk _ hb
  have hlt : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨blk, by rw [h i hlt]; exact hb, rfl, fun _ => rfl⟩

/-- A write into one block keeps the others. -/
theorem keptOut_wr {Y : Nat → Prop} (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) :
    KeptOut (fun i => i = b) Y m (wr m b o bs) := by
  intro i blk hi hb
  refine ⟨blk, ?_, rfl, fun _ => rfl⟩
  rw [wr_getElem?, if_neg (fun h => hi h.2.symm)]
  exact hb

/-- The end of one block's lifetime keeps the others. -/
theorem keptOut_kill {Y : Nat → Prop} (m : Mem) (b : Nat) :
    KeptOut (fun i => i = b) Y m { m with blocks := m.blocks.modify b kill } := by
  intro i blk hi hb
  refine ⟨blk, ?_, rfl, fun _ => rfl⟩
  rw [kill_get_ne m (fun e => hi e.symm)]
  exact hb

theorem taBlk_keptBut {X : Nat → Prop} {m m' : Mem} {b : Nat} (hk : KeptBut X m m') (hx : ¬ X b)
    (h : TaBlk m b) : TaBlk m' b := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  obtain ⟨-, e2, e3, e4, e5, -⟩ := block_but_parent e
  exact ⟨blk', hb', by rw [e2]; exact h1, by rw [e5]; exact h2, by rw [e3]; exact h3,
    by rw [e4]; exact h4⟩

theorem blockOf_keptBut {X : Nat → Prop} {m m' : Mem} {b : Nat} {blk : Block}
    (hk : KeptBut X m m') (hx : ¬ X b) (hb : m.blocks[b]? = some blk) :
    (blockOf m' b).data = blk.data := by
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  rw [blockOf_eq hb', (block_but_parent e).1]

theorem region_keptBut {X : Nat → Prop} {m m' : Mem} {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (hk : KeptBut X m m') (hx : ¬ X b) (h : Region m (.obj b o) bs) :
    Region m' (.obj b o) bs := by
  obtain ⟨b0, off, blk, hp, hb, hl, h0, hsz, hd⟩ := h
  cases hp
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  obtain ⟨e1, e2, -⟩ := block_but_parent e
  exact ⟨b, o, blk', rfl, hb', by rw [e2]; exact hl, h0, by rw [e1]; exact hsz,
    fun i hi => by rw [e1]; exact hd i hi⟩

/-- A range of a block that is kept holds its bytes where it was. -/
theorem sameBytes_keptBut {X : Nat → Prop} {m m' : Mem} {b : Nat} {o : Int} {n al : Nat}
    {blk : Block} (hk : KeptBut X m m') (hx : ¬ X b) (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (h0 : 0 ≤ o) (hn : o + n ≤ blk.data.size) (ha : o.toNat % al = 0)
    (hal : blk.align % al = 0) : SameBytes n al m (.obj b o) m' (.obj b o) := by
  obtain ⟨blk', hb', e⟩ := hk b blk hx hb
  obtain ⟨e1, e2, -, e4, -⟩ := block_but_parent e
  exact ⟨b, o, blk, b, o, blk', rfl, hb, h0, hn, rfl, hb', by rw [e2]; exact hl, h0,
    by rw [e1]; exact hn, ha, by rw [e4]; exact hal, fun k _ => by rw [e1]⟩

/-! ## The C side -/

/-- `MP_TARRAY_GROW` on the array that the member at byte `off` of the
list at `list_1` points to, of elements of `es` bytes: where the count is
no less than the elements the allocation holds, the array moves to an
allocation of twice the count and two more. -/
def growAtC (off : Int) (es : U64) (loc : Ptr) (fuel : Nat) (list_1 : Ptr) : M PUnit :=
  forIn (Fuel.mk fuel) PUnit.unit fun _ _ => do
    forIn Once.mk PUnit.unit fun _ _ => do
      let t7 : I32 ← Mem.load I32 list_1
      have nextidx__2 : U64 := (SInt.toU 64 t7)
      let t8 : Ptr ← Ptr.add list_1 1 off
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : U64 ← Talloc.ta_get_size t9
      let t11 : U64 ← UInt.div t10 es
      if (decide (nextidx__2 ≥ t11)) then do
        forIn (Fuel.mk fuel) PUnit.unit fun _ _ => do
          forIn Once.mk PUnit.unit fun _ _ => do
            let t12 : Ptr ← Ptr.add list_1 1 off
            let t13 : Ptr ← Ptr.add list_1 1 off
            let t14 : Ptr ← Mem.load Ptr t13
            let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__2
            let t16 : U64 ← Talloc.ta_calc_array_size es t15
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

/-- The growth of a list's elements is the growth of the member at byte 8
with elements of 16 bytes. -/
theorem growC_eq (loc : Ptr) (fuel : Nat) (l : Ptr) : growC loc fuel l = growAtC 8 16 loc fuel l :=
  rfl

theorem udivE (sz : U64) {es : U64} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 16) :
    UInt.div sz es = .ok (UInt.ofNat 64 (sz.toNat / E)) := by
  unfold UInt.div
  rw [hes, if_neg (by omega)]
  rfl

theorem run_growAtC_keep {m : Mem} {l l8 q : Ptr} {num : I32} {loc : Ptr} {k : Nat} {sz es : U64}
    {off : Int} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 16)
    (h1 : (Mem.load I32 l).run m = .ok (num, m))
    (h2 : (Ptr.add l 1 off).run m = .ok (l8, m))
    (h3 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h4 : (Talloc.ta_get_size q).run m = .ok (sz, m))
    (h5 : ¬ (SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / E))) :
    (growAtC off es loc (k + 1) l).run m = .ok (PUnit.unit, m) := by
  unfold growAtC
  simp only [fuel_succ, once_forIn, StateT.run_bind, h1, h2, h3, h4, except_bind_ok,
    run_liftM_ok (udivE sz hes hE), h5, decide_false, Bool.false_eq_true, ite_false,
    StateT.run_pure, except_pure, zero_ne_zero_i32, Bool.not_false, ite_true]

theorem run_growAtC_move {m m' m'' : Mem} {l l8 q q' : Ptr} {num : I32} {loc : Ptr} {k : Nat}
    {sz n1 n2 es : U64} {off : Int} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 16)
    (h1 : (Mem.load I32 l).run m = .ok (num, m))
    (h2 : (Ptr.add l 1 off).run m = .ok (l8, m))
    (h3 : (Mem.load Ptr l8).run m = .ok (q, m))
    (h4 : (Talloc.ta_get_size q).run m = .ok (sz, m))
    (h5 : SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / E))
    (h6 : (Talloc.ta_calc_prealloc_elems (SInt.toU 64 num)).run m = .ok (n1, m))
    (h7 : (Talloc.ta_calc_array_size es n1).run m = .ok (n2, m))
    (h8 : (Talloc.ta_realloc_size l q n2).run m = .ok (q', m'))
    (h9 : (Talloc.ta_dbg_set_loc q' loc).run m' = .ok (q', m'))
    (h10 : (Mem.store l8 q').run m' = .ok ((), m'')) :
    (growAtC off es loc (k + 1) l).run m = .ok (PUnit.unit, m'') := by
  unfold growAtC
  simp only [fuel_succ, once_forIn, StateT.run_bind, h1, h2, h3, h4, except_bind_ok,
    run_liftM_ok (udivE sz hes hE), h5, decide_true, ite_true, StateT.run_pure,
    except_pure, zero_ne_zero_i32, Bool.not_false, h6, h7, ta_xrealloc_eq, h8, h9, h10]

/-! ## The sizes the C side computes -/

theorem growAt_size {es : U64} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 16) (n : Nat)
    (h : n < 2 ^ 21) : (es * ((UInt.ofNat 64 n + 1) * 2)).toNat = E * (2 * (n + 1)) := by
  have h2 := prealloc_size n h
  have e : (es * ((UInt.ofNat 64 n + 1) * 2)).toNat =
      (es.toNat * ((UInt.ofNat 64 n + 1) * 2 : U64).toNat) % 2 ^ 64 := BitVec.toNat_mul _ _
  rw [e, hes, h2]
  rcases hE with rfl | rfl <;> omega

theorem run_array_sizeE {es : U64} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 16) (n : Nat)
    (h : n < 2 ^ 21) (m : Mem) :
    (Talloc.ta_calc_array_size es ((UInt.ofNat 64 n + 1) * 2)).run m =
      .ok (es * ((UInt.ofNat 64 n + 1) * 2), m) := by
  unfold Talloc.ta_calc_array_size
  simp only [hes, prealloc_size n h]
  rcases hE with rfl | rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    rfl
  · rw [if_neg (by omega), if_neg (by omega)]
    rfl

/-! ## After the array grew -/

/-- The memory `m1` after `growAtC off es` ran from `m` on the list in
block `bl` that holds `n` elements, whose array was at `q`: the array is
now the block `b1`, with room for one more element of `E` bytes; the
list's other members and every block but the list's and the old array's
are kept; the array is where it was and nothing changed, or it is a new
block that starts with the old one's bytes. The old array's block, where it is still live,
    is talloc's. -/
structure Grew (m m1 : Mem) (bl : Nat) (off : Int) (E n : Nat) (q : Ptr) (b1 : Nat) : Prop where
  size_le : m.blocks.size ≤ m1.blocks.size
  kept : KeptOut (fun i => i = bl ∨ parentOf q = some i) (fun i => parentOf q = some i) m m1
  fresh : ∀ i blk, m.blocks.size ≤ i → m1.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc
  list : TaBlk m1 bl
  size : (blockOf m1 bl).data.size = (blockOf m bl).data.size
  flds : ∀ (β : Type) [CVal β] (o : Int) (v : β),
    (o + (CVal.size β : Int) ≤ off ∨ off + 8 ≤ o) →
    FieldIs m (.obj bl 0) o β v → FieldIs m1 (.obj bl 0) o β v
  ptr : FieldIs m1 (.obj bl 0) off Ptr (.obj b1 0)
  nebl : b1 ≠ bl
  blk : TaBlk m1 b1
  room : E * (n + 1) ≤ (blockOf m1 b1).data.size
  how : (q = .obj b1 0 ∧ m1 = m) ∨
    (b1 = m.blocks.size ∧ ∀ bv old, q = .obj bv 0 → m.blocks[bv]? = some old →
      ∀ k, k < old.data.size → k < E * n → (blockOf m1 b1).data[k]? = old.data[k]?)
  was : ∀ i blk, q = .obj i 0 → m1.blocks[i]? = some blk → blk.live = true → blk.kind = .talloc

/-- The array moved to a block `nb` pushed on a memory `M` that keeps the
caller's blocks, and the list's pointer to it was stored: what `M` must
say for `Grew` to hold after the store. -/
theorem grew_store {m M : Mem} {bl : Nat} {q : Ptr} {off : Int} {E n : Nat} {nb : Block}
    (hoff : off = 8 ∨ off = 16) (hbl : TaBlk m bl) (hsz : 24 ≤ (blockOf m bl).data.size)
    (hMsz : M.blocks.size = m.blocks.size + 1)
    (hkept : KeptOut (fun i => parentOf q = some i) (fun i => parentOf q = some i) m M)
    (hqbl : parentOf q ≠ some bl)
    (hnb : M.blocks[m.blocks.size]? = some nb) (hl : nb.live = true) (hk : nb.kind = .talloc)
    (hro : nb.readonly = false) (hal : nb.align % 8 = 0) (hroom : E * (n + 1) ≤ nb.data.size)
    (hbytes : ∀ bv old, q = .obj bv 0 → m.blocks[bv]? = some old →
      ∀ k, k < old.data.size → k < E * n → nb.data[k]? = old.data[k]?)
    (hold : ∀ i blk, q = .obj i 0 → M.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc) :
    Grew m (wr M bl off (CVal.encode (Ptr.obj m.blocks.size 0))) bl off E n q m.blocks.size := by
  obtain ⟨lblk, hlb, hll, hlk, hlro, hlal⟩ := hbl
  rw [blockOf_eq hlb] at hsz
  have hbl_lt : bl < m.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  obtain ⟨lblk', hlb', hle, -⟩ := hkept bl lblk hqbl hlb
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := block_but_parent hle
  have hesz : (CVal.encode (Ptr.obj m.blocks.size 0)).size = 8 := by simp [CVal.encode]
  have hoff0 : 0 ≤ off ∧ off + 8 ≤ 24 ∧ off.toNat % 8 = 0 := by
    rcases hoff with rfl | rfl <;> decide
  have hacc : AccessOk M bl 0 24 8 true := by
    unfold AccessOk
    rw [hlb']
    exact ⟨by rw [e2]; exact hll, le_refl _, by rw [e1]; omega, fun _ => by rw [e3]; exact hlro,
      .inr ⟨rfl, by rw [e4]; exact hlal⟩⟩
  have hget : ∀ i, i ≠ bl → (wr M bl off (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[i]? =
      M.blocks[i]? := by
    intro i hi
    rw [wr_getElem?, if_neg (by omega)]
  have hgetl : (wr M bl off (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[bl]? =
      some { lblk' with
        data := write lblk'.data off.toNat (CVal.encode (Ptr.obj m.blocks.size 0)) } := by
    rw [wr_getElem?, if_pos ⟨hoff0.1, rfl⟩, hlb']
    rfl
  refine
    { size_le := by simp only [wr_size]; omega
      kept := fun i blk hi hb => ?_
      fresh := fun i blk hi hb hlive => ?_
      list := ⟨_, hgetl, by simp only; rw [e2]; exact hll, by simp only; rw [e5]; exact hlk,
        by simp only; rw [e3]; exact hlro, by simp only; rw [e4]; exact hlal⟩
      size := ?_
      flds := fun β _ o v ho hf => ?_
      ptr := fieldIs_wr_encode (n := 24) (al := 8) hacc rfl (Int.zero_add _).symm hoff0.1
        (by simp only [CVal.size]; omega)
        (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; exact hoff0.2.2⟩)
        (by simp [CVal.encode, CVal.size]) (Equiv.Loop.decode_encode_obj _ _)
      nebl := by omega
      blk := ⟨nb, by rw [hget _ (by omega)]; exact hnb, hl, hk, hro, hal⟩
      room := by rw [blockOf_eq (by rw [hget _ (by omega)]; exact hnb)]; exact hroom
      how := .inr ⟨rfl, fun bv old hq hob k hk hk2 => by
        rw [blockOf_eq (by rw [hget _ (by omega)]; exact hnb)]
        exact hbytes bv old hq hob k hk hk2⟩
      was := fun i blk hq hb hlive => by
        rw [hget i (fun e => hqbl (by rw [hq, e]; rfl))] at hb
        exact hold i blk hq hb hlive }
  · rw [hget i (fun e => hi (.inl e))]
    exact hkept i blk (fun e => hi (.inr e)) hb
  · rw [hget i (by omega)] at hb
    have hi' : i = m.blocks.size := by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega
    subst hi'
    rw [hnb] at hb
    cases hb
    exact hk
  · rw [blockOf_eq hgetl, blockOf_eq hlb]
    simp only [Loop.size_write, e1]
  · refine fieldIs_wr_apart (fieldIs_congr hlb hlb' e1 e2 e4 hf) (.inr ?_)
    rw [hesz]
    rcases ho with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)

/-- `growAtC` on a member of a list of fewer than `addBound` elements
returns, and leaves the member's array with room for one more
(`Grew`). -/
theorem growAt_run {m : Mem} {bl : Nat} {q : Ptr} {off : Int} {es : U64} {E n : Nat} (loc : Ptr)
    (hoff : off = 8 ∨ off = 16) (hes : es.toNat = E) (hE : E = 8 ∨ E = 16)
    (hbl : TaBlk m bl) (hsz : 24 ≤ (blockOf m bl).data.size)
    (hnum : FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 n))
    (hptr : FieldIs m (.obj bl 0) off Ptr q)
    (hq : q = .null ∨ ∃ bv, q = .obj bv 0 ∧ bv ≠ bl ∧ TaBlk m bv)
    (hroom : n < addBound) :
    ∃ m1 b1, Grew m m1 bl off E n q b1 ∧
      ∀ k, (growAtC off es loc (k + 1) (.obj bl 0)).run m = .ok (PUnit.unit, m1) := by
  have hlen : n < 2 ^ 21 := by unfold addBound at hroom; omega
  have r1 : (Mem.load I32 (.obj bl 0)).run m = .ok (SInt.ofInt 32 n, m) := by
    have := (FieldIs.runs hnum).2; rwa [Int.zero_add] at this
  have r2 : (Ptr.add (.obj bl 0) 1 off).run m = .ok (.obj bl off, m) := by
    have := (FieldIs.runs hptr).1; rwa [Int.zero_add] at this
  have r3 : (Mem.load Ptr (.obj bl off)).run m = .ok (q, m) := by
    have := (FieldIs.runs hptr).2; rwa [Int.zero_add] at this
  have hnumU := toU64_ofInt32 n (by omega)
  have r6 := run_prealloc n hlen m
  have r7 := run_array_sizeE hes hE n hlen m
  have hS := growAt_size hes hE n hlen
  have hS' : (es * ((UInt.ofNat 64 n + 1) * 2)).bv.toNat = E * (2 * (n + 1)) := hS
  obtain ⟨lblk, hlb, hll, hlk, hlro, hlal⟩ := id hbl
  have hsz' := hsz
  rw [blockOf_eq hlb] at hsz'
  have hbl_lt : bl < m.blocks.size := (Array.getElem?_eq_some_iff.mp hlb).1
  have hPtr : CVal.noBytes (Ptr.obj m.blocks.size 0) = none := rfl
  have hesz : (CVal.encode (Ptr.obj m.blocks.size 0)).size = 8 := by simp [CVal.encode]
  have hoff0 : 0 ≤ off ∧ off + 8 ≤ 24 ∧ off.toNat % 8 = 0 := by
    rcases hoff with rfl | rfl <;> decide
  have hEpos : 8 ≤ E ∧ E ≤ 16 := by rcases hE with rfl | rfl <;> omega
  have hSlim : E * (2 * (n + 1)) < Mem.allocLimit ∧ E * (2 * (n + 1)) ≠ 0 ∧
      E * (n + 1) ≤ E * (2 * (n + 1)) := by
    simp only [Mem.allocLimit]
    unfold addBound at hroom
    rcases hE with rfl | rfl <;> omega
  rcases hq with rfl | ⟨bv, rfl, hvl, hvb⟩
  · -- no array yet
    have r4 : (Talloc.ta_get_size .null).run m = .ok (0, m) := run_ta_get_size_null m
    have r5 : SInt.toU 64 (SInt.ofInt 32 (n : Int)) ≥ UInt.ofNat 64 ((0 : U64).toNat / E) := by
      rw [hnumU]
      show (UInt.ofNat 64 ((0 : U64).toNat / E)).toNat ≤ _
      have : (0 : U64).toNat = 0 := rfl
      rw [this, Nat.zero_div, toNat_ofNat64]
      omega
    have hpar : TallocParent m (.obj bl 0) := .inr ⟨bl, lblk, rfl, hlb, hll, hlk⟩
    have r8 := s_ta_realloc_null hpar (es * ((UInt.ofNat 64 n + 1) * 2))
      (by rw [hS']; exact hSlim.2.1) (by rw [hS']; exact hSlim.1)
    rw [hS'] at r8
    obtain ⟨nbk, hnbk⟩ : ∃ nbk : Block, nbk =
        { data := Array.replicate (E * (2 * (n + 1))) .undef, align := 16,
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
    have hacc : AccessOk M bl off (CVal.encode (Ptr.obj m.blocks.size 0)).size (CVal.align Ptr)
        true := by
      unfold AccessOk
      rw [hMold bl hbl_lt, hlb, hesz]
      exact ⟨hll, hoff0.1, by omega, fun _ => hlro, .inr ⟨hoff0.2.2, hlal⟩⟩
    have r10 : (Mem.store (.obj bl off) (Ptr.obj m.blocks.size 0)).run M =
        .ok ((), wr M bl off (CVal.encode (Ptr.obj m.blocks.size 0))) := by
      rw [run_store_if M bl off _ hPtr, if_pos hacc]
    refine ⟨_, m.blocks.size, ?_,
      fun k => run_growAtC_move hes hE r1 r2 r3 r4 r5 (by rw [hnumU]; exact r6) r7 r8 r9 r10⟩
    refine grew_store hoff hbl hsz (by rw [hM]; simp) (fun i blk _ hb => ?_) (by simp [parentOf])
        hMnew (by rw [hnbk]) (by rw [hnbk]) (by rw [hnbk]) (by simp [hnbk])
        (by rw [hnbk]; simp only [Array.size_replicate]; exact hSlim.2.2)
        (fun bv old hq => by cases hq) (fun i blk hq => by cases hq)
    exact ⟨blk, by rw [hMold i (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl, fun _ => rfl⟩
  · obtain ⟨old, hob, hol, hok, horo, hoal⟩ := id hvb
    have hbv_lt : bv < m.blocks.size := (Array.getElem?_eq_some_iff.mp hob).1
    have hta : TallocOk m bv := by unfold TallocOk; rw [hob]; exact ⟨hol, hok⟩
    have r4 := s_ta_get_size hta
    rw [blockOf_eq hob] at r4
    by_cases r5 : SInt.toU 64 (SInt.ofInt 32 (n : Int)) ≥
        UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / E)
    · have r5' : (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / E)).toNat ≤
          (UInt.ofNat 64 n).toNat := by rw [← hnumU]; exact r5
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64] at r5'
      have hne : old.data.size ≠ E * (2 * (n + 1)) := by
        rcases hE with rfl | rfl <;> omega
      have r8 := s_ta_realloc_obj (ctx := .obj bl 0) hta (es * ((UInt.ofNat 64 n + 1) * 2))
        (by rw [hS']; exact hSlim.2.1) (by rw [hS']; exact hSlim.1)
        (by rw [hS', blockOf_eq hob]; exact hne)
      rw [hS', blockOf_eq hob] at r8
      obtain ⟨M, hM⟩ : ∃ M : Mem, M =
          { m with blocks := regrown m.blocks bv old (E * (2 * (n + 1))) } := ⟨_, rfl⟩
      rw [← hM] at r8
      have hMget : ∀ i, M.blocks[i]? =
          if i = m.blocks.size then
            some (reparent bv m.blocks.size (moved old (E * (2 * (n + 1)))))
          else if bv = i then (m.blocks[i]?).map (fun blk => kill (reparent bv m.blocks.size blk))
          else (m.blocks[i]?).map (reparent bv m.blocks.size) := by
        intro i; rw [hM]; exact regrown_getElem? _ _ _ _ _
      have hMnew : M.blocks[m.blocks.size]? =
          some (reparent bv m.blocks.size (moved old (E * (2 * (n + 1))))) := by
        rw [hMget, if_pos rfl]
      have r9 : (Talloc.ta_dbg_set_loc (.obj m.blocks.size 0) loc).run M =
          .ok (.obj m.blocks.size 0, M) :=
        s_ta_dbg_set_loc (by
          unfold TallocOk; rw [hMnew]
          exact ⟨by rw [reparent_live, moved_live], by rw [reparent_kind, moved_kind]⟩) loc
      have hMl : M.blocks[bl]? = some (reparent bv m.blocks.size lblk) := by
        rw [hMget, if_neg (by omega), if_neg hvl, hlb]; rfl
      have hacc : AccessOk M bl off (CVal.encode (Ptr.obj m.blocks.size 0)).size (CVal.align Ptr)
          true := by
        unfold AccessOk
        rw [hMl, hesz]
        exact ⟨by rw [reparent_live]; exact hll, hoff0.1, by rw [reparent_data]; omega,
          fun _ => by rw [reparent_readonly]; exact hlro,
          .inr ⟨hoff0.2.2, by rw [reparent_align]; exact hlal⟩⟩
      have r10 : (Mem.store (.obj bl off) (Ptr.obj m.blocks.size 0)).run M =
          .ok ((), wr M bl off (CVal.encode (Ptr.obj m.blocks.size 0))) := by
        rw [run_store_if M bl off _ hPtr, if_pos hacc]
      refine ⟨_, m.blocks.size, ?_,
        fun k => run_growAtC_move hes hE r1 r2 r3 r4 r5 (by rw [hnumU]; exact r6) r7 r8 r9 r10⟩
      refine grew_store hoff hbl hsz (by rw [hM]; simp [regrown_size])
          (fun i blk hq hb => ?_) (by simp [parentOf]; omega) hMnew
          (by rw [reparent_live, moved_live]) (by rw [reparent_kind, moved_kind])
          (by rw [reparent_readonly, moved_readonly]) (by rw [reparent_align, moved_align])
          (by
            rw [reparent_data, moved_size]
            exact hSlim.2.2)
          (fun bv' old' hq hob' k hk hk2 => ?_)
          (fun i blk hq hb hlive => by
            cases hq
            rw [hMget, if_neg (by omega), if_pos rfl, hob] at hb
            cases hb
            cases hlive)
      · have hi : i < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
        have hib : bv ≠ i := fun e => hq (by rw [e]; rfl)
        refine ⟨reparent bv m.blocks.size blk, ?_, reparent_but_parent _ _ _, fun hj => ?_⟩
        · rw [hMget, if_neg (by omega), if_neg hib, hb]; rfl
        · exact reparent_other _ _ _ (fun e => hj bv e rfl)
      · cases hq
        rw [hob] at hob'
        cases hob'
        rw [reparent_data]
        simp only [moved]
        rw [Loop.write_get]
        simp only [Array.size_extract, Array.size_replicate]
        have hk3 : k < E * (2 * (n + 1)) := by rcases hE with rfl | rfl <;> omega
        rw [if_pos (by omega), Array.getElem?_extract, if_pos (by omega)]
        simp
    · have r5' : ¬ (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / E)).toNat ≤
          (UInt.ofNat 64 n).toNat := by rw [← hnumU]; exact r5
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64] at r5'
      have hroomK : E * (n + 1) ≤ old.data.size := by
        rcases hE with rfl | rfl <;> omega
      refine ⟨m, bv, ?_, fun k => run_growAtC_keep hes hE r1 r2 r3 r4 r5⟩
      exact
        { size_le := Nat.le_refl _
          kept := keptOut_refl _ _ _
          fresh := fun i blk hi hb _ => absurd (Array.getElem?_eq_some_iff.mp hb).1 (by omega)
          list := hbl
          size := rfl
          flds := fun β _ o v _ hf => hf
          ptr := hptr
          nebl := hvl
          blk := hvb
          room := by rw [blockOf_eq hob]; exact hroomK
          how := .inl ⟨rfl, rfl⟩
          was := fun i blk hq hb hlive => by
            cases hq
            rw [hob] at hb
            cases hb
            exact hok }

end Equiv.Tree
