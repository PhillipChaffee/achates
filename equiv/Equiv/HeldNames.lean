import Equiv.StrListLoop
import Equiv.Freed
import Equiv.TreeGrow
import Equiv.Regrow
import Equiv.Keeps
import Equiv.BstrRef
import Equiv.SimFrame
import Equiv.SimListed

/-!
# A function that fills a list of names, with other lists beside it

`stream_lavf.c`'s `get_safe_protocols` and `get_unsafe_protocols`, and
`stream.c`'s `stream_get_proto_list`, append copies of names to a talloc
array of their own (`MP_TARRAY_APPEND`), read the names from lists that
their callees made, and free those lists.

`NamesHeld m p l n e qs M` is the memory `M` of such a function, called at `m`:

* every block of `m` is as it was;
* `p` is the function's own array, NULL before the first append. It has
  room for `n` pointers, holds the names `l`, and NULL after them where
  `e` is true;
* `qs` are the callees' lists still there: the block of each array and
  its names;
* every other live block is a name in one of these arrays, whose parent
  is that array.

There is a rule for each thing such a function does: a callee's list
(`NamesHeld.call`), room for one more pointer (`NamesHeld.room`), a copy of a name
(`NamesHeld.dup`), its pointer stored (`NamesHeld.put`), the NULL at the end
(`NamesHeld.close`), and a list freed (`NamesHeld.free`). At the end `NamesHeld` says
what the theorem of the function asks (`NamesHeld.names`, `NamesHeld.unchanged`).
-/

namespace Equiv
open Achates Tree

/-- The bytes of a name of the port. -/
abbrev NameVec := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- The live block `b` has no parent: the array of a list. -/
def Alone (M : Mem) (b : Nat) : Prop :=
  ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.parent = none

/-- `q` is the start of a block under the block `b`, with the bytes of `v`
and a NUL. -/
def Under (M : Mem) (b : Nat) (q : Ptr) (v : NameVec) : Prop :=
  ∃ c blk, q = .obj c 0 ∧ M.blocks[c]? = some blk ∧ blk.live = true ∧ blk.parent = some b ∧
    IsCStr M q v.slice

/-- The array at the start of the block `b` holds the names `l`. -/
def NamesAt (M : Mem) (b : Nat) (l : List NameVec) : Prop :=
  ∀ i (h : i < l.length), ∃ q, FieldIs M (.obj b 0) ((8 * i : Nat) : Int) Ptr q ∧ Under M b q l[i]

/-- The pointer at place `n` of the array is NULL. -/
def EndsAt (M : Mem) (b n : Nat) : Prop := FieldIs M (.obj b 0) ((8 * n : Nat) : Int) Ptr .null

/-- The block `b` is an array with no parent and room for `n` pointers,
which a store may write. -/
def RoomAt (M : Mem) (b n : Nat) : Prop :=
  ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.parent = none ∧ blk.kind = .talloc ∧
    blk.readonly = false ∧ blk.align = 16 ∧ 8 * n ≤ blk.data.size ∧ blk.data.size < 2 ^ 64

/-- `i` is the array at `p` or one of `qs`. -/
def Rooted (p : Ptr) (qs : List (Nat × List NameVec)) (i : Nat) : Prop :=
  p = .obj i 0 ∨ ∃ x ∈ qs, x.1 = i

/-- The memory `M` of a function called at `m` that fills the array at `p`
and holds the lists `qs` (see the top of the module). -/
structure NamesHeld (m : Mem) (p : Ptr) (l : List NameVec) (n : Nat) (e : Bool)
    (qs : List (Nat × List NameVec)) (M : Mem) : Prop where
  size : m.blocks.size ≤ M.blocks.size
  same : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  before : ParentsIn m
  parents : ParentsIn M
  tree : ∀ i blk, m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ blk.dtor = none ∧
      ((Rooted p qs i ∧ blk.parent = none) ∨ ∃ b, Rooted p qs b ∧ blk.parent = some b)
  own : (p = .null ∧ l = [] ∧ n = 0 ∧ e = false) ∨ ∃ b, p = .obj b 0 ∧ m.blocks.size ≤ b ∧
    RoomAt M b n ∧ NamesAt M b l ∧ (e = true → EndsAt M b l.length)
  others : ∀ x ∈ qs, m.blocks.size ≤ x.1 ∧ Alone M x.1 ∧ NamesAt M x.1 x.2 ∧
    EndsAt M x.1 x.2.length
  nodup : (qs.map Prod.fst).Nodup
  apart : ∀ x ∈ qs, p ≠ .obj x.1 0

section
variable {m M M' : Mem} {p : Ptr} {l : List NameVec} {n b : Nat} {e : Bool}
  {qs : List (Nat × List NameVec)}

theorem Under.frame {q : Ptr} {v : NameVec} (h : Under M b q v)
    (hc : ∀ (c : Nat) (blk : Block), M.blocks[c]? = some blk → blk.live = true →
      blk.parent = some b → M'.blocks[c]? = some blk) : Under M' b q v := by
  obtain ⟨c, blk, rfl, h1, h2, h3, h4⟩ := h
  have h5 := hc c blk h1 h2 h3
  exact ⟨c, blk, rfl, h5, h2, h3, region_frame_at h4 fun _ => h5.trans h1.symm⟩

theorem NamesAt.frame (h : NamesAt M b l) (hb : M'.blocks[b]? = M.blocks[b]?)
    (hc : ∀ (c : Nat) (blk : Block), M.blocks[c]? = some blk → blk.live = true →
      blk.parent = some b → M'.blocks[c]? = some blk) : NamesAt M' b l := fun i hi => by
  obtain ⟨q, h1, h2⟩ := h i hi
  exact ⟨q, strList_fieldIs_on hb h1, h2.frame hc⟩

theorem NamesAt.list (h : NamesAt M b l) (he : EndsAt M b l.length) : StrList M (.obj b 0) l :=
  ⟨fun i hi => by
    obtain ⟨q, h1, c, blk, h2, h3, h4, h5, h6⟩ := h i hi
    exact ⟨q, h1, h6⟩, he⟩

theorem RoomAt.mono {n' : Nat} (h : RoomAt M b n) (hn : n' ≤ n) : RoomAt M b n' := by
  obtain ⟨blk, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨blk, h1, h2, h3, h4, h5, h6, by omega, h8⟩

theorem getElem?_lt {bs : Array Block} {i : Nat} {blk : Block} (h : bs[i]? = some blk) :
    i < bs.size := (Array.getElem?_eq_some_iff.mp h).1

/-- A function's memory when it starts. -/
theorem NamesHeld.start (hm : ParentsIn m) : NamesHeld m .null [] 0 false [] m where
  size := Nat.le_refl _
  same _ _ := rfl
  before := hm
  parents := hm
  tree i blk hi hb _ := absurd (getElem?_lt hb) (Nat.not_lt.mpr hi)
  own := .inl ⟨rfl, rfl, rfl, rfl⟩
  others _ h := by cases h
  nodup := List.nodup_nil
  apart _ h := by cases h

/-- A live block of the function's memory that names a parent names a block. -/
theorem NamesHeld.parent_lt (h : NamesHeld m p l n e qs M) {i j : Nat} {blk : Block}
    (hb : M.blocks[i]? = some blk) (hl : blk.live = true) (hp : blk.parent = some j) :
    j < M.blocks.size := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact h.parents i hi hl j hp

/-- The caller's memory is there as it was. -/
theorem NamesHeld.frame (h : NamesHeld m p l n e qs M) {q : Ptr} {l' : List NameVec} (hq : StrList m q l') :
    StrList M q l' := hq.frame h.same

theorem NamesHeld.cstr (h : NamesHeld m p l n e qs M) {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hq : IsCStr m q s) : IsCStr M q s := region_frame hq h.same

theorem NamesHeld.statics {init : Achates.M Unit} (h : NamesHeld m p l n e qs M) (hs : StaticsReady init m) :
    StaticsReady init M := by
  obtain ⟨m0, h0, h1, h2⟩ := hs
  refine ⟨m0, h0, Nat.le_trans h1 h.size, fun i hi => ?_⟩
  rw [h.same i (Nat.lt_of_lt_of_le hi h1)]
  exact h2 i hi

/-- One of the callees' lists. -/
theorem NamesHeld.list (h : NamesHeld m p l n e qs M) {y : List NameVec} (hx : (b, y) ∈ qs) :
    StrList M (.obj b 0) y := by
  obtain ⟨-, -, h1, h2⟩ := h.others _ hx
  exact h1.list h2

/-- A callee's new list. -/
theorem NamesHeld.call {k : Nat} {r : Ptr} {y : List NameVec} (h : NamesHeld m p l n e qs M)
    (hN : NewNames k M M' r y) :
    ∃ b, r = .obj b 0 ∧ NamesHeld m p l n e ((b, y) :: qs) M' ∧ Names k y := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, ⟨b, rfl, hbM, hL, hc⟩, hk⟩ := hN
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [h2 i hi, Array.getElem?_eq_getElem hi]
  have hkeep : ∀ (c : Nat) (blk : Block), M.blocks[c]? = some blk → M'.blocks[c]? = some blk :=
    fun c blk hb => (hold c (getElem?_lt hb)).trans hb
  have hNA : NamesAt M' b y := fun i hi => by
    obtain ⟨q, hq, hs⟩ := hL.1 i hi
    obtain ⟨c, blk, hf, hb, hp⟩ := hc i hi
    have hqc : q = .obj c 0 := (strAt_of_fieldIs hq).symm.trans (strAt_of_fieldIs hf)
    subst hqc
    obtain ⟨b', o', blk', he, hb', hl', -⟩ := id hs
    cases he
    cases hb.symm.trans hb'
    exact ⟨_, hq, c, blk, rfl, hb, hl', hp, hs⟩
  have hroot : Alone M' b := by
    obtain ⟨t, ht, -⟩ := hL.2
    obtain ⟨b', off, he, -, hok⟩ := run_add_ok_obj ht
    cases he
    obtain ⟨blk, hb, hl⟩ := addOk_live hok
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    refine ⟨_, hb, hl, ?_⟩
    rcases h4 b hi hbM hl with ⟨-, hp⟩ | ⟨b', he, hne, -⟩
    · exact hp
    · cases he
      exact absurd rfl hne
  have hnew : ∀ i, Rooted p qs i → i < M.blocks.size := by
    rintro i (rfl | ⟨x, hx, rfl⟩)
    · rcases h.own with ⟨hp, -⟩ | ⟨b', hp, -, ⟨blk, hb, -⟩, -⟩
      · cases hp
      · cases hp
        exact getElem?_lt hb
    · obtain ⟨-, ⟨blk, hb, -⟩, -⟩ := h.others x hx
      exact getElem?_lt hb
  have hR : ∀ i, Rooted p qs i → Rooted p ((b, y) :: qs) i := by
    rintro i (hp | ⟨x, hx, hi⟩)
    · exact .inl hp
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hi⟩
  have hRb : Rooted p ((b, y) :: qs) b := .inr ⟨_, List.mem_cons_self .., rfl⟩
  refine ⟨b, rfl, ?_, hk⟩
  refine ⟨Nat.le_trans h.size h1, fun i hi => (hold i (Nat.lt_of_lt_of_le hi h.size)).trans
    (h.same i hi), h.before, h5, fun i blk hi hb hl => ?_, ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
    · obtain ⟨g1, g2, g3⟩ := h.tree i blk hi ((hold i hlt).symm.trans hb) hl
      refine ⟨g1, g2, g3.imp (fun g => ⟨hR i g.1, g.2⟩) ?_⟩
      rintro ⟨b', g, g'⟩
      exact ⟨b', hR b' g, g'⟩
    · obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨g1, g2, -⟩ := h3 i hi' hnl hl
      refine ⟨g1, g2, ?_⟩
      rcases h4 i hi' hnl hl with ⟨he, hp⟩ | ⟨b', he, -, hp⟩
      · cases he
        exact .inl ⟨hRb, hp⟩
      · cases he
        exact .inr ⟨b, hRb, hp⟩
  · refine h.own.imp_right ?_
    rintro ⟨b', g1, g2, ⟨blk, g3, g4⟩, g5, g6⟩
    have hb' := hold b' (getElem?_lt g3)
    exact ⟨b', g1, g2, ⟨blk, hb'.trans g3, g4⟩, g5.frame hb' fun c blk hc _ _ => hkeep c blk hc,
      fun he => strList_fieldIs_on hb' (g6 he)⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Nat.le_trans h.size hbM, hroot, hNA, hL.2⟩
    · obtain ⟨g1, ⟨blk, g2, g3⟩, g4, g5⟩ := h.others x hx
      have hb' := hold x.1 (getElem?_lt g2)
      exact ⟨g1, ⟨blk, hb'.trans g2, g3⟩, g4.frame hb' fun c blk hc _ _ => hkeep c blk hc,
        strList_fieldIs_on hb' g5⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, h.nodup⟩
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hx
    have := hnew b (.inr ⟨x, hx, he⟩)
    omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · intro hp
      have := hnew b (.inl hp)
      omega
    · exact h.apart x hx

/-! ## The function's own array -/

/-- A pointer of an array, in a block with the same bytes there. -/
theorem slot_of {b' i : Nat} {blk blk' : Block} {q : Ptr} (hb : M.blocks[b]? = some blk)
    (h : FieldIs M (.obj b 0) ((8 * i : Nat) : Int) Ptr q) (hb' : M'.blocks[b']? = some blk')
    (hl : blk'.live = true) (ha : blk'.align = 16) (hs : 8 * i + 8 ≤ blk'.data.size)
    (hd : ∀ j, 8 * i ≤ j → j < 8 * i + 8 → blk'.data[j]? = blk.data[j]?) :
    FieldIs M' (.obj b' 0) ((8 * i : Nat) : Int) Ptr q := by
  obtain ⟨blk0, hb0, h1, h2, h3, h4, h5⟩ := fieldIs_blk.mp h
  cases hb.symm.trans hb0
  have ho : (0 + ((8 * i : Nat) : Int)).toNat = 8 * i := by omega
  rw [ho] at h5
  have hsz : CVal.size Ptr = 8 := rfl
  have hal : CVal.align Ptr = 8 := rfl
  rw [hsz] at h3 h5
  refine fieldIs_blk.mpr ⟨blk', hb', hl, by omega, by rw [hsz]; omega, .inr ?_, ?_⟩
  · rw [ho, hal, ha]
    omega
  · rw [ho, hsz, ← h5]
    congr 1
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_extract, Array.getElem?_extract]
    by_cases hj : j < 8
    · rw [if_pos (by omega), if_pos (by omega), hd _ (by omega) (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]

theorem write_extract (d bs : Array MByte) (o : Nat) (h : o + bs.size ≤ d.size) :
    (write d o bs).extract o (o + bs.size) = bs := by
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_extract, Loop.write_get]
  split
  · rw [if_pos (by omega)]
    congr 1
    omega
  · rename_i hj
    rw [Loop.size_write] at hj
    exact (Array.getElem?_eq_none (by omega)).symm

/-- `Talloc.ta_calc_array_size` for the room `MP_TARRAY_GROW` asks. -/
theorem run_array_size8 (n : Nat) (h : n < 2 ^ 21) (m : Mem) :
    (Talloc.ta_calc_array_size 8 ((UInt.ofNat 64 n + 1) * 2)).run m =
      .ok ((8 : U64) * ((UInt.ofNat 64 n + 1) * 2), m) := by
  unfold Talloc.ta_calc_array_size
  have h8 : (8 : U64).toNat = 8 := rfl
  simp only [h8, prealloc_size n h]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem grow_size8 (n : Nat) (h : n < 2 ^ 21) :
    ((8 : U64) * ((UInt.ofNat 64 n + 1) * 2)).bv.toNat = 16 * (n + 1) := by
  show (BitVec.ofNat 64 8 * ((BitVec.ofNat 64 n + BitVec.ofNat 64 1) * BitVec.ofNat 64 2)).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem udiv8 (sz : U64) : UInt.div sz (8 : U64) = .ok (UInt.ofNat 64 (sz.toNat / 8)) := by
  unfold UInt.div
  have : (8 : U64).toNat = 8 := rfl
  rw [this]
  rfl

/-- An `int` count is its value. -/
theorem i32_of_toInt {q : I32} {n : Nat} (h : SInt.toInt q = (n : Int)) :
    q = SInt.ofInt 32 (n : Int) := by
  rw [← h]
  show q = ⟨BitVec.ofInt 32 q.bv.toInt⟩
  rw [BitVec.ofInt_toInt]

/-- `MP_TARRAY_GROW` on the array `p` of pointers with `num` in use. -/
abbrev roomC (loc : Ptr) (fuel : Nat) (p : Ptr) (num : I32) : Achates.M Ptr :=
  forIn (Fuel.mk fuel) p fun _ p => do
    let p ← forIn Once.mk p fun _ p => do
      let t1 : U64 ← Talloc.ta_get_size p
      let t2 : U64 ← UInt.div t1 (8 : U64)
      if decide (SInt.toU 64 num ≥ t2) then do
        let p ← forIn (Fuel.mk fuel) p fun _ p => do
          let p ← forIn Once.mk p fun _ p => do
            let t3 : U64 ← Talloc.ta_calc_prealloc_elems (SInt.toU 64 num)
            let t4 : U64 ← Talloc.ta_calc_array_size (8 : U64) t3
            let t5 : Ptr ← Talloc.ta_xrealloc_size Ptr.null p t4
            let t6 : Ptr ← Talloc.ta_dbg_set_loc t5 loc
            pure (ForInStep.yield t6)
          if !((0 : I32) != 0) then pure (ForInStep.done p) else pure (ForInStep.yield p)
        pure (ForInStep.yield p)
      else pure (ForInStep.yield p)
    if !((0 : I32) != 0) then pure (ForInStep.done p) else pure (ForInStep.yield p)

theorem run_roomC_keep {num : I32} {loc : Ptr} {k : Nat} {sz : U64}
    (h4 : (Talloc.ta_get_size p).run M = .ok (sz, M))
    (h5 : ¬ (SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / 8))) :
    (roomC loc (k + 1) p num).run M = .ok (p, M) := by
  simp only [roomC, fuel_succ, once_forIn, StateT.run_bind, h4, except_bind_ok,
    run_liftM_ok (udiv8 sz), h5, decide_false, Bool.false_eq_true, ite_false, StateT.run_pure,
    except_pure, zero_ne_zero_i32, Bool.not_false, ite_true]

theorem run_roomC_move {q : Ptr} {num : I32} {loc : Ptr} {k : Nat} {sz n1 n2 : U64}
    (h4 : (Talloc.ta_get_size p).run M = .ok (sz, M))
    (h5 : SInt.toU 64 num ≥ UInt.ofNat 64 (sz.toNat / 8))
    (h6 : (Talloc.ta_calc_prealloc_elems (SInt.toU 64 num)).run M = .ok (n1, M))
    (h7 : (Talloc.ta_calc_array_size 8 n1).run M = .ok (n2, M))
    (h8 : (Talloc.ta_realloc_size .null p n2).run M = .ok (q, M'))
    (h9 : (Talloc.ta_dbg_set_loc q loc).run M' = .ok (q, M')) :
    (roomC loc (k + 1) p num).run M = .ok (q, M') := by
  simp only [roomC, fuel_succ, once_forIn, StateT.run_bind, h4, except_bind_ok,
    run_liftM_ok (udiv8 sz), h5, decide_true, ite_true, StateT.run_pure,
    except_pure, zero_ne_zero_i32, Bool.not_false, h6, h7, ta_xrealloc_eq, h8, h9]

theorem Rooted.move {b' i : Nat} (h : Rooted (.obj b 0) qs i) (hi : i ≠ b) :
    Rooted (.obj b' 0) qs i := by
  rcases h with h | h
  · cases h
    exact absurd rfl hi
  · exact .inr h

/-- Room for one more pointer: the array is there, big enough. -/
theorem NamesHeld.room (h : NamesHeld m p l n false qs M) {num : I32} (hn : SInt.toInt num = (l.length : Int))
    (hl : l.length < 2 ^ 20) (loc : Ptr) :
    ∃ b M', (∀ k, (roomC loc (k + 1) p num).run M = .ok (.obj b 0, M')) ∧
      NamesHeld m (.obj b 0) l (l.length + 1) false qs M' := by
  obtain rfl := i32_of_toInt hn
  have hnumU := toU64_ofInt32 l.length (by omega)
  have r6 := run_prealloc l.length (by omega) M
  have r7 := run_array_size8 l.length (by omega) M
  have hS := grow_size8 l.length (by omega)
  rcases h.own with ⟨rfl, rfl, rfl, -⟩ | ⟨b, rfl, hbm, ⟨old, hob, hol, hop, hok, hor, hoa, hon, ho64⟩,
    hNA, -⟩
  · -- no array yet
    have r4 : (Talloc.ta_get_size .null).run M = .ok (0, M) := run_ta_get_size_null M
    have r5 : SInt.toU 64 (SInt.ofInt 32 (([] : List NameVec).length : Int)) ≥
        UInt.ofNat 64 ((0 : U64).toNat / 8) := by
      show (UInt.ofNat 64 ((0 : U64).toNat / 8)).toNat ≤ _
      exact Nat.zero_le _
    have r8 := s_ta_realloc_null (m := M) (ctx := .null) (.inl rfl)
      ((8 : U64) * ((UInt.ofNat 64 ([] : List NameVec).length + 1) * 2))
      (by rw [hS]; omega) (by rw [hS]; simp [Mem.allocLimit])
    rw [hS] at r8
    refine ⟨M.blocks.size, _, fun k => run_roomC_move r4 r5 (by rw [hnumU]; exact r6) r7 r8
      (run_ta_dbg_set_loc (.inr ⟨_, _, rfl, Array.getElem?_push_size, rfl, rfl⟩) loc), ?_⟩
    have hold : ∀ i, i < M.blocks.size → (M.blocks.push
        { data := Array.replicate (16 * (([] : List NameVec).length + 1)) .undef, align := 16,
          kind := .talloc, parent := parentOf .null })[i]? = M.blocks[i]? :=
      fun i hi => push_get_lt M _ hi
    refine ⟨by simp only [Array.size_push]; have := h.size; omega,
      fun i hi => (hold i (Nat.lt_of_lt_of_le hi h.size)).trans (h.same i hi), h.before, ?_, ?_, ?_,
      fun x hx => ?_, h.nodup, fun x hx he => ?_⟩
    · intro i hi hil q hq
      simp only [Array.size_push] at hi ⊢
      rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
      · rw [Array.getElem_push_lt hlt] at hq hil
        have := h.parents i hlt hil q hq
        omega
      · obtain rfl : i = M.blocks.size := by omega
        rw [Array.getElem_push_eq] at hq
        cases hq
    · intro i blk hi hb hbl
      rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
      · obtain ⟨g1, g2, g3⟩ := h.tree i blk hi ((hold i hlt).symm.trans hb) hbl
        refine ⟨g1, g2, g3.imp (fun g => ⟨?_, g.2⟩) ?_⟩
        · exact .inr (g.1.resolve_left (by simp))
        · rintro ⟨b', g, g'⟩
          exact ⟨b', .inr (g.resolve_left (by simp)), g'⟩
      · obtain rfl : i = M.blocks.size := by
          have := getElem?_lt hb
          simp only [Array.size_push] at this
          omega
        cases (Array.getElem?_push_size (xs := M.blocks)).symm.trans hb
        exact ⟨rfl, rfl, .inl ⟨.inl rfl, rfl⟩⟩
    · refine .inr ⟨_, rfl, h.size, ⟨_, Array.getElem?_push_size, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩,
        fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩ <;> simp
    · obtain ⟨g1, ⟨blk, g2, g3⟩, g4, g5⟩ := h.others x hx
      have hb' := hold x.1 (getElem?_lt g2)
      exact ⟨g1, ⟨blk, hb'.trans g2, g3⟩,
        g4.frame hb' fun c blk hc _ _ => (hold c (getElem?_lt hc)).trans hc,
        strList_fieldIs_on hb' g5⟩
    · obtain ⟨-, ⟨blk, g2, -⟩, -⟩ := h.others x hx
      have := getElem?_lt g2
      injection he with he
      omega
  · have hblt := getElem?_lt hob
    have hsize : ∀ z : Nat, z < 2 ^ 64 → (UInt.ofNat 64 ((UInt.ofNat 64 z).toNat / 8)).toNat ≤
        (UInt.ofNat 64 l.length).toNat → z < 16 * (l.length + 1) := by
      intro z h64 hz
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64, Nat.mod_eq_of_lt h64,
        Nat.mod_eq_of_lt (show z / 8 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show l.length < 2 ^ 64 by omega)] at hz
      omega
    have r4 := run_ta_get_size_obj hob hol hok
    by_cases r5 : SInt.toU 64 (SInt.ofInt 32 (l.length : Int)) ≥
        UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 8)
    · have r5' : (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 8)).toNat ≤
          (UInt.ofNat 64 l.length).toNat := by rw [← hnumU]; exact r5
      have hsz : old.data.size < 16 * (l.length + 1) := hsize _ ho64 r5'
      have r8 := run_ta_realloc_obj (ctx := .null) hob hol hok
        ((8 : U64) * ((UInt.ofNat 64 l.length + 1) * 2))
        (by show BitVec.toNat _ ≠ 0; rw [hS]; omega)
        (by show BitVec.toNat _ < _; rw [hS]; unfold Mem.allocLimit; omega)
        (by show _ ≠ BitVec.toNat _; rw [hS]; omega)
      rw [show ((8 : U64) * ((UInt.ofNat 64 l.length + 1) * 2)).toNat = 16 * (l.length + 1) from hS]
        at r8
      obtain ⟨s, hs⟩ : ∃ s, s = 16 * (l.length + 1) := ⟨_, rfl⟩
      rw [← hs] at r8 hsz
      have hget : ∀ i, (regrown M.blocks b old s)[i]? =
          if i = M.blocks.size then some (moved old s)
          else if b = i then (M.blocks[i]?).map (fun blk => kill (reparent b M.blocks.size blk))
          else (M.blocks[i]?).map (reparent b M.blocks.size) := by
        intro i
        rw [regrown_getElem?, reparent_other b _ (moved old s) (by simp [moved, hop])]
      have hnew : (regrown M.blocks b old s)[M.blocks.size]? = some (moved old s) := by
        rw [hget, if_pos rfl]
      -- A block that does not name the array as its parent, and is not it, stays.
      have hkeep : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → i ≠ b →
          (blk.live = true → blk.parent ≠ some b) →
          (regrown M.blocks b old s)[i]? = some blk := by
        intro i blk hi hib hp
        rw [hget, if_neg (by have := getElem?_lt hi; omega), if_neg (Ne.symm hib), hi]
        exact congrArg some (reparent_ne hp)
      refine ⟨M.blocks.size, _, fun k => run_roomC_move r4 r5 (by rw [hnumU]; exact r6) r7 r8
        (run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc), ?_⟩
      -- The block each live block of the new memory was.
      have hback : ∀ (i : Nat) (blk : Block), (regrown M.blocks b old s)[i]? = some blk →
          blk.live = true → (i = M.blocks.size ∧ blk = moved old s) ∨
            (i ≠ b ∧ ∃ blk0, M.blocks[i]? = some blk0 ∧ blk = reparent b M.blocks.size blk0) := by
        intro i blk hi hbl
        rw [hget] at hi
        split at hi
        · rename_i hiM
          exact .inl ⟨hiM, (Option.some.inj hi).symm⟩
        · split at hi
          · cases hM : M.blocks[i]? with
            | none => simp [hM] at hi
            | some x =>
              rw [hM] at hi
              cases hi
              have : (kill (reparent b M.blocks.size x)).live = true := hbl
              rw [kill_live] at this
              cases this
          · rename_i hib
            cases hM : M.blocks[i]? with
            | none => simp [hM] at hi
            | some x =>
              rw [hM] at hi
              exact .inr ⟨Ne.symm hib, x, rfl, (Option.some.inj hi).symm⟩
      refine ⟨by simp only [regrown_size]; have := h.size; omega, fun i hi => ?_, h.before, ?_,
        fun i blk hi hb hbl => ?_, ?_, fun x hx => ?_, h.nodup, fun x hx he => ?_⟩
      · have hi' := Nat.lt_of_lt_of_le hi h.size
        have hM : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi'
        refine (hkeep i _ hM (by omega) fun hl hp => ?_).trans (hM.symm.trans (h.same i hi))
        have hm := h.same i hi
        rw [hM, Array.getElem?_eq_getElem hi] at hm
        rw [Option.some.inj hm] at hl hp
        have := h.before i hi hl b hp
        omega
      · intro i hi hil q hq
        have hi' : (regrown M.blocks b old s)[i]? = some ((regrown M.blocks b old s)[i]'hi) :=
          Array.getElem?_eq_getElem hi
        rw [show ({ M with blocks := regrown M.blocks b old s } : Mem).blocks.size =
          M.blocks.size + 1 from regrown_size _ _ _ _]
        have key : ∀ (j : Nat) (blk : Block), M.blocks[j]? = some blk → blk.live = true →
            (reparent b M.blocks.size blk).parent = some q → q < M.blocks.size + 1 := by
          intro j blk hj hl hp
          unfold reparent at hp
          split at hp
          · cases hp
            omega
          · have := h.parent_lt hj hl hp
            omega
        change ((regrown M.blocks b old s)[i]'hi).live = true at hil
        change ((regrown M.blocks b old s)[i]'hi).parent = some q at hq
        rcases hback i _ hi' hil with ⟨-, he⟩ | ⟨-, x, hx, he⟩
        · rw [he] at hq
          simp [moved, hop] at hq
        · rw [he] at hq hil
          exact key i x hx (by rwa [reparent_live] at hil) hq
      · rcases hback i blk hb hbl with ⟨rfl, rfl⟩ | ⟨hib, x, hx, rfl⟩
        · exact ⟨rfl, (h.tree b old hbm hob hol).2.1, .inl ⟨.inl rfl, hop⟩⟩
        · obtain ⟨g1, g2, g3⟩ := h.tree i x hi hx (by rwa [reparent_live] at hbl)
          refine ⟨by rwa [reparent_kind], by rwa [reparent_dtor], ?_⟩
          rcases g3 with ⟨g, g'⟩ | ⟨b', g, g'⟩
          · exact .inl ⟨g.move hib, by rw [reparent_other _ _ _ (by rw [g']; simp)]; exact g'⟩
          · by_cases hbb : b' = b
            · subst hbb
              refine .inr ⟨_, .inl rfl, ?_⟩
              unfold reparent
              rw [if_pos (by simp [g', show x.live = true by rwa [reparent_live] at hbl])]
            · exact .inr ⟨b', g.move hbb, by
                rw [reparent_other _ _ _ (by rw [g']; simpa using hbb)]; exact g'⟩
      · refine .inr ⟨_, rfl, h.size, ⟨_, hnew, rfl, hop, rfl, rfl, rfl,
          by rw [moved_size]; omega, by rw [moved_size]; omega⟩, fun i hi => ?_, by simp⟩
        obtain ⟨q, hq, c, x, rfl, hc, hcl, hcp, hcs⟩ := hNA i hi
        have hcb : c ≠ b := fun he => by
          subst he
          cases hob.symm.trans hc
          rw [hop] at hcp
          cases hcp
        have hc' : (regrown M.blocks b old s)[c]? = some (reparent b M.blocks.size x) := by
          rw [hget, if_neg (by have := getElem?_lt hc; omega), if_neg (Ne.symm hcb), hc]
          rfl
        refine ⟨_, slot_of hob hq hnew rfl rfl (by rw [moved_size]; omega) fun j h1 h2 => ?_,
          c, _, rfl, hc', by rwa [reparent_live], ?_, ?_⟩
        · have hj : j < old.data.size := by
            obtain ⟨blk0, hb0, -, -, g3, -⟩ := fieldIs_blk.mp hq
            cases hob.symm.trans hb0
            have : CVal.size Ptr = 8 := rfl
            omega
          simp only [moved]
          rw [Loop.write_get]
          simp only [Array.size_extract, Array.size_replicate]
          rw [if_pos (by omega), Array.getElem?_extract, if_pos (by omega)]
          simp
        · unfold reparent
          rw [if_pos (by simp [hcp, hcl])]
        · obtain ⟨b', o', blk0, he, hb0, hl0, h00, h1, h2⟩ := hcs
          cases he
          cases hc.symm.trans hb0
          exact ⟨c, 0, _, rfl, hc', by rwa [reparent_live], h00, by rwa [reparent_data],
            by rwa [reparent_data]⟩
      · obtain ⟨g1, ⟨blk, g2, g3, g4⟩, g5, g6⟩ := h.others x hx
        have hxb : x.1 ≠ b := fun he => h.apart x hx (by rw [he])
        have hb' := (hkeep x.1 blk g2 hxb (fun _ => by rw [g4]; simp))
        refine ⟨g1, ⟨blk, hb', g3, g4⟩, g5.frame (hb'.trans g2.symm) fun c y hc hcl hcp => ?_,
          strList_fieldIs_on (hb'.trans g2.symm) g6⟩
        refine hkeep c y hc (fun he => ?_) (fun _ => by rw [hcp]; simpa using hxb)
        subst he
        cases hob.symm.trans hc
        rw [hop] at hcp
        cases hcp
      · obtain ⟨-, ⟨blk, g2, -⟩, -⟩ := h.others x hx
        have := getElem?_lt g2
        injection he with he
        omega
    · refine ⟨b, M, fun k => run_roomC_keep r4 r5, ?_⟩
      have r5' : ¬ (UInt.ofNat 64 ((UInt.ofNat 64 old.data.size).toNat / 8)).toNat ≤
          (UInt.ofNat 64 l.length).toNat := by rw [← hnumU]; exact r5
      rw [toNat_ofNat64, toNat_ofNat64, toNat_ofNat64] at r5'
      exact { h with own := .inr ⟨b, rfl, hbm, ⟨old, hob, hol, hop, hok, hor, hoa, by omega, ho64⟩,
        hNA, by simp⟩ }

/-- The function's own array, once it is there. -/
theorem NamesHeld.own_at (h : NamesHeld m (.obj b 0) l n e qs M) : m.blocks.size ≤ b ∧ RoomAt M b n ∧
    NamesAt M b l ∧ (e = true → EndsAt M b l.length) := by
  rcases h.own with ⟨h1, -⟩ | ⟨b', h1, h2⟩
  · cases h1
  · cases h1
    exact h2

/-- A copy of a name, under the array. -/
theorem NamesHeld.dup (h : NamesHeld m (.obj b 0) l n e qs M) {q : Ptr} {v : NameVec}
    (hq : IsCStr M q v.slice) (hz : ∀ x ∈ v.val, x ≠ ⟨0⟩) (hl : v.val.length < 2 ^ 12) :
    ∃ q' M', (Talloc.ta_xstrdup (.obj b 0) q).run M = .ok (q', M') ∧
      NamesHeld m (.obj b 0) l n e qs M' ∧ Under M' b q' v := by
  obtain ⟨hbm, ⟨old, hob, hol, hop, hok, hor, hoa, hon, ho64⟩, hNA, hE⟩ := h.own_at
  obtain ⟨b1, o1, rfl⟩ := region_obj hq
  have r := Regrow.run_ta_xstrdup (M := M) (ctx := .obj b 0) (c := v.val)
    (.inr ⟨b, old, rfl, hob, hol, hok⟩) hq hz (by unfold allocBound; omega)
  have hold : ∀ (i : Nat) (nb y : Block), M.blocks[i]? = some y →
      ({ M with blocks := M.blocks.push nb } : Mem).blocks[i]? = some y :=
    fun i nb y hi => (push_get_lt M nb (getElem?_lt hi)).trans hi
  refine ⟨_, _, r, ?_, ?_⟩
  swap
  · exact ⟨_, _, rfl, Array.getElem?_push_size, rfl, rfl, Regrow.region_new _ _ _ rfl rfl⟩
  refine ⟨by simp only [Array.size_push]; have := h.size; omega, fun i hi => ?_, h.before, ?_,
    fun i blk hi hb hbl => ?_, ?_, fun x hx => ?_, h.nodup, h.apart⟩
  · exact (push_get_lt M _ (Nat.lt_of_lt_of_le hi h.size)).trans (h.same i hi)
  · intro i hi hil q hq
    simp only [Array.size_push] at hi ⊢
    rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
    · rw [Array.getElem_push_lt hlt] at hq hil
      have := h.parents i hlt hil q hq
      omega
    · obtain rfl : i = M.blocks.size := by omega
      rw [Array.getElem_push_eq] at hq
      cases hq
      have := getElem?_lt hob
      omega
  · rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
    · exact h.tree i blk hi ((push_get_lt M _ hlt).symm.trans hb) hbl
    · obtain rfl : i = M.blocks.size := by
        have := getElem?_lt hb
        simp only [Array.size_push] at this
        omega
      cases (Array.getElem?_push_size (xs := M.blocks)).symm.trans hb
      exact ⟨rfl, rfl, .inr ⟨b, .inl rfl, rfl⟩⟩
  · exact .inr ⟨b, rfl, hbm, ⟨old, hold b _ old hob, hol, hop, hok, hor, hoa, hon, ho64⟩,
      hNA.frame ((hold b _ old hob).trans hob.symm) fun c y hc _ _ => hold c _ y hc,
      fun he => strList_fieldIs_on ((hold b _ old hob).trans hob.symm) (hE he)⟩
  · obtain ⟨g1, ⟨blk, g2, g3⟩, g4, g5⟩ := h.others x hx
    exact ⟨g1, ⟨blk, hold x.1 _ blk g2, g3⟩,
      g4.frame ((hold x.1 _ blk g2).trans g2.symm) fun c y hc _ _ => hold c _ y hc,
      strList_fieldIs_on ((hold x.1 _ blk g2).trans g2.symm) g5⟩

/-- The address of the next pointer of the array. -/
theorem NamesHeld.slot (h : NamesHeld m (.obj b 0) l n e qs M) {q : I32} {k : Nat}
    (hq : SInt.toInt q = (k : Int)) (hk : k ≤ n) :
    (Ptr.add (.obj b 0) 8 (SInt.toInt q)).run M = .ok (.obj b ((8 * k : Nat) : Int), M) := by
  obtain ⟨-, ⟨old, hob, hol, -, -, -, -, hon, -⟩, -⟩ := h.own_at
  rw [hq, s_add]
  · congr 3
    push_cast
    omega
  · unfold AddOk
    rw [hob]
    exact ⟨hol, by omega, by push_cast; omega⟩

/-- A pointer stored after the names of the array: the array, its names
and that pointer, and all else, as they were. -/
theorem NamesHeld.store (h : NamesHeld m (.obj b 0) l n false qs M) (hn : l.length + 1 ≤ n) {q : Ptr}
    (hq1 : CVal.noBytes q = none) (hq2 : CVal.decode (α := Ptr) (CVal.encode q) = .ok q) :
    ∃ M', (Mem.store (.obj b ((8 * l.length : Nat) : Int)) q).run M = .ok ((), M') ∧
      NamesHeld m (.obj b 0) l n false qs M' ∧
      FieldIs M' (.obj b 0) ((8 * l.length : Nat) : Int) Ptr q ∧
      ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨hbm, ⟨old, hob, hol, hop, hok, hor, hoa, hon, ho64⟩, hNA, -⟩ := h.own_at
  have hsz : (CVal.encode q).size = 8 := CStr.size_encode_ptr q
  have hal : CVal.align Ptr = 8 := rfl
  have hacc : AccessOk M b ((8 * l.length : Nat) : Int) (CVal.encode q).size (CVal.align Ptr)
      true := by
    unfold AccessOk
    rw [hob, hsz, hal]
    exact ⟨hol, by omega, by push_cast; omega, fun _ => hor, .inr ⟨by omega, by simp [hoa]⟩⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = wr M b ((8 * l.length : Nat) : Int) (CVal.encode q) := ⟨_, rfl⟩
  have hst : (Mem.store (.obj b ((8 * l.length : Nat) : Int)) q).run M = .ok ((), M') := by
    rw [run_store_if M b _ _ hq1, if_pos hacc, hM']
  have hne : ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hM', wr_getElem?, if_neg (fun hc => hi hc.2.symm)]
  have hnew : M'.blocks[b]? = some { old with
      data := write old.data (8 * l.length) (CVal.encode q) } := by
    rw [hM', wr_getElem?, if_pos ⟨by omega, rfl⟩, hob]
    rfl
  have hsize : M'.blocks.size = M.blocks.size := by
    rw [hM']
    unfold wr
    split <;> simp
  have hback : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → ∃ blk0,
      M.blocks[i]? = some blk0 ∧ blk.live = blk0.live ∧ blk.kind = blk0.kind ∧
        blk.dtor = blk0.dtor ∧ blk.parent = blk0.parent := by
    intro i blk hi
    by_cases hib : i = b
    · subst hib
      cases hnew.symm.trans hi
      exact ⟨old, hob, rfl, rfl, rfl, rfl⟩
    · exact ⟨blk, (hne i hib).symm.trans hi, rfl, rfl, rfl, rfl⟩
  have hkid : ∀ (b' c : Nat) (y : Block), M.blocks[c]? = some y → y.live = true →
      y.parent = some b' → M'.blocks[c]? = some y := by
    intro b' c y hc _ hcp
    refine (hne c fun he => ?_).trans hc
    subst he
    cases hob.symm.trans hc
    rw [hop] at hcp
    cases hcp
  refine ⟨M', hst, ⟨by rw [hsize]; exact h.size, fun i hi => (hne i (by omega)).trans (h.same i hi),
    h.before, ?_, fun i blk hi hb hbl => ?_, ?_, fun x hx => ?_, h.nodup, h.apart⟩, ?_, hne⟩
  · intro i hi hl q' hq'
    obtain ⟨blk0, h0, g1, -, -, hp⟩ := hback i _ (Array.getElem?_eq_getElem hi)
    rw [hsize]
    exact h.parent_lt h0 (g1.symm.trans hl) (hp.symm.trans hq')
  · obtain ⟨blk0, h0, g1, g2, g3, g4⟩ := hback i blk hb
    rw [g2, g3, g4]
    exact h.tree i blk0 hi h0 (g1.symm.trans hbl)
  · refine .inr ⟨b, rfl, hbm, ⟨_, hnew, hol, hop, hok, hor, hoa, ?_, ?_⟩, fun i hi => ?_, by simp⟩
    · show 8 * n ≤ (write _ _ _).size
      rw [Loop.size_write]
      exact hon
    · show (write _ _ _).size < _
      rw [Loop.size_write]
      exact ho64
    · obtain ⟨q', hq', hU⟩ := hNA i hi
      refine ⟨q', slot_of hob hq' hnew hol hoa ?_ fun j h1 h2 => ?_, hU.frame fun c y => hkid b c y⟩
      · show _ ≤ (write _ _ _).size
        rw [Loop.size_write]
        omega
      · show (write _ _ _)[j]? = _
        rw [Loop.write_get, if_neg (by omega)]
  · obtain ⟨g1, ⟨blk, g2, g3⟩, g4, g5⟩ := h.others x hx
    have hxb : x.1 ≠ b := fun he => h.apart x hx (by rw [he])
    exact ⟨g1, ⟨blk, (hne _ hxb).trans g2, g3⟩, g4.frame (hne _ hxb) fun c y => hkid x.1 c y,
      strList_fieldIs_on (hne _ hxb) g5⟩
  · have hP : CVal.size Ptr = 8 := rfl
    refine fieldIs_blk.mpr ⟨_, hnew, hol, by omega, ?_, .inr ⟨by rw [hal]; omega, by rw [hal]; simp [hoa]⟩, ?_⟩
    · show _ ≤ (((write _ _ _).size : Nat) : Int)
      rw [Loop.size_write, hP]
      push_cast
      omega
    · show CVal.decode ((write _ _ _).extract _ _) = _
      have ho : (0 + ((8 * l.length : Nat) : Int)).toNat = 8 * l.length := by omega
      rw [ho, hP, ← hsz, write_extract _ _ _ (by rw [hsz]; omega)]
      exact hq2

/-- The copy's pointer goes after the names. -/
theorem NamesHeld.put (h : NamesHeld m (.obj b 0) l n false qs M) (hn : l.length + 1 ≤ n) {q : Ptr}
    {v : NameVec} (hU : Under M b q v) :
    ∃ M', (Mem.store (.obj b ((8 * l.length : Nat) : Int)) q).run M = .ok ((), M') ∧
      NamesHeld m (.obj b 0) (l ++ [v]) n false qs M' := by
  obtain ⟨c, blk, rfl, hc, hcl, hcp, hcs⟩ := hU
  obtain ⟨M', hst, h', hF, hne⟩ := h.store hn (q := .obj c 0) rfl (CStr.decode_encode_obj _ _)
  obtain ⟨-, ⟨old, hob, -, hop, -⟩, -⟩ := h.own_at
  have hcb : c ≠ b := fun he => by
    subst he
    cases hob.symm.trans hc
    rw [hop] at hcp
    cases hcp
  refine ⟨M', hst, { h' with own := ?_ }⟩
  obtain ⟨g1, g2, g3, -⟩ := h'.own_at
  refine .inr ⟨b, rfl, g1, g2, fun i hi => ?_, by simp⟩
  rcases Nat.lt_or_ge i l.length with hlt | hnl
  · rw [List.getElem_append_left hlt]
    exact g3 i hlt
  · obtain rfl : i = l.length := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact ⟨_, hF, c, blk, rfl, (hne c hcb).trans hc, hcl, hcp,
      region_frame_at hcs fun _ => hne c hcb⟩

/-- The NULL after the names. -/
theorem NamesHeld.close (h : NamesHeld m (.obj b 0) l n false qs M) (hn : l.length + 1 ≤ n) :
    ∃ M', (Mem.store (.obj b ((8 * l.length : Nat) : Int)) Ptr.null).run M = .ok ((), M') ∧
      NamesHeld m (.obj b 0) l n true qs M' := by
  obtain ⟨M', hst, h', hF, -⟩ := h.store hn (q := .null) rfl decode_encode_null
  refine ⟨M', hst, { h' with own := ?_ }⟩
  obtain ⟨g1, g2, g3, -⟩ := h'.own_at
  exact .inr ⟨b, rfl, g1, g2, g3, fun _ => hF⟩

/-! ## A call that leaves the memory as it is -/

/-- A callee that logs, say: what the function holds is held still. -/
theorem NamesHeld.still (h : NamesHeld m p l n e qs M) (hU : Unchanged M M') : NamesHeld m p l n e qs M' := by
  have hold : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → M'.blocks[i]? = some blk :=
    fun _ _ hb => Loop.unchanged_get hU hb
  have hsame : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  refine ⟨Nat.le_trans h.size hU.1, fun i hi => (hsame i (Nat.lt_of_lt_of_le hi h.size)).trans
    (h.same i hi), h.before, h.parents.unchanged hU, fun i blk hi hb hl => ?_, h.own.imp_right ?_,
    fun x hx => ?_, h.nodup, h.apart⟩
  · rcases Nat.lt_or_ge i M.blocks.size with hlt | hnl
    · exact h.tree i blk hi ((hsame i hlt).symm.trans hb) hl
    · obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU.2.2 i hi' hnl] at hl
      cases hl
  · rintro ⟨b, rfl, g1, ⟨blk, g2, g3⟩, g4, g5⟩
    have hb := (hold b blk g2).trans g2.symm
    exact ⟨b, rfl, g1, ⟨blk, hold b blk g2, g3⟩, g4.frame hb fun c y hc _ _ => hold c y hc,
      fun he => strList_fieldIs_on hb (g5 he)⟩
  · obtain ⟨g1, ⟨blk, g2, g3⟩, g4, g5⟩ := h.others x hx
    have hb := (hold x.1 blk g2).trans g2.symm
    exact ⟨g1, ⟨blk, hold x.1 blk g2, g3⟩, g4.frame hb fun c y hc _ _ => hold c y hc,
      strList_fieldIs_on hb g5⟩

/-! ## A list freed -/

theorem NamesHeld.free {xs ys : List (Nat × List NameVec)} {y : List NameVec}
    (h : NamesHeld m p l n e (xs ++ (b, y) :: ys) M) :
    ∃ M', (Talloc.ta_free (.obj b 0)).run M = .ok ((), M') ∧ NamesHeld m p l n e (xs ++ ys) M' := by
  have hx : (b, y) ∈ xs ++ (b, y) :: ys := by simp
  obtain ⟨hbm, ⟨old, hob, hol, hop⟩, -⟩ := h.others _ hx
  have hblt := getElem?_lt hob
  obtain ⟨hok, hod, -⟩ := h.tree b old hbm hob hol
  have hsub : ∀ x ∈ xs ++ ys, x ∈ xs ++ (b, y) :: ys := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
  have hnd := h.nodup
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append]
    at hnd
  have hbne : ∀ x ∈ xs ++ ys, x.1 ≠ b := fun x hx he => hnd.1 (List.mem_map.mpr ⟨x, hx, he⟩)
  -- The tree of the array: itself and its names.
  have htree : ∀ i, InTree M b i ↔ i = b ∨ ∃ blk, M.blocks[i]? = some blk ∧ blk.live = true ∧
      blk.kind = .talloc ∧ blk.parent = some b := by
    intro i
    constructor
    · intro hi
      induction hi with
      | root => exact .inl rfl
      | @child i j blk hb hl hk hp hj ih =>
        rcases ih with rfl | ⟨blk', hb', hl', hk', hp'⟩
        · exact .inr ⟨blk, hb, hl, hk, hp⟩
        · -- a name has no names under it
          exfalso
          have hjm : m.blocks.size ≤ j := by
            by_contra hn
            have hj' : j < m.blocks.size := by omega
            have hs := h.same j hj'
            rw [hb', Array.getElem?_eq_getElem hj'] at hs
            rw [Option.some.inj hs] at hl' hp'
            have := h.before j hj' hl' b hp'
            omega
          have him : m.blocks.size ≤ i := by
            by_contra hn
            have hi' : i < m.blocks.size := by omega
            have hs := h.same i hi'
            rw [hb, Array.getElem?_eq_getElem hi'] at hs
            rw [Option.some.inj hs] at hl hp
            have := h.before i hi' hl j hp
            omega
          obtain ⟨-, -, ⟨-, hr⟩ | ⟨b', hr, hr'⟩⟩ := h.tree i blk him hb hl
          · rw [hr] at hp
            cases hp
          · cases hp.symm.trans hr'
            rcases hr with rfl | ⟨x, hx', rfl⟩
            · obtain ⟨-, ⟨blk'', g1, -, g3, -⟩, -⟩ := h.own_at
              cases hb'.symm.trans g1
              rw [g3] at hp'
              cases hp'
            · obtain ⟨-, ⟨blk'', g1, -, g3⟩, -⟩ := h.others x hx'
              cases hb'.symm.trans g1
              rw [g3] at hp'
              cases hp'
    · rintro (rfl | ⟨blk, hb, hl, hk, hp⟩)
      · exact .root
      · exact .child hb hl hk hp .root
  have hmem := fun i => (mem_descendants (i := i) hblt).trans (htree i)
  have hrun : (Talloc.ta_free (.obj b 0)).run M =
      .ok ((), killAll M (Talloc.descendants M b)) := by
    unfold Talloc.ta_free
    rw [StateT.run_bind, run_block (.inr ⟨b, old, rfl, hob, hol, hok⟩) _, except_bind_ok]
    show (Talloc.freeBlocks "ta_free" (Talloc.descendants M b)).run M = _
    refine run_freeBlocks _ fun i hi blk hb => ?_
    rcases (hmem i).mp hi with rfl | ⟨blk', hb', hl', -, hp'⟩
    · cases hob.symm.trans hb
      exact hod
    · cases hb'.symm.trans hb
      refine (h.tree i blk ?_ hb hl').2.1
      by_contra hn
      have hi' : i < m.blocks.size := by omega
      have hs := h.same i hi'
      rw [hb, Array.getElem?_eq_getElem hi'] at hs
      rw [Option.some.inj hs] at hl' hp'
      have := h.before i hi' hl' b hp'
      omega
  refine ⟨_, hrun, ?_⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = killAll M (Talloc.descendants M b) := ⟨_, rfl⟩
  rw [← hM']
  have hget : ∀ i, M'.blocks[i]? = if i ∈ Talloc.descendants M b then (M.blocks[i]?).map kill
      else M.blocks[i]? := fun i => by rw [hM', killAll_get]
  have hkeep : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → i ≠ b →
      (blk.live = true → blk.parent ≠ some b) → M'.blocks[i]? = some blk := by
    intro i blk hb hib hp
    rw [hget, if_neg, hb]
    intro hi
    rcases (hmem i).mp hi with rfl | ⟨blk', hb', hl', -, hp'⟩
    · exact hib rfl
    · cases hb.symm.trans hb'
      exact hp hl' hp'
  have hback : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → ∃ blk0,
      M.blocks[i]? = some blk0 ∧ blk.parent = blk0.parent ∧
        (blk.live = true → blk = blk0 ∧ i ≠ b ∧ blk0.parent ≠ some b) := by
    intro i blk hi
    rw [hget] at hi
    split at hi
    · cases hM : M.blocks[i]? with
      | none => simp [hM] at hi
      | some x =>
        rw [hM] at hi
        cases hi
        exact ⟨x, rfl, rfl, fun hl => by cases hl⟩
    · rename_i hn
      refine ⟨blk, hi, rfl, fun hl => ⟨rfl, fun he => hn ((hmem i).mpr (.inl he)), fun hp => ?_⟩⟩
      refine hn ((hmem i).mpr (.inr ⟨blk, hi, hl, ?_, hp⟩))
      refine (h.tree i blk ?_ hi hl).1
      by_contra hn'
      have hi' : i < m.blocks.size := by omega
      have hs := h.same i hi'
      rw [hi, Array.getElem?_eq_getElem hi'] at hs
      rw [Option.some.inj hs] at hl hp
      have := h.before i hi' hl b hp
      omega
  have hsize : M'.blocks.size = M.blocks.size := by rw [hM', killAll_size]
  have hroot : ∀ i, i ≠ b → Rooted p (xs ++ (b, y) :: ys) i → Rooted p (xs ++ ys) i := by
    rintro i hib (hi | ⟨x, hx', rfl⟩)
    · exact .inl hi
    · refine .inr ⟨x, ?_, rfl⟩
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact List.mem_append_left _ hx'
      · rcases List.mem_cons.mp hx' with rfl | hx'
        · exact absurd rfl hib
        · exact List.mem_append_right _ hx'
  -- An array other than the one freed, and its names, stay.
  have hstay : ∀ (b' : Nat) (blk : Block), M.blocks[b']? = some blk → blk.parent = none → b' ≠ b →
      M'.blocks[b']? = M.blocks[b']? ∧ ∀ (c : Nat) (y : Block), M.blocks[c]? = some y →
        y.live = true → y.parent = some b' → M'.blocks[c]? = some y := by
    intro b' blk hb hp hne
    refine ⟨(hkeep b' blk hb hne (fun _ => by rw [hp]; simp)).trans hb.symm, fun c y hc _ hcp => ?_⟩
    refine hkeep c y hc (fun he => ?_) (fun _ => by rw [hcp]; simpa using hne)
    subst he
    cases hob.symm.trans hc
    rw [hop] at hcp
    cases hcp
  refine ⟨by rw [hsize]; exact h.size, fun i hi => ?_, h.before, fun i hi hl q hq => ?_,
    fun i blk hi hb hbl => ?_, h.own.imp_right ?_, fun x hx' => ?_, hnd.2,
    fun x hx' => h.apart x (hsub x hx')⟩
  · have hi' := Nat.lt_of_lt_of_le hi h.size
    have hM : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi'
    refine (hkeep i _ hM (by omega) fun hl hp => ?_).trans (hM.symm.trans (h.same i hi))
    have hs := h.same i hi
    rw [hM, Array.getElem?_eq_getElem hi] at hs
    rw [Option.some.inj hs] at hl hp
    have := h.before i hi hl b hp
    omega
  · obtain ⟨blk0, h0, hp, hs⟩ := hback i _ (Array.getElem?_eq_getElem hi)
    rw [hsize]
    exact h.parent_lt h0 ((hs hl).1 ▸ hl) (hp.symm.trans hq)
  · obtain ⟨blk0, h0, -, hs⟩ := hback i blk hb
    obtain ⟨rfl, hib, hpb⟩ := hs hbl
    obtain ⟨g1, g2, g3⟩ := h.tree i blk hi h0 hbl
    refine ⟨g1, g2, g3.imp (fun g => ⟨hroot i hib g.1, g.2⟩) ?_⟩
    rintro ⟨b', g, g'⟩
    exact ⟨b', hroot b' (fun he => hpb (he ▸ g')) g, g'⟩
  · rintro ⟨b', rfl, g1, ⟨blk, g2, g3, g4, g5⟩, g6, g7⟩
    have hne : b' ≠ b := fun he => h.apart _ hx (by rw [he])
    obtain ⟨k1, k2⟩ := hstay b' blk g2 g4 hne
    exact ⟨b', rfl, g1, ⟨blk, k1.trans g2, g3, g4, g5⟩, g6.frame k1 k2,
      fun he => strList_fieldIs_on k1 (g7 he)⟩
  · obtain ⟨g1, ⟨blk, g2, g3, g4⟩, g5, g6⟩ := h.others x (hsub x hx')
    obtain ⟨k1, k2⟩ := hstay x.1 blk g2 g4 (hbne x hx')
    exact ⟨g1, ⟨blk, k1.trans g2, g3, g4⟩, g5.frame k1 k2, strList_fieldIs_on k1 g6⟩

/-! ## The end of the function -/

/-- The function returns its array, and nothing else of its own is left. -/
theorem NamesHeld.names {k : Nat} (h : NamesHeld m p l n true [] M) (hk : Names k l) : NewNames k m M p l := by
  rcases h.own with ⟨-, -, -, he⟩ | ⟨b, rfl, hbm, -, hNA, hE⟩
  · cases he
  have hroot : ∀ i, Rooted (.obj b 0) [] i → i = b := by
    rintro i (hi | ⟨x, hx, -⟩)
    · cases hi
      rfl
    · cases hx
  have hlast := hNA.list (hE rfl)
  refine ⟨⟨⟨h.size, fun i hi => (h.same i hi).trans (Array.getElem?_eq_getElem hi),
    fun i hi hm hl => ?_⟩, fun i hi hm hl => ?_, h.parents⟩, ⟨b, rfl, hbm, hlast, fun i hi => ?_⟩,
    hk⟩
  · obtain ⟨g1, g2, g3⟩ := h.tree i _ hm (Array.getElem?_eq_getElem hi) hl
    refine ⟨g1, g2, g3.imp (fun g => g.2) ?_⟩
    rintro ⟨b', g, g'⟩
    cases hroot b' g
    exact ⟨b, g', hbm⟩
  · obtain ⟨-, -, g3⟩ := h.tree i _ hm (Array.getElem?_eq_getElem hi) hl
    obtain ⟨-, ⟨old, hob, -, hop, -⟩, -⟩ := h.own_at
    rcases g3 with ⟨g, g'⟩ | ⟨b', g, g'⟩
    · cases hroot i g
      exact .inl ⟨rfl, g'⟩
    · cases hroot b' g
      refine .inr ⟨b, rfl, fun he => ?_, g'⟩
      subst he
      cases hob.symm.trans (Array.getElem?_eq_getElem hi)
      rw [hop] at g'
      cases g'
  · obtain ⟨q, hq, c, blk, rfl, hc, -, hcp, -⟩ := hNA i hi
    exact ⟨c, blk, hq, hc, hcp⟩

/-- A function that made no list of its own leaves the caller's memory as
it was. -/
theorem NamesHeld.unchanged (h : NamesHeld m .null [] 0 false [] M) : Unchanged m M := by
  refine ⟨h.size, fun i hi => (h.same i hi).trans (Array.getElem?_eq_getElem hi),
    fun i hi hm => ?_⟩
  cases hl : M.blocks[i].live with
  | false => rfl
  | true =>
    have hroot : ∀ i, ¬ Rooted .null [] i := by
      rintro i (hi | ⟨x, hx, -⟩)
      · cases hi
      · cases hx
    obtain ⟨-, -, ⟨g, -⟩ | ⟨b, g, -⟩⟩ := h.tree i _ hm (Array.getElem?_eq_getElem hi) hl
    · exact absurd g (hroot i)
    · exact absurd g (hroot b)

end

end Equiv
