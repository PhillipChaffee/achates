import Equiv.TreeSet
import Equiv.Regrow

/-!
# A copy of a string stored in a map's new element

The library of a function that has a map's adder add an element and then
makes it a string: it stores the string's tag in the element, reads the
node's list, has a copier allocate a copy of the string under the list,
and stores the copy's address in the element (mpv's
`node_map_add_string`, whose copier is talloc's `ta_xstrdup`).

* `SetAt.trans`, `setAt_grown`: the memory after several steps that write
  in one element and allocate.
* `store_in`: a store in the 16 bytes of an element.
* `mapGrown_region`, `mapGrown_elem_ne`: bytes outside the map's three
  blocks are as they were after the adder, and the element the adder made
  does not lie in their block.
* `strTail`, `agree_strTail`: the steps after the adder, with any copier
  that allocates under the list and returns a C string in a block of its
  own.
* `setStrC`, `equal_setStr`: the function with `ta_xstrdup`, against a
  port that sets the element to the string's bytes before its first NUL.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-! ## Steps on the memory -/

/-- Bytes in a block that is kept. -/
theorem region_blk {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hb : ∀ blk, m.blocks[b]? = some blk → m'.blocks[b]? = some blk)
    (h : Region m (.obj b o) bs) : Region m' (.obj b o) bs := by
  obtain ⟨_, _, blk, hp, hblk, hl, h0, hsz, hd⟩ := h
  cases hp
  exact ⟨b, o, blk, rfl, hb blk hblk, hl, h0, hsz, hd⟩

/-- Two steps that each keep all of a block but its bytes keep all of it
but its bytes. -/
theorem block_data_eq {a b c : Block} (e1 : { b with data := a.data } = a)
    (e2 : { c with data := b.data } = b) : { c with data := a.data } = a := by
  cases a
  cases b
  cases c
  simp_all

theorem SetAt.trans {m m1 m2 : Mem} {r : Ptr} (h1 : SetAt m m1 r) (h2 : SetAt m1 m2 r) :
    SetAt m m2 r := by
  obtain ⟨b, o, e, h0, hsz, hk, hb, hf⟩ := h1
  obtain ⟨b', o', e', -, hsz', hk', hb', hf'⟩ := h2
  rw [e] at e'
  cases e'
  refine ⟨b, o, e, h0, Nat.le_trans hsz hsz', fun j blk hj hjb => hk' j blk hj (hk j blk hj hjb),
    fun blk hblk => ?_, fun j blk hj hjb hl => ?_⟩
  · obtain ⟨blk1, hb1, e1, s1, d1⟩ := hb blk hblk
    obtain ⟨blk2, hb2, e2, s2, d2⟩ := hb' blk1 hb1
    exact ⟨blk2, hb2, block_data_eq e1 e2, s2.trans s1, fun j hj => (d2 j hj).trans (d1 j hj)⟩
  · by_cases hj1 : m1.blocks.size ≤ j
    · exact hf' j blk hj1 hjb hl
    · have hg : m1.blocks[j]? = some m1.blocks[j] := Array.getElem?_eq_getElem (by omega)
      by_cases hjb' : j = b
      · subst hjb'
        obtain ⟨blk2, hb2, e2, -, -⟩ := hb' _ hg
        rw [hjb] at hb2
        cases hb2
        obtain ⟨l1, -, -, k1, -⟩ := block_but_data e2
        rw [k1]
        exact hf j _ hj hg (by rw [← l1]; exact hl)
      · have := hk' j _ hjb' hg
        rw [this] at hjb
        cases hjb
        exact hf j _ hj hg hl

/-- A call that allocates and keeps every block writes in no element. -/
theorem setAt_grown {m m' : Mem} {ctx : Ptr} (h : Grown m m' ctx) (b : Nat) {o : Int}
    (h0 : 0 ≤ o) : SetAt m m' (.obj b o) := by
  obtain ⟨hsz, hk, hf⟩ := h
  refine ⟨b, o, rfl, h0, hsz, fun j blk hj hjb => ?_, fun blk hblk => ?_,
    fun j blk hj hjb hl => ?_⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hjb
    exact hk j hlt
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hblk
    exact ⟨_, hk b hlt, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hjb
    exact (hf j hlt hj hl).1

/-- An allocation of a talloc block under `ctx`. -/
theorem grown_push (m : Mem) (ctx : Ptr) (blk : Block)
    (hk : blk.kind = .talloc ∧ blk.parent = parentOf ctx) :
    Grown m { m with blocks := m.blocks.push blk } ctx := by
  refine ⟨by simp [Array.size_push], fun i h => ?_, fun i h hi hl => ?_⟩
  · rw [push_get_lt m blk h]
    exact Array.getElem?_eq_getElem h
  · have e : i = m.blocks.size := by
      simp only [Array.size_push] at h
      omega
    subst e
    simp only [Array.getElem_push_eq]
    exact hk

/-- A store of a value `v` in the 16 bytes at `(b, o)`, `k` bytes in: it
writes the bytes of `w`, which the member there then reads as. -/
theorem store_in {β γ : Type} [CVal β] [CVal γ] {m : Mem} {b : Nat} {o o' k : Int} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hro : blk.readonly = false)
    (hal8 : blk.align % 8 = 0) (h0 : 0 ≤ o) (ho8 : o.toNat % 8 = 0)
    (ho16 : o.toNat + 16 ≤ blk.data.size) (v : β) (w : γ) (hnb : CVal.noBytes v = none)
    (hcode : CVal.encode v = CVal.encode w) (hsz : (CVal.encode w).size = CVal.size γ)
    (hdec : CVal.decode (α := γ) (CVal.encode w) = .ok w) (ho : o' = o + k) (hk0 : 0 ≤ k)
    (hk : k.toNat + CVal.size γ ≤ 16) (hal : 8 % CVal.align β = 0)
    (hkal : k.toNat % CVal.align β = 0) (halw : 8 % CVal.align γ = 0)
    (hkw : k.toNat % CVal.align γ = 0) :
    (Mem.store (.obj b o') v).run m = .ok ((), wr m b o' (CVal.encode w)) ∧
      SetAt m (wr m b o' (CVal.encode w)) (.obj b o) ∧
      FieldIs (wr m b o' (CVal.encode w)) (.obj b o) k γ w := by
  subst ho
  have hd : CVal.align β ∣ 8 := Nat.dvd_of_mod_eq_zero hal
  have hacc16 : AccessOk m b o 16 8 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, h0, by omega, fun _ => hro, .inr ⟨ho8, hal8⟩⟩
  have hacc : AccessOk m b (o + k) (CVal.encode v).size (CVal.align β) true := by
    unfold AccessOk
    rw [hb, hcode, hsz]
    refine ⟨hl, by omega, by omega, fun _ => hro, .inr ⟨?_, ?_⟩⟩
    · rw [Int.toNat_add h0 hk0]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
        (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero ho8)) (Nat.dvd_of_mod_eq_zero hkal))
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal8))
  refine ⟨by rw [run_store_if _ _ _ _ hnb, if_pos hacc, hcode],
    setAt_wr m b _ h0 (by omega) (by rw [hsz]; omega), ?_⟩
  exact fieldIs_wr_encode (n := 16) (al := 8) hacc16 rfl rfl hk0 (by omega)
    (.inr ⟨by decide, halw, hkw⟩) hsz hdec

/-! ## Bytes outside the map, after the adder -/

/-- Bytes in none of the map's three blocks are as they were after a call
that grew the map. -/
theorem mapGrown_region {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m' : Mem} {p s : Ptr} {xs : List α} {ks : List κ}
    {bs : List Aeneas.Std.U8} (hown : OwnMap Z R K tag m p xs ks) (hg : MapGrown m m' p)
    (hout : MapOut m p s) (h : Region m s bs) : Region m' s bs := by
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen, hklen, hvals, hkeys, hdist, hv,
    hkv⟩ := hown
  obtain ⟨hsz, hkept, hfresh, hwhere⟩ := hg _ _ _ hlist hvals hkeys
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsize, hd⟩ := h
  obtain ⟨n1, n2, n3⟩ := hout _ _ _ b hlist hvals hkeys (parentOf_obj _ _)
  obtain ⟨blk', hb', e, -⟩ := hkept b blk (fun hX => by
    rcases hX with hX | hX | hX
    exacts [n1 hX, n2 hX, n3 hX]) hb
  obtain ⟨ed, el, -⟩ := block_but_parent e
  exact ⟨b, o, blk', rfl, hb', by rw [el]; exact hl, h0, by rw [ed]; exact hsize,
    by rw [ed]; exact hd⟩

/-- The element a call that grew the map left lies in no block that was
outside the map's three before the call. -/
theorem mapGrown_elem_ne {α κ : Type} {Z Z' : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m' : Mem} {p s rp : Ptr} {xs0 xs : List α} {ks0 ks : List κ} {i b : Nat}
    (hown0 : OwnMap Z R K tag m p xs0 ks0) (hg : MapGrown m m' p) (hout : MapOut m p s)
    (hs : parentOf s = some b) (hb : b < m.blocks.size) (hown : OwnMap Z' R K tag m' p xs ks)
    (he : ElemAt m' p rp i) (hi : i < xs.length) : parentOf rp ≠ some b := by
  obtain ⟨bp, op, bl', bv', k', blk, rfl, rfl, -, -, -, -, hlist', -, -, -, -, hvals', hkeys',
    -⟩ := hown.elem he hi
  obtain ⟨bp0, op0, bl, q, k, e0, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := hown0
  cases e0
  obtain ⟨-, -, -, hwhere⟩ := hg _ _ _ hlist hvals hkeys
  obtain ⟨-, n2, -⟩ := hout _ _ _ b hlist hvals hkeys hs
  intro hrp
  rw [parentOf_obj] at hrp
  cases hrp
  exact n2 ((hwhere _ _ _ _ hlist' hvals' hkeys' hb).1 (parentOf_obj _ _))

/-- A C string's bytes before its first NUL, and that NUL, are the first
of its bytes. -/
theorem take_cnt (s : List Aeneas.Std.U8) :
    (s ++ [(⟨0⟩ : Aeneas.Std.U8)]).take ((Loop.cnt s).length + 1) =
      Loop.cnt s ++ [(⟨0⟩ : Aeneas.Std.U8)] := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    by_cases h : a = 0#u8
    · subst h
      rfl
    · have hb : (a != 0#u8) = true := by simpa using h
      have e : Loop.cnt (a :: t) = a :: Loop.cnt t := by
        simp only [Loop.cnt, List.takeWhile, hb]
      rw [e]
      simp only [List.cons_append, List.length_cons, List.take_succ_cons]
      rw [ih]

/-! ## The steps after the adder -/

/-- What the C side does with the address `e` of the element the adder
made, in the node at `dst`: the tag `t`, the list, a copy by `ccopy`
under the list, the copy's address. -/
def strTail (ccopy : Ptr → M Ptr) (t : U32) (dst e : Ptr) : M Unit := do
  let t3 : Ptr ← Ptr.add e 1 8
  Mem.store t3 t
  let t5 : Ptr ← Mem.load Ptr dst
  let t6 : Ptr ← ccopy t5
  Mem.store e t6
  pure ()

/-- The steps after the adder, in the memory `m` the adder left (`hg`,
`hown`, `he`). The copier allocates under the list it is given and
returns a C string in a block it made, in any memory that differs from
`m` in the element alone (`hcopy`); the port's value `c` of the copy
gives the element `mk c`, a string of those bytes (`hx`), and the port
goes on with it (`hfin`). -/
theorem agree_strTail {α κ τ ρ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {Q : Unit → Mem → ρ → Prop} {m0 m : Mem} {dst rp : Ptr} {xs : List α}
    {ks : List κ} {i : Nat} {ccopy : Nat → Ptr → M Ptr} {rcopy : Aeneas.Std.Result τ}
    {rfin : τ → Aeneas.Std.Result ρ} (t : U32) (sel : τ → List Aeneas.Std.U8) (mk : τ → α)
    (hZ : ∀ j, Z j → j < m.blocks.size) (hg : MapGrown m0 m dst) (hown : OwnMap Z R K tag m dst xs ks) (he : ElemAt m dst rp i)
    (hi : i < xs.length)
    (hcopy : ∀ m1 l, SetAt m m1 rp → TallocParent m1 l → ∃ n : Nat, ∀ fuel : Nat, n ≤ fuel →
      Agree (fun r m2 y => Grown m1 m2 l ∧ Region m2 r (sel y ++ [⟨0⟩]) ∧ NewBlk m1 r)
        ((ccopy fuel l).run m1) rcopy)
    (hx : ∀ M q c, rcopy = .ok c → FieldIs M q 8 U32 t → CStrField M q 0 (sel c) →
      R M q (mk c))
    (hfin : ∀ c m3, rcopy = .ok c → MapGrown m0 m3 dst →
      OwnMap Z R K tag m3 dst (xs.set i (mk c)) ks → ∃ z, rfin c = .ok z ∧ Q () m3 z) :
    ∃ n : Nat, ∀ fuel : Nat, n ≤ fuel →
      Agree Q ((strTail (ccopy fuel) t dst rp).run m) (rcopy >>= rfin) := by
  obtain ⟨bp, op, bl, bv, k, blk, hp, hrp, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen, hvals,
    hkeys, hkbv, hb, hl, hkd, hro, hal8, hsz16, helm, hkv⟩ := hown.elem he hi
  obtain ⟨off, hoff⟩ : ∃ off : Int, off = ((16 * i : Nat) : Int) := ⟨_, rfl⟩
  rw [← hoff] at hrp
  have h0 : 0 ≤ off := by omega
  have ho8 : off.toNat % 8 = 0 := by omega
  have ho16 : off.toNat + 16 ≤ blk.data.size := by omega
  subst hp hrp
  -- The element's second member.
  have hadd : (Ptr.add (.obj bv off) 1 8).run m = .ok (.obj bv (off + 8), m) := by
    have e : off + (8 : Int) * ((1 : Nat) : Int) = off + 8 := by omega
    rw [s_add (by
      unfold AddOk
      rw [hb, e]
      exact ⟨hl, by omega, by omega⟩), e]
  obtain ⟨hst1, hs1, hf8⟩ := store_in (o' := off + 8) (k := 8) hb hl hro hal8 h0 ho8 ho16 t t rfl
    rfl (by first | rfl | simp [CVal.encode, CVal.size])
    (Equiv.Loop.decode_encode_uint (by decide) t) rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = wr m bv (off + 8) (CVal.encode t) := ⟨_, rfl⟩
  rw [← hm1] at hst1 hs1 hf8
  have hother1 : ∀ j, j ≠ bv → m1.blocks[j]? = m.blocks[j]? := fun j hj => by
    rw [hm1]
    exact wr_other m _ _ hj
  obtain ⟨blk1, hb1, eb1, hds1, -⟩ := wr_block m bv (CVal.encode t) (by omega : 0 ≤ off + 8) hb
  rw [← hm1] at hb1
  obtain ⟨e1l, e1r, e1a, -⟩ := block_but_data eb1
  have hsize1 : m1.blocks.size = m.blocks.size := by rw [hm1, wr_size]
  -- The list.
  have hlist1 : FieldIs m1 (.obj bp op) 0 Ptr (.obj bl 0) := by
    rw [hm1]
    exact fieldIs_wr_apart hlist (.inl h2)
  have hload := (fieldIs_zero.mp hlist1).2
  have htp : TallocParent m1 (.obj bl 0) := by
    obtain ⟨lb, hlb, ll, lk, -⟩ := hbl
    exact .inr ⟨bl, lb, rfl, by rw [hother1 bl (Ne.symm h1)]; exact hlb, ll, lk⟩
  obtain ⟨n, hn⟩ := hcopy m1 (.obj bl 0) hs1 htp
  refine ⟨n, fun fuel hf => ?_⟩
  have hpre : (strTail (ccopy fuel) t (.obj bp op) (.obj bv off)).run m =
      ((ccopy fuel (.obj bl 0)).run m1 >>= fun am =>
        (Mem.store (.obj bv off) am.1 >>= fun _ => pure ()).run am.2) := by
    unfold strTail
    simp only [StateT.run_bind, hadd, hst1, hload, except_bind_ok]
  rw [hpre]
  rcases hn fuel hf with ⟨q, m2, hrun, c, hrc, hG, hreg, bq, oq, rfl, hbq⟩ | ⟨e, hrun, hu⟩ |
    ⟨e, hrun, hstop, f, hrf⟩
  · rw [hrun]
    obtain ⟨hlt1, eg1⟩ := Array.getElem?_eq_some_iff.mp hb1
    have hkeep12 : ∀ j blk0, m1.blocks[j]? = some blk0 → m2.blocks[j]? = some blk0 :=
      fun j blk0 hj => by
        obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hj
        rw [← e]
        exact hG.2.1 j hlt
    have hb2 : m2.blocks[bv]? = some blk1 := hkeep12 bv blk1 hb1
    obtain ⟨hst3, hs3, hf0⟩ := store_in (o' := off) (k := 0) hb2 (by rw [e1l]; exact hl)
      (by rw [e1r]; exact hro) (by rw [e1a]; exact hal8) h0 ho8 (by rw [hds1]; exact ho16)
      (Ptr.obj bq oq) (Ptr.obj bq oq) rfl rfl (Equiv.Loop.size_encode_ptr _)
      (Equiv.Loop.decode_encode_obj _ _) (by omega) (Int.le_refl 0)
      (by first | decide | simp [CVal.size]) (by first | decide | simp [CVal.align])
      (by first | decide | simp [CVal.align]) (by first | decide | simp [CVal.align])
      (by first | decide | simp [CVal.align])
    obtain ⟨m3, hm3⟩ : ∃ m3, m3 = wr m2 bv off (CVal.encode (Ptr.obj bq oq)) := ⟨_, rfl⟩
    rw [← hm3] at hst3 hs3 hf0
    have hbq' : bq ≠ bv := by omega
    have hf8' : FieldIs m3 (.obj bv off) 8 U32 t := by
      rw [hm3]
      exact fieldIs_wr_apart (fieldIs_block (fun blk0 hj => hkeep12 bv blk0 hj) hf8)
        (.inr (.inr (by rw [Equiv.Loop.size_encode_ptr]; omega)))
    have hreg3 : Region m3 (.obj bq oq) (sel c ++ [⟨0⟩]) := by
      rw [hm3]
      exact region_blk (fun blk0 hj => by rw [wr_other m2 _ _ hbq']; exact hj) hreg
    have hsAll : SetAt m m3 (.obj bv off) := hs1.trans ((setAt_grown hG bv h0).trans hs3)
    have hxA : ∀ X : Nat → Prop, (∀ j, X j → j < m.blocks.size) →
        Apart R 16 8 X m3 (.obj bv off) (mk c) :=
      fun X hX M p' hkb hsb => hx M p' c hrc
        (fieldIs_same hsb hf8' (by decide) (by decide) (.inr ⟨by decide, by decide⟩))
        ⟨_, fieldIs_same hsb hf0 (Int.le_refl 0) (by first | decide | simp [CVal.size])
            (.inr ⟨by first | decide | simp [CVal.align],
              by first | decide | simp [CVal.align]⟩),
          region_keptBut hkb (fun hXq => absurd (hX bq hXq) (by omega)) hreg3⟩
    obtain ⟨z, hz, hQ⟩ := hfin c m3 hrc (mapGrown_setAt hg hown he hi hsAll)
      (ownMap_setAt hZ hown he hi hsAll hxA)
    refine .inl ⟨(), m3, ?_, z, by rw [hrc]; simp only [Aeneas.Std.bind_tc_ok]; exact hz, hQ⟩
    simp only [except_bind_ok, StateT.run_bind, hst3]
    rfl
  · rw [hrun]
    exact .inr (.inl ⟨e, rfl, hu⟩)
  · rw [hrun]
    exact .inr (.inr ⟨e, rfl, hstop, f, by rw [hrf]; simp only [Aeneas.Std.bind_tc_fail]⟩)

/-! ## The function with talloc's `ta_xstrdup` -/

/-- A function that takes a C string that is not NULL (it asserts so),
has the adder `cadd` add an element, and makes the element a string of
tag `tg` that is a copy of the C string under the node's list. -/
def setStrC (cadd : Nat → M Ptr) (s1 s2 : Ptr) (line : I32) (s3 : Ptr) (tg : I32) (fuel : Nat)
    (dst val : Ptr) : M Unit := do
  let mut dst_v : Ptr := dst
  let mut val_v : Ptr := val
  let mut t1 : Unit := default
  if (val_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3
    t1 := ()
  let t2 : Ptr ← cadd fuel
  let mut entry_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add entry_1 1 8
  let t4 : U32 := (SInt.toU 32 tg)
  Mem.store t3 t4
  let t5 : Ptr ← Mem.load Ptr dst_v
  let t6 : Ptr ← Talloc.ta_xstrdup t5 val_v
  Mem.store entry_1 t6
  pure ()

/-- A function that has a map's adder add an element (`cadd`, whose
theorem is `hadd`; it runs the same at every greater fuel) and makes it a
copy of the C string `val`, of the bytes `s`, shorter than `allocBound`
and outside the map's three blocks: the map owns its arrays again with
the element `x'`, which the bytes of `s` before its first NUL make
(`hx`); the port goes on from the adder's result to the same (`hA`). -/
theorem equal_setStr {σ ρ α κ : Type} {A : Ptr → Mem → σ → Prop} {Q : Unit → Mem → ρ → Prop}
    {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32} {cadd : Nat → M Ptr}
    {m : Mem} {dst val : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {s1 s2 s3 : Ptr}
    {line tg : I32} (x' : α) {radd : Aeneas.Std.Result σ} {rset : σ → Aeneas.Std.Result ρ}
    {r : Aeneas.Std.Result ρ} (hZ : ∀ j, Z j → j < m.blocks.size)
    (hmono : FuelMono cadd) (hadd : Equal A cadd m radd)
    (hval : IsCStr m val s) (hsmall : s.length < allocBound)
    (hx : ∀ M q, FieldIs M q 8 U32 (SInt.toU 32 tg) → CStrField M q 0 (Loop.cnt s.val) →
      R M q x')
    (hA : ∀ rp m' y, radd = .ok y → A rp m' y → ∃ xs0 ks0 xs ks i,
      OwnMap Z R K tag m dst xs0 ks0 ∧ MapOut m dst val ∧ MapGrown m m' dst ∧
      OwnMap Z R K tag m' dst xs ks ∧ ElemAt m' dst rp i ∧ i < xs.length ∧
      ∀ m3, MapGrown m m3 dst → OwnMap Z R K tag m3 dst (xs.set i x') ks →
        ∃ z, rset y = .ok z ∧ Q () m3 z)
    (hr : r = radd >>= rset) :
    Equal Q (fun fuel => setStrC cadd s1 s2 line s3 tg fuel dst val) m r := by
  subst hr
  have hnn : val ≠ .null := isCStr_ne_null hval
  have hk : ∀ a m' y, radd = .ok y → A a m' y → ∃ n : Nat, ∀ fuel : Nat, n ≤ fuel →
      Agree Q ((strTail (fun l => Talloc.ta_xstrdup l val) (SInt.toU 32 tg) dst a).run m')
        (rset y) := by
    intro a m' y hy hq
    obtain ⟨xs0, ks0, xs, ks, i, hown0, hout, hg, hown, he, hi, hfin⟩ := hA a m' y hy hq
    obtain ⟨vb, vo, vblk, rfl, hvb, hvl, hv0, hvsz, hvd⟩ := id hval
    have hreg' : Region m' (.obj vb vo) (s.val ++ [⟨0⟩]) := mapGrown_region hown0 hg hout hval
    have hne := mapGrown_elem_ne hown0 hg hout (parentOf_obj vb vo)
      (Array.getElem?_eq_some_iff.mp hvb).1 hown he hi
    have hlen : (Loop.cnt s.val).length < allocBound :=
      Nat.lt_of_le_of_lt (Loop.cnt_length_le _) hsmall
    have hcopy : ∀ m1 l, SetAt m' m1 a → TallocParent m1 l → ∃ n : Nat, ∀ fuel : Nat,
        n ≤ fuel → Agree (fun r m2 (y : List Aeneas.Std.U8) => Grown m1 m2 l ∧
          Region m2 r (id y ++ [⟨0⟩]) ∧ NewBlk m1 r)
          ((Talloc.ta_xstrdup l (.obj vb vo)).run m1) (.ok (Loop.cnt s.val)) := by
      intro m1 l hs1 htp
      obtain ⟨b, o, er, -, -, hkeep, -, -⟩ := hs1
      have hreg1 : Region m1 (.obj vb vo) (s.val ++ [⟨0⟩]) :=
        region_blk (fun blk0 hj => hkeep vb blk0
          (fun e => hne (by rw [er, parentOf_obj, e])) hj) hreg'
      have hcut : Region m1 (.obj vb vo) (Loop.cnt s.val ++ [⟨0⟩]) := by
        rw [← take_cnt]
        exact Equiv.Loop.region_take hreg1 _
      refine ⟨0, fun fuel _ => .inl ⟨_, _, Regrow.run_ta_xstrdup htp hcut (Regrow.cnt_no_nul _) hlen, _, rfl,
        grown_push _ _ _ ⟨rfl, rfl⟩, ?_, ⟨_, _, rfl, Nat.le_refl _⟩⟩⟩
      exact region_block (by simp) (by simp) (by simp)
    have h := agree_strTail (rcopy := (.ok (Loop.cnt s.val) :
        Aeneas.Std.Result (List Aeneas.Std.U8))) (rfin := fun _ => rset y)
      (ccopy := fun _ l => Talloc.ta_xstrdup l (.obj vb vo)) (SInt.toU 32 tg) id (fun _ => x')
      (fun j hj => Nat.lt_of_lt_of_le (hZ j hj) (hown0.grown_le hg)) hg hown he hi hcopy
      (fun M q c hc h8 h0 => by
        simp only [Aeneas.Std.Result.ok.injEq] at hc
        subst hc
        exact hx M q h8 h0)
      (fun c m3 hc hg3 ho3 => hfin m3 hg3 ho3)
    simpa only [Aeneas.Std.bind_tc_ok] using h
  obtain ⟨n, hn⟩ := ev_bind_mono (R := Q)
    (f := fun _ am => (strTail (fun l => Talloc.ta_xstrdup l val) (SInt.toU 32 tg) dst am.1).run
      am.2) (g := rset) hmono rfl hadd (fun a m' y hy hq => hk a m' y hy hq)
  refine ⟨n, fun fuel hf => ?_⟩
  have e : (setStrC cadd s1 s2 line s3 tg fuel dst val).run m =
      ((cadd fuel).run m >>= fun am =>
        (strTail (fun l => Talloc.ta_xstrdup l val) (SInt.toU 32 tg) dst am.1).run am.2) := by
    unfold setStrC strTail
    simp only [bne_iff_ne, ne_eq, hnn, not_false_eq_true, ite_true, StateT.run_bind,
      StateT.run_pure, pure_bind]
  show Agree Q ((setStrC cadd s1 s2 line s3 tg fuel dst val).run m) _
  rw [e]
  exact hn fuel hf

end Equiv.Tree
