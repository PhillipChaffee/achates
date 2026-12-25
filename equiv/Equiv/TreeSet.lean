import Equiv.TreeCall

/-!
# A store through the address of a map's element

What the template for a function that adds an element to a node's map
and then stores a value through the address it got needs
(`src/equiv/tree_set.rs`):

* `SetAt`: a memory that differs from another in the 16 bytes of one
  element and in blocks made since.
* `ownMap_setAt`, `mapGrown_setAt`: the node owns its arrays with the
  element replaced, and what the adder did to the memory still holds.
* `store_elem`: a store of at most eight bytes at the element's address.
* `BitsOf`: a `double` against the port's 64 bits.
* `setAtC`, `equal_setScalar`: the function that calls the adder and
  stores a scalar through the address.
* `index_mut_at`, `keys_ne`: steps of the template's script.
-/
open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-! ## The memory after a store in one element -/

/-- `m2` is `m` but for the 16 bytes at `r` and for blocks made since:
every other block is kept, the block of `r` keeps all but those bytes,
and each block made that is live is a talloc allocation. -/
def SetAt (m m2 : Mem) (r : Ptr) : Prop :=
  ∃ b o, r = .obj b o ∧ 0 ≤ o ∧ m.blocks.size ≤ m2.blocks.size ∧
    (∀ j blk, j ≠ b → m.blocks[j]? = some blk → m2.blocks[j]? = some blk) ∧
    (∀ blk, m.blocks[b]? = some blk → ∃ blk', m2.blocks[b]? = some blk' ∧
      { blk' with data := blk.data } = blk ∧ blk'.data.size = blk.data.size ∧
      ∀ j, (j < o.toNat ∨ o.toNat + 16 ≤ j) → blk'.data[j]? = blk.data[j]?) ∧
    (∀ j blk, m.blocks.size ≤ j → m2.blocks[j]? = some blk → blk.live = true →
      blk.kind = .talloc)

/-- A write within the 16 bytes at `(b, o)`. -/
theorem setAt_wr (m : Mem) (b : Nat) {o o' : Int} (bs : Array MByte) (h0 : 0 ≤ o) (h1 : o ≤ o')
    (h2 : o' + bs.size ≤ o + 16) : SetAt m (wr m b o' bs) (.obj b o) := by
  refine ⟨b, o, rfl, h0, by rw [wr_size],
    fun j blk hj hb => by rw [wr_other m o' bs hj]; exact hb, fun blk hb => ?_,
    fun j blk hj hb => ?_⟩
  · obtain ⟨blk', hb', e, hs, hd⟩ := wr_block m b bs (by omega : 0 ≤ o') hb
    exact ⟨blk', hb', e, hs, fun j hj => hd j (.inr (by omega))⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    rw [wr_size] at this
    omega

/-- Where element `i` of a map that owns its arrays lies, and what the
map's ownership says there. -/
theorem OwnMap.elem {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32}
    {m : Mem} {p r : Ptr} {xs : List α} {ks : List κ} {i : Nat} (h : OwnMap Z R K tag m p xs ks)
    (he : ElemAt m p r i) (hi : i < xs.length) :
    ∃ bp op bl bv k blk, p = .obj bp op ∧ r = .obj bv ((16 * i : Nat) : Int) ∧ bp ≠ bl ∧ bv ≠ bl ∧
      bv ≠ bp ∧ FieldIs m p 8 U32 tag ∧ FieldIs m p 0 Ptr (.obj bl 0) ∧ TaBlk m bl ∧
      FieldIs m (.obj bl 0) 0 I32 (SInt.ofInt 32 xs.length) ∧ xs.length < 2 ^ 31 ∧
      ks.length = xs.length ∧ FieldIs m (.obj bl 0) 8 Ptr (.obj bv 0) ∧
      FieldIs m (.obj bl 0) 16 Ptr k ∧ parentOf k ≠ some bv ∧ m.blocks[bv]? = some blk ∧
      blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧ blk.align % 8 = 0 ∧
      16 * xs.length ≤ blk.data.size ∧
      (∀ j (hj : j < xs.length), Apart R 16 8
        (fun c => Z c ∨ c = bl ∨ parentOf (Ptr.obj bv 0) = some c ∨ parentOf k = some c) m
        (.obj bv ((16 * j : Nat) : Int)) xs[j]) ∧
      ArrOf K 8 (fun c => Z c ∨ c = bl ∨ parentOf (Ptr.obj bv 0) = some c ∨ parentOf k = some c) m bp bl
        k ks := by
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen, hklen, hvals, hkeys, hdist, hv,
    hkv⟩ := h
  obtain ⟨l', q', hl', hq', hrun⟩ := he
  obtain rfl := fieldIs_inj hlist hl'
  obtain rfl := fieldIs_inj hvals hq'
  rcases hv with ⟨-, rfl⟩ | ⟨bv, rfl, h1, h2, ht, hsz, helm⟩
  · exact absurd hi (Nat.not_lt_zero _)
  · obtain ⟨blk, hb, hl, hkd, hro, hal⟩ := id ht
    rw [blockOf_eq hb] at hsz
    have hr := run_slot (E := 16) (i := i) hb hl (by omega)
    rw [hr] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at hrun
    subst hrun
    exact ⟨bp, op, bl, bv, k, blk, rfl, rfl, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen,
      hvals, hkeys, hdist bv (parentOf_obj _ _), hb, hl, hkd, hro, hal, hsz, helm, hkv⟩

/-- A call that grew the map of a node that owned its arrays took no
block away. -/
theorem OwnMap.grown_le {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m0 m : Mem} {p : Ptr} {xs : List α} {ks : List κ}
    (h : OwnMap Z R K tag m0 p xs ks) (hg : MapGrown m0 m p) :
    m0.blocks.size ≤ m.blocks.size := by
  obtain ⟨bp, op, bl, q, k, rfl, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := h
  exact (hg _ _ _ hlist hvals hkeys).1

/-- The element `i` of a map that owns its arrays is related at its
address. -/
theorem OwnMap.elem_holds {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop}
    {tag : U32} {m : Mem} {p r : Ptr} {xs : List α} {ks : List κ} {i : Nat}
    (h : OwnMap Z R K tag m p xs ks) (he : ElemAt m p r i) (hi : i < xs.length) : R m r xs[i] := by
  obtain ⟨bp, op, bl, bv, k, blk, rfl, rfl, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen, hvals,
    hkeys, hkbv, hb, hl, hkd, hro, hal, hsz, helm, hkv⟩ := h.elem he hi
  exact helm i hi m _ (keptBut_refl _ _)
    (sameBytes_refl hb hl (Int.natCast_nonneg _) (by omega) (by rw [Int.toNat_natCast]; omega) hal)

/-- A map owns its arrays with element `i` replaced, in a memory that
differs in that element's bytes, where the new element is related
whatever blocks the map had are kept. -/
theorem ownMap_setAt {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32}
    {m m2 : Mem} {p r : Ptr} {xs : List α} {ks : List κ} {i : Nat} {x' : α}
    (hZ : ∀ j, Z j → j < m.blocks.size) (h : OwnMap Z R K tag m p xs ks) (he : ElemAt m p r i)
    (hi : i < xs.length) (hs : SetAt m m2 r)
    (hx : ∀ X : Nat → Prop, (∀ j, X j → j < m.blocks.size) → Apart R 16 8 X m2 r x') :
    OwnMap Z R K tag m2 p (xs.set i x') ks := by
  obtain ⟨bp, op, bl, bv, k, blk, rfl, rfl, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen, hvals,
    hkeys, hkbv, hb, hl, hkd, hro, hal, hsz, helm, hkv⟩ := h.elem he hi
  obtain ⟨b, o, e, h0, hsize, hkeep, hblk, hfresh⟩ := hs
  cases e
  obtain ⟨blk', hb', eb, hds, hd⟩ := hblk blk hb
  obtain ⟨e1, e2, e3, e4, -⟩ := block_but_data eb
  simp only [Int.toNat_natCast] at hd
  have hX : KeptBut (fun c => Z c ∨ c = bl ∨ parentOf (Ptr.obj bv 0) = some c ∨ parentOf k = some c) m
      m2 := fun c blk0 hc hb0 =>
    ⟨blk0, hkeep c blk0 (fun e => hc (.inr (.inr (.inl (by rw [e, parentOf_obj]))))) hb0, rfl⟩
  have hbl2 : TaBlk m2 bl := by
    obtain ⟨b0, hb0, r0⟩ := hbl
    exact ⟨b0, hkeep bl b0 (Ne.symm h1) hb0, r0⟩
  have hbv2 : TaBlk m2 bv :=
    ⟨blk', hb', by rw [e1]; exact hl, by rw [e4]; exact hkd, by rw [e2]; exact hro,
      by rw [e3]; exact hal⟩
  have hfl : ∀ {T : Type} [CVal T] {oo kk : Int} {u : T}, FieldIs m (.obj bl oo) kk T u →
      FieldIs m2 (.obj bl oo) kk T u :=
    fun hf => fieldIs_block (fun b0 hb0 => hkeep bl b0 (Ne.symm h1) hb0) hf
  have hfp : ∀ {T : Type} [CVal T] {kk : Int} {u : T}, FieldIs m (.obj bp op) kk T u →
      FieldIs m2 (.obj bp op) kk T u :=
    fun hf => fieldIs_block (fun b0 hb0 => hkeep bp b0 (Ne.symm h2) hb0) hf
  have hlt : ∀ c, (Z c ∨ c = bl ∨ parentOf (Ptr.obj bv 0) = some c ∨ parentOf k = some c) →
      c < m.blocks.size := by
    have ht : ∀ c, TaBlk m c → c < m.blocks.size := fun c ⟨b0, hb0, _⟩ =>
      (Array.getElem?_eq_some_iff.mp hb0).1
    rintro c (e | e | e | e)
    · exact hZ c e
    · rw [e]; exact ht _ hbl
    · rw [parentOf_obj] at e; cases e; exact (Array.getElem?_eq_some_iff.mp hb).1
    · rcases hkv with ⟨rfl, -⟩ | ⟨b2, rfl, -, -, hb2, -⟩
      · cases e
      · rw [parentOf_obj] at e; cases e; exact ht _ hb2
  refine ⟨bp, op, bl, .obj bv 0, k, rfl, hne, hfp htag, hfp hlist, hbl2,
    by rw [List.length_set]; exact hfl hnum, by rw [List.length_set]; exact hlen,
    by rw [List.length_set]; exact hklen, hfl hvals, hfl hkeys,
    fun c e => by rw [parentOf_obj] at e; cases e; exact hkbv,
    .inr ⟨bv, rfl, h1, h2, hbv2, by rw [blockOf_eq hb', hds, List.length_set]; exact hsz,
      fun j hj => ?_⟩, ?_⟩
  · have hj' : j < xs.length := by rw [List.length_set] at hj; exact hj
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self]
      exact hx _ hlt
    · rw [List.getElem_set_ne (fun e => hji e.symm)]
      refine (helm j hj').move hX ?_ (fun _ _ hc => hc)
      refine ⟨bv, _, blk, bv, _, blk', rfl, hb, Int.natCast_nonneg _, by omega, rfl, hb',
        by rw [e1]; exact hl, Int.natCast_nonneg _, by omega, by rw [Int.toNat_natCast]; omega,
        by rw [e3]; exact hal, fun t ht => ?_⟩
      rw [Int.toNat_natCast]
      exact hd _ (by omega)
  · rcases hkv with hk0 | ⟨b2, rfl, g1, g2, gt, gsz, gel⟩
    · exact .inl hk0
    · obtain ⟨kb, hkb, kl, -, -, kal⟩ := id gt
      have hne2 : b2 ≠ bv := fun e => hkbv (by rw [e, parentOf_obj])
      have hkb2 := hkeep b2 kb hne2 hkb
      rw [blockOf_eq hkb] at gsz
      refine .inr ⟨b2, rfl, g1, g2, by
        obtain ⟨b0, hb0, r0⟩ := gt
        exact ⟨b0, hkeep b2 b0 hne2 hb0, r0⟩, by rw [blockOf_eq hkb2]; exact gsz, fun j hj => ?_⟩
      have hEj : 8 * j + 8 ≤ 8 * ks.length := by omega
      refine (gel j hj).move hX ?_ (fun _ _ hc => hc)
      exact ⟨b2, _, kb, b2, _, kb, rfl, hkb, Int.natCast_nonneg _, by omega, rfl, hkb2, kl,
        Int.natCast_nonneg _, by omega, by rw [Int.toNat_natCast]; omega, kal, fun _ _ => rfl⟩

/-- What the adder did to the memory, it did to a memory that differs in
one element of the map: the element lies in the array's block, which was
the array's before the call or is one the call made. -/
theorem mapGrown_setAt {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop}
    {tag : U32} {m0 m m2 : Mem} {p r : Ptr} {xs : List α} {ks : List κ} {i : Nat}
    (hg : MapGrown m0 m p) (h : OwnMap Z R K tag m p xs ks) (he : ElemAt m p r i)
    (hi : i < xs.length) (hs : SetAt m m2 r) : MapGrown m0 m2 p := by
  obtain ⟨bp, op, bl, bv, k, blk, rfl, rfl, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen, hvals,
    hkeys, hkbv, hb, hl, hkd, hro, hal, hsz, helm, hkv⟩ := h.elem he hi
  obtain ⟨b, o, e, h0, hsize, hkeep, hblk, hfresh⟩ := hs
  cases e
  intro l0 q0 k0 hl0 hq0 hk0
  obtain ⟨gsz, gkept, gfresh, gwhere⟩ := hg l0 q0 k0 hl0 hq0 hk0
  have hbvX : bv < m0.blocks.size → parentOf q0 = some bv := fun hlt =>
    (gwhere _ _ _ bv hlist hvals hkeys hlt).1 (parentOf_obj _ _)
  have hstep : KeptOut (fun c => c = bv) (fun _ => False) m m2 := fun c blk0 hc hb0 =>
    ⟨blk0, hkeep c blk0 hc hb0, rfl, fun _ => rfl⟩
  refine ⟨Nat.le_trans gsz hsize,
    gkept.trans hstep (fun c hc e => .inr (.inl (by rw [e]; exact hbvX (by rw [← e]; exact hc))))
      (fun _ hf => hf.elim),
    fun c blk2 hc hb2 hlive => ?_, fun l2 q2 k2 c hl2 hq2 hk2 hc => ?_⟩
  · by_cases hcm : m.blocks.size ≤ c
    · exact hfresh c blk2 hcm hb2 hlive
    · by_cases hcb : c = bv
      · subst hcb
        obtain ⟨blk', hb', eb, -, -⟩ := hblk blk hb
        obtain ⟨-, -, -, e4, -⟩ := block_but_data eb
        rw [hb'] at hb2
        cases hb2
        rw [e4]
        exact hkd
      · have hcm' : m.blocks[c]? = some m.blocks[c] := Array.getElem?_eq_getElem (by omega)
        have := hkeep c _ hcb hcm'
        rw [this] at hb2
        cases hb2
        exact gfresh c _ hc hcm' hlive
  · have hl2' := fieldIs_block (fun b0 hb0 => hkeep bp b0 (Ne.symm h2) hb0) hlist
    obtain rfl := fieldIs_inj hl2' hl2
    obtain rfl := fieldIs_inj (fieldIs_block (fun b0 hb0 => hkeep bl b0 (Ne.symm h1) hb0) hvals)
      hq2
    obtain rfl := fieldIs_inj (fieldIs_block (fun b0 hb0 => hkeep bl b0 (Ne.symm h1) hb0) hkeys)
      hk2
    exact gwhere _ _ _ c hlist hvals hkeys hc

/-! ## A store through the element's address -/

/-- A store of a value `v` of at most eight bytes at the address of
element `i`: it writes the bytes of `w`, which the element's first member
then reads as, and leaves the element's second eight bytes. -/
theorem store_elem {α κ β γ : Type} [CVal β] [CVal γ] {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m : Mem} {p r : Ptr} {xs : List α} {ks : List κ}
    {i : Nat} (h : OwnMap Z R K tag m p xs ks) (he : ElemAt m p r i) (hi : i < xs.length) (v : β)
    (w : γ) (hnb : CVal.noBytes v = none) (hcode : CVal.encode v = CVal.encode w)
    (hsz : (CVal.encode w).size = CVal.size γ)
    (hdec : CVal.decode (α := γ) (CVal.encode w) = .ok w) (h8 : CVal.size γ ≤ 8)
    (hal : 8 % CVal.align β = 0) (halw : 8 % CVal.align γ = 0) :
    ∃ m2, (Mem.store r v).run m = .ok ((), m2) ∧ SetAt m m2 r ∧ FieldIs m2 r 0 γ w ∧
      ∀ (T : Type) [CVal T] (u : T), FieldIs m r 8 T u → FieldIs m2 r 8 T u := by
  obtain ⟨bp, op, bl, bv, k, blk, rfl, rfl, hne, h1, h2, htag, hlist, hbl, hnum, hlen, hklen, hvals,
    hkeys, hkbv, hb, hl, hkd, hro, hal8, hsz16, helm, hkv⟩ := h.elem he hi
  have hd : CVal.align β ∣ 8 := Nat.dvd_of_mod_eq_zero hal
  have hacc16 : AccessOk m bv ((16 * i : Nat) : Int) 16 8 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, Int.natCast_nonneg _, by omega, fun _ => hro,
      .inr ⟨by rw [Int.toNat_natCast]; omega, hal8⟩⟩
  have hacc : AccessOk m bv ((16 * i : Nat) : Int) (CVal.encode v).size (CVal.align β) true := by
    unfold AccessOk
    rw [hb, hcode, hsz]
    refine ⟨hl, Int.natCast_nonneg _, by omega, fun _ => hro, .inr ⟨?_, ?_⟩⟩
    · rw [Int.toNat_natCast]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd ⟨2 * i, by omega⟩)
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal8))
  refine ⟨wr m bv ((16 * i : Nat) : Int) (CVal.encode w), ?_, ?_, ?_, fun T _ u hf => ?_⟩
  · rw [run_store_if _ _ _ _ hnb, if_pos hacc, hcode]
  · exact setAt_wr m bv _ (Int.natCast_nonneg _) (Int.le_refl _) (by rw [hsz]; omega)
  · exact fieldIs_wr_encode (n := 16) (al := 8) hacc16 rfl (by simp) (Int.le_refl 0) (by omega)
      (.inr ⟨by decide, halw, by simp⟩) hsz hdec
  · exact fieldIs_wr_apart hf (.inr (.inr (by rw [hsz]; omega)))

/-! ## A `double` against the port's bits -/

/-- The `double` `x` is no NaN and its 64 bits are the integer `y`: how a
`double` argument corresponds to the port's, which takes the bits. The C
model does not store a NaN (it does not keep a NaN's sign and payload). -/
def BitsOf (x : F64) (y : Aeneas.Std.U64) : Prop := x.isNaN = false ∧ x.toBits.toNat = y.val

theorem BitsOf.noBytes {x : F64} {y : Aeneas.Std.U64} (h : BitsOf x y) :
    CVal.noBytes x = none := by
  show (if x.isNaN then some nanStore else none) = none
  rw [h.1]
  rfl

theorem BitsOf.encode {x : F64} {y : Aeneas.Std.U64} (h : BitsOf x y) :
    CVal.encode x = CVal.encode (⟨y.bv⟩ : U64) := by
  show leBytes 8 x.toBits.toNat = leBytes (64 / 8) (⟨y.bv⟩ : U64).toNat
  rw [h.2]
  rfl

/-! ## The function that adds an element and stores a scalar in it -/

/-- The C side of a function that has `cadd` add an element to a node's
map and stores `v` through the address it returns. -/
def setAtC {β : Type} [CVal β] (cadd : Nat → M Ptr) (v : β) (fuel : Nat) : M Unit := do
  let t1 : Ptr ← cadd fuel
  Mem.store t1 v
  pure ()

/-- A function that adds an element to a node's map (`cadd`, whose
theorem is `hadd`; it runs the same at every greater fuel) and stores `v`
through the address it got, against a port that does `radd` and then
`rset` on what `radd` gave. `hA` reads the adder's theorem: the node owns
its arrays, the address is the one of element `i`, whose tag member holds
`t`, and what the adder did to the memory; the node owned them before the
call too, and the blocks of `Z` are ones it had (`hZ`); it gives the port's side of
the replacement of that element by `x'`. `hx` is the relation of `x'`
from its two members, the second of which reads `w`, whose bytes are
those of `v`. -/
theorem equal_setScalar {σ ρ α κ β γ : Type} [CVal β] [CVal γ] {A : Ptr → Mem → σ → Prop}
    {Q : Unit → Mem → ρ → Prop} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag t : U32} {cadd : Nat → M Ptr} {m : Mem} {dst : Ptr} {v : β} (w : γ) (x' : α)
    {radd : Aeneas.Std.Result σ} {rset : σ → Aeneas.Std.Result ρ} {r : Aeneas.Std.Result ρ}
    (hZ : ∀ j, Z j → j < m.blocks.size) (hmono : FuelMono cadd) (hadd : Equal A cadd m radd)
    (hnb : CVal.noBytes v = none) (hcode : CVal.encode v = CVal.encode w)
    (hsz : (CVal.encode w).size = CVal.size γ)
    (hdec : CVal.decode (α := γ) (CVal.encode w) = .ok w) (h8 : CVal.size γ ≤ 8)
    (hal : 8 % CVal.align β = 0) (halw : 8 % CVal.align γ = 0)
    (hx : ∀ M q, FieldIs M q 8 U32 t → FieldIs M q 0 γ w → R M q x')
    (hA : ∀ rp m' y, radd = .ok y → A rp m' y → ∃ xs0 ks0 xs ks i,
      OwnMap Z R K tag m dst xs0 ks0 ∧ MapGrown m m' dst ∧ OwnMap Z R K tag m' dst xs ks ∧ ElemAt m' dst rp i ∧ i < xs.length ∧
      FieldIs m' rp 8 U32 t ∧
      ∀ m2, MapGrown m m2 dst → OwnMap Z R K tag m2 dst (xs.set i x') ks →
        ∃ z, rset y = .ok z ∧ Q () m2 z)
    (hr : r = radd >>= rset) :
    Equal Q (fun fuel => setAtC cadd v fuel) m r := by
  subst hr
  have hk : ∀ a m' y, radd = .ok y → A a m' y → ∃ n : Nat, ∀ fuel : Nat, n ≤ fuel →
      Agree Q ((do Mem.store a v; pure ()).run m') (rset y) := by
    intro a m' y hy hq
    obtain ⟨xs0, ks0, xs, ks, i, hown0, hg, hown, he, hi, htag, hfin⟩ := hA a m' y hy hq
    obtain ⟨m2, hrun, hs, hf0, hf8⟩ := store_elem hown he hi v w hnb hcode hsz hdec h8 hal halw
    obtain ⟨z, hz, hQ⟩ := hfin m2 (mapGrown_setAt hg hown he hi hs)
      (ownMap_setAt (fun j hj => Nat.lt_of_lt_of_le (hZ j hj) (hown0.grown_le hg)) hown he hi hs (fun X _ M q hk hsb =>
        hx M q (fieldIs_same hsb (hf8 U32 t htag) (by decide) (by decide)
            (.inr ⟨by decide, by decide⟩))
          (fieldIs_same hsb hf0 (Int.le_refl 0) (by omega) (.inr ⟨halw, by simp⟩))))
    refine ⟨0, fun fuel _ => .inl ⟨(), m2, ?_, z, hz, hQ⟩⟩
    show (Mem.store a v >>= fun _ => pure ()).run m' = _
    rw [StateT.run_bind, hrun]
    rfl
  obtain ⟨n, hn⟩ := ev_bind_mono (R := Q)
    (f := fun _ am => (do Mem.store am.1 v; pure ()).run am.2) (g := rset) hmono rfl hadd
    (fun a m' y hy hq => hk a m' y hy hq)
  refine ⟨n, fun fuel hf => ?_⟩
  have e : (setAtC cadd v fuel).run m =
      ((cadd fuel).run m >>= fun am => (do Mem.store am.1 v; pure ()).run am.2) := by
    unfold setAtC
    simp only [StateT.run_bind]
  show Agree Q ((setAtC cadd v fuel).run m) _
  rw [e]
  exact hn fuel hf

/-! ## Steps of the template's script -/

/-- The port's access to element `i` of a vector, to change it. -/
theorem index_mut_at {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (i : Aeneas.Std.Usize)
    (h : i.val < v.val.length) :
    ∃ x, Aeneas.Std.alloc.vec.Vec.index_mut (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok (x, Aeneas.Std.alloc.vec.Vec.set v i) ∧
      ∀ y, (Aeneas.Std.alloc.vec.Vec.set v i y).val = v.val.set i.val y := by
  rw [Aeneas.Std.alloc.vec.Vec.index_mut_slice_index]
  unfold Aeneas.Std.alloc.vec.Vec.index_mut_usize Aeneas.Std.alloc.vec.Vec.index_usize
  have hg : v[i.val]? = some (v.val[i.val]'h) := List.getElem?_eq_getElem h
  rw [hg]
  exact ⟨v.val[i.val]'h, by simp only [Aeneas.Std.bind_tc_ok], fun y => by simp [Aeneas.Std.alloc.vec.Vec.set]⟩

/-- A list with as many keys as elements, one of which is element `i`,
has a key. -/
theorem keys_ne {α κ : Type} {xs : List α} {ks : List κ} {i : Nat} (hl : ks.length = xs.length)
    (hi : i < xs.length) : ks ≠ [] := by
  intro e
  rw [e] at hl
  simp only [List.length_nil] at hl
  omega

/-- The index of an element a list has. -/
theorem lt_of_get {α : Type} {xs : List α} {i : Nat} {e : α} (h : xs[i]? = some e) :
    i < xs.length := (List.getElem?_eq_some_iff.mp h).1

theorem get_of_get {α : Type} {xs : List α} {i : Nat} {e : α} (h : xs[i]? = some e) :
    xs[i]'(lt_of_get h) = e := (List.getElem?_eq_some_iff.mp h).2

end Equiv.Tree
