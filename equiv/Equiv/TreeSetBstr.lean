import Equiv.TreeSetStr

/-!
# A copy of a `struct bstr` stored in a map's new element

The library of a function that takes a `struct bstr` by value, has a map's
adder add an element and then makes it a string: a copy of the `bstr`
under the node's list (mpv's `node_map_add_bstr`, whose copier is
`bstrto0`). The C side keeps the `bstr` in a local from before the
adder's call to its return, so the adder runs in a memory that has one
block more than the caller's, and that block ends after the last store.

* `OwnMap.taBlk`: the map's three blocks are talloc allocations, so none
  of them is a local's.
* `ownMap_drop`, `mapGrown_drop`: a node that owns its arrays owns them
  after a block that no element or key depends on (`OwnMap`'s `Z`) ends,
  and what the adder did to the memory with the local it did to the
  caller's.
* `mapGrown_block`, `mapGrown_statics`: a block outside the map's three
  is as it was after the adder, and so are the static objects.
* `setBstrC`, `equal_setBstr`: the function, with any copier that
  allocates under the list and returns a C string in a block of its own.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-! ## The end of a local -/

/-- The three blocks of a map that owns its arrays are talloc
allocations. -/
theorem OwnMap.taBlk {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m : Mem} {p l q k : Ptr} {xs : List α} {ks : List κ}
    (h : OwnMap Z R K tag m p xs ks) (hl : FieldIs m p 0 Ptr l) (hq : FieldIs m l 8 Ptr q)
    (hk : FieldIs m l 16 Ptr k) :
    ∀ i, (parentOf l = some i ∨ parentOf q = some i ∨ parentOf k = some i) → TaBlk m i := by
  obtain ⟨bp, op, bl, q0, k0, rfl, -, -, hlist, hbl, -, -, -, hvals, hkeys, -, hv, hkv⟩ := h
  obtain rfl := fieldIs_inj hlist hl
  obtain rfl := fieldIs_inj hvals hq
  obtain rfl := fieldIs_inj hkeys hk
  rintro i (e | e | e)
  · rw [parentOf_obj] at e; cases e; exact hbl
  · rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, -, -, hbv, -⟩
    · cases e
    · rw [parentOf_obj] at e; cases e; exact hbv
  · rcases hkv with ⟨rfl, -⟩ | ⟨bv, rfl, -, -, hbv, -⟩
    · cases e
    · rw [parentOf_obj] at e; cases e; exact hbv

theorem TaBlk.lt {m : Mem} {b : Nat} (h : TaBlk m b) : b < m.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- An array of a list, in a memory that differs in one block that no
element depends on and that is not the array's. -/
theorem arrOf_drop {α : Type} {R : Mem → Ptr → α → Prop} {E : Nat} {X Y : Nat → Prop}
    {m m2 : Mem} {bp bl kb : Nat} {q : Ptr} {xs : List α} (hE : E = 8 ∨ E = 16)
    (hk : ∀ i, i ≠ kb → m2.blocks[i]? = m.blocks[i]?) (hkb : ¬ TaBlk m kb) (hX : X kb)
    (hxy : ∀ j, Y j → X j) (h : ArrOf R E X m bp bl q xs) : ArrOf R E Y m2 bp bl q xs := by
  rcases h with h | ⟨bv, rfl, h1, h2, ht, hsz, helm⟩
  · exact .inl h
  · have hne : bv ≠ kb := fun e => hkb (e ▸ ht)
    obtain ⟨blk, hb, hl, hr⟩ := id ht
    have hb2 : m2.blocks[bv]? = some blk := by rw [hk bv hne]; exact hb
    rw [blockOf_eq hb] at hsz
    refine .inr ⟨bv, rfl, h1, h2, ⟨blk, hb2, hl, hr⟩, by rw [blockOf_eq hb2]; exact hsz,
      fun i hi => ?_⟩
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    refine (helm i hi).move (fun j blk0 hj hb0 => ⟨blk0, ?_, rfl⟩) ?_ (fun j _ hj => hxy j hj)
    · rw [hk j (fun e => hj (e ▸ hX))]; exact hb0
    · exact ⟨bv, _, blk, bv, _, blk, rfl, hb, Int.natCast_nonneg _, by omega, rfl, hb2, hl,
        Int.natCast_nonneg _, by omega,
        by rw [Int.toNat_natCast]; rcases hE with rfl | rfl <;> omega, hr.2.2, fun _ _ => rfl⟩

/-- A node that owns its arrays, no element or key of which depends on
the block `kb`, owns them in a memory that differs in that block alone,
where `kb` is neither the node's block nor a talloc allocation. -/
theorem ownMap_drop {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m2 : Mem} {p : Ptr} {xs : List α} {ks : List κ}
    {kb : Nat} (hk : ∀ i, i ≠ kb → m2.blocks[i]? = m.blocks[i]?) (hkb : ¬ TaBlk m kb)
    (hp : parentOf p ≠ some kb) (h : OwnMap (fun j => Z j ∨ j = kb) R K tag m p xs ks) :
    OwnMap Z R K tag m2 p xs ks := by
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen, hklen, hvals, hkeys, hdist, hv,
    hkv⟩ := h
  have hbp : bp ≠ kb := fun e => hp (by rw [parentOf_obj, e])
  have hblk : bl ≠ kb := fun e => hkb (e ▸ hbl)
  have hfp : ∀ {T : Type} [CVal T] {kk : Int} {u : T}, FieldIs m (.obj bp op) kk T u →
      FieldIs m2 (.obj bp op) kk T u :=
    fun hf => fieldIs_block (fun b0 hb0 => by rw [hk bp hbp]; exact hb0) hf
  have hfl : ∀ {T : Type} [CVal T] {kk : Int} {u : T}, FieldIs m (.obj bl 0) kk T u →
      FieldIs m2 (.obj bl 0) kk T u :=
    fun hf => fieldIs_block (fun b0 hb0 => by rw [hk bl hblk]; exact hb0) hf
  have hbl2 : TaBlk m2 bl := by
    obtain ⟨b0, hb0, r0⟩ := hbl
    exact ⟨b0, by rw [hk bl hblk]; exact hb0, r0⟩
  exact ⟨bp, op, bl, q, k, rfl, hne, hfp htag, hfp hlist, hbl2, hfl hnum, hlen, hklen, hfl hvals,
    hfl hkeys, hdist, arrOf_drop (.inr rfl) hk hkb (.inl (.inr rfl)) (fun j => .imp_left .inl) hv,
    arrOf_drop (.inl rfl) hk hkb (.inl (.inr rfl)) (fun j => .imp_left .inl) hkv⟩

/-- What the adder did to a memory with one block more than the caller's,
the local's, it did to the caller's, once the local has ended. -/
theorem mapGrown_drop {α κ : Type} {Z Z' : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m0 mB m m2 : Mem} {p : Ptr} {xs0 xs : List α}
    {ks0 ks : List κ} (hsz : mB.blocks.size = m0.blocks.size + 1)
    (hold : CStr.Kept m0.blocks mB.blocks) (hown0 : OwnMap Z R K tag m0 p xs0 ks0)
    (hg : MapGrown mB m p) (hown : OwnMap Z' R K tag m p xs ks)
    (hs2 : m2.blocks.size = m.blocks.size)
    (hk : ∀ i, i ≠ m0.blocks.size → m2.blocks[i]? = m.blocks[i]?)
    (hdead : ∀ blk, m2.blocks[m0.blocks.size]? = some blk → blk.live = false)
    (hkb : ¬ TaBlk m m0.blocks.size) (hp : parentOf p ≠ some m0.blocks.size) :
    MapGrown m0 m2 p := by
  intro l q k hl hq hkk
  have hta := hown0.taBlk hl hq hkk
  obtain ⟨gsz, gkept, gfresh, gwhere⟩ := hg l q k (kept_fieldIs hold hl) (kept_fieldIs hold hq)
    (kept_fieldIs hold hkk)
  have hstep : KeptOut (fun c => c = m0.blocks.size) (fun _ => False) m m2 := fun c blk hc hb =>
    ⟨blk, by rw [hk c hc]; exact hb, rfl, fun _ => rfl⟩
  refine ⟨by omega,
    ((keptOut_of_kept hold).trans gkept (fun _ _ h => h) (fun _ h => h)).trans hstep
      (fun c hc e => by omega) (fun _ hf => hf.elim), fun i blk hi hb hlive => ?_,
    fun l2 q2 k2 b hl2 hq2 hk2 hb => ?_⟩
  · by_cases hik : i = m0.blocks.size
    · subst hik
      rw [hdead blk hb] at hlive
      cases hlive
    · exact gfresh i blk (by omega) (by rw [← hk i hik]; exact hb) hlive
  · obtain ⟨bp, op, bl, q1, k1, rfl, -, -, hlist, hbl, -, -, -, hvals, hkeys, -⟩ := hown
    have hbp : bp ≠ m0.blocks.size := fun e => hp (by rw [parentOf_obj, e])
    have hblk : bl ≠ m0.blocks.size := fun e => hkb (e ▸ hbl)
    obtain rfl := fieldIs_inj
      (fieldIs_block (fun b0 hb0 => by rw [hk bp hbp]; exact hb0) hlist) hl2
    obtain rfl := fieldIs_inj
      (fieldIs_block (fun b0 hb0 => by rw [hk bl hblk]; exact hb0) hvals) hq2
    obtain rfl := fieldIs_inj
      (fieldIs_block (fun b0 hb0 => by rw [hk bl hblk]; exact hb0) hkeys) hk2
    exact gwhere _ _ _ b hlist hvals hkeys (by omega)

/-- The blocks of `Z` and the local's are ones the memory with the local
has. -/
theorem with_local {Z : Nat → Prop} {m m1 : Mem} (hZ : ∀ b, Z b → b < m.blocks.size)
    (hsz : m1.blocks.size = m.blocks.size + 1) {b : Nat} (hb : Z b ∨ b = m.blocks.size) :
    b < m1.blocks.size := by
  rcases hb with h | h
  · have := hZ b h; omega
  · omega

/-- A pointer outside the map's three blocks is outside them in a memory
that keeps every block. -/
theorem mapOut_kept {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m' : Mem} {p s : Ptr} {xs : List α} {ks : List κ}
    (hown : OwnMap Z R K tag m p xs ks) (hk : CStr.Kept m.blocks m'.blocks)
    (hout : MapOut m p s) : MapOut m' p s := by
  obtain ⟨bp, op, bl, q0, k0, rfl, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := hown
  intro l q k b hl hq hkk hsb
  obtain rfl := fieldIs_inj (kept_fieldIs hk hlist) hl
  obtain rfl := fieldIs_inj (kept_fieldIs hk hvals) hq
  obtain rfl := fieldIs_inj (kept_fieldIs hk hkeys) hkk
  exact hout _ _ _ b hlist hvals hkeys hsb

/-! ## Blocks outside the map, after the adder -/

/-- A block with no talloc parent outside the map's three is as it was
after a call that grew the map. -/
theorem mapGrown_block {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m' : Mem} {p : Ptr} {xs : List α} {ks : List κ}
    (hown : OwnMap Z R K tag m p xs ks) (hg : MapGrown m m' p) {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) (hpar : blk.parent = none) (hta : ¬ TaBlk m b) :
    m'.blocks[b]? = some blk := by
  obtain ⟨bp, op, bl, q, k, rfl, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := id hown
  obtain ⟨-, hkept, -⟩ := hg _ _ _ hlist hvals hkeys
  obtain ⟨blk', hb', -, he⟩ :=
    hkept b blk (fun hX => hta (hown.taBlk hlist hvals hkeys b hX)) hb
  rw [hb', he (fun j hj => by rw [hpar] at hj; cases hj)]

/-- The static objects are as they were after a call that grew the
map. -/
theorem mapGrown_statics {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {init : M Unit} {m m' : Mem} {p : Ptr} {xs : List α}
    {ks : List κ} (hk : Keeps init) (hs : StaticsReady init m)
    (hown : OwnMap Z R K tag m p xs ks) (hg : MapGrown m m' p) : StaticsReady init m' := by
  obtain ⟨bp, op, bl, q, k, rfl, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := id hown
  obtain ⟨hsz, hkept, -⟩ := hg _ _ _ hlist hvals hkeys
  exact statics_keptOut hk hs hkept hsz (fun i hi _ => hown.taBlk hlist hvals hkeys i hi)

/-! ## The function with a `struct bstr` in a local -/

/-- A function that takes a `struct bstr` by value, keeps it in a local
until it returns, stops at an `assert` where its start is NULL, has the
adder `cadd` add an element, and makes the element a string of tag `tg`
that is a copy of the `bstr` by `ccopy` under the node's list. -/
def setBstrC (cadd : Nat → M Ptr) (ccopy : Nat → Ptr → Agg → M Ptr) (s1 s2 : Ptr) (line : I32)
    (s3 : Ptr) (tg : I32) (fuel : Nat) (dst : Ptr) (val : Agg) : M Unit := do
  let val_p ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut dst_v : Ptr := dst
    Mem.storeAgg val_p val 8
    let t1 : Ptr ← Mem.load Ptr val_p
    let mut t2 : Unit := default
    if (t1 != Ptr.null) then
      t2 := ()
    else
      Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3
      t2 := ()
    let t3 : Ptr ← cadd fuel
    let mut entry_1 : Ptr := t3
    let t4 : Ptr ← Ptr.add entry_1 1 8
    let t5 : U32 := (SInt.toU 32 tg)
    Mem.store t4 t5
    let t6 : Ptr ← Mem.load Ptr dst_v
    let t7 : Agg ← Mem.loadAgg val_p 16 8
    let t8 : Ptr ← ccopy fuel t6 t7
    Mem.store entry_1 t8
    pure ()
    : M Unit)
  Mem.popFrame [val_p]
  pure result

/-- A function that has a map's adder add an element (`cadd`; it runs the
same at every greater fuel) and makes it a copy, by `ccopy`, of the
`struct bstr` `val`, whose bytes lie outside the map's three blocks. The
adder's theorem `hadd` and the copier's `hcopy` are taken in the memories
they run in, which have the local's block beside the caller's: the
adder's with that block in the set no element or key depends on (`hA`).
The map owns its arrays again after the local ends, with the element
`mk c` that the port's copy `c` makes (`hx`), and the port goes on from
the two results to the same. -/
theorem equal_setBstr {σ ρ α κ τ : Type} {A : Mem → Ptr → Mem → σ → Prop}
    {Q : Unit → Mem → ρ → Prop} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {init : M Unit} {cadd : Nat → M Ptr}
    {ccopy : Nat → Ptr → Agg → M Ptr} {m : Mem} {dst : Ptr} {val : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {s1 s2 s3 : Ptr} {line tg : I32}
    (sel : τ → List Aeneas.Std.U8) (mk : τ → α) {radd : Aeneas.Std.Result σ}
    {rcopy : Aeneas.Std.Result τ} {rset : σ → τ → Aeneas.Std.Result ρ} {r : Aeneas.Std.Result ρ}
    (hkeep : Keeps init) (hs : StaticsReady init m) (hZ : ∀ j, Z j → j < m.blocks.size)
    (hmono : FuelMono cadd)
    (hadd : ∀ m1, StaticsReady init m1 → CStr.Kept m.blocks m1.blocks →
      m1.blocks.size = m.blocks.size + 1 → Equal (A m1) cadd m1 radd)
    (hval : IsBstr m val s)
    (hcopy : ∀ m1 l, StaticsReady init m1 → TallocParent m1 l → IsBstr m1 val s →
      Equal (fun r m2 y => Grown m1 m2 l ∧ Region m2 r (sel y ++ [⟨0⟩]) ∧ NewBlk m1 r)
        (fun fuel => ccopy fuel l val) m1 rcopy)
    (hx : ∀ M q c, rcopy = .ok c → FieldIs M q 8 U32 (SInt.toU 32 tg) →
      CStrField M q 0 (sel c) → R M q (mk c))
    (hA : ∀ m1 rp m' y, radd = .ok y → A m1 rp m' y → ∃ xs0 ks0 xs ks i,
      OwnMap Z R K tag m dst xs0 ks0 ∧ BstrOut m dst val ∧ MapGrown m1 m' dst ∧
      OwnMap (fun j => Z j ∨ j = m.blocks.size) R K tag m' dst xs ks ∧ ElemAt m' dst rp i ∧
      i < xs.length ∧
      ∀ c m3, rcopy = .ok c → MapGrown m m3 dst → OwnMap Z R K tag m3 dst (xs.set i (mk c)) ks →
        ∃ z, rset y c = .ok z ∧ Q () m3 z)
    (hr : r = radd >>= fun y => rcopy >>= rset y) :
    Equal Q (fun fuel => setBstrC cadd ccopy s1 s2 line s3 tg fuel dst val) m r := by
  subst hr
  obtain ⟨hvsz, vp, hvp, hvlen, hvreg⟩ := id hval
  obtain ⟨cb, co, cblk, rfl, hcb, -⟩ := id hvreg
  have hcblt : cb < m.blocks.size := (Array.getElem?_eq_some_iff.mp hcb).1
  obtain ⟨mA, mB, hal, hst, hBsz, hBold, hBkb⟩ := local_agg m val hvsz
  have hkB : CStr.Kept m.blocks mB.blocks := fun i hi => by
    rw [hBold i hi]
  have hsB : StaticsReady init mB := by
    obtain ⟨m0, h0, hsz0, hx0⟩ := hs
    exact ⟨m0, h0, by omega, fun i hi => by rw [hBold i (by omega)]; exact hx0 i hi⟩
  have hld : (Mem.load Ptr (.obj m.blocks.size 0)).run mB = .ok (.obj cb co, mB) :=
    run_load hBkb rfl (Int.le_refl _) (by simp [CVal.size, hvsz]) (.inr ⟨rfl, by simp [CVal.align]⟩)
      hvp
  have htaB : ¬ TaBlk mB m.blocks.size := by
    rintro ⟨blk, hb, -, hkd, -⟩
    rw [hBkb] at hb
    cases hb
    cases hkd
  let kill1 : Mem → Mem := fun M => { M with blocks := M.blocks.modify m.blocks.size kill }
  have hk : ∀ a m' y, radd = .ok y → A mB a m' y → ∃ n : Nat, ∀ fuel : Nat, n ≤ fuel →
      Agree (fun u M z => Q u (kill1 M) z)
        ((strTail (fun l => do
            let t : Agg ← Mem.loadAgg (.obj m.blocks.size 0) 16 8
            ccopy fuel l t) (SInt.toU 32 tg) dst a).run m')
        (rcopy >>= rset y) := by
    intro a m' y hy hq
    obtain ⟨xs0, ks0, xs, ks, i, hown0, hout, hg, hown, he, hi, hfin⟩ := hA mB a m' y hy hq
    have hown0B : OwnMap Z R K tag mB dst xs0 ks0 := ownMap_kept hkB (fun _ _ h => h) hown0
    have hdst : parentOf dst ≠ some m.blocks.size := by
      obtain ⟨bp, op, bl, q, k, rfl, -, htag, -⟩ := hown0
      obtain ⟨pb, hpb, -⟩ := fieldIs_blk.mp htag
      have := (Array.getElem?_eq_some_iff.mp hpb).1
      rw [parentOf_obj]
      intro e
      cases e
      omega
    have houtB : MapOut mB dst (.obj cb co) := mapOut_kept hown0 hkB (hout _ hvp)
    have hregB : Region mB (.obj cb co) s.val :=
      region_blk (fun blk hb => by rw [hBold cb hcblt]; exact hb) hvreg
    have hreg' : Region m' (.obj cb co) s.val := mapGrown_region hown0B hg houtB hregB
    have hne := mapGrown_elem_ne hown0B hg houtB (parentOf_obj cb co) (by omega) hown he hi
    have hkb' := mapGrown_block hown0B hg hBkb rfl htaB
    have hs' : StaticsReady init m' := mapGrown_statics hkeep hsB hown0B hg
    have hle : mB.blocks.size ≤ m'.blocks.size := hown0B.grown_le hg
    have hZ' : ∀ j, (Z j ∨ j = m.blocks.size) → j < m'.blocks.size := by
      rintro j (h | h)
      · have := hZ j h; omega
      · omega
    refine agree_strTail (rcopy := rcopy) (rfin := rset y)
      (ccopy := fun fuel l => do
        let t : Agg ← Mem.loadAgg (.obj m.blocks.size 0) 16 8
        ccopy fuel l t) (SInt.toU 32 tg) sel mk hZ' hg hown he hi ?_ hx ?_
    · intro m1 l hs1 htp
      obtain ⟨bp, op, bl, bv, k, blk, -, hrp, -, -, -, -, -, -, -, -, -, -, -, -, hbvb, hbl, hbkd,
        hbro, hbal, -⟩ := hown.elem he hi
      obtain ⟨b, o, er, -, hsz1, hkeep1, -, -⟩ := hs1
      rw [hrp] at er
      cases er
      have hbvT : TaBlk m' bv := ⟨blk, hbvb, hbl, hbkd, hbro, hbal⟩
      have hkbv : m.blocks.size ≠ bv := by
        intro e
        rw [← e, hkb'] at hbvb
        cases hbvb
        cases hbkd
      have hkb1 := hkeep1 _ _ hkbv hkb'
      have hs1' : StaticsReady init m1 :=
        statics_keptOut (X := fun c => c = bv) (Y := fun _ => False) hkeep hs'
          (fun c blk0 hc hb0 => ⟨blk0, hkeep1 c blk0 hc hb0, rfl, fun _ => rfl⟩) hsz1
          (fun c hc _ => hc ▸ hbvT)
      have hreg1 : Region m1 (.obj cb co) s.val :=
        region_blk (fun blk0 hj => hkeep1 cb blk0
          (fun e => hne (by rw [hrp, parentOf_obj, e])) hj) hreg'
      have hla : (Mem.loadAgg (.obj m.blocks.size 0) 16 8).run m1 = .ok (val, m1) := by
        rw [s_loadAgg (by
          unfold AccessOk
          rw [hkb1]
          exact ⟨rfl, Int.le_refl _, by simp [hvsz], (fun h => by cases h), .inr ⟨rfl, by simp⟩⟩),
          blockOf_eq hkb1]
        show Except.ok ((⟨val.bytes.extract 0 (0 + 16)⟩ : Agg), m1) = _
        rw [Nat.zero_add, extract_all _ _ hvsz]
      obtain ⟨n, hn⟩ := hcopy m1 l hs1' htp ⟨hvsz, _, hvp, hvlen, hreg1⟩
      refine ⟨n, fun fuel hf => ?_⟩
      have e : ((do
          let t : Agg ← Mem.loadAgg (.obj m.blocks.size 0) 16 8
          ccopy fuel l t : M Ptr)).run m1 = (ccopy fuel l val).run m1 := by
        simp only [StateT.run_bind, hla, except_bind_ok]
      rw [e]
      exact hn fuel hf
    · intro c m3 hc hg3 ho3
      have hkb3 := mapGrown_block hown0B hg3 hBkb rfl htaB
      have hta3 : ¬ TaBlk m3 m.blocks.size := by
        rintro ⟨blk, hb, -, hkd, -⟩
        rw [hkb3] at hb
        cases hb
        cases hkd
      have hget : ∀ i, i ≠ m.blocks.size → (kill1 m3).blocks[i]? = m3.blocks[i]? :=
        fun i hi => kill_get_ne m3 (fun e => hi e.symm)
      refine hfin c (kill1 m3) hc ?_ (ownMap_drop hget hta3 hdst ho3)
      refine mapGrown_drop hBsz hkB hown0 hg3 ho3 (by simp [kill1]) hget ?_ hta3 hdst
      intro blk hb
      simp only [kill1, Array.getElem?_modify, if_true, hkb3, Option.map_some,
        Option.some.injEq] at hb
      subst hb
      rfl
  obtain ⟨n, hn⟩ := ev_bind_mono (R := fun u M z => Q u (kill1 M) z)
    (f := fun fuel am => (strTail (fun l => do
            let t : Agg ← Mem.loadAgg (.obj m.blocks.size 0) 16 8
            ccopy fuel l t) (SInt.toU 32 tg) dst am.1).run am.2)
    (g := fun y => rcopy >>= rset y) hmono rfl (hadd mB hsB hkB hBsz)
    (fun a m' y hy hq => hk a m' y hy hq)
  refine ⟨n, fun fuel hf => ?_⟩
  have e : (setBstrC cadd ccopy s1 s2 line s3 tg fuel dst val).run m =
      (((cadd fuel).run mB >>= fun am => (strTail (fun l => do
            let t : Agg ← Mem.loadAgg (.obj m.blocks.size 0) 16 8
            ccopy fuel l t) (SInt.toU 32 tg) dst am.1).run am.2) >>= fun am =>
        .ok ((), kill1 am.2)) := by
    have ht1 : Ptr.obj cb co ≠ .null := fun e => by cases e
    unfold setBstrC strTail
    simp only [StateT.run_bind, hal, hst, hld, except_bind_ok, bne_iff_ne, ne_eq, ht1,
      not_false_eq_true, ite_true, StateT.run_pure, pure_bind, bind_assoc, s_popFrame]
    rfl
  show Agree Q ((setBstrC cadd ccopy s1 s2 line s3 tg fuel dst val).run m) _
  rw [e]
  rcases hn fuel hf with ⟨a, m2, hrun, z, hz, hQ⟩ | ⟨err, hrun, hu⟩ | ⟨err, hrun, hstop⟩
  · rw [hrun]
    exact .inl ⟨(), kill1 m2, rfl, z, hz, hQ⟩
  · rw [hrun]
    exact .inr (.inl ⟨err, rfl, hu⟩)
  · rw [hrun]
    exact .inr (.inr ⟨err, rfl, hstop⟩)

end Equiv.Tree
