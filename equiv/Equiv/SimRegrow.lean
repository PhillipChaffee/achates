import Equiv.SimGrow
import Equiv.Outs
import Equiv.TaEnded

/-!
# A function that grows its caller's talloc buffer and moves its caller's `bstr`

`mp_parse_escape (talloc_ctx, dst, code)` appends to the buffer of the
`struct bstr` at `dst` and stores a shorter view at `code`. Both are its
caller's, so the caller's blocks are not as they were at the call, which
is what every other world of `Equiv/SimFrame.lean` says (`Quiet`).

`Regrow m k0 n p q rb ro mb q' v s` is the world of such a function. `m` is
the memory at the call, `p` the `struct bstr` whose buffer was `q`, and
`.obj rb ro` the `struct bstr` it moves. The caller's blocks are those of
`mb` now, so the world is `Quiet` at `mb`, and every rule for a view of the
caller's bytes and every callee that leaves its caller's memory as it is
applies as it stands. A step that writes the caller's memory gives a world
at a new `mb`, the caller's blocks after it (`callerOf`):

* `St.regrow_grow`: a callee grew the buffer (`TaGrown`);
* `St.regrow_grow_local`: it also moved a `struct bstr` in a local;
* `St.regrow_grow_moved`: it also moved the `struct bstr` at `.obj rb ro`;
* `St.regrow_store`: a `struct bstr` stored at `.obj rb ro`;
* `St.regrow_reset`: `(bstr){0}` stored at `p`, whose buffer the function
  has read into a local.

What the function leaves at its end is in the world all along: `GrownBut`
is `TaGrownIn` of the memory now but for the function's `n` locals
(`St.left_regrow`). The `struct bstr` at `.obj rb ro` holds a view of
`s` at each step, in a block that is neither `p`'s, nor the buffer's, nor
its own (`Clear`), so a growth and a store leave the view's bytes.
-/

namespace Equiv
open Achates

/-! ## The caller's blocks -/

/-- The first `k` blocks of `M`. -/
def callerOf (k : Nat) (M : Mem) : Mem := { M with blocks := M.blocks.extract 0 k }

theorem callerOf_size {k : Nat} {M : Mem} (h : k ≤ M.blocks.size) :
    (callerOf k M).blocks.size = k := by
  simp only [callerOf, Array.size_extract]
  omega

theorem callerOf_get {k : Nat} {M : Mem} {i : Nat} (h : i < k) :
    (callerOf k M).blocks[i]? = M.blocks[i]? := by
  simp only [callerOf, Array.getElem?_extract, Nat.zero_add, Nat.sub_zero]
  by_cases hi : i < M.blocks.size
  · rw [if_pos (by omega)]
  · rw [Array.getElem?_eq_none (by omega)]
    split <;> rfl

theorem extract_congr {α : Type} {a b : Array α} {i n : Nat} (hs : a.size = b.size)
    (h : ∀ c, c < n → a[i + c]? = b[i + c]?) : a.extract i (i + n) = b.extract i (i + n) := by
  apply Array.ext_getElem?
  intro c
  rw [Array.getElem?_extract, Array.getElem?_extract, hs]
  split
  · exact h c (by omega)
  · rfl

/-! ## What the function has done to its caller's memory so far -/

/-- `TaGrownIn m M p q rs`, but for the `n` locals of the function, which
are still live in `M`, and with the buffer `q` in a block of `m`. -/
def GrownBut (m : Mem) (n : Nat) (M : Mem) (p q : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size + n ≤ M.blocks.size ∧
  (∀ i, parentOf q = some i → i < m.blocks.size) ∧
  (∀ i (h : i < m.blocks.size), parentOf q ≠ some i → ∃ blk', M.blocks[i]? = some blk' ∧
    blk'.live = m.blocks[i].live ∧ blk'.readonly = m.blocks[i].readonly ∧
    blk'.align = m.blocks[i].align ∧ blk'.kind = m.blocks[i].kind ∧
    blk'.dtor = m.blocks[i].dtor ∧ blk'.data.size = m.blocks[i].data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 16 → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
      blk'.data[j]? = m.blocks[i].data[j]?) ∧
    (blk'.parent = m.blocks[i].parent ∨
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q ∧ m.blocks[i].live = true) ∨
      ∃ j, m.blocks[i].parent = some j ∧ m.blocks.size ≤ j ∧ m.blocks[i].live = true)) ∧
  (∀ i (h : i < M.blocks.size), (m.blocks.size + n ≤ i ∨ parentOf q = some i) →
    M.blocks[i].live = true → M.blocks[i].kind = .talloc)

section
variable {m M M' : Mem} {n : Nat} {p q : Ptr} {rs : List (Ptr × Nat)}

/-- A step that leaves each of the caller's blocks as it was, or with other
bytes at `p` or in the regions `rs`, and each block past the locals as it
was or dead. -/
theorem GrownBut.step (h : GrownBut m n M p q rs) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hold : ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]? ∨
      ∃ blk d, M.blocks[i]? = some blk ∧ M'.blocks[i]? = some { blk with data := d } ∧
        d.size = blk.data.size ∧
        ∀ j : Nat, ApartAt (.obj i j) 1 p 16 → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
          d[j]? = blk.data[j]?)
    (hnew : ∀ i, m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? ∨
      ∀ blk, M'.blocks[i]? = some blk → blk.live = false) : GrownBut m n M' p q rs := by
  obtain ⟨h1, hq, h2, h3⟩ := h
  refine ⟨Nat.le_trans h1 hsz, hq, fun i hi hqi => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', l, r, a, kd, d, s, x, pp⟩ := h2 i hi hqi
    rcases hold i hi with e | ⟨blk, dd, hb, hb2, hs, hx⟩
    · exact ⟨blk', e.trans hb', l, r, a, kd, d, s, x, pp⟩
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      exact ⟨_, hb2, l, r, a, kd, d, hs.trans s, fun j hj hr => (hx j hj hr).trans (x j hj hr), pp⟩
  · have hget : M'.blocks[i]? = some M'.blocks[i] := Array.getElem?_eq_getElem hi
    have key : M'.blocks[i]? = M.blocks[i]? ∨
        (∃ blk d, M.blocks[i]? = some blk ∧ M'.blocks[i]? = some { blk with data := d }) ∨
        ∀ blk, M'.blocks[i]? = some blk → blk.live = false := by
      rcases hc with hc | hc
      · rcases hnew i hc with e | e
        · exact .inl e
        · exact .inr (.inr e)
      · rcases hold i (hq i hc) with e | ⟨blk, d, hb, hb2, -⟩
        · exact .inl e
        · exact .inr (.inl ⟨blk, d, hb, hb2⟩)
    rcases key with e | ⟨blk, d, hb, hb2⟩ | e
    · rw [hget] at e
      obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp e.symm
      have := h3 i hlt hc (by rw [he]; exact hl)
      rw [he] at this
      exact this
    · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hget] at hb2
      have e2 := Option.some.inj hb2
      rw [e2] at hl ⊢
      subst he
      exact h3 i hlt hc hl
    · rw [e _ hget] at hl
      cases hl

/-- A callee grew the buffer, which is `q1` by now, and wrote the regions
`rs2`, which hold no byte of the caller's outside `rs`. -/
theorem GrownBut.grow {q1 : Ptr} {rs2 : List (Ptr × Nat)} (h : GrownBut m n M p q rs)
    (hf : TaFresh m q q1) (h2 : TaGrownIn M M' p q1 rs2)
    (hrs : ∀ i j : Nat, i < m.blocks.size → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
      ∀ r ∈ rs2, ApartAt (.obj i j) 1 r.1 r.2) : GrownBut m n M' p q rs := by
  obtain ⟨hs1, hqlt, hk1, hn1⟩ := h
  obtain ⟨hs2, hk2, hn2⟩ := h2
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
  refine ⟨by omega, hqlt, fun i hi hq => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨b1, hb1, l1, r1, a1, k1, d1, s1, x1, p1⟩ := hk1 i hi hq
    have hi1 : i < M.blocks.size := by omega
    have hq1 : parentOf q1 ≠ some i := by
      intro he
      rcases hfr i he with h | h
      · exact hq h
      · omega
    obtain ⟨b2, hb2, l2, r2, a2, k2, d2, s2, x2, p2⟩ := hk2 i hi1 hq1
    have e1 : M.blocks[i] = b1 := by
      rw [Array.getElem?_eq_getElem hi1] at hb1
      exact Option.some.inj hb1
    rw [e1] at l2 r2 a2 k2 d2 s2 x2 p2
    refine ⟨b2, hb2, l2.trans l1, r2.trans r1, a2.trans a1, k2.trans k1, d2.trans d1,
      s2.trans s1, fun j hj hr => (x2 j hj (hrs i j hi hr)).trans (x1 j hj hr), ?_⟩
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
  · by_cases hi1 : M.blocks.size ≤ i
    · exact hn2 i hi (.inl hi1) hl
    · by_cases hq1 : parentOf q1 = some i
      · exact hn2 i hi (.inr hq1) hl
      · have hi1' : i < M.blocks.size := by omega
        obtain ⟨b2, hb2, l2, -, -, k2, -⟩ := hk2 i hi1' hq1
        have e2 : M'.blocks[i] = b2 := by
          rw [Array.getElem?_eq_getElem hi] at hb2
          exact Option.some.inj hb2
        rw [e2] at hl ⊢
        rw [k2]
        exact hn1 i hi1' hc (by rw [← l2]; exact hl)

/-- The function's end: its locals are dead. -/
theorem GrownBut.pop (h : GrownBut m n M p q rs) (hsz : M'.blocks.size = M.blocks.size)
    (hget : ∀ i : Nat, M'.blocks[i]? =
      if m.blocks.size ≤ i ∧ i < m.blocks.size + n then (M.blocks[i]?).map kill
      else M.blocks[i]?) : TaGrownIn m M' p q rs := by
  obtain ⟨h1, hq, h2, h3⟩ := h
  refine ⟨by omega, fun i hi hqi => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', rest⟩ := h2 i hi hqi
    exact ⟨blk', by rw [hget, if_neg (by omega)]; exact hb', rest⟩
  · have hg := hget i
    have hiM : i < M.blocks.size := by omega
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiM] at hg
    by_cases hloc : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [if_pos hloc] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      rw [hg] at hl
      cases hl
    · rw [if_neg hloc] at hg
      have e := Option.some.inj hg
      rw [e] at hl ⊢
      refine h3 i hiM ?_ hl
      rcases hc with hc | hc
      · exact .inl (by omega)
      · exact .inr hc

end

/-! ## The `struct bstr` of the buffer, by its block -/

/-- The 16 bytes at `p` are a `struct bstr` the C side may read and write,
whose `start` is `q` and whose `len` is `len`: `TaBstr` without what it
says of the buffer. -/
def TaHead (m : Mem) (p q : Ptr) (len : Nat) : Prop :=
  ∃ b o blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧ 0 ≤ o ∧
    o + 16 ≤ blk.data.size ∧ blk.readonly = false ∧ o.toNat % 8 = 0 ∧ blk.align % 8 = 0 ∧
    CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = .ok q ∧
    CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 len)

section
variable {m m' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} {len : Nat}

theorem TaBstr.head (h : TaBstr m p q v) : TaHead m p q v.length := by
  obtain ⟨b, o, blk, hp, hb, -, hl, h0, hn, hro, hal, hbal, hd0, hd8, -, -⟩ := h.elim
  exact ⟨b, o, blk, hp, hb, hl, h0, hn, hro, hal, hbal, hd0, hd8⟩

theorem TaHead.bstr (h : TaHead m p q v.length) (hq : TaBuf m q v) (ho : OtherBlock p q) :
    TaBstr m p q v := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hn, hro, hal, hbal, hd0, hd8⟩ := h
  refine taBstr_of ?_ (by rw [blockOf_eq hb]; exact hd0) (by rw [blockOf_eq hb]; exact hd8) hq ho
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, by omega, fun _ => hro, Or.inr ⟨hal, hbal⟩⟩

theorem TaHead.at (h : TaHead m p q len)
    (hf : ∀ b o, p = .obj b o → m'.blocks[b]? = m.blocks[b]?) : TaHead m' p q len := by
  obtain ⟨b, o, blk, rfl, hb, rest⟩ := h
  exact ⟨b, o, blk, rfl, (hf b o rfl).trans hb, rest⟩

theorem TaHead.lt (h : TaHead m p q len) : ∀ b o, p = .obj b o → b < m.blocks.size := by
  obtain ⟨b, o, blk, rfl, hb, -⟩ := h
  intro b' o' he
  cases he
  exact (Array.getElem?_eq_some_iff.mp hb).1

end

/-! ## The world -/

/-- The view `a` points into none of the blocks of `p`, `q` and
`.obj rb ro`, and into the block the `struct bstr` at `.obj rb ro` pointed
into in `m`. -/
def Clear (m : Mem) (p q : Ptr) (rb : Nat) (ro : Int) (a : Agg) : Prop :=
  OtherView p a ∧ OtherView q a ∧ OtherView (.obj rb ro) a ∧
    SameBlock [⟨bytesAt m rb ro 16⟩] a

theorem Clear.same {m : Mem} {p q : Ptr} {rb : Nat} {ro : Int} {a a' : Agg}
    (h : Clear m p q rb ro a) (hs : SameBlock [a] a') : Clear m p q rb ro a' :=
  ⟨OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.1) hs,
    OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.2.1) hs,
    OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.2.2.1) hs, by
    obtain ⟨x, hx, b, o, o', h1, h2⟩ := h.2.2.2
    obtain ⟨y, hy, b1, o1, o1', h3, h4⟩ := hs
    obtain rfl := List.mem_singleton.mp hy
    cases h2.symm.trans h3
    exact ⟨x, hx, b, o, o1', h1, h4⟩⟩

/-- The `struct bstr` at `p` points into the same block in `m'` as in
`m`: what a caller that hands a callee a `struct bstr` to move needs, to
know where the bytes are after the call. -/
def SlotSame (m m' : Mem) (p : Ptr) : Prop :=
  ∀ b o, p = .obj b o → SameBlock [⟨bytesAt m b o 16⟩] ⟨bytesAt m' b o 16⟩

/-- The world of a function called at `m`, with `n` locals, that grows the
buffer of the `struct bstr` at `p`, which was `q` at the call, and moves the
`struct bstr` at `.obj rb ro`. The caller's blocks are those of `mb` now;
the buffer is `q'`, of the bytes `v`, and the `struct bstr` at `.obj rb ro`
is a view of `s`. -/
structure Regrow (m : Mem) (k0 n : Nat) (p q : Ptr) (rb : Nat) (ro : Int) (mb : Mem) (q' : Ptr)
    (v : List Aeneas.Std.U8) (s : Aeneas.Std.Slice Aeneas.Std.U8) (M : Mem) : Prop where
  bsize : mb.blocks.size = m.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?
  grown : GrownBut m n M p q [(.obj rb ro, 16)]
  head : TaHead mb p q' v.length
  buf : TaBuf M q' v
  other : OtherBlock p q'
  fits : TaFits M q' v.length
  fresh : TaFresh m q q'
  ends : TaEnd m q k0 → TaEnd M q' v.length
  away : ∀ b, parentOf q' = some b → b < m.blocks.size ∨ m.blocks.size + n ≤ b
  apart : ApartAt p 16 (.obj rb ro) 16 ∧ OtherBlock q (.obj rb ro)
  code : ∃ a, AccessOk mb rb ro 16 8 true ∧ bytesAt mb rb ro 16 = a.bytes ∧ IsBstr mb a s ∧
    Clear m p q rb ro a

section
variable {m M M' mb : Mem} {n j k0 : Nat} {p q q' : Ptr} {rb : Nat} {ro : Int}
  {v : List Aeneas.Std.U8} {s : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot}

theorem Regrow.rb_lt (h : Regrow m k0 n p q rb ro mb q' v s M) : rb < m.blocks.size := by
  obtain ⟨a, hacc, -⟩ := h.code
  rw [← h.bsize]
  exact accessOk_lt hacc

/-- The buffer is in another block than the `struct bstr` the function
moves. -/
theorem Regrow.rb_ne (h : Regrow m k0 n p q rb ro mb q' v s M) : parentOf q' ≠ some rb := by
  intro he
  have hlt := h.rb_lt
  rcases h.fresh with rfl | hf
  · cases q' with
    | obj b o => cases he; exact h.apart.2 _ _ _ _ rfl rfl rfl
    | null => cases he
    | fn _ => cases he
    | addr _ => cases he
  · cases q' with
    | obj b o => cases he; have := hf _ o rfl; omega
    | null => cases he
    | fn _ => cases he
    | addr _ => cases he

/-- The `struct bstr` of the buffer, in the memory now. -/
theorem Regrow.taBstr (h : Regrow m k0 n p q rb ro mb q' v s M) : TaBstr M p q' v :=
  (h.head.at fun b o hp => h.old b (by rw [← h.bsize]; exact h.head.lt b o hp)).bstr h.buf h.other

theorem Regrow.modify (h : Regrow m k0 n p q rb ro mb q' v s M) (hj : j < n) (f : Block → Block) :
    Regrow m k0 n p q rb ro mb q' v s { M with blocks := M.blocks.modify (m.blocks.size + j) f } :=
        by
  have hq : ∀ b, parentOf q' = some b →
      (M.blocks.modify (m.blocks.size + j) f)[b]? = M.blocks[b]? := fun b hb => by
    have := h.away b hb
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
  refine ⟨h.bsize, fun i hi => ?_, ?_, h.head, taBuf_at hq h.buf, h.other, taFits_at hq h.fits,
    h.fresh, fun he => taEnd_at hq (h.ends he), h.away, h.apart, h.code⟩
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact h.old i hi
  · refine h.grown.step (by simp only [Array.size_modify]; exact Nat.le_refl _)
      (fun i hi => .inl ?_) (fun i hi => .inl ?_)
    · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]

theorem Regrow.call (h : Regrow m k0 n p q rb ro mb q' v s M) (hU : Unchanged M M') :
    Regrow m k0 n p q rb ro mb q' v s M' := by
  have ho := sameOld_of_unchanged hU
  have hsz := h.grown.1
  refine ⟨h.bsize, fun i hi => (ho i (by omega)).trans (h.old i hi), ?_, h.head,
    taBuf_same ho h.buf, h.other, taFits_same ho h.buf h.fits, h.fresh,
    fun he => taEnd_same ho h.buf (h.ends he), h.away, h.apart, h.code⟩
  refine h.grown.step hU.1 (fun i hi => .inl (ho i (by omega))) (fun i hi => ?_)
  by_cases hlt : i < M.blocks.size
  · exact .inl (ho i hlt)
  · refine .inr fun blk hb => ?_
    obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i hlt' (by omega)

instance : Quiet (Regrow m k0 n p q rb ro mb q' v s) mb :=
  ⟨fun h => by have := h.grown.1; have := h.bsize; omega,
    fun h i hi => h.old i (by rw [← h.bsize]; exact hi), fun h hU => h.call hU⟩

/-! ### The start -/

/-- The state of such a function once its locals are made. -/
theorem St.regrow (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hb : TaBstr m p q v) (hf : TaFits m q v.length) (hc : BstrIn m (.obj rb ro) s)
    (ha : TaApartRef m p q (.obj rb ro)) :
    St (Regrow m v.length n p q rb ro m q v s) m.blocks.size fr M := by
  have hW := hS.world
  have ho : SameOld m M := hW.old
  have hq := taOwned_of_taBuf hb.2.2.2.1
  refine ⟨⟨rfl, hW.old, ⟨hW.size, fun i hi => (hq i hi).1, fun i hi _ => ?_, fun i hi hc hl => ?_⟩,
    hb.head, taBuf_same ho hb.2.2.2.1, hb.2.2.2.2, taFits_same ho hb.2.2.2.1 hf, taFresh_self m q,
    fun he => taEnd_same ho hb.2.2.2.1 he,
    fun b hb' => .inl (hq b hb').1, ⟨ha.1, ha.2.1⟩, ?_⟩, hS.slots,
    fun M' j f hj _ hW' => hW'.modify (by omega) f⟩
  · exact ⟨m.blocks[i], (hW.old i hi).trans (Array.getElem?_eq_getElem hi), rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ => rfl, .inl rfl⟩
  · rcases hc with hc | hc
    · have := hW.past i _ hc (Array.getElem?_eq_getElem hi)
      rw [this] at hl
      cases hl
    · have hlt := (hq i hc).1
      have e : M.blocks[i]? = some m.blocks[i] :=
        (hW.old i hlt).trans (Array.getElem?_eq_getElem hlt)
      rw [Array.getElem?_eq_getElem hi] at e
      have e' := Option.some.inj e
      rw [e'] at hl ⊢
      exact (hq i hc).2 _ (Array.getElem?_eq_getElem hlt) hl
  · obtain ⟨b, o, a, hp, hacc, hby, hv, hov⟩ := hc
    cases hp
    have h3 := ha.2.2 _ _ rfl
    rw [hby] at h3
    refine ⟨a, hacc, hby, hv, h3.1, h3.2, hov, ?_⟩
    rw [hby]
    obtain ⟨-, pv, hpv, -, hr⟩ := hv
    obtain ⟨vb, vo, rfl⟩ := region_obj hr
    exact sameBlock_mk (List.mem_singleton_self _) hpv hpv

/-! ### A callee that grows the buffer -/

/-- A block that is none of those of the `struct bstr`, of the buffer and of
the regions `rs`, after the buffer grew: as it was, but for its parent,
which changes only where it was the buffer or a block of no caller. -/
theorem TaGrownIn.apartBlock {b : Nat} {o : Int} {rs : List (Ptr × Nat)}
    (h : TaGrownIn M M' (.obj b o) q rs) {i : Nat} (hi : i < M.blocks.size)
    (hq : parentOf q ≠ some i) (hb : i ≠ b) (hr : ∀ r ∈ rs, parentOf r.1 ≠ some i) :
    ∃ par, M'.blocks[i]? = some { M.blocks[i] with parent := par } ∧
      (M.blocks[i].parent = none → par = none) := by
  obtain ⟨blk', hb', l, r, a, kd, d, -, x, pp⟩ := h.2.1 i hi hq
  refine ⟨blk'.parent, ?_, fun hn => ?_⟩
  · rw [hb']
    congr 1
    refine block_ext l r a kd d (Array.ext_getElem? fun c => x c (Or.inl hb) fun r hrs => ?_) rfl
    have h1 := hr r hrs
    cases hr1 : r.1 with
    | obj b' o' => rw [hr1] at h1; exact Or.inl fun he => h1 (by rw [he]; rfl)
    | _ => trivial
  · rw [hn] at pp
    rcases pp with h | ⟨h1, h2, -⟩ | ⟨j, h, -⟩
    · exact h
    · rw [← h2] at h1; cases h1
    · cases h

/-- The buffer now, where it is in a block of the caller's: the one the
function was given. -/
theorem Regrow.buf_old (hW : Regrow m k0 n p q rb ro mb q' v s M) {i : Nat}
    (hi : i < m.blocks.size) (he : parentOf q' = some i) : parentOf q = some i := by
  rcases hW.fresh with rfl | hf
  · exact he
  · cases q' with
    | obj b o => cases he; have := hf _ o rfl; omega
    | null => cases he
    | fn _ => cases he
    | addr _ => cases he

/-- A view of the caller's memory that is clear of the `struct bstr` of the
buffer, of the buffer and of the regions `rs`, after the buffer grew. -/
theorem Regrow.view_grown {rs : List (Ptr × Nat)} {a : Agg} {t : Aeneas.Std.Slice Aeneas.Std.U8}
    (hW : Regrow m k0 n p q rb ro mb q' v s M) (hG : TaGrownIn M M' p q' rs) (hv : IsBstr mb a t)
    (hp : OtherView p a) (hq : OtherView q a) (hr : ∀ r ∈ rs, OtherView r.1 a) :
    IsBstr (callerOf m.blocks.size M') a t := by
  obtain ⟨pb, po, pblk, rfl, hpb, -⟩ := id hW.head
  have hsz := hW.grown.1
  obtain ⟨hsz16, pv, hpv, hlen, hreg⟩ := hv
  obtain ⟨vb, vo, blk, rfl, hvb, hlive, hv0, hvsz, hvd⟩ := hreg
  have hvb_lt : vb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hvb).1
  have hne : ∀ {x : Ptr}, OtherView x a → parentOf x ≠ some vb := fun {x} hx he => by
    cases x with
    | obj b o => cases he; exact hx _ o vb vo rfl hpv rfl
    | null => cases he
    | fn _ => cases he
    | addr _ => cases he
  obtain ⟨par, hb2, -⟩ := hG.apartBlock (by omega) (fun he => hne hq (hW.buf_old hvb_lt he))
    (fun he => hp pb po vb vo rfl hpv he.symm) fun r hrs => hne (hr r hrs)
  have hMvb : M.blocks[vb]? = some blk := (hW.old vb hvb_lt).trans hvb
  have e : M.blocks[vb] = blk := by
    rw [Array.getElem?_eq_getElem (by omega)] at hMvb
    exact Option.some.inj hMvb
  rw [e] at hb2
  exact ⟨hsz16, _, hpv, hlen, vb, vo, _, rfl, (callerOf_get hvb_lt).trans hb2, hlive, hv0, hvsz,
    hvd⟩

/-- The `struct bstr` the function moves, after a callee that grew the
buffer and wrote the regions `rs`, all in locals. -/
theorem Regrow.code_grown {rs : List (Ptr × Nat)} (hW : Regrow m k0 n p q rb ro mb q' v s M)
    (hG : TaGrownIn M M' p q' rs)
    (hr : ∀ r ∈ rs, ∀ i, parentOf r.1 = some i → m.blocks.size ≤ i) :
    ∃ a, AccessOk (callerOf m.blocks.size M') rb ro 16 8 true ∧
      bytesAt (callerOf m.blocks.size M') rb ro 16 = a.bytes ∧
      IsBstr (callerOf m.blocks.size M') a s ∧ Clear m p q rb ro a := by
  have hsz := hW.grown.1
  obtain ⟨a, hacc, hby, hv, hcl⟩ := hW.code
  have hrb := hW.rb_lt
  have hrl : ∀ r ∈ rs, ∀ i, i < m.blocks.size → parentOf r.1 ≠ some i := fun r hrs i hi he => by
    have := hr r hrs i he
    omega
  obtain ⟨blk', hb', l, r, al, kd, d, sz, x, -⟩ := hG.2.1 rb (by omega) hW.rb_ne
  have hMrb : M.blocks[rb]? = some M.blocks[rb] := Array.getElem?_eq_getElem (by omega)
  have hmb : mb.blocks[rb]? = some M.blocks[rb] := (hW.old rb hrb).symm.trans hMrb
  have hcb : (callerOf m.blocks.size M').blocks[rb]? = some blk' := (callerOf_get hrb).trans hb'
  unfold AccessOk at hacc
  rw [hmb] at hacc
  obtain ⟨hl, h0, hn16, hro, hal⟩ := hacc
  refine ⟨a, ?_, ?_, hW.view_grown hG hv hcl.1 hcl.2.1 fun r hrs b o vb vo he hp hb => ?_, hcl⟩
  · unfold AccessOk
    rw [hcb]
    exact ⟨l.trans hl, h0, by rw [sz]; exact hn16, fun hw => r.trans (hro hw), by rw [al]; exact hal⟩
  · rw [← hby]
    simp only [bytesAt, blockOf_eq hcb, blockOf_eq hmb]
    refine extract_congr sz fun c hc => x _ ?_ fun r hrs => ?_
    · have h1 := hW.apart.1
      cases p with
      | obj pb po => simp only [ApartAt] at h1 ⊢; omega
      | _ => trivial
    · have h1 := hrl r hrs rb hrb
      cases hr1 : r.1 with
      | obj b' o' => rw [hr1] at h1; exact Or.inl fun he => h1 (by rw [he]; rfl)
      | _ => trivial
  · subst hb
    obtain ⟨-, pv, hpv, -, hreg⟩ := hv
    rw [hpv] at hp
    cases hp
    refine hrl r hrs b ?_ (by rw [he]; rfl)
    rw [← hW.bsize]
    exact region_lt hreg

/-- A local after a callee that grew the buffer and wrote the regions `rs`
in other blocks: it holds what it held. -/
theorem St.slot_grown {rs : List (Ptr × Nat)} {i : Nat} {t : Slot}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hL : Loose fr) (hG : TaGrownIn M M' p q' rs) (hi : fr[i]? = some t)
    (hr : ∀ r ∈ rs, parentOf r.1 ≠ some (m.blocks.size + i)) :
    ∃ blk, M'.blocks[m.blocks.size + i]? = some blk ∧ t blk := by
  have hW := hS.world
  obtain ⟨pb, po, pblk, rfl, hpb, -⟩ := id hW.head
  have hpb_lt : pb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
  have hin : i < n := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨par, hb', -⟩ := hG.apartBlock hlt
    (fun he => by have := hW.away _ he; omega) (by omega) hr
  exact ⟨_, hb', hL t (List.mem_of_getElem? hi) _ par hs⟩

/-- The state after a callee that grew the buffer to `q''`, of the bytes
`w`, and wrote the regions `rs`, which hold no byte of the caller's but
those of the `struct bstr` the function moves: the caller's blocks are
those it left. `hcode` is that `struct bstr` now, and `hsl` the locals. -/
theorem St.regrow_grown {q'' : Ptr} {w : List Aeneas.Std.U8} {rs : List (Ptr × Nat)}
    {fr' : List Slot} {s' : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr'.length = n)
    (hG : TaGrownIn M M' p q' rs)
    (hrs : ∀ i j : Nat, i < m.blocks.size → ApartAt (.obj i j) 1 (.obj rb ro) 16 →
      ∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2)
    (hB : TaBstr M' p q'' w) (hF : TaFits M' q'' w.length)
    (hQ : TaFreshEnd M M' q' v.length q'' w.length)
    (hcode : ∃ a, AccessOk (callerOf m.blocks.size M') rb ro 16 8 true ∧
      bytesAt (callerOf m.blocks.size M') rb ro 16 = a.bytes ∧
      IsBstr (callerOf m.blocks.size M') a s' ∧ Clear m p q rb ro a)
    (hsl : ∀ i t, fr'[i]? = some t →
      ∃ blk, M'.blocks[m.blocks.size + i]? = some blk ∧ t blk) :
    St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') q'' w s') m.blocks.size fr' M' := by
  have hW := hS.world
  have hsz := hW.grown.1
  have hsz' := hG.1
  obtain ⟨pb, po, pblk, rfl, hpb, -⟩ := id hW.head
  have hpb_lt : pb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  refine ⟨⟨callerOf_size (by omega), fun i hi => (callerOf_get hi).symm,
    hW.grown.grow hW.fresh hG fun i j hi h => hrs i j hi (h _ (List.mem_singleton_self _)),
    hB.head.at fun b o hp => by cases hp; exact callerOf_get hpb_lt, hB.2.2.2.1, hB.2.2.2.2, hF,
    taFresh_trans hW.fresh (by omega) hQ.1, fun he => hQ.2 (hW.ends he), fun b hb => ?_, hW.apart,
        hcode⟩, hsl,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩
  rcases hQ.1 with rfl | hQ
  · exact hW.away b hb
  · cases q'' with
    | obj b' o => cases hb; have := hQ _ o rfl; exact .inr (by omega)
    | null => cases hb
    | fn _ => cases hb
    | addr _ => cases hb

/-- The same for a callee that wrote nothing but the buffer. -/
theorem St.regrow_grow {q'' : Ptr} {w : List Aeneas.Std.U8}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hL : Loose fr) (hG : TaGrown M M' p q') (hB : TaBstr M' p q'' w)
    (hF : TaFits M' q'' w.length)
    (hQ : TaFreshEnd M M' q' v.length q'' w.length) :
    St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') q'' w s) m.blocks.size fr M' := by
  have hG' := taGrownIn_of_taGrown [] hG
  exact hS.regrow_grown hn hG' (fun _ _ _ _ _ h => nomatch h) hB hF hQ
    (hS.world.code_grown hG' fun _ h => nomatch h)
    fun i t hi => hS.slot_grown hn hL hG' hi fun _ h => nomatch h

/-- A view of the memory now whose bytes are in the caller's blocks. -/
theorem isBstr_callerOf {a' : Agg} {t : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat}
    (hv : IsBstr M' a' t) (hlt : ∀ b o, Agg.get Ptr a' 0 = .ok (.obj b o) → b < k) :
    IsBstr (callerOf k M') a' t := by
  obtain ⟨h16, pv, hpv, hl, hr⟩ := hv
  obtain ⟨vb, vo, rfl⟩ := region_obj hr
  exact ⟨h16, _, hpv, hl, region_frame_at hr fun _ => callerOf_get (hlt vb vo hpv)⟩

/-- The same for a callee that grew the buffer and moved the `struct bstr`
in the local `j`, a view of the caller's bytes: `a'` is that view now. -/
theorem St.regrow_grow_local {q'' : Ptr} {w : List Aeneas.Std.U8} {a : Agg}
    {t t' : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hL : Loose fr) (hj : fr[j]? = some (aggS a)) (ha : IsBstr mb a t) (hcl : Clear m p q rb ro a)
    (hG : TaGrownIn M M' p q' [(.obj (m.blocks.size + j) 0, 16)])
    (hI : BstrIn M' (.obj (m.blocks.size + j) 0) t')
    (hV : SlotSame M M' (.obj (m.blocks.size + j) 0)) (hB : TaBstr M' p q'' w)
    (hF : TaFits M' q'' w.length)
    (hQ : TaFreshEnd M M' q' v.length q'' w.length) :
    ∃ a', St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') q'' w s) m.blocks.size
        (fr.set j (aggS a')) M' ∧
      IsBstr (callerOf m.blocks.size M') a' t' ∧ Clear m p q rb ro a' := by
  have hW := hS.world
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk, hb, hl, hro, hal, hbs, hbd⟩ := hS.slots _ _ hj
  obtain ⟨_, _, a', he, hacc, hby, hv, -⟩ := hI
  cases he
  have hby0 : bytesAt M (m.blocks.size + j) 0 16 = a.bytes := by
    simp only [bytesAt, blockOf_eq hb]
    rw [← hbd]
    exact extract_all _ _ hbs
  have hsb := hV _ _ rfl
  rw [hby0, hby] at hsb
  have hcl' := hcl.same hsb
  obtain ⟨pb, po, pblk, rfl, hpb, -⟩ := id hW.head
  have hlt : pb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  obtain ⟨blk', hb', l, r, al, -, -, sz, -, -⟩ := hG.2.1 (m.blocks.size + j)
    (Array.getElem?_eq_some_iff.mp hb).1 fun he => by have := hW.away _ he; omega
  have hMj : M.blocks[m.blocks.size + j]'(Array.getElem?_eq_some_iff.mp hb).1 = blk :=
    (Array.getElem?_eq_some_iff.mp hb).2
  rw [hMj] at l r al sz
  have hloc : ∀ r ∈ [((Ptr.obj (m.blocks.size + j) 0 : Ptr), 16)], ∀ i, parentOf r.1 = some i →
      m.blocks.size + j = i := fun r hr i he => by
    cases List.mem_singleton.mp hr
    exact Option.some.inj he
  refine ⟨a', hS.regrow_grown (by rw [List.length_set]; exact hn) hG (fun i c hi _ r hr => ?_) hB hF
    hQ (hW.code_grown hG fun r hr i he => by have := hloc r hr i he; omega) fun i u hi => ?_, ?_,
    hcl'⟩
  · cases List.mem_singleton.mp hr
    exact Or.inl (by omega)
  · rw [List.getElem?_set] at hi
    by_cases hij : j = i
    · subst hij
      rw [if_pos rfl, if_pos hjn] at hi
      cases hi
      refine ⟨blk', hb', l.trans hl, r.trans hro, al.trans hal, sz.trans hbs, ?_⟩
      have e := hby
      simp only [bytesAt, blockOf_eq hb'] at e
      rw [← e]
      exact (extract_all _ _ (sz.trans hbs)).symm
    · rw [if_neg hij] at hi
      exact hS.slot_grown hn hL hG hi fun r hr he => hij (by have := hloc r hr _ he; omega)
  · refine isBstr_callerOf hv fun b o hp => ?_
    obtain ⟨x, hx, b1, o1, o1', h1, h2⟩ := hsb
    obtain rfl := List.mem_singleton.mp hx
    rw [hp] at h2
    cases h2
    obtain ⟨-, pv, hpv, -, hr⟩ := ha
    have hpv' : Agg.get Ptr a 0 = .ok (.obj b o1) := h1
    rw [hpv'] at hpv
    cases hpv
    rw [← hW.bsize]
    exact region_lt hr

/-- The same for a callee that grew the buffer and moved the `struct bstr`
the function moves. -/
theorem St.regrow_grow_moved {q'' : Ptr} {w : List Aeneas.Std.U8}
    {s' : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hL : Loose fr) (hG : TaGrownIn M M' p q' [(.obj rb ro, 16)]) (hI : BstrIn M' (.obj rb ro) s')
    (hV : SlotSame M M' (.obj rb ro)) (hB : TaBstr M' p q'' w) (hF : TaFits M' q'' w.length)
    (hQ : TaFreshEnd M M' q' v.length q'' w.length) :
    St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') q'' w s') m.blocks.size fr M' := by
  have hW := hS.world
  have hrb := hW.rb_lt
  obtain ⟨a, hacc0, hby0, hva, hcl⟩ := hW.code
  obtain ⟨_, _, a', he, hacc, hby, hv, -⟩ := hI
  cases he
  have hsb := hV _ _ rfl
  have hby1 : bytesAt M rb ro 16 = a.bytes := by
    rw [← hby0]
    simp only [bytesAt, blockOf, hW.old rb hrb]
  rw [hby1, hby] at hsb
  refine hS.regrow_grown hn hG (fun i c hi h r hr => ?_) hB hF hQ
    ⟨a', ?_, ?_, isBstr_callerOf hv fun b o hp => ?_, hcl.same hsb⟩ fun i t hi =>
      hS.slot_grown hn hL hG hi fun r hr he => ?_
  · cases List.mem_singleton.mp hr
    exact h
  · unfold AccessOk at hacc ⊢
    rw [callerOf_get hrb]
    exact hacc
  · rw [← hby]
    simp only [bytesAt, blockOf, callerOf_get hrb]
  · obtain ⟨x, hx, b1, o1, o1', h1, h2⟩ := hsb
    obtain rfl := List.mem_singleton.mp hx
    rw [hp] at h2
    cases h2
    obtain ⟨-, pv, hpv, -, hr⟩ := hva
    have hpv' : Agg.get Ptr a 0 = .ok (.obj b o1) := h1
    rw [hpv'] at hpv
    cases hpv
    rw [← hW.bsize]
    exact region_lt hr
  · cases List.mem_singleton.mp hr
    have : rb = m.blocks.size + i := Option.some.inj he
    omega

/-- The talloc parent of the caller's after a callee that grew the buffer,
where the parent is not the buffer the function was given. -/
theorem St.regrow_parent {rs : List (Ptr × Nat)} {ctx : Ptr}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hG : TaGrownIn M M' p q' rs)
    (h : TallocParent mb ctx) (ho : OtherBlock ctx q) :
    TallocParent (callerOf m.blocks.size M') ctx := by
  have hW := hS.world
  have hsz := hW.grown.1
  rcases h with h | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact .inl h
  · have hlt : b < m.blocks.size := by
      rw [← hW.bsize]
      exact (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨blk', hb', l, -, -, kd, -⟩ := hG.2.1 b (by omega) fun he => by
      have := hW.buf_old hlt he
      cases q with
      | obj b1 o1 => cases this; exact ho _ _ _ o1 rfl rfl rfl
      | null => cases this
      | fn _ => cases this
      | addr _ => cases this
    have e : M.blocks[b]'(by omega) = blk := by
      have h1 := (hW.old b hlt).trans hb
      rw [Array.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    rw [e] at l kd
    exact .inr ⟨b, blk', rfl, (callerOf_get hlt).trans hb', l.trans hl, kd.trans hk⟩

/-- The static objects after a callee that grew the buffer: none is the
`struct bstr` of the buffer, the buffer (a talloc allocation) or in the
regions `rs`, and none has a parent. -/
theorem St.regrow_statics {rs : List (Ptr × Nat)} {init : Achates.M Unit}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hG : TaGrownIn M M' p q' rs)
    (h : StaticsReady init mb) (hk : Keeps init) (hp : NotStatic init p)
    (hr : ∀ r ∈ rs, NotStatic init r.1 ∨ ∃ j o, r.1 = .obj (m.blocks.size + j) o) :
    StaticsReady init (callerOf m.blocks.size M') := by
  have hW := hS.world
  have hsz := hW.grown.1
  obtain ⟨pb, po, pblk, rfl, -⟩ := id hW.head
  obtain ⟨m0, h0, hx⟩ := h
  have hpl := plain_init hk h0
  have hle : m0.blocks.size ≤ m.blocks.size := by
    rw [← hW.bsize]
    exact hx.1
  refine ⟨m0, h0, by rw [callerOf_size (by have := hG.1; omega)]; exact hle, fun i hi => ?_⟩
  have hiM : i < M.blocks.size := by omega
  have e : M.blocks[i] = m0.blocks[i] := by
    have h1 := (hW.old i (by omega)).trans (hx.2 i hi)
    rw [Array.getElem?_eq_getElem hiM] at h1
    exact Option.some.inj h1
  obtain ⟨hk0, hp0⟩ := hpl i hi
  have hq : parentOf q' ≠ some i := fun he => by
    rcases hW.buf with ⟨rfl, -⟩ | ⟨⟨b, blk, rfl, hb, -, hkb, -⟩, -⟩
    · cases he
    · cases he
      rw [Array.getElem?_eq_getElem hiM, e] at hb
      cases hb
      rw [hk0] at hkb
      cases hkb
  have hrs : ∀ r ∈ rs, parentOf r.1 ≠ some i := fun r hrs he => by
    rcases hr r hrs with hn | ⟨j, o, hj⟩
    · cases hr1 : r.1 with
      | obj b o => rw [hr1] at he; cases he; have := hn m0 h0 _ o hr1; omega
      | null => rw [hr1] at he; cases he
      | fn _ => rw [hr1] at he; cases he
      | addr _ => rw [hr1] at he; cases he
    · rw [hj] at he
      have : m.blocks.size + j = i := Option.some.inj he
      omega
  obtain ⟨par, hb', hpar⟩ := hG.apartBlock hiM hq
    (fun he => by have := hp m0 h0 pb po rfl; omega) hrs
  have hpar' := hpar (by rw [e]; exact hp0)
  rw [callerOf_get (by omega), hb', hpar', e, ← hp0]

/-! ### A store into one of the caller's blocks -/

/-- A talloc parent, after other bytes in the block `b`. -/
theorem tallocParent_write {mb mb' : Mem} {b : Nat} {ctx : Ptr}
    (hne : ∀ i, i < mb.blocks.size → i ≠ b → mb'.blocks[i]? = mb.blocks[i]?)
    (hb : ∃ blk d, mb.blocks[b]? = some blk ∧ mb'.blocks[b]? = some { blk with data := d })
    (h : TallocParent mb ctx) : TallocParent mb' ctx := by
  rcases h with h | ⟨i, blk, rfl, hi, hl, hk⟩
  · exact .inl h
  · by_cases he : i = b
    · subst he
      obtain ⟨blk', d, h1, h2⟩ := hb
      cases h1.symm.trans hi
      exact .inr ⟨i, _, rfl, h2, hl, hk⟩
    · exact .inr ⟨i, blk, rfl,
        (hne i (Array.getElem?_eq_some_iff.mp hi).1 he).trans hi, hl, hk⟩

/-- The static objects, after other bytes in the block `b`, which is none of
them. -/
theorem staticsReady_write {mb mb' : Mem} {b : Nat} {o : Int} {init : Achates.M Unit}
    (hsz : mb'.blocks.size = mb.blocks.size)
    (hne : ∀ i, i < mb.blocks.size → i ≠ b → mb'.blocks[i]? = mb.blocks[i]?)
    (h : StaticsReady init mb) (hn : NotStatic init (.obj b o)) : StaticsReady init mb' := by
  obtain ⟨m0, h0, hx⟩ := h
  have hb := hn m0 h0 b o rfl
  refine ⟨m0, h0, by rw [hsz]; exact hx.1, fun i hi => ?_⟩
  rw [hne i (Nat.lt_of_lt_of_le hi hx.1) (by omega)]
  exact hx.2 i hi

/-! ### A store of the `struct bstr` the function moves -/

/-- The state after a store of the view `a'` at `.obj rb ro`; the caller's
talloc parent and the static objects are as they were. -/
theorem St.regrow_store {a' : Agg} {s' : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hsz : a'.bytes.size = 16) (hv : IsBstr mb a' s') (hc : Clear m p q rb ro a') :
    ∃ M', (Mem.storeAgg (.obj rb ro) a' 8).run M = .ok ((), M') ∧
      St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') q' v s') m.blocks.size fr M' ∧
      (∀ x t, IsBstr mb x t → OtherView (.obj rb ro) x →
        IsBstr (callerOf m.blocks.size M') x t) ∧
      (∀ ctx, TallocParent mb ctx → TallocParent (callerOf m.blocks.size M') ctx) ∧
      (∀ init, StaticsReady init mb → NotStatic init (.obj rb ro) →
        StaticsReady init (callerOf m.blocks.size M')) := by
  have hW := hS.world
  have hszM := hW.grown.1
  have hrb := hW.rb_lt
  obtain ⟨a, hacc, hby, hva, hcl⟩ := hW.code
  have hMrb : M.blocks[rb]? = some M.blocks[rb] := Array.getElem?_eq_getElem (by omega)
  have hmb : mb.blocks[rb]? = some M.blocks[rb] := (hW.old rb hrb).symm.trans hMrb
  have haccM : AccessOk M rb ro a'.bytes.size 8 true := by
    rw [hsz]
    unfold AccessOk at hacc ⊢
    rw [hmb] at hacc
    rw [hMrb]
    exact hacc
  unfold AccessOk at hacc
  rw [hmb] at hacc
  obtain ⟨hl, h0, hn16, hro, hal⟩ := hacc
  refine ⟨_, s_storeBytes haccM, ?_⟩
  generalize hM' : ({ M with blocks := M.blocks.modify rb fun blk =>
    { blk with data := write blk.data ro.toNat a'.bytes } } : Mem) = M'
  have hget : ∀ i, M'.blocks[i]? = if rb = i then (M.blocks[i]?).map (fun blk =>
      { blk with data := write blk.data ro.toNat a'.bytes }) else M.blocks[i]? := fun i => by
    subst hM'
    simp only [Array.getElem?_modify]
  have hsize : M'.blocks.size = M.blocks.size := by
    subst hM'
    simp only [Array.size_modify]
  have hne : ∀ i, i ≠ rb → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hget, if_neg (Ne.symm hi)]
  have hrb' : M'.blocks[rb]? = some { M.blocks[rb] with
      data := write M.blocks[rb].data ro.toNat a'.bytes } := by
    rw [hget, if_pos rfl, hMrb]
    rfl
  have hcget : ∀ i, i < m.blocks.size → i ≠ rb →
      (callerOf m.blocks.size M').blocks[i]? = mb.blocks[i]? := fun i hi hir =>
    (callerOf_get hi).trans ((hne i hir).trans (hW.old i hi))
  have hcrb := (callerOf_get (M := M') hrb).trans hrb'
  have hq : ∀ b, parentOf q' = some b → M'.blocks[b]? = M.blocks[b]? := fun b hb =>
    hne b fun he => hW.rb_ne (he ▸ hb)
  have hview : ∀ x t, IsBstr mb x t → OtherView (.obj rb ro) x →
      IsBstr (callerOf m.blocks.size M') x t := fun x t hx ho => by
    obtain ⟨hsz16, pv, hp, hlen, hr⟩ := hx
    obtain ⟨vb, vo, rfl⟩ := region_obj hr
    have hvb_lt : vb < mb.blocks.size := region_lt hr
    exact ⟨hsz16, _, hp, hlen, region_frame_at hr fun _ =>
      hcget vb (by rw [← hW.bsize]; exact hvb_lt) (fun he => ho rb ro vb vo rfl hp he.symm)⟩
  refine ⟨⟨⟨callerOf_size (by omega), fun i hi => (callerOf_get hi).symm, ?_, ?_, taBuf_at hq hW.buf,
    hW.other, taFits_at hq hW.fits, hW.fresh, fun he => taEnd_at hq (hW.ends he), hW.away, hW.apart,
        ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, hview, fun ctx hctx => ?_,
    fun init hst hns => ?_⟩
  · refine hW.grown.step (Nat.le_of_eq hsize.symm) (fun i hi => ?_) (fun i hi => .inl (hne i (by omega)))
    by_cases hir : i = rb
    · subst hir
      refine .inr ⟨_, _, hMrb, hrb', size_write _ _ _, fun j _ hj => ?_⟩
      have h1 := hj _ (List.mem_singleton_self _)
      simp only [ApartAt] at h1
      rw [getElem?_write, if_neg (by rw [hsz]; omega)]
    · exact .inl (hne i hir)
  · obtain ⟨pb, po, blk, rfl, hpb, hpl, hp0, hpn, hpro, hpal, hpbal, hd0, hd8⟩ := hW.head
    have hpb_lt : pb < m.blocks.size := by
      rw [← hW.bsize]
      exact (Array.getElem?_eq_some_iff.mp hpb).1
    by_cases hpr : pb = rb
    · subst hpr
      have e' := Option.some.inj (hmb.symm.trans hpb)
      subst e'
      have h1 := hW.apart.1
      simp only [ApartAt] at h1
      refine ⟨pb, po, _, rfl, hcrb, hpl, hp0, by rw [size_write]; exact hpn, hpro, hpal, hpbal, ?_, ?_⟩
      · rw [extract_write_other _ _ _ _ _ (by rw [hsz]; omega)]
        exact hd0
      · rw [extract_write_other _ _ _ _ _ (by rw [hsz]; omega)]
        exact hd8
    · exact ⟨pb, po, blk, rfl, (hcget pb hpb_lt hpr).trans hpb, hpl, hp0, hpn, hpro, hpal, hpbal,
        hd0, hd8⟩
  · refine ⟨a', ?_, ?_, ?_, hc⟩
    · unfold AccessOk
      rw [hcrb]
      exact ⟨hl, h0, by rw [size_write]; exact hn16, hro, hal⟩
    · simp only [bytesAt, blockOf_eq hcrb]
      exact extract_write_same _ _ _ 16 hsz (by omega)
    · exact hview a' s' hv hc.2.2.1
  · obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
    exact ⟨blk, (hne _ (by omega)).trans hb, hs⟩
  · exact tallocParent_write (fun i hi hir => hcget i (by rw [← hW.bsize]; exact hi) hir)
      ⟨_, _, hmb, hcrb⟩ hctx
  · exact staticsReady_write (by rw [callerOf_size (by omega), hW.bsize])
      (fun i hi hir => hcget i (by rw [← hW.bsize]; exact hi) hir) hst hns

/-! ### The buffer handed on -/

/-- The `struct bstr` of the buffer, read whole. -/
theorem St.head_agg (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) :
    ∃ a, (Mem.loadAgg p 16 8).run M = .ok (a, M) ∧ a.bytes.size = 16 ∧
      Agg.get Ptr a 0 = .ok q' ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 v.length) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hn, -, hal, hbal, hd0, hd8⟩ := hS.world.taBstr.head
  refine ⟨⟨bytesAt M b o 16⟩, ?_, ?_, ?_, ?_⟩
  · rw [run_loadAgg_if, if_pos]
    unfold AccessOk
    rw [hb]
    exact ⟨hl, h0, by omega, nofun, Or.inr ⟨hal, hbal⟩⟩
  · simp only [bytesAt, blockOf_eq hb, Array.size_extract]
    omega
  · have e : (bytesAt M b o 16).extract 0 8 = blk.data.extract o.toNat (o.toNat + 8) := by
      simp only [bytesAt, blockOf_eq hb, Array.extract_extract]
      congr 1; omega
    exact (congrArg (CVal.decode (α := Ptr)) e).trans hd0
  · have e : (bytesAt M b o 16).extract 8 16 =
        blk.data.extract (o + 8).toNat ((o + 8).toNat + 8) := by
      simp only [bytesAt, blockOf_eq hb, Array.extract_extract]
      congr 1 <;> omega
    exact (congrArg (CVal.decode (α := U64)) e).trans hd8

/-- The state after a store of `(bstr){0}` at `p`: the function has no
buffer, and the one it had is as it was. -/
theorem St.regrow_reset {z : Agg} (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M)
    (hn : fr.length = n) (hsz : z.bytes.size = 16) (hz0 : Agg.get Ptr z 0 = .ok .null)
    (hz8 : Agg.get U64 z 8 = .ok 0) :
    ∃ M', (Mem.storeAgg p z 8).run M = .ok ((), M') ∧
      St (Regrow m k0 n p q rb ro (callerOf m.blocks.size M') .null [] s) m.blocks.size fr M' ∧
      TaBuf M' q' v ∧
      (∀ ctx, TallocParent mb ctx → TallocParent (callerOf m.blocks.size M') ctx) ∧
      (∀ init, StaticsReady init mb → NotStatic init p →
        StaticsReady init (callerOf m.blocks.size M')) := by
  have hW := hS.world
  have hszM := hW.grown.1
  obtain ⟨pb, po, blk, rfl, hpb, hpl, hp0, hpn, hpro, hpal, hpbal, -, -⟩ := id hW.head
  have hpb_lt : pb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  have hMpb : M.blocks[pb]? = some blk := (hW.old pb hpb_lt).trans hpb
  have hacc : AccessOk M pb po z.bytes.size 8 true := by
    unfold AccessOk
    rw [hsz, hMpb]
    exact ⟨hpl, hp0, by omega, fun _ => hpro, Or.inr ⟨hpal, hpbal⟩⟩
  refine ⟨_, s_storeBytes hacc, ?_⟩
  generalize hM' : ({ M with blocks := M.blocks.modify pb fun blk =>
    { blk with data := write blk.data po.toNat z.bytes } } : Mem) = M'
  have hget : ∀ i, M'.blocks[i]? = if pb = i then (M.blocks[i]?).map (fun blk =>
      { blk with data := write blk.data po.toNat z.bytes }) else M.blocks[i]? := fun i => by
    subst hM'
    simp only [Array.getElem?_modify]
  have hsize : M'.blocks.size = M.blocks.size := by
    subst hM'
    simp only [Array.size_modify]
  have hne : ∀ i, i ≠ pb → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hget, if_neg (Ne.symm hi)]
  have hpb' : M'.blocks[pb]? = some { blk with data := write blk.data po.toNat z.bytes } := by
    rw [hget, if_pos rfl, hMpb]
    rfl
  have hcget : ∀ i, i < mb.blocks.size → i ≠ pb →
      (callerOf m.blocks.size M').blocks[i]? = mb.blocks[i]? := fun i hi hir => by
    rw [hW.bsize] at hi
    exact (callerOf_get hi).trans ((hne i hir).trans (hW.old i hi))
  have hcpb := (callerOf_get (M := M') hpb_lt).trans hpb'
  have hq : ∀ b, parentOf q' = some b → M'.blocks[b]? = M.blocks[b]? := fun b hb =>
    hne b fun he => by
      cases q' with
      | obj b' o' => cases hb; exact hW.other _ _ _ _ rfl rfl he.symm
      | null => cases hb
      | fn _ => cases hb
      | addr _ => cases hb
  have hz16 : (write blk.data po.toNat z.bytes).extract po.toNat (po.toNat + 16) = z.bytes :=
    extract_write_same _ _ _ 16 hsz (by omega)
  refine ⟨⟨⟨callerOf_size (by omega), fun i hi => (callerOf_get hi).symm, ?_, ?_, .inl ⟨rfl, rfl⟩,
    (fun _ _ _ _ _ h => nomatch h), (fun _ _ h => nomatch h), .inr (fun _ _ h => nomatch h),
    (fun _ => taEnd_null _ _), (fun _ h => nomatch h), hW.apart, ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, taBuf_at hq hW.buf,
    fun ctx => tallocParent_write hcget ⟨_, _, hpb, hcpb⟩,
    fun init => staticsReady_write (by rw [callerOf_size (by omega), hW.bsize]) hcget⟩
  · refine hW.grown.step (Nat.le_of_eq hsize.symm) (fun i hi => ?_) (fun i hi => .inl (hne i (by omega)))
    by_cases hir : i = pb
    · subst hir
      refine .inr ⟨_, _, hMpb, hpb', size_write _ _ _, fun j hj _ => ?_⟩
      simp only [ApartAt] at hj
      rw [getElem?_write, if_neg (by rw [hsz]; omega)]
    · exact .inl (hne i hir)
  · refine ⟨pb, po, _, rfl, hcpb, hpl, hp0, by rw [size_write]; exact hpn, hpro, hpal, hpbal, ?_, ?_⟩
    · have e : (write blk.data po.toNat z.bytes).extract po.toNat (po.toNat + 8) =
          z.bytes.extract 0 8 := by
        refine Eq.trans ?_ (congrArg (fun d => d.extract 0 8) hz16)
        simp only [Array.extract_extract]
        congr 1 <;> omega
      exact (congrArg (CVal.decode (α := Ptr)) e).trans hz0
    · have e : (write blk.data po.toNat z.bytes).extract (po + 8).toNat ((po + 8).toNat + 8) =
          z.bytes.extract 8 16 := by
        refine Eq.trans ?_ (congrArg (fun d => d.extract 8 16) hz16)
        simp only [Array.extract_extract]
        congr 1 <;> omega
      exact (congrArg (CVal.decode (α := U64)) e).trans hz8
  · obtain ⟨a, hacc', hby, hva, hcl⟩ := hW.code
    have hrb := hW.rb_lt
    have h1 := hW.apart.1
    simp only [ApartAt] at h1
    refine ⟨a, ?_, ?_, ?_, hcl⟩
    · by_cases hr : rb = pb
      · subst hr
        unfold AccessOk at hacc' ⊢
        rw [hpb] at hacc'
        rw [hcpb]
        exact ⟨hacc'.1, hacc'.2.1, by rw [size_write]; exact hacc'.2.2.1, hacc'.2.2.2⟩
      · unfold AccessOk at hacc' ⊢
        rw [hcget rb (by rw [hW.bsize]; exact hrb) hr]
        exact hacc'
    · rw [← hby]
      by_cases hr : rb = pb
      · subst hr
        unfold AccessOk at hacc'
        rw [hpb] at hacc'
        simp only [bytesAt, blockOf_eq hpb, blockOf_eq hcpb]
        exact extract_write_other _ _ _ _ _ (by have := hacc'.2.1; rw [hsz]; omega)
      · simp only [bytesAt, blockOf, hcget rb (by rw [hW.bsize]; exact hrb) hr]
    · obtain ⟨h16, pv, hpv, hlen, hr⟩ := hva
      obtain ⟨vb, vo, rfl⟩ := region_obj hr
      exact ⟨h16, _, hpv, hlen, region_frame_at hr fun hlt =>
        hcget vb hlt fun he => hcl.1 pb po vb vo rfl hpv he.symm⟩
  · obtain ⟨blk', hb, hs⟩ := hS.slots i t hi
    exact ⟨blk', (hne _ (by omega)).trans hb, hs⟩

/-! ### Reads of the `struct bstr` the function moves -/

/-- The `struct bstr` at `.obj rb ro`, read whole. -/
theorem St.code_agg (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) :
    ∃ a, (Mem.loadAgg (.obj rb ro) 16 8).run M = .ok (a, M) ∧ a.bytes.size = 16 ∧
      IsBstr mb a s ∧ Clear m p q rb ro a := by
  have hW := hS.world
  obtain ⟨a, hacc, hby, hva, hcl⟩ := hW.code
  have hold := hW.old rb hW.rb_lt
  have haccM : AccessOk M rb ro 16 8 false := by
    unfold AccessOk at hacc ⊢
    rw [hold]
    split at hacc
    · exact ⟨hacc.1, hacc.2.1, hacc.2.2.1, nofun, hacc.2.2.2.2⟩
    · exact hacc.elim
  refine ⟨a, ?_, hva.1, hva, hcl⟩
  rw [run_loadAgg_if, if_pos haccM]
  have : bytesAt M rb ro 16 = a.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, hold]
  rw [this]

/-- The members of the `struct bstr` at `.obj rb ro`: a pointer to the
bytes of `s` in the caller's memory, and their number. -/
theorem St.code_members (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) :
    (Ptr.add (.obj rb ro) 1 8).run M = .ok (.obj rb (ro + 8), M) ∧
    (Mem.load U64 (.obj rb (ro + 8))).run M = .ok (UInt.ofNat 64 s.length, M) ∧
    ∃ b o, (Mem.load Ptr (.obj rb ro)).run M = .ok (.obj b o, M) ∧ Region mb (.obj b o) s.val := by
  have hW := hS.world
  obtain ⟨a, hacc, hby, hva, hcl⟩ := hW.code
  have hold := hW.old rb hW.rb_lt
  obtain ⟨hsz16, pv, hp, hlen, hr⟩ := hva
  obtain ⟨vb, vo, rfl⟩ := region_obj hr
  have hlt : rb < M.blocks.size := by
    have := hW.grown.1
    have := hW.rb_lt
    omega
  have hMrb : M.blocks[rb]? = some M.blocks[rb] := Array.getElem?_eq_getElem hlt
  have hmb : mb.blocks[rb]? = some M.blocks[rb] := hold.symm.trans hMrb
  unfold AccessOk at hacc
  rw [hmb] at hacc
  obtain ⟨hl, h0, hn16, -, hal⟩ := hacc
  have hd : M.blocks[rb].data.extract ro.toNat (ro.toNat + 16) = a.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf_eq hmb]
  have hal' : ro.toNat % 8 = 0 ∧ M.blocks[rb].align % 8 = 0 := by
    rcases hal with hal | hal
    · omega
    · exact hal
  refine ⟨?_, ?_, vb, vo, ?_, hr⟩
  · have := run_add (off := ro) (es := 1) (i := 8) hMrb hl (by omega) (by omega)
    simpa using this
  · refine run_load hMrb hl (by omega) (by change ro + 8 + (8 : Nat) ≤ _; omega)
      (Or.inr ⟨by change (ro + 8).toNat % 8 = 0; omega, hal'.2⟩) ?_
    have e : M.blocks[rb].data.extract (ro + 8).toNat ((ro + 8).toNat + 8) =
        a.bytes.extract 8 16 := by
      rw [← hd, Array.extract_extract]
      congr 1 <;> omega
    exact (congrArg (CVal.decode (α := U64)) e).trans hlen
  · refine run_load hMrb hl h0 (by change ro + (8 : Nat) ≤ _; omega)
      (Or.inr ⟨hal'.1, hal'.2⟩) ?_
    have e : M.blocks[rb].data.extract ro.toNat (ro.toNat + 8) = a.bytes.extract 0 8 := by
      rw [← hd, Array.extract_extract]
      congr 1 <;> omega
    exact (congrArg (CVal.decode (α := Ptr)) e).trans hp

/-! ### The end -/

/-- The end of the function's body, for `Sim.body`: its locals end, and
what is left is what its theorem says of the caller's memory. -/
theorem St.left_regrow {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', TaGrownIn m M' p q [(.obj rb ro, 16)] → BstrIn M' (.obj rb ro) s →
      SlotSame m M' (.obj rb ro) → TaBstr M' p q' v → TaFits M' q' v.length →
      TaFreshEnd m M' q k0 q' v.length → R a M' y) :
    Left ps R a M r := by
  subst hps
  have hW := hS.world
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hold : ∀ i, i < mb.blocks.size → M'.blocks[i]? = mb.blocks[i]? := fun i hi => by
    rw [hget, if_neg (by have := hW.bsize; omega)]
    exact hW.old i (by rw [← hW.bsize]; exact hi)
  have hq : ∀ b, parentOf q' = some b → M'.blocks[b]? = M.blocks[b]? := fun b hb => by
    have := hW.away b hb
    rw [hget, if_neg (by omega)]
  obtain ⟨a0, hacc, hby, hva, hcl⟩ := hW.code
  refine ⟨y, hr, M', hrun, h M' (hW.grown.pop hsz hget) ?_ ?_ ?_ (taFits_at hq hW.fits)
    ⟨hW.fresh, fun he => taEnd_at hq (hW.ends he)⟩⟩
  · exact BstrIn.frame ⟨rb, ro, a0, rfl, hacc, hby, hva, hcl.2.2.1⟩ hold
  · intro b o he
    cases he
    have e : bytesAt M' rb ro 16 = a0.bytes := by
      rw [← hby]
      simp only [bytesAt, blockOf, hold rb (by rw [hW.bsize]; exact hW.rb_lt)]
    rw [e]
    exact hcl.2.2.2
  · exact (hW.head.at fun b o hp => hold b (hW.head.lt b o hp)).bstr (taBuf_at hq hW.buf) hW.other

end

/-! ## A local of one byte, as a view -/

/-- A local `char` that holds `c`, as the one byte `u` of the same bits: the
view C makes of it with `(bstr){&c, 1}`. -/
theorem St.byte_view {W : Mem → Prop} {k j : Nat} {fr : List Slot} {M : Mem} {c : I8}
    {u : Aeneas.Std.U8} (hS : St W k fr M) (hj : fr[j]? = some (valS I8 (some c)))
    (hu : u.bv = c.bv) : Region M (.obj (k + j) 0) [u] := by
  obtain ⟨blk, hb, hl, -, -, hsz, hd⟩ := hS.slots _ _ hj
  have hsz1 : blk.data.size = 1 := hsz
  have hdec := hd c rfl
  refine ⟨_, _, blk, rfl, hb, hl, Int.le_refl _, by rw [hsz1]; rfl, fun i hi => ?_⟩
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  obtain ⟨x, hx⟩ : ∃ x, blk.data = #[x] :=
    ⟨blk.data[0], Array.ext (by simp [hsz1]) fun i h1 _ => by
      have : i = 0 := by omega
      subst this
      rfl⟩
  rw [hx] at hdec ⊢
  cases x with
  | byte b =>
    have h1 : CVal.decode (α := I8) #[MByte.byte b] = .ok ⟨BitVec.ofNat 8 b.toNat⟩ := by
      change (do pure (⟨BitVec.ofNat 8 (← leNat #[MByte.byte b])⟩ : I8) : Except Err I8) = _
      rw [Loop.leNat_one]
      rfl
    rw [h1] at hdec
    have hc : c.bv = BitVec.ofNat 8 b.toNat := by
      cases hdec
      rfl
    have hb8 : b = UInt8.ofBitVec u.bv := by
      rw [hu, hc]
      cases b
      simp
    subst hb8
    rfl
  | undef =>
    exfalso
    simp [CVal.decode, leNat, Array.foldrM, Array.foldrM.fold, pure, Except.pure, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at hdec
  | frag _ _ =>
    exfalso
    simp [CVal.decode, leNat, Array.foldrM, Array.foldrM.fold, pure, Except.pure, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at hdec
  | va _ _ =>
    exfalso
    simp [CVal.decode, leNat, Array.foldrM, Array.foldrM.fold, pure, Except.pure, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at hdec

end Equiv
