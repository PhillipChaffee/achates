import Equiv.SimGrow
import Equiv.Outs

/-!
# A function that grows its caller's talloc buffer and moves its caller's `bstr`

`mp_parse_escape (talloc_ctx, dst, code)` appends to the buffer of the
`struct bstr` at `dst` and stores a shorter view at `code`. Both are its
caller's, so the caller's blocks are not as they were at the call, which
is what every other world of `Equiv/SimFrame.lean` says (`Quiet`).

`Regrow m n p q rb ro mb q' v s` is the world of such a function. `m` is
the memory at the call, `p` the `struct bstr` whose buffer was `q`, and
`.obj rb ro` the `struct bstr` it moves. The caller's blocks are those of
`mb` now, so the world is `Quiet` at `mb`, and every rule for a view of the
caller's bytes and every callee that leaves its caller's memory as it is
applies as it stands. A step that writes the caller's memory gives a world
at a new `mb`, the caller's blocks after it (`callerOf`):

* `St.regrow_grow`: a callee grew the buffer (`TaGrown`);
* `St.regrow_store`: a `struct bstr` stored at `.obj rb ro`.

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
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q) ∨
      ∃ j, m.blocks[i].parent = some j ∧ m.blocks.size ≤ j)) ∧
  (∀ i (h : i < M.blocks.size), (m.blocks.size + n ≤ i ∨ parentOf q = some i) →
    M.blocks[i].live = true → M.blocks[i].kind = .talloc)

section
variable {m M M' : Mem} {n : Nat} {p q : Ptr} {rs : List (Ptr × Nat)}

/-- A step that leaves each of the caller's blocks as it was, or with other
bytes in the regions `rs`, and each block past the locals as it was or
dead. -/
theorem GrownBut.step (h : GrownBut m n M p q rs) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hold : ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]? ∨
      ∃ blk d, M.blocks[i]? = some blk ∧ M'.blocks[i]? = some { blk with data := d } ∧
        d.size = blk.data.size ∧
        ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → d[j]? = blk.data[j]?)
    (hnew : ∀ i, m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? ∨
      ∀ blk, M'.blocks[i]? = some blk → blk.live = false) : GrownBut m n M' p q rs := by
  obtain ⟨h1, hq, h2, h3⟩ := h
  refine ⟨Nat.le_trans h1 hsz, hq, fun i hi hqi => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', l, r, a, kd, d, s, x, pp⟩ := h2 i hi hqi
    rcases hold i hi with e | ⟨blk, dd, hb, hb2, hs, hx⟩
    · exact ⟨blk', e.trans hb', l, r, a, kd, d, s, x, pp⟩
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      exact ⟨_, hb2, l, r, a, kd, d, hs.trans s, fun j hj hr => (hx j hr).trans (x j hj hr), pp⟩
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

/-- A callee grew the buffer, which is `q1` by now. -/
theorem GrownBut.grow {q1 : Ptr} (h : GrownBut m n M p q rs) (hf : TaFresh m q q1)
    (h2 : TaGrown M M' p q1) : GrownBut m n M' p q rs := by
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
      s2.trans s1, fun j hj hr => (x2 j hj).trans (x1 j hj hr), ?_⟩
    rcases p1 with p1 | p1 | p1
    · rcases p2 with p2 | ⟨hsm, p2⟩ | ⟨j, p2, hj⟩
      · exact .inl (p2.trans p1)
      · cases hq1' : parentOf q1 with
        | none => rw [hq1'] at hsm; cases hsm
        | some j =>
          rw [hq1'] at p2
          rcases hfr j hq1' with h | h
          · exact .inr (.inl ⟨by rw [h]; rfl, by rw [← p1, p2, h]⟩)
          · exact .inr (.inr ⟨j, by rw [← p1, p2], h⟩)
      · exact .inr (.inr ⟨j, by rw [← p1, p2], by omega⟩)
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

/-- The view `a` points into none of the blocks of `p`, `q` and `r`. -/
def Clear (p q r : Ptr) (a : Agg) : Prop := OtherView p a ∧ OtherView q a ∧ OtherView r a

theorem Clear.same {p q r : Ptr} {a a' : Agg} (h : Clear p q r a) (hs : SameBlock [a] a') :
    Clear p q r a' :=
  ⟨OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.1) hs,
    OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.2.1) hs,
    OtherView.same (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact h.2.2) hs⟩

/-- The world of a function called at `m`, with `n` locals, that grows the
buffer of the `struct bstr` at `p`, which was `q` at the call, and moves the
`struct bstr` at `.obj rb ro`. The caller's blocks are those of `mb` now;
the buffer is `q'`, of the bytes `v`, and the `struct bstr` at `.obj rb ro`
is a view of `s`. -/
structure Regrow (m : Mem) (n : Nat) (p q : Ptr) (rb : Nat) (ro : Int) (mb : Mem) (q' : Ptr)
    (v : List Aeneas.Std.U8) (s : Aeneas.Std.Slice Aeneas.Std.U8) (M : Mem) : Prop where
  bsize : mb.blocks.size = m.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?
  grown : GrownBut m n M p q [(.obj rb ro, 16)]
  head : TaHead mb p q' v.length
  buf : TaBuf M q' v
  other : OtherBlock p q'
  fits : TaFits M q' v.length
  fresh : TaFresh m q q'
  away : ∀ b, parentOf q' = some b → b < m.blocks.size ∨ m.blocks.size + n ≤ b
  apart : ApartAt p 16 (.obj rb ro) 16 ∧ OtherBlock q (.obj rb ro)
  code : ∃ a, AccessOk mb rb ro 16 8 true ∧ bytesAt mb rb ro 16 = a.bytes ∧ IsBstr mb a s ∧
    Clear p q (.obj rb ro) a

section
variable {m M M' mb : Mem} {n j : Nat} {p q q' : Ptr} {rb : Nat} {ro : Int}
  {v : List Aeneas.Std.U8} {s : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot}

theorem Regrow.rb_lt (h : Regrow m n p q rb ro mb q' v s M) : rb < m.blocks.size := by
  obtain ⟨a, hacc, -⟩ := h.code
  rw [← h.bsize]
  exact accessOk_lt hacc

/-- The buffer is in another block than the `struct bstr` the function
moves. -/
theorem Regrow.rb_ne (h : Regrow m n p q rb ro mb q' v s M) : parentOf q' ≠ some rb := by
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
theorem Regrow.taBstr (h : Regrow m n p q rb ro mb q' v s M) : TaBstr M p q' v :=
  (h.head.at fun b o hp => h.old b (by rw [← h.bsize]; exact h.head.lt b o hp)).bstr h.buf h.other

theorem Regrow.modify (h : Regrow m n p q rb ro mb q' v s M) (hj : j < n) (f : Block → Block) :
    Regrow m n p q rb ro mb q' v s { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hq : ∀ b, parentOf q' = some b →
      (M.blocks.modify (m.blocks.size + j) f)[b]? = M.blocks[b]? := fun b hb => by
    have := h.away b hb
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
  refine ⟨h.bsize, fun i hi => ?_, ?_, h.head, taBuf_at hq h.buf, h.other, taFits_at hq h.fits,
    h.fresh, h.away, h.apart, h.code⟩
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact h.old i hi
  · refine h.grown.step (by simp only [Array.size_modify]; exact Nat.le_refl _)
      (fun i hi => .inl ?_) (fun i hi => .inl ?_)
    · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]

theorem Regrow.call (h : Regrow m n p q rb ro mb q' v s M) (hU : Unchanged M M') :
    Regrow m n p q rb ro mb q' v s M' := by
  have ho := sameOld_of_unchanged hU
  have hsz := h.grown.1
  refine ⟨h.bsize, fun i hi => (ho i (by omega)).trans (h.old i hi), ?_, h.head,
    taBuf_same ho h.buf, h.other, taFits_same ho h.buf h.fits, h.fresh, h.away, h.apart, h.code⟩
  refine h.grown.step hU.1 (fun i hi => .inl (ho i (by omega))) (fun i hi => ?_)
  by_cases hlt : i < M.blocks.size
  · exact .inl (ho i hlt)
  · refine .inr fun blk hb => ?_
    obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i hlt' (by omega)

instance : Quiet (Regrow m n p q rb ro mb q' v s) mb :=
  ⟨fun h => by have := h.grown.1; have := h.bsize; omega,
    fun h i hi => h.old i (by rw [← h.bsize]; exact hi), fun h hU => h.call hU⟩

/-! ### The start -/

/-- The state of such a function once its locals are made. -/
theorem St.regrow (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hb : TaBstr m p q v) (hf : TaFits m q v.length) (hc : BstrIn m (.obj rb ro) s)
    (ha : TaApartRef m p q (.obj rb ro)) :
    St (Regrow m n p q rb ro m q v s) m.blocks.size fr M := by
  have hW := hS.world
  have ho : SameOld m M := hW.old
  have hq := taOwned_of_taBuf hb.2.2.2.1
  refine ⟨⟨rfl, hW.old, ⟨hW.size, fun i hi => (hq i hi).1, fun i hi _ => ?_, fun i hi hc hl => ?_⟩,
    hb.head, taBuf_same ho hb.2.2.2.1, hb.2.2.2.2, taFits_same ho hb.2.2.2.1 hf, taFresh_self m q,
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
    exact ⟨a, hacc, hby, hv, h3.1, h3.2, hov⟩

/-! ### A callee that grows the buffer -/

/-- A block in another block than the `struct bstr` and than the buffer,
after the buffer grew: as it was, but for its parent. -/
theorem TaGrown.apartBlock {b : Nat} {o : Int} (h : TaGrown M M' (.obj b o) q) {i : Nat}
    (hi : i < M.blocks.size) (hq : parentOf q ≠ some i) (hb : i ≠ b) :
    ∃ par, M'.blocks[i]? = some { M.blocks[i] with parent := par } := by
  obtain ⟨blk', hb', l, r, a, kd, d, -, x, -⟩ := h.2.1 i hi hq
  refine ⟨blk'.parent, ?_⟩
  rw [hb']
  congr 1
  exact block_ext l r a kd d (Array.ext_getElem? fun c => x c (Or.inl hb)) rfl

/-- The state after a callee that grew the buffer to `q''`, of the bytes
`w`: the caller's blocks are those it left. -/
theorem St.regrow_grow {q'' : Ptr} {w : List Aeneas.Std.U8}
    (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hL : Loose fr) (hG : TaGrown M M' p q') (hB : TaBstr M' p q'' w)
    (hF : TaFits M' q'' w.length) (hQ : TaFresh M q' q'') :
    St (Regrow m n p q rb ro (callerOf m.blocks.size M') q'' w s) m.blocks.size fr M' := by
  have hW := hS.world
  have hsz := hW.grown.1
  have hsz' := hG.1
  obtain ⟨pb, po, pblk, rfl, hpb, -⟩ := id hW.head
  have hpb_lt : pb < m.blocks.size := by
    rw [← hW.bsize]
    exact (Array.getElem?_eq_some_iff.mp hpb).1
  -- the buffer before is none of the blocks below
  have hfresh : ∀ i, i < m.blocks.size → parentOf q' = some i → parentOf q = some i := by
    intro i hi he
    rcases hW.fresh with rfl | hf
    · exact he
    · cases q' with
      | obj b o => cases he; have := hf _ o rfl; omega
      | null => cases he
      | fn _ => cases he
      | addr _ => cases he
  refine ⟨⟨callerOf_size (by omega), fun i hi => (callerOf_get hi).symm, hW.grown.grow hW.fresh hG,
    hB.head.at fun b o hp => by cases hp; exact callerOf_get hpb_lt, hB.2.2.2.1, hB.2.2.2.2, hF,
    taFresh_trans hW.fresh (by omega) hQ, fun b hb => ?_, hW.apart, ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩
  · rcases hQ with rfl | hQ
    · exact hW.away b hb
    · cases q'' with
      | obj b' o => cases hb; have := hQ _ o rfl; exact .inr (by omega)
      | null => cases hb
      | fn _ => cases hb
      | addr _ => cases hb
  · obtain ⟨a, hacc, hby, hv, hcl⟩ := hW.code
    have hrb := hW.rb_lt
    obtain ⟨blk', hb', l, r, al, kd, d, sz, x, -⟩ := hG.2.1 rb (by omega) hW.rb_ne
    have hMrb : M.blocks[rb]? = some M.blocks[rb] := Array.getElem?_eq_getElem (by omega)
    have hmb : mb.blocks[rb]? = some M.blocks[rb] := (hW.old rb hrb).symm.trans hMrb
    have hacc0 := hacc
    unfold AccessOk at hacc
    rw [hmb] at hacc
    obtain ⟨hl, h0, hn16, hro, hal⟩ := hacc
    have hcb : (callerOf m.blocks.size M').blocks[rb]? = some blk' := (callerOf_get hrb).trans hb'
    refine ⟨a, ?_, ?_, ?_, hcl⟩
    · unfold AccessOk
      rw [hcb]
      exact ⟨l.trans hl, h0, by rw [sz]; exact hn16, fun hw => r.trans (hro hw), by rw [al]; exact hal⟩
    · rw [← hby]
      simp only [bytesAt, blockOf_eq hcb, blockOf_eq hmb]
      refine extract_congr sz fun c hc => x _ ?_
      have h1 := hW.apart.1
      simp only [ApartAt] at h1 ⊢
      omega
    · obtain ⟨hsz16, pv, hp, hlen, hr⟩ := hv
      obtain ⟨vb, vo, blk, rfl, hvb, hlive, hv0, hvsz, hvd⟩ := hr
      have hvb_lt : vb < m.blocks.size := by
        rw [← hW.bsize]
        exact (Array.getElem?_eq_some_iff.mp hvb).1
      have hne : parentOf q' ≠ some vb := by
        intro he
        have hqv := hfresh vb hvb_lt he
        cases q with
        | obj b o => cases hqv; exact hcl.2.1 _ o vb vo rfl hp rfl
        | null => cases hqv
        | fn _ => cases hqv
        | addr _ => cases hqv
      obtain ⟨par, hb2⟩ := hG.apartBlock (by omega) hne (fun he => hcl.1 pb po vb vo rfl hp he.symm)
      have hMvb : M.blocks[vb]? = some blk := (hW.old vb hvb_lt).trans hvb
      have e : M.blocks[vb] = blk := by
        rw [Array.getElem?_eq_getElem (by omega)] at hMvb
        exact Option.some.inj hMvb
      rw [e] at hb2
      exact ⟨hsz16, _, hp, hlen, vb, vo, _, rfl, (callerOf_get hvb_lt).trans hb2, hlive, hv0, hvsz,
        hvd⟩
  · obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
    have hin : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨par, hb'⟩ := hG.apartBlock hlt
      (fun he => by have := hW.away _ he; omega) (by omega)
    exact ⟨_, hb', hL t (List.mem_of_getElem? hi) _ par hs⟩

/-! ### A store of the `struct bstr` the function moves -/

/-- The state after a store of the view `a'` at `.obj rb ro`; the caller's
talloc parent and the static objects are as they were. -/
theorem St.regrow_store {a' : Agg} {s' : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) (hn : fr.length = n)
    (hsz : a'.bytes.size = 16) (hv : IsBstr mb a' s') (hc : Clear p q (.obj rb ro) a') :
    ∃ M', (Mem.storeAgg (.obj rb ro) a' 8).run M = .ok ((), M') ∧
      St (Regrow m n p q rb ro (callerOf m.blocks.size M') q' v s') m.blocks.size fr M' ∧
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
  refine ⟨⟨⟨callerOf_size (by omega), fun i hi => (callerOf_get hi).symm, ?_, ?_, taBuf_at hq hW.buf,
    hW.other, taFits_at hq hW.fits, hW.fresh, hW.away, hW.apart, ?_⟩, fun i t hi => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, fun ctx hctx => ?_, fun init hst hns => ?_⟩
  · refine hW.grown.step (Nat.le_of_eq hsize.symm) (fun i hi => ?_) (fun i hi => .inl (hne i (by omega)))
    by_cases hir : i = rb
    · subst hir
      refine .inr ⟨_, _, hMrb, hrb', size_write _ _ _, fun j hj => ?_⟩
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
    · obtain ⟨hsz16, pv, hp, hlen, hr⟩ := hv
      obtain ⟨vb, vo, rfl⟩ := region_obj hr
      have hvb_lt : vb < mb.blocks.size := region_lt hr
      exact ⟨hsz16, _, hp, hlen, region_frame_at hr fun _ =>
        hcget vb (by rw [← hW.bsize]; exact hvb_lt) (fun he => hc.2.2 rb ro vb vo rfl hp he.symm)⟩
  · obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
    exact ⟨blk, (hne _ (by omega)).trans hb, hs⟩
  · rcases hctx with hctx | ⟨b, blk, rfl, hb, hlive, hkind⟩
    · exact .inl hctx
    · have hb_lt : b < m.blocks.size := by
        rw [← hW.bsize]
        exact (Array.getElem?_eq_some_iff.mp hb).1
      by_cases hbr : b = rb
      · subst hbr
        have e' := Option.some.inj (hmb.symm.trans hb)
        subst e'
        exact .inr ⟨b, _, rfl, hcrb, hlive, hkind⟩
      · exact .inr ⟨b, blk, rfl, (hcget b hb_lt hbr).trans hb, hlive, hkind⟩
  · obtain ⟨m0, h0', hx⟩ := hst
    have hns' := hns m0 h0' rb ro rfl
    refine ⟨m0, h0', by rw [callerOf_size (by omega), ← hW.bsize]; exact hx.1, fun i hi => ?_⟩
    rw [hcget i (by rw [← hW.bsize]; exact Nat.lt_of_lt_of_le hi hx.1) (by omega)]
    exact hx.2 i hi

/-! ### Reads of the `struct bstr` the function moves -/

/-- The `struct bstr` at `.obj rb ro`, read whole. -/
theorem St.code_agg (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) :
    ∃ a, (Mem.loadAgg (.obj rb ro) 16 8).run M = .ok (a, M) ∧ a.bytes.size = 16 ∧
      IsBstr mb a s ∧ Clear p q (.obj rb ro) a := by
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
theorem St.code_members (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) :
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
    (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', TaGrownIn m M' p q [(.obj rb ro, 16)] → BstrIn M' (.obj rb ro) s →
      TaBstr M' p q' v → TaFits M' q' v.length → TaFresh m q q' → R a M' y) :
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
  refine ⟨y, hr, M', hrun, h M' (hW.grown.pop hsz hget) ?_ ?_ (taFits_at hq hW.fits) hW.fresh⟩
  · exact BstrIn.frame ⟨rb, ro, a0, rfl, hacc, hby, hva, hcl.2.2⟩ hold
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
