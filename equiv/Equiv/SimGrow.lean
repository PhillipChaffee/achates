import Equiv.Kin
import Equiv.SimOut
import Equiv.TaLoop
import Equiv.Parents

/-!
# A function that fills a `struct bstr` of its own with talloc memory

`bstr_sanitize_utf8_latin1` has a local `struct bstr` that starts as `{0}`,
appends to it any number of times, and returns it. Its caller gets the
allocation the last append left, under `talloc_ctx`; nothing else the
function did is left (`Grown`).

`Filling par m n q v` is the world of such a function between two of its
steps (`Equiv/SimFrame.lean`): the caller's blocks are as they were, each
live block past the `n` locals is a talloc allocation under `par`, and `q`
is the buffer, of the bytes `v`. The callee that appends says `TaGrown` of
the memory it leaves. That is stated for any caller, so it allows three
things this caller can rule out:

* that a block's parent changed because it was the buffer: no block of the
  caller's names a block that does not exist (`ParentsIn`), and those past
  the locals have the parent `par`, which is older than the buffer;
* that an allocation the callee made has another parent than `ctx`: it does
  not (`KinStep`, `Equiv/Kin.lean`);
* that the buffer is a block of the caller's: it starts as NULL.

`St.grow` is the step, `St.pop_filling` the function's end.
-/

namespace Equiv
open Achates

/-! ## The world of the function -/

/-- A block a function leaves its caller: where it is live, a talloc
allocation under `par`. -/
def Kin (par : Option Nat) (blk : Block) : Prop :=
  blk.live = true → blk.kind = .talloc ∧ blk.parent = par

/-- The world of a function called at `m`, with `n` locals, that fills a
`struct bstr` of its own: `q` is the buffer, whose bytes are `v`. -/
structure Filling (par : Option Nat) (m : Mem) (n : Nat) (q : Ptr) (v : List Aeneas.Std.U8)
    (M : Mem) : Prop where
  world : World (Kin par) m n M
  buf : TaBuf M q v
  fits : TaFits M q v.length
  past : ∀ b, parentOf q = some b → m.blocks.size + n ≤ b

section
variable {par : Option Nat} {m M M' : Mem} {n j : Nat} {q q' : Ptr} {v w : List Aeneas.Std.U8}
  {fr : List Slot}

/-- `q` is a buffer where its block is as it was. -/
theorem taBuf_at (h : ∀ b, parentOf q = some b → M'.blocks[b]? = M.blocks[b]?)
    (hq : TaBuf M q v) : TaBuf M' q v := by
  rcases hq with hn | ⟨⟨b, blk, rfl, hb, rest⟩, hr⟩
  · exact .inl hn
  · refine .inr ⟨⟨b, blk, rfl, (h b rfl).trans hb, rest⟩, ?_⟩
    obtain ⟨_, _, blk1, he, hb1, hr⟩ := hr
    cases he
    exact ⟨b, 0, blk1, rfl, (h b rfl).trans hb1, hr⟩

theorem taFits_at {k : Nat} (h : ∀ b, parentOf q = some b → M'.blocks[b]? = M.blocks[b]?)
    (hf : TaFits M q k) : TaFits M' q k := by
  rintro b blk rfl hb
  exact hf b blk rfl ((h b rfl).symm.trans hb)

theorem Filling.modify (h : Filling par m n q v M) (hj : j < n) (f : Block → Block) :
    Filling par m n q v { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hq : ∀ b, parentOf q = some b →
      (M.blocks.modify (m.blocks.size + j) f)[b]? = M.blocks[b]? := fun b hb => by
    have := h.past b hb
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
  exact ⟨h.world.modify hj f, taBuf_at hq h.buf, taFits_at hq h.fits, h.past⟩

instance : Quiet (Filling par m n q v) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.world.size, fun h => h.world.old, fun h hU =>
    ⟨h.world.trans hU, taBuf_same (sameOld_of_unchanged hU) h.buf,
      taFits_same (sameOld_of_unchanged hU) h.buf h.fits, h.past⟩⟩

/-- A function that has made nothing but its locals: the buffer is NULL. -/
theorem St.filling (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (par : Option Nat) : St (Filling par m n .null []) m.blocks.size fr M := by
  refine ⟨⟨⟨hS.world.size, hS.world.old, fun i blk hi hb hl => ?_, fun blk h hl => ?_⟩,
    .inl ⟨rfl, rfl⟩, taFits_null _ _, fun _ h => by cases h⟩, hS.slots,
    fun M' i f hi _ hW => hW.modify (by omega) f⟩
  · rw [hS.world.past i blk hi hb] at hl
    cases hl
  · rw [h] at hl
    cases hl

/-! ## A call that grows the buffer -/

theorem block_ext {a b : Block} (h1 : a.live = b.live) (h2 : a.readonly = b.readonly)
    (h3 : a.align = b.align) (h4 : a.kind = b.kind) (h5 : a.dtor = b.dtor)
    (h6 : a.data = b.data) (h7 : a.parent = b.parent) : a = b := by
  cases a
  cases b
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

/-- A block that is neither the buffer nor the `struct bstr`, after the
buffer grew: as it was, but for its parent. -/
theorem TaGrown.other {b : Nat} (h : TaGrown M M' (.obj b 0) q) {i : Nat}
    (hi : i < M.blocks.size) (hq : parentOf q ≠ some i) (hb : i ≠ b) :
    ∃ p, M'.blocks[i]? = some { M.blocks[i] with parent := p } ∧
      (p = M.blocks[i].parent ∨
        ((parentOf q).isSome ∧ M.blocks[i].parent = parentOf q ∧ M.blocks[i].live = true) ∨
        ∃ c, M.blocks[i].parent = some c ∧ M.blocks.size ≤ c ∧ M.blocks[i].live = true) := by
  obtain ⟨blk', hb', l, r, a, kd, d, -, x, hp⟩ := h.2.1 i hi hq
  refine ⟨blk'.parent, ?_, hp⟩
  rw [hb']
  congr 1
  exact block_ext l r a kd d (Array.ext_getElem? fun c => x c (Or.inl hb)) rfl

/-- The same block where its parent is older than the buffer: as it was. -/
theorem TaGrown.same {b : Nat} (h : TaGrown M M' (.obj b 0) q) {i l : Nat}
    (hi : i < M.blocks.size) (hq : parentOf q ≠ some i) (hb : i ≠ b)
    (hp : M.blocks[i].live = true → ∀ c, M.blocks[i].parent = some c → c < l)
    (hql : ∀ c, parentOf q = some c → l ≤ c) (hl : l ≤ M.blocks.size) : M'.blocks[i]? = some M.blocks[i] := by
  obtain ⟨p, hb', h1⟩ := h.other hi hq hb
  have : p = M.blocks[i].parent := by
    rcases h1 with h1 | ⟨hs, h1, hv⟩ | ⟨c, h1, hc, hv⟩
    · exact h1
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      have := hp hv c (h1.trans hc)
      have := hql c hc
      omega
    · have := hp hv c h1
      omega
  subst this
  exact hb'

/-- The world after a call that grew the buffer of the function's local
`j`. -/
theorem Filling.grow (h : Filling par m n q v M) (hj : j < n) (hm : ParentsIn m)
    (hG : TaGrown M M' (.obj (m.blocks.size + j) 0) q) (hQ : TaFresh M q q')
    (hB : TaBuf M' q' w) (hF : TaFits M' q' w.length)
    (hK : KinStep par (m.blocks.size + n) M M') : Filling par m n q' w M' := by
  have hsz := h.world.size
  refine ⟨⟨Nat.le_trans hsz hG.1, fun i hi => ?_, fun i blk hi hb hl => ?_, h.world.dead⟩, hB, hF,
    fun b hb => ?_⟩
  · have hi' : i < M.blocks.size := by omega
    have hM : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi'
    have he : M.blocks[i] = m.blocks[i] := by
      have := h.world.old i hi
      rw [hM, Array.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    rw [← h.world.old i hi, hM]
    refine hG.same (l := m.blocks.size + n) hi'
      (fun hq => by have := h.past i hq; omega) (by omega) (fun hl c hc => ?_) h.past hsz
    rw [he] at hc hl
    have := hm i hi hl c hc
    omega
  · have hkind : blk.kind = .talloc := by
      by_cases hc : i < M.blocks.size ∧ parentOf q ≠ some i
      · obtain ⟨p, hb', -⟩ := hG.other hc.1 hc.2 (by omega)
        rw [hb'] at hb
        obtain rfl := Option.some.inj hb
        exact (h.world.past i _ hi (Array.getElem?_eq_getElem hc.1) hl).1
      · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        refine hG.2.2 i hlt ?_ hl
        by_cases hlt' : i < M.blocks.size
        · exact Or.inr (Decidable.byContradiction fun hne => hc ⟨hlt', hne⟩)
        · exact Or.inl (by omega)
    refine ⟨hkind, hK.kin (fun c hc hlive => ?_)
      (fun i blk hi hb hl _ => (h.world.past i blk hi hb hl).2) i blk hi hb hl hkind⟩
    obtain ⟨blk0, hb0, hl0⟩ := hlive
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
    obtain ⟨blk', hb', l, -⟩ := hG.2.1 c hlt fun hq => by have := h.past c hq; omega
    exact ⟨blk', hb', l.trans hl0⟩
  · rcases hQ with rfl | hQ
    · exact h.past b hb
    · cases q' with
      | obj b' o =>
        cases hb
        have := hQ _ o rfl
        omega
      | _ => cases hb

/-- Slots that say nothing of a block's parent, as every kind of local
is. -/
def Loose (fr : List Slot) : Prop :=
  ∀ s ∈ fr, ∀ (blk : Block) (p : Option Nat), s blk → s { blk with parent := p }

theorem loose_nil : Loose [] := fun _ h => by cases h

theorem loose_cons {k al : Nat} {Q : Array MByte → Prop} (h : Loose fr) :
    Loose (slotS k al Q :: fr) := by
  intro s hs blk p h1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h1
  · exact h s hs blk p h1

/-- The state after a call that grew the buffer of the local `j`. -/
theorem St.grow {p0 : Option Ptr} {n0 : Option U64}
    (hS : St (Filling par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS p0 n0)) (hL : Loose fr) (hm : ParentsIn m)
    (hG : TaGrown M M' (.obj (m.blocks.size + j) 0) q)
    (hB : TaBstr M' (.obj (m.blocks.size + j) 0) q' w) (hF : TaFits M' q' w.length)
    (hQ : TaFresh M q q') (hK : KinStep par (m.blocks.size + n) M M') :
    St (Filling par m n q' w) m.blocks.size
      (fr.set j (bstrS (some q') (some (UInt.ofNat 64 w.length)))) M' := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have hsz := hS.world.world.size
  have hlocal : ∀ i, i < n → m.blocks.size + i < M.blocks.size ∧
      parentOf q ≠ some (m.blocks.size + i) := fun i hi =>
    ⟨by omega, fun h => by have := hS.world.past _ h; omega⟩
  refine ⟨hS.world.grow (by omega) hm hG hQ hB.2.2.2.1 hF hK, fun i s hi => ?_,
    fun M1 i f hi _ hW => hW.modify (by simpa [hn] using hi) f⟩
  rw [List.getElem?_set] at hi
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left hjn] at hi
    cases hi
    obtain ⟨blk, hb, hl, hro, hal, hsz', -⟩ := hS.slots _ _ hj
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', l, r, a, -, -, d, -⟩ :=
      hG.2.1 _ (hlocal j (by omega)).1 (hlocal j (by omega)).2
    obtain ⟨_, _, blk1, he, hb1, -, -, -, -, -, -, -, hp, hlen, -⟩ := hB.elim
    cases he
    obtain rfl : blk' = blk1 := Option.some.inj (hb'.symm.trans hb1)
    refine ⟨blk', hb', l.trans hl, r.trans hro, a.trans hal, d.trans hsz', fun x hx => ?_,
      fun x hx => ?_⟩
    · cases hx
      exact hp
    · cases hx
      exact hlen
  · rw [ite_eq_right h] at hi
    obtain ⟨blk, hb, hs⟩ := hS.slots i s hi
    have hin : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨p, hb', -⟩ := hG.other (hlocal i hin).1 (hlocal i hin).2 (by omega)
    exact ⟨_, hb', hL s (List.mem_of_getElem? hi) _ p hs⟩

/-! ## What the callee asks -/

/-- The local `struct bstr`, as the callee gets it by its address. -/
theorem St.taBstr (hS : St (Filling par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS (some q) (some (UInt.ofNat 64 v.length)))) :
    TaBstr M (.obj (m.blocks.size + j) 0) q v := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk, hb, -, -, -, -, hp, hl⟩ := hS.slots _ _ hj
  refine taBstr_of (hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ hS.world.buf ?_
  · rw [blockOf_eq hb]
    exact hp q rfl
  · rw [blockOf_eq hb]
    exact hl _ rfl
  · intro b o b' o' h1 h2
    cases h1
    have := hS.world.past b' (by rw [h2]; rfl)
    omega

/-- A view of the caller's memory points neither into the local nor into its
buffer. -/
theorem St.taApart (hS : St (Filling par m n q v) m.blocks.size fr M) {a : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m a s) :
    TaApart (.obj (m.blocks.size + j) 0) q a := by
  refine ⟨h.other_local, ?_⟩
  obtain ⟨-, p, hp, -, b, o, blk, rfl, hb, -⟩ := h
  intro b1 o1 b2 o2 h1 h2
  rw [hp] at h2
  cases h2
  have := hS.world.past b1 (by rw [h1]; rfl)
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- A local is no static object. -/
theorem notStatic_local {init : Achates.M Unit} (h : StaticsReady init m) (j : Nat) :
    NotStatic init (.obj (m.blocks.size + j) 0) := by
  intro m0 h0 b o hp
  cases hp
  obtain ⟨m1, h1, hx⟩ := h
  rw [h0] at h1
  cases h1
  exact Nat.le_trans hx.1 (Nat.le_add_right _ _)

/-- The caller's talloc context, inside the function. -/
theorem St.tallocParent {W : Mem → Prop} {k : Nat} [Quiet W m] (hS : St W k fr M) {ctx : Ptr}
    (h : TallocParent m ctx) : TallocParent M ctx := tallocParent_frame h hS.old

/-! ## The function's end -/

/-- The end of a function that returns its buffer: its locals end, and what
is left is the allocation. -/
theorem St.pop_filling (hS : St (Filling par m n q v) m.blocks.size fr M) {ctx : Ptr}
    (hc : parentOf ctx = par) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Grown m M' ctx ∧
      TaBuf M' q v := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world.world
  refine ⟨M', hrun, ⟨?_, fun i hi => ?_, fun i hi hk hl => ?_⟩, taBuf_at (fun b hb => ?_)
    hS.world.buf⟩
  · have := hW.size
    omega
  · rw [hget, ite_eq_right (by omega), hW.old i hi, Array.getElem?_eq_getElem hi]
  · have hg := hget i
    rw [Array.getElem?_eq_getElem hi] at hg
    by_cases h : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [ite_eq_left h] at hg
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hg; cases hg
      | some blk =>
        rw [hM] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg] at hl
        cases hl
    · rw [ite_eq_right h] at hg
      rw [hc]
      exact hW.past i _ (by omega) hg.symm hl
  · have := hS.world.past b hb
    rw [hget, ite_eq_right (by omega)]

/-- The end of the function's body, for `Sim.body`. -/
theorem St.left_filling {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Filling par m n q v) m.blocks.size fr M)
    {ctx : Ptr} (hc : parentOf ctx = par) (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Grown m M' ctx → TaBuf M' q v → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hG, hB⟩ := hS.pop_filling hc
  exact ⟨y, hr, M', hrun, h M' hG hB⟩

/-- A buffer that holds something, as a view of its bytes. -/
theorem TaBuf.isBstr (h : TaBuf M q v) (hv : v ≠ []) {a : Agg} (hs : a.bytes.size = 16)
    (hp : Agg.get Ptr a 0 = .ok q) (hn : Agg.get U64 a 8 = .ok (UInt.ofNat 64 v.length))
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hy : y.val = v) : IsBstr M a y := by
  subst hy
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h hv
  · exact ⟨hs, q, hp, hn, h⟩

/-- The `struct bstr` value `r` points to the start of a block that `m` does
not have: one made after it. -/
def FreshBstr (m : Mem) (r : Agg) : Prop :=
  ∃ b : Nat, Agg.get Ptr r 0 = .ok (.obj b 0) ∧ m.blocks.size ≤ b

theorem FreshBstr.mono {m M : Mem} {r : Agg} (h : FreshBstr M r)
    (hs : m.blocks.size ≤ M.blocks.size) : FreshBstr m r := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, h1, Nat.le_trans hs h2⟩

/-- A buffer that holds something is not NULL. -/
theorem TaBuf.obj (h : TaBuf M q v) (hv : v ≠ []) : ∃ b, q = .obj b 0 := by
  rcases h with ⟨-, h⟩ | ⟨⟨b, _, h, -⟩, -⟩
  · exact absurd h hv
  · exact ⟨b, h⟩

/-- The buffer of a function that fills a `struct bstr` of its own is a
block its caller's memory did not have. -/
theorem St.fresh_buf {k : Nat} (hS : St (Filling par m n q v) k fr M) (hv : v ≠ []) {a : Agg}
    (hp : Agg.get Ptr a 0 = .ok q) : FreshBstr m a := by
  obtain ⟨b, rfl⟩ := TaBuf.obj hS.world.buf hv
  exact ⟨b, hp, Nat.le_trans (Nat.le_add_right _ _) (hS.world.past b rfl)⟩

end

macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.tallocParent $hS (by assumption))
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.taBstr $hS rfl rfl)
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.St.taApart $hS (by assumption))
macro_rules | `(tactic| sim_arg $hS) => `(tactic| exact ($hS).world.fits)
macro_rules
  | `(tactic| sim_arg $hS) => `(tactic| exact Equiv.notStatic_local (by assumption) _)

/-- `Loose` of a function's locals. -/
macro "loose" : tactic =>
  `(tactic| (repeat refine Equiv.loose_cons ?_) <;> exact Equiv.loose_nil)

end Equiv
