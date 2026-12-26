import StreamEquiv.TreeTable
import Equiv.AllocRoom
import Equiv.TaBuf
import Equiv.Parents
import Equiv.NullBstr
import Equiv.Printf

/-! # A stream read into an allocation of the function's own

`stream_read_complete` reads all of a stream into a talloc allocation it
grows as it goes, and hands that allocation to its caller. This module has
the parts of such a proof: the allocation (`Alloced`), what `ta_xrealloc_size`
does to it and to nothing else (`grow_null`, `grow_obj`), the state while
the function reads (`Reading`), and what the caller gets (`Handed`).
-/

namespace Equiv
open Achates

/-! ## One allocation -/

/-- The block `nb` is a talloc allocation of `sz` bytes under `ctx`, with no
destructor and no children. -/
structure Alloced (m : Mem) (ctx : Ptr) (nb sz : Nat) : Prop where
  block : ∃ blk, m.blocks[nb]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.dtor = none ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.parent = parentOf ctx ∧
    blk.data.size = sz
  alone : ∀ i (h : i < m.blocks.size), m.blocks[i].live = true → m.blocks[i].parent ≠ some nb

/-- `m` once the allocation `nb` is freed. -/
def without (m : Mem) (nb : Nat) : Mem := { m with blocks := m.blocks.modify nb kill }

variable {m M m' : Mem} {ctx : Ptr} {nb sz : Nat} {A A' : List Nat} {W : Nat → Nat → Prop}

theorem without_get (m : Mem) (nb i : Nat) :
    (without m nb).blocks[i]? = if nb = i then (m.blocks[i]?).map kill else m.blocks[i]? := by
  unfold without
  rw [Array.getElem?_modify]

theorem without_size (m : Mem) (nb : Nat) : (without m nb).blocks.size = m.blocks.size := by
  simp [without]

theorem ParentsIn.moved (h : ParentsIn m) (hm : Moved m m' A A' W) : ParentsIn m' := by
  intro i hi hl q hq
  rcases hm.tall i hi hl with ⟨g1, g2, -, g4⟩ | ⟨-, g⟩
  · exact hm.lt (h i g1 g2 q (g4 ▸ hq))
  · exact (g q hq).1

theorem Alloced.lt (h : Alloced m ctx nb sz) : nb < m.blocks.size := by
  obtain ⟨⟨_, h, -⟩, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem Alloced.leaf (h : Alloced m ctx nb sz) (hp : ParentsIn m) : TaLeaf m nb := by
  obtain ⟨⟨blk, h1, h2, h3, h4, -⟩, h5⟩ := h
  exact ⟨by rw [blockOf_eq h1]; exact h3, by rw [blockOf_eq h1]; exact h4,
    fun i hi hl _ q hq => ⟨hp i hi hl q hq, fun he => h5 i hi hl (he ▸ hq)⟩⟩

theorem Alloced.parent (h : Alloced m ctx nb sz) : TallocParent m (.obj nb 0) := by
  obtain ⟨⟨blk, h1, h2, h3, -⟩, -⟩ := h
  exact .inr ⟨nb, blk, rfl, h1, h2, h3⟩

/-- `ta_free` of the allocation frees it and nothing else. -/
theorem Alloced.free (h : Alloced m ctx nb sz) (hp : ParentsIn m) :
    (Talloc.ta_free (.obj nb 0)).run m = .ok ((), without m nb) := by
  obtain ⟨blk, h1, h2, -⟩ := h.block
  refine run_ta_free_leaf (h.leaf hp) h.lt ?_
  rw [Array.getElem?_eq_getElem h.lt] at h1
  rw [Option.some.inj h1]; exact h2

theorem Alloced.access (h : Alloced m ctx nb sz) {o : Int} {k al : Nat} {w : Bool}
    (hk : 0 ≤ o ∧ o + k ≤ sz) (ha : o.toNat % al = 0 ∧ 16 % al = 0) : AccessOk m nb o k al w := by
  obtain ⟨blk, h1, h2, -, -, h5, h6, -, h8⟩ := h.block
  unfold AccessOk
  simp only [h1]
  exact ⟨h2, hk.1, by omega, fun _ => h5, .inr ⟨ha.1, by rw [h6]; exact ha.2⟩⟩

/-- A call that was not handed the allocation leaves it, but for the bytes
`W`. -/
theorem Alloced.moved (h : Alloced m ctx nb sz) (hm : Moved m m' A A' W) (hA : nb ∉ A) :
    Alloced m' ctx nb sz := by
  obtain ⟨blk, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.block
  obtain ⟨blk', g1, g2, g3, -⟩ := hm.old nb h.lt hA
  have he : m.blocks[nb]'h.lt = blk := by
    rw [Array.getElem?_eq_getElem h.lt] at h1; exact Option.some.inj h1
  rw [he] at g2 g3
  refine ⟨⟨blk', g1, ?_, ?_, ?_, ?_, ?_, ?_, g3.trans h8⟩, fun i hi hl hq => ?_⟩
  · have := congrArg Block.live g2; exact this.trans h2
  · have := congrArg Block.kind g2; exact this.trans h3
  · have := congrArg Block.dtor g2; exact this.trans h4
  · have := congrArg Block.readonly g2; exact this.trans h5
  · have := congrArg Block.align g2; exact this.trans h6
  · have := congrArg Block.parent g2; exact this.trans h7
  · rcases hm.tall i hi hl with ⟨g1, g2, -, g4⟩ | ⟨-, g⟩
    · exact h.alone i g1 g2 (g4 ▸ hq)
    · have := h.lt
      rcases (g nb hq).2 with h | h
      · exact hA h
      · omega

theorem kill_of_meta {a b : Block} (h : { a with data := b.data } = b) : kill a = kill b := by
  have h1 := congrArg Block.align h
  have h2 := congrArg Block.readonly h
  have h3 := congrArg Block.kind h
  have h4 := congrArg Block.parent h
  have h5 := congrArg Block.dtor h
  cases a; cases b
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

/-- What a call that wrote only into the allocation did, for one that does
not see the allocation. -/
theorem Moved.without (h : Moved m m' A A' W) (hlt : nb < m.blocks.size) (hA : nb ∉ A)
    {W' : Nat → Nat → Prop} (hW : ∀ i j, W i j → i = nb ∨ W' i j) :
    Moved (without m nb) (without m' nb) A A' W' := by
  have hA' : nb ∉ A' := fun hc => (h.own nb hc).elim hA (by omega)
  have key : ∀ i (hi : i < m.blocks.size), i ≠ nb → (Equiv.without m nb).blocks[i]'(by rw [without_size]; exact hi) = m.blocks[i] := by
    intro i hi hn
    have := without_get m nb i
    rw [if_neg (Ne.symm hn), Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (by rw [without_size]; exact hi)] at this
    exact Option.some.inj this
  have key' : ∀ i (hi : i < m'.blocks.size), i ≠ nb → (Equiv.without m' nb).blocks[i]'(by rw [without_size]; exact hi) = m'.blocks[i] := by
    intro i hi hn
    have := without_get m' nb i
    rw [if_neg (Ne.symm hn), Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (by rw [without_size]; exact hi)] at this
    exact Option.some.inj this
  have dead : ∀ hi, ((Equiv.without m' nb).blocks[nb]'hi).live = false := by
    intro hi
    have := without_get m' nb nb
    rw [if_pos rfl, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (by rw [without_size] at hi; exact hi)] at this
    rw [Option.some.inj this]; rfl
  refine ⟨by rw [without_size, without_size]; exact h.size, fun i hi hn => ?_, fun i hi => ?_, fun i hi hn hlt' => ?_,
    fun i hi hs hn => ?_, fun i hi hl => ?_⟩
  · rw [without_size] at hi
    obtain ⟨blk', h1, h2, h3, h4⟩ := h.old i hi hn
    by_cases hin : i = nb
    · subst hin
      have e1 := without_get m i i
      rw [if_pos rfl, Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (by rw [without_size]; exact hlt)] at e1
      have e2 := Option.some.inj e1
      refine ⟨kill blk', by rw [without_get, if_pos rfl, h1]; rfl, ?_, ?_, fun j _ => ?_⟩
      · rw [e2, ← kill_of_meta h2]
      · rw [e2]; rfl
      · rw [e2]; rfl
    · refine ⟨blk', by rw [without_get, if_neg (Ne.symm hin), h1], ?_, ?_, fun j hj => ?_⟩
      · rw [key i hi hin]; exact h2
      · rw [key i hi hin]; exact h3
      · rw [key i hi hin]; exact h4 j fun hw => (hW i j hw).elim hin hj
  · rw [without_size]; exact h.own i hi
  · rw [without_size] at hlt'
    rw [key' i hlt' (fun he => hA (he ▸ hi))]; exact h.lost i hi hn hlt'
  · rw [without_size] at hi hs
    by_cases hin : i = nb
    · subst hin; exact dead _
    · rw [key' i hi hin]; exact h.fresh i hi hs hn
  · have hi' := hi
    rw [without_size] at hi'
    by_cases hin : i = nb
    · subst hin; rw [dead hi] at hl; cases hl
    · rw [key' i hi' hin] at hl ⊢
      rcases h.tall i hi' hl with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩
      · refine .inl ⟨by rw [without_size]; exact g1, ?_⟩
        rw [key i g1 hin]; exact ⟨g2, g3, g4⟩
      · refine .inr ⟨by rw [without_size]; exact g1, fun q hq => ?_⟩
        rw [without_size, without_size]; exact g2 q hq

/-! ## `ta_xrealloc_size` -/

/-- From `m` to `M` one block was made, `m.blocks.size`, under `ctx`; the
allocation of `A` it replaces, if any, is dead; the rest is as it was. -/
theorem moved_grow {A : List Nat} {x : Block} (hs : M.blocks.size = m.blocks.size + 1)
    (hsame : ∀ i, i < m.blocks.size → i ∉ A → M.blocks[i]? = m.blocks[i]?)
    (hdead : ∀ i ∈ A, ∀ h : i < M.blocks.size, M.blocks[i].live = false)
    (hA : ∀ i ∈ A, i < m.blocks.size)
    (hnew : M.blocks[m.blocks.size]? = some x) (hx : x.parent = parentOf ctx)
    (hc : ∀ q, parentOf ctx = some q → q < m.blocks.size ∧ q ∉ A) (W : Nat → Nat → Prop) :
    Moved m M (A ++ (parentOf ctx).toList) (m.blocks.size :: (parentOf ctx).toList) W := by
  refine ⟨by omega, fun i hi hn => ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩, fun i hi => ?_,
    fun i hi hn h => ?_, fun i hi hs' hn => ?_, fun i hi hl => ?_⟩
  · rw [hsame i hi (fun h => hn (List.mem_append_left _ h)), Array.getElem?_eq_getElem hi]
  · rcases List.mem_cons.mp hi with rfl | h
    · exact .inr (Nat.le_refl _)
    · exact .inl (List.mem_append_right _ h)
  · rcases List.mem_append.mp hi with h1 | h1
    · exact hdead i h1 h
    · exact absurd (List.mem_cons_of_mem _ h1) hn
  · exact absurd (by rw [show i = m.blocks.size by omega]; exact List.mem_cons_self) hn
  · by_cases h : i < m.blocks.size
    · by_cases hiA : i ∈ A
      · rw [hdead i hiA hi] at hl; cases hl
      · have := hsame i h hiA
        rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem hi] at this
        have := Option.some.inj this
        rw [this] at hl ⊢
        exact .inl ⟨h, hl, rfl, rfl⟩
    · have hi' : i = m.blocks.size := by omega
      subst hi'
      rw [Array.getElem?_eq_getElem hi] at hnew
      rw [Option.some.inj hnew, hx]
      refine .inr ⟨Nat.le_refl _, fun q hq => ⟨by have := (hc q hq).1; omega, .inl ?_⟩⟩
      rw [hq]; simp

theorem TallocParent.block {m : Mem} (h : TallocParent m ctx) {q : Nat} (hq : parentOf ctx = some q) :
    q < m.blocks.size := by
  rcases h with rfl | ⟨b, blk, rfl, hb, -⟩
  · cases hq
  · cases hq; exact (Array.getElem?_eq_some_iff.mp hb).1

/-- The first allocation. -/
theorem grow_null (hc : TallocParent m ctx) (hp : ParentsIn m) {size : U64} (h0 : size.toNat ≠ 0)
    (hs : size.toNat < Mem.allocLimit) :
    ∃ M, (Talloc.ta_xrealloc_size ctx .null size).run m = .ok (.obj m.blocks.size 0, M) ∧
      Alloced M ctx m.blocks.size size.toNat ∧ Unchanged m (without M m.blocks.size) ∧
      Moved m M (parentOf ctx).toList (m.blocks.size :: (parentOf ctx).toList) Nowhere ∧
      ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]? := by
  obtain ⟨M, x, hM, hr, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ : ∃ M x, M = { m with blocks := m.blocks.push x } ∧
      (Talloc.ta_xrealloc_size ctx .null size).run m = .ok (.obj m.blocks.size 0, M) ∧
      x.data.size = size.toNat ∧ x.live = true ∧ x.kind = .talloc ∧ x.dtor = none ∧
      x.parent = parentOf ctx ∧ x.readonly = false ∧ x.align = 16 :=
    ⟨_, _, rfl, run_ta_realloc_null hc size h0 hs, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsz : M.blocks.size = m.blocks.size + 1 := by rw [hM]; simp
  have hnew : M.blocks[m.blocks.size]? = some x := hM ▸ push_get_new m x
  have hold : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]? := fun i hi => hM ▸ push_get_lt m x hi
  have hm := moved_grow (A := []) (ctx := ctx) hsz (fun i hi _ => hold i hi) (by simp) (by simp) hnew hx5
    (fun q hq => ⟨hc.block hq, by simp⟩) Nowhere
  refine ⟨M, hr, ⟨⟨x, hnew, hx2, hx3, hx4, hx6, hx7, hx5, hx1⟩, fun i hi hl hq => ?_⟩, ⟨?_, fun i hi => ?_, fun i hi h1 => ?_⟩, hm, hold⟩
  · rcases Nat.lt_or_ge i m.blocks.size with h | h
    · have := hold i h
      rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem hi] at this
      rw [Option.some.inj this] at hl hq
      exact absurd (hp i h hl _ hq) (by omega)
    · have hi' : i = m.blocks.size := by omega
      subst hi'
      rw [Array.getElem?_eq_getElem hi] at hnew
      rw [Option.some.inj hnew, hx5] at hq
      exact absurd (hc.block hq) (by omega)
  · rw [without_size]; omega
  · rw [without_get, if_neg (by omega), hold i hi, Array.getElem?_eq_getElem hi]
  · rw [without_size] at hi
    have hi' : i = m.blocks.size := by omega
    subst hi'
    have := without_get M m.blocks.size m.blocks.size
    rw [if_pos rfl, hnew, Array.getElem?_eq_getElem (by rw [without_size]; exact hi)] at this
    rw [Option.some.inj this]; rfl

/-- A later one, which moves the bytes. -/
theorem grow_obj (h : Alloced m ctx nb sz) (hp : ParentsIn m) (hc : ∀ q, parentOf ctx = some q → q < m.blocks.size ∧ q ≠ nb)
    {size : U64} (h0 : size.toNat ≠ 0) (hs : size.toNat < Mem.allocLimit) (hne : sz ≠ size.toNat)
    {t : List Aeneas.Std.U8} (ht : Region m (.obj nb 0) t) (hl : t.length ≤ size.toNat) :
    ∃ M, (Talloc.ta_xrealloc_size ctx (.obj nb 0) size).run m = .ok (.obj m.blocks.size 0, M) ∧
      Alloced M ctx m.blocks.size size.toNat ∧ Region M (.obj m.blocks.size 0) t ∧
      Unchanged (without m nb) (without M m.blocks.size) ∧
      Moved m M (nb :: (parentOf ctx).toList) (m.blocks.size :: (parentOf ctx).toList) Nowhere ∧
      ∀ i, i < m.blocks.size → i ≠ nb → M.blocks[i]? = m.blocks[i]? := by
  have hlt := h.lt
  obtain ⟨old, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.block
  have halone := h.alone
  obtain ⟨M, x, hM, hr, hxe⟩ : ∃ M x, M = { m with blocks := regrown m.blocks nb old size.toNat } ∧
      (Talloc.ta_xrealloc_size ctx (.obj nb 0) size).run m = .ok (.obj m.blocks.size 0, M) ∧
      x = moved old size.toNat :=
    ⟨_, _, rfl, run_ta_realloc_obj h1 h2 h3 size h0 hs (by rw [h8]; exact hne), rfl⟩
  have hxp : x.parent = parentOf ctx := by rw [hxe]; exact h7
  have hget : ∀ i, M.blocks[i]? = if i = m.blocks.size then some x
      else if nb = i then (m.blocks[i]?).map kill else m.blocks[i]? := by
    intro i
    rw [hM, regrown_getElem?]
    split
    · rw [reparent_ne]
      · rw [hxe]
      · intro _ hq
        have hq' : old.parent = some nb := hq
        rw [Array.getElem?_eq_getElem hlt] at h1
        have h1' := Option.some.inj h1
        exact halone nb hlt (by rw [h1']; exact h2) (by rw [h1']; exact hq')
    · rcases Nat.lt_or_ge i m.blocks.size with hi | hi
      · have : reparent nb m.blocks.size m.blocks[i] = m.blocks[i] := reparent_ne (halone i hi)
        rw [Array.getElem?_eq_getElem hi]
        simp only [Option.map_some, this]
      · rw [Array.getElem?_eq_none hi]; simp
  have hsz : M.blocks.size = m.blocks.size + 1 := by rw [hM]; simp only [regrown_size]
  have hnew : M.blocks[m.blocks.size]? = some x := by rw [hget, if_pos rfl]
  have hold : ∀ i, i < m.blocks.size → i ≠ nb → M.blocks[i]? = m.blocks[i]? := fun i hi hn => by
    rw [hget, if_neg (by omega), if_neg (Ne.symm hn)]
  have hnbd : M.blocks[nb]? = (m.blocks[nb]?).map kill := by rw [hget, if_neg (by omega), if_pos rfl]
  have hdead : ∀ hi : nb < M.blocks.size, M.blocks[nb].live = false := by
    intro hi
    have := hnbd
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hlt] at this
    rw [Option.some.inj this]; rfl
  have hm := moved_grow (A := [nb]) (ctx := ctx) hsz (fun i hi hn => hold i hi (by simpa using hn))
    (by simpa using hdead) (by simpa using hlt) hnew hxp (fun q hq => by simpa using hc q hq) Nowhere
  have hxs : x.data.size = size.toNat := by rw [hxe]; exact moved_size _ _
  refine ⟨M, hr, ⟨⟨x, hnew, by rw [hxe]; rfl, by rw [hxe]; rfl, by rw [hxe]; exact h4, by rw [hxe]; rfl, by rw [hxe]; rfl,
    hxp, hxs⟩, fun i hi hl hq => ?_⟩, ?_, ⟨?_, fun i hi => ?_, fun i hi h1 => ?_⟩, hm, hold⟩
  · rcases Nat.lt_or_ge i m.blocks.size with h | h
    · by_cases hin : i = nb
      · subst hin; rw [hdead hi] at hl; cases hl
      · have := hold i h hin
        rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem hi] at this
        rw [Option.some.inj this] at hl hq
        exact absurd (hp i h hl _ hq) (by omega)
    · have hi' : i = m.blocks.size := by omega
      subst hi'
      rw [Array.getElem?_eq_getElem hi] at hnew
      rw [Option.some.inj hnew, hxp] at hq
      exact absurd (hc _ hq).1 (by omega)
  · obtain ⟨blk, g1, -, -, -, g5, g6⟩ := ht.facts
    rw [h1] at g1; cases g1
    refine ⟨_, _, x, rfl, hnew, by rw [hxe]; rfl, Int.le_refl _, by rw [hxs]; omega, ?_⟩
    intro i hi
    obtain ⟨b', off, blk, he, hb', -, -, hsz', hd⟩ := ht
    cases he
    rw [h1] at hb'; cases hb'
    have := hd i hi
    have hlen : (old.data.extract 0 (min old.data.size size.toNat)).size = min old.data.size size.toNat := by simp
    have hi1 : i < old.data.size := by push_cast at hsz'; omega
    have hx1 : x.data = Equiv.write (Array.replicate size.toNat .undef) 0 (old.data.extract 0 (min old.data.size size.toNat)) := by
      rw [hxe]; rfl
    rw [hx1, Loop.write_get, hlen, Array.size_replicate, if_pos (by simp; omega)]
    simpa [Array.getElem?_extract, hi1, show i < size.toNat by omega] using this
  · rw [without_size, without_size]; omega
  · rw [without_size] at hi
    rw [without_get, if_neg (by omega)]
    have e := without_get m nb i
    rw [Array.getElem?_eq_getElem (by rw [without_size]; exact hi)] at e
    rw [e, hget, if_neg (by omega)]
  · rw [without_size] at hi h1
    have hi' : i = m.blocks.size := by omega
    subst hi'
    have := without_get M m.blocks.size m.blocks.size
    rw [if_pos rfl, hnew, Array.getElem?_eq_getElem (by rw [without_size]; exact hi)] at this
    rw [Option.some.inj this]; rfl

/-- An allocation asked to be the size it is stays. -/
theorem grow_same (h : Alloced m ctx nb sz) {size : U64} (h0 : size.toNat ≠ 0)
    (hs : size.toNat < Mem.allocLimit) (he : sz = size.toNat) :
    (Talloc.ta_xrealloc_size ctx (.obj nb 0) size).run m = .ok (.obj nb 0, m) := by
  obtain ⟨blk, h1, -, -, -, -, -, -, h8⟩ := h.block
  change (Talloc.ta_realloc_size ctx (.obj nb 0) size).run m = _
  unfold Talloc.ta_realloc_size
  rw [if_neg (by omega), if_neg h0]
  simp only [StateT.run_bind, run_block h.parent, except_bind_ok, parentOf]
  simp only [StateT.run_get, except_pure, except_bind_ok, h1]
  rw [if_pos (h8.trans he)]
  rfl

/-! ## The `bstr` the function returns -/

/-- A pointer and a length stored in a local of 16 bytes and read back: a
`struct bstr` made in place. -/
theorem bstr_literal {c : Nat} (hw : Host.Writable m (.obj c 0) 16 8) (p : Ptr) (x : U64)
    (hn : CVal.noBytes p = none) (hd : CVal.decode (CVal.encode p) = .ok p) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run m = .ok ((), m1) ∧
      (Mem.store (.obj c 0) p).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) x).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok p ∧ Agg.get U64 a 8 = .ok x) ∧
      Moved m m3 [] [] (Span (.obj c 0) 16) := by
  obtain ⟨_, _, he, hok⟩ := hw
  cases he
  have hp1 : (CVal.encode p).size = 8 := CStr.size_encode_ptr _
  have hp2 : (CVal.encode x).size = 8 := CStr.size_encode_uint _
  have step : ∀ (M : Mem) (o : Int) (bs : Array MByte), AccessOk M c 0 16 8 true → 0 ≤ o ∧ o + bs.size ≤ 16 →
      AccessOk (wr M c o bs) c 0 16 8 true ∧ Moved M (wr M c o bs) [] [] (Span (.obj c 0) 16) := by
    intro M o bs h ho
    have hm : Moved M (wr M c o bs) [] [] (Span (.obj c 0) 16) :=
      moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, by omega, by omega⟩
    obtain ⟨_, _, he, h'⟩ := Host.Writable.moved (p := .obj c 0) ⟨_, _, rfl, h⟩ hm (by simp)
    cases he
    exact ⟨h', hm⟩
  have sub : ∀ (M : Mem) (o : Int) (n al : Nat), AccessOk M c 0 16 8 true → 0 ≤ o ∧ o + n ≤ 16 →
      (al ≤ 1 ∨ al = 8 ∧ o.toNat % 8 = 0) → AccessOk M c o n al true := by
    intro M o n al h ho ha
    unfold AccessOk at h ⊢
    split at h
    · refine ⟨h.1, ho.1, by omega, h.2.2.2.1, ?_⟩
      rcases ha with ha | ⟨rfl, ha⟩
      · exact .inl ha
      · exact .inr ⟨ha, by have := h.2.2.2.2; omega⟩
    · exact h
  have rd : ∀ {M : Mem}, AccessOk M c 0 16 8 true → AccessOk M c 0 16 8 false := by
    intro M h
    unfold AccessOk at h ⊢
    split at h
    · exact ⟨h.1, h.2.1, h.2.2.1, (fun h => by cases h), h.2.2.2.2⟩
    · exact h
  have hu : (Array.replicate 16 MByte.undef).size = 16 := by simp
  obtain ⟨k1, g1⟩ := step m 0 (Array.replicate 16 .undef) hok (by omega)
  obtain ⟨k2, g2⟩ := step _ 0 (CVal.encode p) k1 (by omega)
  obtain ⟨k3, g3⟩ := step _ 8 (CVal.encode x) k2 (by omega)
  refine ⟨wr m c 0 (Array.replicate 16 MByte.undef),
    wr (wr m c 0 (Array.replicate 16 MByte.undef)) c 0 (CVal.encode p), _, _, ?_, ?_, ?_, ?_, s_loadAgg (rd k3), ?_, (g1.trans g2).trans g3⟩
  · unfold Mem.undefine Mem.fill
    rw [run_storeBytes_if, if_pos (by rw [hu]; exact sub _ _ _ _ hok (by omega) (.inl (by omega)))]
  · rw [run_store_if _ _ _ _ hn, if_pos (by rw [hp1]; exact sub _ _ _ _ k1 (by omega) (.inr ⟨rfl, rfl⟩))]
  · generalize wr (wr m c 0 (Array.replicate 16 MByte.undef)) c 0 (CVal.encode p) = M at k2
    unfold AccessOk at k2
    split at k2
    · rename_i blk hb
      have := run_add (off := 0) (es := 1) (i := 8) hb k2.1 (by omega) (by have := k2.2.2.1; omega)
      simpa using this
    · exact k2.elim
  · rw [run_store_if _ _ _ _ rfl, if_pos (by rw [hp2]; exact sub _ _ _ _ k2 (by omega) (.inr ⟨rfl, rfl⟩))]
  · generalize wr m c 0 (Array.replicate 16 MByte.undef) = M at k1 k2 k3 ⊢
    obtain ⟨blk, hb, hs⟩ : ∃ blk, M.blocks[c]? = some blk ∧ 16 ≤ blk.data.size := by
      unfold AccessOk at k1
      split at k1
      · rename_i blk hb; exact ⟨blk, hb, by have := k1.2.2.1; omega⟩
      · exact k1.elim
    have h1 : (blockOf (wr (wr M c 0 (CVal.encode p)) c 8 (CVal.encode x)) c).data =
        Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x) := by
      have e1 : (wr M c 0 (CVal.encode p)).blocks[c]? = some { blk with data := Equiv.write blk.data 0 (CVal.encode p) } := by
        rw [wr_getElem?]; simp [hb]
      have e2 : (wr (wr M c 0 (CVal.encode p)) c 8 (CVal.encode x)).blocks[c]? =
          some { blk with data := Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x) } := by
        rw [wr_getElem?]; simp [e1]
      rw [blockOf_eq e2]
    rw [h1]
    have hsz : (Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x)).size = blk.data.size := by
      rw [Loop.size_write, Loop.size_write]
    have hsub : ∀ (D : Array MByte) (a : Nat), a + 8 ≤ 16 →
        (D.extract 0 16).extract a (a + 8) = D.extract a (a + 8) := by
      intro D a ha
      apply Array.ext_getElem?
      intro j
      simp only [Array.getElem?_extract, Array.size_extract, Nat.zero_add]
      by_cases h : j < min (a + 8) D.size - a
      · rw [if_pos (by omega), if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    have e1 : (Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x)).extract 0 8 = CVal.encode p := by
      rw [Loop.extract_write_other _ _ _ _ _ (Or.inl (by omega)), Loop.extract_write_same _ _ _ _ (by omega) (by omega)]
    have e2 : (Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x)).extract 8 16 = CVal.encode x := by
      rw [Loop.extract_write_same _ _ _ _ (by omega) (by rw [Loop.size_write]; omega)]
    generalize Equiv.write (Equiv.write blk.data 0 (CVal.encode p)) 8 (CVal.encode x) = D at hsz e1 e2 ⊢
    simp only [Int.toNat_zero, Nat.zero_add]
    refine ⟨by rw [Array.size_extract, hsz]; omega, ?_, ?_⟩
    · have h2 := hsub D 0 (by omega)
      rw [Nat.zero_add, e1] at h2
      rw [← decode_bstr_start]
      show CVal.decode ((D.extract 0 16).extract 0 8) = _
      rw [h2]; exact hd
    · have h2 := hsub D 8 (by omega)
      rw [show 8 + 8 = 16 from rfl, e2] at h2
      rw [← decode_bstr_len]
      show CVal.decode ((D.extract 0 16).extract 8 16) = _
      rw [h2]; exact Loop.decode_encode_uint (by decide) x

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 : Mem}
  {N0 N L : List Nat} {s q : Ptr} {t t' : List Aeneas.Std.U8} {v v' : stream_h.Stream}

/-! ## The state while the function reads -/

/-- The function was called at `m0`, where the stream at `s` had the blocks
`N0` and the function's own objects are the blocks `L`. Now the stream is
`v`, and `q` is NULL, or an allocation of `sz` bytes the function made
under `ctx`, which begins with the bytes `t`. But for that allocation,
the function did what `Moved` says. -/
structure Reading (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem)
    (N0 L : List Nat) (s ctx q : Ptr) (sz : Nat) (t : List Aeneas.Std.U8) (v : stream_h.Stream)
    (N : List Nat) (M : Mem) : Prop where
  tree : Tree wd K d M s v N
  kept : KeptIn init K M
  parents : ParentsIn M
  par : TallocParent M ctx
  pout : ∀ c, parentOf ctx = some c → c < m0.blocks.size ∧ c ∉ N0 ∧ ¬ K c
  locs : ∀ i ∈ L, i < m0.blocks.size ∧ i ∉ N0 ∧ ¬ K i
  buf : ∃ mq, Moved m0 mq N0 N (InBlocks L) ∧ ((q = .null ∧ t = [] ∧ mq = M) ∨
    ∃ nb, q = .obj nb 0 ∧ m0.blocks.size ≤ nb ∧ nb ∉ N ∧ ¬ K nb ∧ Alloced M ctx nb sz ∧
      Region M q t ∧ mq = without M nb)

/-- Before the first allocation. -/
theorem Reading.start (h : Tree wd K d m s v N0) (hk : KeptIn init K m) (hp : ParentsIn m)
    (hc : TallocParent m ctx) (ho : Outside K N0 ctx) (hL : ∀ i ∈ L, i < m.blocks.size ∧ i ∉ N0 ∧ ¬ K i) :
    Reading init wd K d m N0 L s ctx .null 0 [] v N0 m := by
  refine ⟨h, hk, hp, hc, fun c hq => ?_, hL, m, Moved.refl _ _ _, .inl ⟨rfl, rfl, rfl⟩⟩
  refine ⟨hc.block hq, ?_⟩
  cases ctx with
  | obj b o => cases hq; exact ho _ _ rfl
  | _ => cases hq

theorem Reading.new (h : Reading init wd K d m0 N0 L s ctx q sz t v N M) {i : Nat}
    (hi : i < m0.blocks.size) (hn : i ∉ N0) : i ∉ N := fun hc => by
  obtain ⟨mq, hm, -⟩ := h.buf
  exact (hm.own i hc).elim hn (by omega)

theorem Reading.le (h : Reading init wd K d m0 N0 L s ctx q sz t v N M) :
    m0.blocks.size ≤ M.blocks.size := by
  obtain ⟨mq, hm, ⟨-, -, rfl⟩ | ⟨nb, -, -, -, -, -, -, rfl⟩⟩ := h.buf
  · exact hm.size
  · have := hm.size; rwa [without_size] at this

theorem Reading.own (h : Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz t v N M) :
    m0.blocks.size ≤ nb ∧ nb ∉ N ∧ ¬ K nb ∧ Alloced M ctx nb sz ∧ Region M (.obj nb 0) t ∧
      Moved m0 (without M nb) N0 N (InBlocks L) := by
  obtain ⟨mq, hm, ⟨hc, -⟩ | ⟨nb', he, h1, h2, h3, h4, h5, rfl⟩⟩ := h.buf
  · cases hc
  · cases he; exact ⟨h1, h2, h3, h4, h5, hm⟩

/-- Room for `k` more bytes. -/
theorem Reading.room (h : Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz t v N M) {k : Nat} {o : Int}
    (hk : t.length + k ≤ sz) (ho : o = t.length) :
    Host.Writable M (.obj nb o) k 1 ∧ Outside K N (.obj nb o) := by
  obtain ⟨-, h2, h3, h4, -⟩ := h.own
  exact ⟨⟨_, _, rfl, h4.access (by omega) (by omega)⟩, fun b o he => by cases he; exact ⟨h2, h3⟩⟩

/-- `ta_xrealloc_size` of the function's allocation. -/
theorem Reading.grow (h : Reading init wd K d m0 N0 L s ctx q sz t v N M) {size : U64}
    (h0 : size.toNat ≠ 0) (hs : size.toNat < Mem.allocLimit) (hl : t.length ≤ size.toNat) :
    ∃ M' nb, (Talloc.ta_xrealloc_size ctx q size).run M = .ok (.obj nb 0, M') ∧
      Reading init wd K d m0 N0 L s ctx (.obj nb 0) size.toNat t v N M' ∧
      ∀ i ∈ L, M'.blocks[i]? = M.blocks[i]? := by
  have hle := h.le
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.new a b
  obtain ⟨h1, h2, h3, h4, h5, h6, mq, hm, hq⟩ := h
  have hcK : ∀ i ∈ (parentOf ctx).toList, ¬ K i ∧ i ∉ N ∧ i < m0.blocks.size := fun i hi => by
    have := h5 i (by simpa using hi)
    exact ⟨this.2.2, hN this.1 this.2.1, this.1⟩
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨nb, rfl, g1, g2, g3, g4, g5, rfl⟩
  · obtain ⟨M', e1, e2, e3, e4, e5⟩ := grow_null h4 h3 h0 hs
    have hoff : Off K mq (parentOf ctx).toList Nowhere := h2.off (fun i hi => (hcK i hi).1) fun _ _ h => h.elim
    have hnK : ¬ K mq.blocks.size := fun hc => absurd (h2.1 _ hc) (by omega)
    have hnN : mq.blocks.size ∉ N := fun hc => absurd (h1.apart _ hc).1 (by omega)
    refine ⟨M', _, e1, ⟨h1.moved e4 hoff fun i hi => ⟨fun hc => (hcK i hc).2.1 hi, fun _ h => h⟩,
      h2.moved e4 (fun i hi => (hcK i hi).1) (fun _ _ h => h.elim), h3.moved e4, ?_, h5, h6,
      _, hm.trans (moved_unchanged e3 _ _), .inr ⟨_, rfl, hle, hnN, hnK, e2, ?_, rfl⟩⟩,
      fun i hi => e5 i (Nat.lt_of_lt_of_le (h6 i hi).1 hle)⟩
    · rcases h4 with h | ⟨b, blk, a1, a2, a3⟩
      · exact .inl h
      · exact .inr ⟨b, blk, a1, (e5 b (Array.getElem?_eq_some_iff.mp a2).1).trans a2, a3⟩
    · exact (Host.Writable.nil ⟨_, _, rfl, e2.access (k := 0) (al := 1) (w := true) (o := 0) (by omega) (by omega)⟩)
  · by_cases hne : sz = size.toNat
    · subst hne
      exact ⟨M, nb, grow_same g4 h0 hs rfl, ⟨h1, h2, h3, h4, h5, h6, _, hm, .inr ⟨nb, rfl, g1, g2, g3, g4, g5, rfl⟩⟩,
        fun _ _ => rfl⟩
    have hcn : ∀ c, parentOf ctx = some c → c < M.blocks.size ∧ c ≠ nb := fun c hc => by
      have := h5 c hc; omega
    obtain ⟨M', e1, e2, e3, e4, e5, e6⟩ := grow_obj g4 h3 hcn h0 hs hne g5 hl
    have hA : ∀ i ∈ nb :: (parentOf ctx).toList, ¬ K i ∧ i ∉ N := fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨g3, g2⟩
      · exact ⟨(hcK i hi).1, (hcK i hi).2.1⟩
    have hoff : Off K M (nb :: (parentOf ctx).toList) Nowhere := h2.off (fun i hi => (hA i hi).1) fun _ _ h => h.elim
    have hnK : ¬ K M.blocks.size := fun hc => absurd (h2.1 _ hc) (by omega)
    have hnN : M.blocks.size ∉ N := fun hc => absurd (h1.apart _ hc).1 (by omega)
    refine ⟨M', _, e1, ⟨h1.moved e5 hoff fun i hi => ⟨fun hc => (hA i hc).2 hi, fun _ h => h⟩,
      h2.moved e5 (fun i hi => (hA i hi).1) (fun _ _ h => h.elim), h3.moved e5, ?_, h5, h6,
      _, hm.trans (moved_unchanged e4 _ _), .inr ⟨_, rfl, hle, hnN, hnK, e2, e3, rfl⟩⟩,
      fun i hi => e6 i (Nat.lt_of_lt_of_le (h6 i hi).1 hle) (by have := (h6 i hi).1; omega)⟩
    rcases h4 with h | ⟨b, blk, a1, a2, a3⟩
    · exact .inl h
    · refine .inr ⟨b, blk, a1, (e6 b (Array.getElem?_eq_some_iff.mp a2).1 ?_).trans a2, a3⟩
      exact (hcn b (by rw [a1]; rfl)).2

theorem parent_moved {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop} (h : TallocParent m ctx)
    (hm : Moved m m' A A' W) (hA : ∀ c, parentOf ctx = some c → c ∉ A) : TallocParent m' ctx := by
  rcases h with h | ⟨b, blk, rfl, a2, a3, a4⟩
  · exact .inl h
  · have hlt := (Array.getElem?_eq_some_iff.mp a2).1
    obtain ⟨blk', g1, g2, -⟩ := hm.old b hlt (hA b rfl)
    have he : m.blocks[b] = blk := by rw [Array.getElem?_eq_getElem hlt] at a2; exact Option.some.inj a2
    rw [he] at g2
    exact .inr ⟨b, blk', rfl, g1, (congrArg Block.live g2).trans a3, (congrArg Block.kind g2).trans a4⟩

/-- A call that read `t'` into the room after `t`. -/
theorem Reading.read (h : Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz t v N M) {o : Int} {k : Nat}
    (ho : o = t.length) (ha : After wd K d M s N (Span (.obj nb o) k) m' v') (hr : Region m' (.obj nb o) t') :
    ∃ N', Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz (t ++ t') v' N' m' ∧
      ∀ i ∈ L, m'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨N', hT, hm⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.own
  have hle := h.le
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.new a b
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have hsp : ∀ i j, Span (.obj nb o) k i j → i = nb := fun i j h => h.1
  have hnN : nb ∉ N' := fun hc => (hm.own nb hc).elim g2 (by have := g4.lt; omega)
  have hreg : Region m' (.obj nb 0) t := by
    obtain ⟨b, off, blk, he, hb, hl, ho0, hsz, hd⟩ := g5
    cases he
    have hlt := g4.lt
    obtain ⟨blk', a1, a2, a3, a4⟩ := hm.old nb hlt g2
    have he : M.blocks[nb] = blk := by rw [Array.getElem?_eq_getElem hlt] at hb; exact Option.some.inj hb
    rw [he] at a2 a3 a4
    refine ⟨nb, 0, blk', rfl, a1, (congrArg Block.live a2).trans hl, Int.le_refl _, by omega, fun i hi => ?_⟩
    rw [a4 _ (fun hs => ?_)]; exact hd i hi
    have := hs.2.1
    simp only [Int.toNat_zero] at this; omega
  refine ⟨N', ⟨hT, h2.moved hm (fun i hi => (h1.apart i hi).2) (fun i j hs => hsp i j hs ▸ g3), h3.moved hm,
    parent_moved h4 hm (fun c hc => hN (h5 c hc).1 (h5 c hc).2.1), h5, h6, _,
    g6.trans (hm.without g4.lt g2 (fun i j hs => .inl (hsp i j hs))),
    .inr ⟨nb, rfl, g1, hnN, g3, g4.moved hm g2, region_append hreg (ho ▸ hr), rfl⟩⟩, fun i hi => ?_⟩
  exact hm.same (Nat.lt_of_lt_of_le (h6 i hi).1 hle) (hN (h6 i hi).1 (h6 i hi).2.1)
    fun j hs => by have := hsp i j hs; have := (h6 i hi).1; omega

/-- A write to one of the function's own objects. -/
theorem Reading.wrote (h : Reading init wd K d m0 N0 L s ctx q sz t v N M) {c : Nat} {n : Nat} (hc : c ∈ L)
    (hm : Moved M m' [] [] (Span (.obj c 0) n)) : Reading init wd K d m0 N0 L s ctx q sz t v N m' := by
  have hle := h.le
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.new a b
  obtain ⟨h1, h2, h3, h4, h5, h6, mq, hq, hb⟩ := h
  obtain ⟨c1, c2, c3⟩ := h6 c hc
  have hsp : ∀ i j, Span (.obj c 0) n i j → i = c := fun i j h => h.1
  have hoff : Off K M [] (Span (.obj c 0) n) := h2.off (by simp) fun i j hs => hsp i j hs ▸ c3
  have hw : ∀ {A : List Nat}, Moved M m' A A (Span (.obj c 0) n) := fun {A} =>
    hm.widen (by simp) (by simp) (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h)
  refine ⟨h1.moved hm hoff fun i hi => ⟨by simp, fun j hs => hN c1 c2 (hsp i j hs ▸ hi)⟩,
    h2.moved hm (by simp) fun i j hs => hsp i j hs ▸ c3, h3.moved hm, parent_moved h4 hm (by simp), h5, h6, ?_⟩
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨nb, rfl, g1, g2, g3, g4, g5, rfl⟩
  · refine ⟨m', hq.trans (hw.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
      fun i j hs => .inr ?_), .inl ⟨rfl, rfl, rfl⟩⟩
    exact hsp i j hs ▸ hc
  · have hne : c ≠ nb := by omega
    refine ⟨_, hq.trans (hw.without g4.lt g2 fun i j hs => .inr ?_),
      .inr ⟨nb, rfl, g1, g2, g3, g4.moved hm (by simp), ?_, rfl⟩⟩
    · exact hsp i j hs ▸ hc
    · exact hm.region (by simp) (fun j hs => hne (hsp _ j hs).symm) g5

/-! ## What the caller gives -/

/-- The bytes a stream opened for partial reads has left are not `2 ^ 32 * k`
or one less than that, for `k ≥ 1`. mpv takes the number of bytes left and
one more as an `int` for the size of its first buffer; that would be 1 or 0,
from which the size never grows, and the C never returns. A stream with no
size is one with nothing left here. -/
def LeftOver {H : Type} (inst : host.Host H) (h : H) (v : stream_h.Stream) : Prop :=
  v.allow_partial_read = true → ∀ size h' v' pos, stream.stream_get_size inst h v = .ok (size, h', v') →
    stream.stream_tell v' = .ok pos → size.val - pos.val ≤ 0 ∨ 2 ≤ (size.val - pos.val + 1) % 2 ^ 32

/-! ## What the caller gets -/

/-- The function returned the `bstr` `a` for the port's `o`: `(bstr){0}` for
`None`; else a talloc allocation it made under `ctx`, of just the bytes of
the port's vector and a NUL, and their number. The stream is `v'`; and once
the caller frees that allocation, the memory is as a function that made
none leaves it (`After`). -/
def Handed (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (s : Ptr) (N : List Nat)
    (W : Nat → Nat → Prop) (ctx : Ptr) (a : Agg) (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))
    (m' : Mem) (v' : stream_h.Stream) : Prop :=
  match o with
  | none => (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 0)) ∧
      After wd K d m s N W m' v'
  | some t => ∃ nb, (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj nb 0) ∧
        Agg.get U64 a 8 = .ok (UInt.ofNat 64 t.val.length)) ∧
      m.blocks.size ≤ nb ∧ Alloced m' ctx nb (t.val.length + 1) ∧ ParentsIn m' ∧
      Region m' (.obj nb 0) (t.val ++ [0#u8]) ∧ After wd K d m s N W (without m' nb) v'

theorem Reading.handed (h : Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz (t ++ [0#u8]) v N M)
    {a : Agg} {o : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (ho : o.val = t) (hsz : sz = t.length + 1)
    (ha : a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj nb 0) ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 t.length)) :
    Handed wd K d m0 s N0 (InBlocks L) ctx a (some o) M v := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.own
  subst ho hsz
  refine ⟨nb, ha, g1, g4, h.parents, g5, N, ?_, g6⟩
  have hoff : Off K M [nb] Nowhere := h.kept.off (by simpa using g3) fun _ _ h => h.elim
  exact h.tree.moved (moved_kill (A' := []) (by simp) (by simp) (by simp) Nowhere) hoff
    fun i hi => ⟨by simp only [List.mem_singleton]; rintro rfl; exact g2 hi, fun _ h => h⟩

/-- The function freed its allocation. -/
theorem Reading.free (h : Reading init wd K d m0 N0 L s ctx (.obj nb 0) sz t v N M) :
    ∃ M', (Talloc.ta_free (.obj nb 0)).run M = .ok ((), M') ∧
      Reading init wd K d m0 N0 L s ctx .null 0 [] v N M' ∧ ∀ i ∈ L, M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.own
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.new a b
  have hm : Moved M (without M nb) [nb] [] Nowhere := moved_kill (A' := []) (by simp) (by simp) (by simp) Nowhere
  have hoff : Off K M [nb] Nowhere := h.kept.off (by simpa using g3) fun _ _ h => h.elim
  refine ⟨_, g4.free h.parents, ⟨h.tree.moved hm hoff
    fun i hi => ⟨by simp only [List.mem_singleton]; rintro rfl; exact g2 hi, fun _ h => h⟩,
    h.kept.moved hm (by simpa using g3) (fun _ _ h => h.elim), h.parents.moved hm,
    parent_moved h.par hm (fun c hc => ?_), h.pout, h.locs, _, g6, .inl ⟨rfl, rfl, rfl⟩⟩, fun i hi => ?_⟩
  · have := (h.pout c hc).1
    simp only [List.mem_singleton]; omega
  · have := (h.locs i hi).1
    rw [without_get, if_neg (by omega)]

theorem Reading.none (h : Reading init wd K d m0 N0 L s ctx .null sz t v N M) {a : Agg}
    (ha : a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 0)) :
    Handed wd K d m0 s N0 (InBlocks L) ctx a none M v := by
  obtain ⟨h1, -, -, -, -, -, mq, hm, ⟨-, -, rfl⟩ | ⟨nb, hc, -⟩⟩ := h
  · exact ⟨ha, N, h1, hm⟩
  · cases hc

/-! ## A callee that C calls and the port does not -/

/-- C's first part, where the port does nothing: it is undefined, or `Q`
holds after it. `(.ok ())` stands for a port that did not stop. -/
theorem _root_.Equiv.Sim.alone {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}
    {Q : β → Mem → Prop} {c : Nat → Achates.M β} {k : Nat → β → Achates.M α}
    (h : Sim (fun a M _ => Q a M) c m (.ok ())) (hk : ∀ a M, Q a M → Sim P (fun f => k f a) M r) :
    Sim P (fun f => c f >>= k f) m r := by
  refine Sim.cut (Q := fun a M _ => Q a M) ?_ hk
  rcases h with ⟨n, a, m', h1, h2⟩ | h | ⟨n, h1, e, h2⟩
  · exact .inl ⟨n, a, m', h1, h2⟩
  · exact .inr (.inl h)
  · simp at h2

/-- `stream_tell` where C calls it once more than the port. -/
theorem Tree.tell_alone {p : Ptr} {N : List Nat} (h : Tree wd K d m p v N) (h_statics : KeptIn init K m) :
    Sim (fun a M _ => M = m ∧ stream.stream_tell v = .ok (i64 a)) (fun fuel => Stream.Stream.Stream_h.stream_tell fuel p) m
      (.ok () : Aeneas.Std.Result Unit) := by
  obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h.held h_statics Nowhere
  generalize hP : (fun (a : Achates.I64) M (_ : Aeneas.Std.Result Unit) => M = m ∧ stream.stream_tell v = .ok (i64 a)) = P0
  tree_unfold
  tree_steps
  tree_math x hx hv
  tree_steps
  refine Sim.tail ?_
  tree_math z hz hzv
  subst hP
  refine Sim.leaf ⟨rfl, ?_⟩
  unfold stream.stream_tell
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  change Aeneas.Std.bind (v.pos + Aeneas.Std.UScalar.hcast .I64 v.buf_cur) _ = _
  rw [hx]
  exact (Aeneas.Std.bind_ok _ _).trans ((Aeneas.Std.bind_ok _ _).trans hz)

/-- What `stream_tell` gives does not depend on the private state. -/
theorem OnlyPriv.tell {v v' : stream_h.Stream} (h : OnlyPriv v v') : stream.stream_tell v' = stream.stream_tell v := by
  unfold OnlyPriv at h; rw [h]; rfl

theorem OnlyPriv.partial_ {v v' : stream_h.Stream} (h : OnlyPriv v v') : v'.allow_partial_read = v.allow_partial_read := by
  unfold OnlyPriv at h; rw [h]; rfl

/-! ## The function's own objects -/

/-- The function's own objects are an `int` at `nl`, and the blocks `O` of
16 bytes each, for the `bstr`s it returns; and it has done no more. -/
structure Owns (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (s ctx : Ptr)
    (v : stream_h.Stream) (N0 : List Nat) (nl : Nat) (O : List Nat) (M : Mem) : Prop where
  locals : Locals init wd K d m0 s v N0 (nl :: O) M
  parents : ParentsIn M
  par : TallocParent M ctx
  int : Host.Writable M (.obj nl 0) 4 4
  views : ∀ c ∈ O, Host.Writable M (.obj c 0) 16 8
  apart : (nl :: O).Nodup

theorem Owns.first (h : Tree wd K d m0 s v N0) (hk : KeptIn init K m0) (hp : ParentsIn m0)
    (hc : TallocParent m0 ctx) :
    ∃ M nl, (Mem.alloca 4 4).run m0 = .ok (.obj nl 0, M) ∧ Owns init wd K d m0 s ctx v N0 nl [] M := by
  obtain ⟨M, nb, h1, h2, h3, -, -, h6⟩ := (Locals.none h hk).push (sz := 4) (al := 4) (by decide)
  exact ⟨M, nb, h1, h2, hp.moved h6, parent_moved hc h6 (by simp), h3, by simp, by simp⟩

theorem Owns.more {nl : Nat} {O : List Nat} (h : Owns init wd K d m0 s ctx v N0 nl O M) :
    ∃ M' c, (Mem.alloca 16 8).run M = .ok (.obj c 0, M') ∧ Owns init wd K d m0 s ctx v N0 nl (O ++ [c]) M' := by
  obtain ⟨M', c, h1, h2, h3, -, h5, h6⟩ := h.locals.push (sz := 16) (al := 8) (by decide)
  refine ⟨M', c, h1, h2, h.parents.moved h6, parent_moved h.par h6 (by simp), h.int.moved h6 (by simp),
    fun i hi => ?_, ?_⟩
  · rcases List.mem_append.mp hi with hi | hi
    · exact (h.views i hi).moved h6 (by simp)
    · simp only [List.mem_singleton] at hi; subst hi; exact h3
  · have := h.apart
    rw [← List.cons_append]
    exact List.nodup_append.mpr ⟨this, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact h5 ha⟩

/-- The state while the function reads (`Reading`), with its own objects:
the `int` is `x`, or not yet one. -/
structure Gather (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem)
    (N0 : List Nat) (nl : Nat) (O : List Nat) (s ctx q : Ptr) (sz : Nat) (t : List Aeneas.Std.U8)
    (v : stream_h.Stream) (N : List Nat) (x : Option Achates.I32) (M : Mem) : Prop where
  read : Reading init wd K d m0 N0 (nl :: O) s ctx q sz t v N M
  int : Host.Writable M (.obj nl 0) 4 4
  val : ∀ y, x = some y → (Mem.load Achates.I32 (.obj nl 0)).run M = .ok (y, M)
  views : ∀ c ∈ O, Host.Writable M (.obj c 0) 16 8
  apart : (nl :: O).Nodup

variable {nl : Nat} {O : List Nat} {x : Option Achates.I32}

theorem Owns.gather (h : Owns init wd K d m0 s ctx v N0 nl O M) (ho : Outside K N0 ctx) :
    Gather init wd K d M N0 nl O s ctx .null 0 [] v N0 none M :=
  ⟨Reading.start h.locals.tree h.locals.kept h.parents h.par ho fun i hi =>
    ⟨(h.locals.apart i hi).2.2, (h.locals.apart i hi).1, (h.locals.apart i hi).2.1⟩,
    h.int, by simp, h.views, h.apart⟩

theorem writable_same {m m' : Mem} {b n al : Nat} {o : Int} (h : m'.blocks[b]? = m.blocks[b]?)
    (hw : Host.Writable m (.obj b o) n al) : Host.Writable m' (.obj b o) n al := by
  obtain ⟨_, _, he, h1⟩ := hw
  cases he
  refine ⟨_, _, rfl, ?_⟩
  unfold AccessOk at h1 ⊢
  rwa [h]

theorem load_same {m m' : Mem} {b : Nat} {y : Achates.I32} (h : m'.blocks[b]? = m.blocks[b]?)
    (hl : (Mem.load Achates.I32 (.obj b 0)).run m = .ok (y, m)) :
    (Mem.load Achates.I32 (.obj b 0)).run m' = .ok (y, m') := by
  rw [run_load_local h, hl]; rfl

theorem Gather.carry (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {q' : Ptr} {sz' : Nat}
    {N' : List Nat} (hr : Reading init wd K d m0 N0 (nl :: O) s ctx q' sz' t' v' N' m')
    (hs : ∀ i ∈ nl :: O, m'.blocks[i]? = M.blocks[i]?) :
    Gather init wd K d m0 N0 nl O s ctx q' sz' t' v' N' x m' :=
  ⟨hr, writable_same (hs nl (by simp)) h.int, fun y hy => load_same (hs nl (by simp)) (h.val y hy),
    fun c hc => writable_same (hs c (by simp [hc])) (h.views c hc), h.apart⟩

/-- The `int` is declared, or takes a value. -/
theorem Gather.undefine (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) :
    ∃ M', (Mem.undefine (.obj nl 0) 4).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx q sz t v N none M' := by
  obtain ⟨_, _, he, hok⟩ := id h.int
  cases he
  have hok' : AccessOk M nl 0 (Array.replicate 4 MByte.undef).size 1 true := by
    rw [Array.size_replicate]
    unfold AccessOk at hok ⊢
    split at hok
    · exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact hok
  have hm : Moved M (wr M nl 0 (Array.replicate 4 MByte.undef)) [] [] (Span (.obj nl 0) 4) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  refine ⟨_, ?_, ⟨h.read.wrote (by simp) hm, h.int.moved hm (by simp), by simp,
    fun c hc => (h.views c hc).moved hm (by simp), h.apart⟩⟩
  unfold Mem.undefine Mem.fill
  rw [run_storeBytes_if, if_pos hok']

theorem Gather.set (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) (y : Achates.I32) :
    ∃ M', (Mem.store (.obj nl 0) y).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx q sz t v N (some y) M' := by
  obtain ⟨_, _, he, hok⟩ := id h.int
  cases he
  have hsz : (CVal.encode y).size = 4 := CStr.size_encode_sint _
  have hm : Moved M (wr M nl 0 (CVal.encode y)) [] [] (Span (.obj nl 0) 4) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by omega⟩
  have hs : (Mem.store (.obj nl 0) y).run M = .ok ((), wr M nl 0 (CVal.encode y)) := by
    rw [run_store_if _ _ _ _ rfl, if_pos (by rw [hsz]; exact hok)]
  refine ⟨_, hs, ⟨h.read.wrote (by simp) hm, h.int.moved hm (by simp), ?_,
    fun c hc => (h.views c hc).moved hm (by simp), h.apart⟩⟩
  rintro _ ⟨⟩
  exact run_load_wr_same M nl 0 _ y (by rw [hsz]; exact hok) hsz (Loop.decode_encode_sint (by decide) y)

/-- The function returns a `bstr` made in one of its own objects. -/
theorem Gather.literal (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {c : Nat} (hc : c ∈ O)
    (p : Ptr) (n : U64) (hn : CVal.noBytes p = none) (hd : CVal.decode (CVal.encode p) = .ok p) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) p).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) n).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok p ∧ Agg.get U64 a 8 = .ok n) ∧
      Reading init wd K d m0 N0 (nl :: O) s ctx q sz t v N m3 := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := bstr_literal (h.views c hc) p n hn hd
  exact ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h.read.wrote (by simp [hc]) h7⟩

/-- The stream's own blocks, to do the steps on its struct. -/
theorem Gather.held {b : Nat} (h : Gather init wd K d m0 N0 nl O (.obj b 0) ctx q sz t v N x M) :
    ∃ r pp P, N = b :: r :: P ∧
      Held init wd K d M N Nowhere b r pp P v (numsOf v) v.buffer.val v.buf_end.val v.buffer_mask.val M := by
  obtain ⟨b', r, pp, P, he, h1, h2⟩ := h.read.tree.held h.read.kept Nowhere
  cases he
  exact ⟨r, pp, P, h1, h2⟩

/-- The test of `s->allow_partial_read`. -/
theorem Gather.asks {b : Nat} (h : Gather init wd K d m0 N0 nl O (.obj b 0) ctx q sz t v N x M) :
    (Ptr.add (.obj b 0) 1 145).run M = .ok (.obj b 145, M) ∧
      (Mem.loadBits (.obj b 145) 0 1).run M = .ok (v.allow_partial_read.toNat, M) := by
  obtain ⟨r, pp, P, -, hS⟩ := h.held
  exact ⟨hS.struct.add _ (by decide), hS.struct.load_allow_partial_read⟩

theorem Gather.after (h : Gather init wd K d m0 N0 nl O s ctx .null 0 [] v N x M)
    (ha : After wd K d M s N Nowhere m' v') :
    ∃ N', Gather init wd K d m0 N0 nl O s ctx .null 0 [] v' N' x m' := by
  obtain ⟨N', hT, hm⟩ := ha
  have hle := h.read.le
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.read.new a b
  have hs : ∀ i ∈ nl :: O, m'.blocks[i]? = M.blocks[i]? := fun i hi =>
    hm.same (Nat.lt_of_lt_of_le (h.read.locs i hi).1 hle) (hN (h.read.locs i hi).1 (h.read.locs i hi).2.1)
      fun j hs => hs.elim
  obtain ⟨h1, h2, h3, h4, h5, h6, mq, hq, ⟨-, -, rfl⟩ | ⟨nb, hc, -⟩⟩ := h.read
  · exact ⟨N', h.carry ⟨hT, h2.moved hm (fun i hi => (h1.apart i hi).2) (fun _ _ h => h.elim), h3.moved hm,
      parent_moved h4 hm (fun c hc => hN (h5 c hc).1 (h5 c hc).2.1), h5, h6, m',
      hq.trans (hm.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h) fun _ _ h => h.elim),
      .inl ⟨rfl, rfl, rfl⟩⟩ hs⟩
  · cases hc

/-- `ta_xrealloc_size` to the size `y`, an `int` that is no more than C's
largest allocation once it is a `size_t`. -/
theorem Gather.grow (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {y : Aeneas.Std.I32}
    (h0 : y.val ≠ 0) (hs : (SInt.toU 64 (imI32 y)).toNat < Mem.allocLimit) (hl : (t.length : Int) ≤ y.val ∨ t = []) :
    0 < y.val ∧ y.val < 2 ^ 26 ∧ ∃ M' nb, (Talloc.ta_xrealloc_size ctx q (SInt.toU 64 (imI32 y))).run M = .ok (.obj nb 0, M') ∧
      Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) y.val.toNat t v N x M' := by
  have h1 : (SInt.toU 64 (imI32 y)).toNat = (y.val % 2 ^ 64).toNat := by
    change (BitVec.signExtend 64 y.bv).toNat = _
    unfold BitVec.signExtend; rw [BitVec.toNat_ofInt]; rfl
  have h2 := ImageOmega.i32_in y
  have h3 : 0 < y.val ∧ y.val < 2 ^ 26 := by
    unfold Mem.allocLimit at hs; omega
  have h4 : (SInt.toU 64 (imI32 y)).toNat = y.val.toNat := by omega
  obtain ⟨M', nb, g1, g2, g3⟩ := h.read.grow (size := SInt.toU 64 (imI32 y)) (by omega) hs
    (by rcases hl with hl | rfl <;> [omega; exact Nat.zero_le _])
  rw [h4] at g2
  exact ⟨h3.1, h3.2, M', nb, g1, h.carry g2 g3⟩

theorem Gather.loc (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) (p : Ptr) :
    (Talloc.ta_dbg_set_loc (.obj nb 0) p).run M = .ok (.obj nb 0, M) :=
  run_ta_dbg_set_loc h.read.own.2.2.2.1.parent p

/-- The place past the bytes so far. -/
theorem Gather.past (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {y : Aeneas.Std.I32}
    (h0 : 0 ≤ y.val ∧ y.val ≤ sz) :
    (Ptr.add (.obj nb 0) 1 (SInt.toInt (imI32 y))).run M = .ok (.obj nb y.val, M) := by
  obtain ⟨blk, h1, h2, -, -, -, -, -, h8⟩ := h.read.own.2.2.2.1.block
  have hi : SInt.toInt (imI32 y) = y.val := rfl
  rw [run_add h1 h2 (by rw [hi]; omega) (by rw [hi]; omega), hi]
  simp

theorem Gather.free (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) :
    ∃ M', (Talloc.ta_free (.obj nb 0)).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx .null 0 [] v N x M' := by
  obtain ⟨M', g1, g2, g3⟩ := h.read.free
  exact ⟨M', g1, h.carry g2 g3⟩

/-- What a callee read past the bytes so far. -/
theorem Gather.more (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {o : Int} {k : Nat}
    (ho : o = t.length) (ha : After wd K d M s N (Span (.obj nb o) k) m' v') (hr : Region m' (.obj nb o) t') :
    ∃ N', Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ t') v' N' x m' := by
  obtain ⟨N', g1, g2⟩ := h.read.read ho ha hr
  exact ⟨N', h.carry g1 g2⟩

/-- Fewer of the bytes. -/
theorem Gather.cut (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) (k : Nat) :
    Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t.take k) v N x M := by
  refine h.carry ?_ fun _ _ => rfl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.read.own
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h.read
  exact ⟨h1, h2, h3, h4, h5, h6, _, g6, .inr ⟨nb, rfl, g1, g2, g3, g4, region_prefix g5 k, rfl⟩⟩

/-- `memset(buf + total, 0, 1)`. -/
theorem Gather.nul (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {o : Int}
    (ho : o = t.length) (hs : t.length + 1 ≤ sz) {n : U64} (hn : n.toNat = 1) :
    ∃ M' N', (Libc.memset (.obj nb o) 0 n).run M = .ok (.obj nb o, M') ∧
      Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ [0#u8]) v N' x M' := by
  obtain ⟨g1, g2, g3, g4, -⟩ := h.read.own
  have hok : AccessOk M nb o 1 1 true := g4.access (by omega) (by omega)
  have hok' : AccessOk M nb o (Array.replicate 1 (MByte.byte 0)).size 1 true := by simpa using hok
  have hm : Moved M (wr M nb o (Array.replicate 1 (MByte.byte 0))) N N (Span (.obj nb o) 1) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  have hsp : ∀ i j, Span (.obj nb o) 1 i j → i = nb := fun i j h => h.1
  have hoff : Off K M [] (Span (.obj nb o) 1) := h.read.kept.off (by simp) fun i j hs => hsp i j hs ▸ g3
  have hm' : Moved M (wr M nb o (Array.replicate 1 (MByte.byte 0))) [] [] (Span (.obj nb o) 1) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  have hT := h.read.tree.moved hm' hoff fun i hi => ⟨by simp, fun j hs => g2 (hsp i j hs ▸ hi)⟩
  have hr : Region (wr M nb o (Array.replicate 1 (MByte.byte 0))) (.obj nb o) [0#u8] := by
    have h0 : Region M (.obj nb o) [] := (h.read.room (k := 1) hs ho).1.nil
    exact region_wr_after (a := []) (d := [0#u8]) h0 (by simp) hok
  obtain ⟨N', g⟩ := h.more ho ⟨N, hT, hm⟩ hr
  refine ⟨_, N', ?_, g⟩
  obtain ⟨blk, b1, b2, -, -, b5, -, -, b8⟩ := g4.block
  have ha := run_access (al := 1) (w := true) (n := 1) (off := o) b1 b2 (by omega) (by omega) (fun _ => b5) (.inl (Nat.le_refl _))
  unfold Libc.memset
  rw [hn]
  simp only [CStr.ptr_obj_beq_null, Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_bind, run_discard ha,
    except_bind_ok]
  unfold Mem.fill
  rw [run_storeBytes_if, if_pos (by simpa using hok)]
  rfl

/-- The end of the function with its allocation. -/
theorem Gather.done (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ [0#u8]) v N x M) {c : Nat}
    (hc : c ∈ O) {o : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (ho : o.val = t) (hsz : sz = t.length + 1)
    {y : Aeneas.Std.I32} (hy : y.val = t.length) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) (.obj nb 0 : Ptr)).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) (SInt.toU 64 (imI32 y))).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      Handed wd K d m0 s N0 (InBlocks (nl :: O)) ctx a (some o) m3 v := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.literal hc (.obj nb 0) (SInt.toU 64 (imI32 y)) rfl (Loop.decode_encode_obj _ _)
  refine ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h7.handed ho hsz ?_⟩
  rw [show SInt.toU 64 (imI32 y) = UInt.ofNat 64 t.length from ?_] at h6
  · exact h6
  · refine congrArg UInt.mk (BitVec.eq_of_toNat_eq ?_)
    change (BitVec.signExtend 64 y.bv).toNat = _
    unfold BitVec.signExtend
    rw [show y.bv.toInt = (t.length : Int) from hy, BitVec.ofInt_natCast]

/-- The end of the function without one. -/
theorem Gather.none (h : Gather init wd K d m0 N0 nl O s ctx .null sz t v N x M) {c : Nat} (hc : c ∈ O) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) Ptr.null).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) (SInt.toU 64 (0 : Achates.I32))).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      Handed wd K d m0 s N0 (InBlocks (nl :: O)) ctx a none m3 v := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.literal hc .null (SInt.toU 64 (0 : Achates.I32)) rfl rfl
  exact ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h7.none h6⟩

/-! ## The port's vector -/

/-- `Vec::resize` with zeros, which cannot fail for a length that is one. -/
theorem port_resize (t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∃ t' : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8,
      Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 t n 0#u8 = .ok t' ∧
      t'.val.length = n.val ∧ ∀ k, k ≤ t.val.length → k ≤ n.val → t'.val.take k = t.val.take k := by
  obtain ⟨t', h1, h2⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.resize_spec Aeneas.Std.core.clone.CloneU8 t n 0#u8 rfl)
  refine ⟨t', h1, by rw [h2, List.resize_length], fun k h3 h4 => ?_⟩
  rw [h2]
  unfold List.resize
  rw [if_pos (Nat.zero_le _), List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    Nat.min_eq_left h4]

/-- The rest of a vector, and the vector with bytes put back in its place. -/
theorem port_vec_from {t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {i : Aeneas.Std.Usize} (h : i.val ≤ t.val.length) :
    ∃ (s1 : Aeneas.Std.Slice Aeneas.Std.U8) (back : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
      Aeneas.Std.alloc.vec.Vec.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) t { start := i } =
        .ok (s1, back) ∧ s1.length + i.val = t.val.length ∧
      ∀ s' : Aeneas.Std.Slice Aeneas.Std.U8, s'.val.length = s1.length → (back s').val = t.val.take i.val ++ s'.val := by
  refine ⟨t.slice.drop i, fun s' => ⟨.from (List.setSlice! t.val i.val s'.val) (by simp)⟩, ?_, ?_, fun s' hs => ?_⟩
  · simp only [Aeneas.Std.alloc.vec.Vec.index_mut, Aeneas.Std.core.slice.index.Slice.index_mut,
      Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [if_pos (show i.val ≤ t.slice.length from h)]
    simp only [Aeneas.Std.bind_tc_ok]
    rfl
  · change (t.slice.drop i).val.length + i.val = t.val.length
    rw [show (t.slice.drop i).val = t.val.drop i.val by simp; rfl, List.length_drop]
    exact Nat.sub_add_cancel h
  · change (Aeneas.Std.Slice.from (List.setSlice! t.val i.val s'.val) _).val = _
    rw [Aeneas.Std.Slice.from_val]
    have h1 : (t.slice.drop i).length = t.val.length - i.val := by
      change (t.slice.drop i).val.length = _
      rw [show (t.slice.drop i).val = t.val.drop i.val by simp; rfl, List.length_drop]
    simp only [List.setSlice!]
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (Nat.le_refl _), List.drop_of_length_le (by omega),
      List.append_nil]

/-! ## The port's loop

Aeneas writes the port's one loop twice, once for each way to it: in the one
the stream is taken apart into its members. Both are a fixed point of
`wholeRound`, and after both the port does `wholeRest`. -/

/-- What the port's loop is from one round to the next. -/
abbrev WholeLoop (H : Type) : Type :=
  H → stream_h.Stream → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.I32 →
    Aeneas.Std.Result (H × stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32)

/-- One round of the port's loop, that goes on with `go`. -/
def wholeRound {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (go : WholeLoop H) : WholeLoop H :=
  fun h s bufsize total_read buf state => do
    if state = 0#i32
    then
      let i ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize bufsize)
      let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i 0#u8
      let i1 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read)
      let (s1, index_mut_back) ←
        Aeneas.Std.alloc.vec.Vec.index_mut (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice
          Aeneas.Std.U8) buf1 { start := i1 }
      let i2 ← bufsize - total_read
      let (readsize, h1, s2, s3) ← stream.stream_read inst h s s1 i2
      let total_read1 ← total_read + readsize
      let state1 ← stream.read_complete_state s2.allow_partial_read total_read1 bufsize max_size
      if state1 = 0#i32
      then
        let i3 ← bufsize >>> 1#i32
        let i4 ← bufsize + i3
        let i5 ← max_size + 1#i32
        let bufsize1 ← stream.min_int i4 i5
        let buf2 := index_mut_back s3
        go h1 s2 bufsize1 total_read1 buf2 state1
      else
        let buf2 := index_mut_back s3
        go h1 s2 bufsize total_read1 buf2 state1
    else Aeneas.Std.Result.ok (h, s, total_read, buf, state)

/-- Half of an `int`, on both sides. -/
theorem half_both (x : Aeneas.Std.I32) : ∃ y : Aeneas.Std.I32,
    (x >>> 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok y ∧
      SInt.shr (imI32 x) (SInt.toInt (1 : Achates.I32)) = .ok (imI32 y) ∧ y.val = x.val / 2 := by
  refine ⟨⟨x.bv.sshiftRight 1⟩, rfl, rfl, ?_⟩
  change (x.bv.sshiftRight 1).toInt = x.bv.toInt / 2
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

/-- Where the port's loop goes after a round. -/
theorem port_state (p : Bool) (t b m : Aeneas.Std.I32) : ∃ st, stream.read_complete_state p t b m = .ok st ∧
    ((m.val ≤ t.val ∧ p = true → st = 1#i32) ∧ (¬ (m.val ≤ t.val ∧ p = true) → t.val < b.val → st = 2#i32) ∧
      (¬ (m.val ≤ t.val ∧ p = true) → ¬ t.val < b.val → m.val < b.val → st = 3#i32) ∧
      (¬ (m.val ≤ t.val ∧ p = true) → ¬ t.val < b.val → ¬ m.val < b.val → st = 0#i32)) := by
  unfold stream.read_complete_state
  have e1 : (t ≥ m) ↔ m.val ≤ t.val := Iff.rfl
  have e2 : (t < b) ↔ t.val < b.val := Iff.rfl
  have e3 : (b > m) ↔ m.val < b.val := Iff.rfl
  simp only [e1, e2, e3]
  by_cases h1 : m.val ≤ t.val <;> cases p <;> by_cases h2 : t.val < b.val <;> by_cases h3 : m.val < b.val <;>
    simp [h1, h2, h3]

theorem wholeRound_end {H : Type} {inst : host.Host H} {max_size : Aeneas.Std.I32} {go : WholeLoop H}
    (hgo : go = wholeRound inst max_size go) {st : Aeneas.Std.I32} (hst : st ≠ 0#i32) (h : H) (s : stream_h.Stream)
    (b t : Aeneas.Std.I32) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : go h s b t v st = .ok (h, s, t, v, st) := by
  rw [hgo]; unfold wholeRound; exact if_neg hst

/-- The port after its loop. -/
def wholeEnd {H : Type} (max_size : Aeneas.Std.I32) :
    H × stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H × stream_h.Stream) :=
  fun (h2, s2, total_read, buf, state) => do
    if state = 3#i32
    then Aeneas.Std.Result.ok (none, h2, s2)
    else
      let total_read1 ←
        if state = 1#i32
        then Aeneas.Std.Result.ok max_size
        else Aeneas.Std.Result.ok total_read
      let i4 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
      let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i4 0#u8
      Aeneas.Std.Result.ok (some buf1, h2, s2)

/-- The port from its loop on. -/
def wholeRest {H : Type} (max_size : Aeneas.Std.I32) (go : WholeLoop H) (h : H) (s : stream_h.Stream)
    (size : Aeneas.Std.I64) : Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H × stream_h.Stream) :=
  Aeneas.Std.bind (stream.read_complete_bufsize s size max_size) fun bufsize =>
    Aeneas.Std.bind (go h s bufsize 0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32) (wholeEnd max_size)

/-- The loop as it stands. -/
def wholeLoop {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) : WholeLoop H :=
  fun h s bufsize total_read buf state =>
    stream.stream_read_complete_loop1 inst h s max_size bufsize total_read buf state

theorem wholeLoop_eq {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) :
    wholeLoop inst max_size = wholeRound inst max_size (wholeLoop inst max_size) := by
  funext h s bufsize total_read buf state
  unfold wholeLoop wholeRound
  rw [stream.stream_read_complete_loop1]

/-- The loop on the members of the stream, with the stream put together
after it. -/
def wholeApart {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) : WholeLoop H :=
  fun h s1 bufsize total_read buf state => do
    let (h2, sir, fbf, wbf, sf, gsf, cf, cf1, i4, i5, i6, i7, p, v, v1, o,
      o1, o2, o3, o4, b, b1, b2, b3, b4, b5, b6, b7, b8, b9, ml, mg, c, i8,
      i9, i10, i11, i12, i13, i14, v2, total_read, buf, state) ←
      stream.stream_read_complete_loop0 inst h s1.info
        s1.fill_buffer s1.write_buffer s1.seek s1.get_size s1.control
        s1.close s1.pos s1.eof s1.mode s1.stream_origin s1.priv_
        s1.url s1.path s1.effective_url s1.mime_type s1.server_filename
        s1.demuxer s1.lavf_type s1.streaming s1.seekable s1.fast_skip
        s1.is_network s1.is_local_fs s1.is_directory s1.is_regular
        s1.access_references s1.allow_partial_read s1.autoprobed
        s1.log s1.global s1.cancel s1.total_unbuffered_read_bytes
        s1.total_stream_seeks s1.requested_buffer_size s1.buf_start
        s1.buf_cur s1.buf_end s1.buffer_mask s1.buffer max_size bufsize
        total_read buf state
    Aeneas.Std.Result.ok (h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5 i6
      i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8 i9
      i10 i11 i12 i13 i14 v2, total_read, buf, state)

theorem bind_under {γ δ ε : Type} {x : Aeneas.Std.Result δ} {f : δ → Aeneas.Std.Result ε}
    {g : ε → Aeneas.Std.Result γ} {f' : δ → Aeneas.Std.Result γ} (h : ∀ a, Aeneas.Std.bind (f a) g = f' a) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g = Aeneas.Std.bind x f' :=
  (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind x) (funext h))

theorem wholeApart_eq {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) :
    wholeApart inst max_size = wholeRound inst max_size (wholeApart inst max_size) := by
  funext h s bufsize total_read buf state
  conv => lhs; unfold wholeApart; rw [stream.stream_read_complete_loop0]
  unfold wholeRound
  by_cases h0 : state = 0#i32
  · rw [if_pos h0, if_pos h0]
    refine bind_under fun x1 => bind_under fun x2 => bind_under fun x3 => bind_under fun x4 => ?_
    refine bind_under fun x5 => ?_
    cases s
    refine bind_under fun x6 => bind_under fun x7 => bind_under fun x8 => ?_
    by_cases h1 : x8 = 0#i32
    · rw [if_pos h1, if_pos h1]
      refine bind_under fun x9 => bind_under fun x10 => bind_under fun x11 => bind_under fun x12 => ?_
      rfl
    · rw [if_neg h1, if_neg h1]
      rfl
  · rw [if_neg h0, if_neg h0]
    cases s
    exact Aeneas.Std.bind_ok _ _

theorem wholeRest_loop {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (h1 : H) (s1 : stream_h.Stream)
    (size : Aeneas.Std.I64) :
    wholeRest max_size (wholeLoop inst max_size) h1 s1 size = (do
      let bufsize ← stream.read_complete_bufsize s1 size max_size
      let (h2, s2, total_read, buf, state) ←
        stream.stream_read_complete_loop1 inst h1 s1 max_size bufsize
          0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32
      if state = 3#i32
      then Aeneas.Std.Result.ok (none, h2, s2)
      else
        let total_read1 ←
          if state = 1#i32
          then Aeneas.Std.Result.ok max_size
          else Aeneas.Std.Result.ok total_read
        let i4 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
        let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i4 0#u8
        Aeneas.Std.Result.ok (some buf1, h2, s2)) := rfl

theorem wholeRest_apart {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (h1 : H) (s1 : stream_h.Stream)
    (size : Aeneas.Std.I64) :
    wholeRest max_size (wholeApart inst max_size) h1 s1 size = (do
      let bufsize ← stream.read_complete_bufsize s1 size max_size
      let (h2, sir, fbf, wbf, sf, gsf, cf, cf1, i4, i5, i6, i7, p, v, v1, o,
        o1, o2, o3, o4, b, b1, b2, b3, b4, b5, b6, b7, b8, b9, ml, mg, c, i8,
        i9, i10, i11, i12, i13, i14, v2, total_read, buf, state) ←
        stream.stream_read_complete_loop0 inst h1 s1.info
          s1.fill_buffer s1.write_buffer s1.seek s1.get_size s1.control
          s1.close s1.pos s1.eof s1.mode s1.stream_origin s1.priv_
          s1.url s1.path s1.effective_url s1.mime_type s1.server_filename
          s1.demuxer s1.lavf_type s1.streaming s1.seekable s1.fast_skip
          s1.is_network s1.is_local_fs s1.is_directory s1.is_regular
          s1.access_references s1.allow_partial_read s1.autoprobed
          s1.log s1.global s1.cancel s1.total_unbuffered_read_bytes
          s1.total_stream_seeks s1.requested_buffer_size s1.buf_start
          s1.buf_cur s1.buf_end s1.buffer_mask s1.buffer max_size bufsize
          0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32
      if state = 3#i32
      then
        Aeneas.Std.Result.ok (none, h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5 i6
          i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8 i9
          i10 i11 i12 i13 i14 v2)
      else
        let total_read1 ←
          if state = 1#i32
          then Aeneas.Std.Result.ok max_size
          else Aeneas.Std.Result.ok total_read
        let i15 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
        let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i15 0#u8
        Aeneas.Std.Result.ok (some buf1, h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5
          i6 i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8
          i9 i10 i11 i12 i13 i14 v2)) :=
  congrArg (Aeneas.Std.bind _) (funext fun _ => bind_under fun _ => Aeneas.Std.bind_ok _ _)

/-- The function's own objects end where it returns. -/
theorem Locals.pop_handed {γ : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M Agg}
    {g : Aeneas.Std.Result γ} {o : γ → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {f : γ → stream_h.Stream}
    (hb : Sim (Ret fun x m' y => Handed wd K d M s N0 (InBlocks L) ctx x (o y) m' (f y)) body M g) :
    Sim (Ret fun x m' y => Handed wd K d m0 s N0 Nowhere ctx x (o y) m' (f y))
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g := by
  have pop : ∀ {m' : Mem} {v'}, After wd K d M s N0 (InBlocks L) m' v' → After wd K d m0 s N0 Nowhere (killAll m' L) v' := by
    rintro m' v' ⟨N', hT, hm⟩
    have hN' : ∀ i ∈ N', i ∉ L := fun i hi hl => by
      rcases hm.own i hi with h1 | h1
      · exact (h.apart i hl).1 h1
      · exact absurd (h.apart i hl).2.2 (by omega)
    have hx : Moved m' (killAll m' L) (L ++ N') N' Nowhere :=
      moved_killAll (by simp +contextual) (fun i hi => ⟨by simp [hi], hN' i hi⟩)
        (fun i hi hn => (List.mem_append.mp hi).resolve_right hn) _
    have hx' : Moved m' (killAll m' L) L [] Nowhere :=
      moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) _
    have hkept : KeptIn init K m' := h.kept.moved hm (fun i hi => (h.tree.apart i hi).2)
      (fun i j hi => (h.apart i hi).2.1)
    refine ⟨N', hT.moved hx' (hkept.off (fun i hi => (h.apart i hi).2.1) fun _ _ h => h.elim)
      (fun i hi => ⟨hN' i hi, fun _ h => h⟩), ?_⟩
    refine h.moved.trans (Moved.trans (hm.widen (by simp +contextual) (by simp +contextual) (fun i hi => ?_)
      (fun i hi hn => ?_) (fun i j hi => .inl (by simp only [List.mem_append]; exact .inl hi))) hx)
    · simp only [List.mem_append] at hi ⊢; tauto
    · simp only [List.mem_append, not_or] at hi hn; tauto
  refine Sim.cut hb ?_
  rintro x m' ⟨y, hy, hq⟩
  refine Sim.step (run_popFrame_map m' L) (Sim.leaf ⟨y, hy, ?_⟩)
  cases he : o y with
  | none =>
    rw [he] at hq
    change Handed wd K d m0 s N0 Nowhere ctx x (o y) _ (f y)
    rw [he]; exact ⟨hq.1, pop hq.2⟩
  | some t =>
    rw [he] at hq
    obtain ⟨nb, h1, h2, h3, h4, h5, h6⟩ := hq
    have hnL : nb ∉ L := fun hc => absurd (h.apart nb hc).2.2 (by omega)
    have hx : Moved m' (killAll m' L) L [] Nowhere :=
      moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) _
    change Handed wd K d m0 s N0 Nowhere ctx x (o y) _ (f y)
    rw [he]
    refine ⟨nb, h1, Nat.le_trans h.moved.size h2, h3.moved hx hnL, h4.moved hx,
      hx.region hnL (fun _ h => h) h5, ?_⟩
    have hc : without (killAll m' L) nb = killAll (without m' nb) L := by
      have : (without (killAll m' L) nb).blocks = (killAll (without m' nb) L).blocks := by
        apply Array.ext_getElem?
        intro i
        rw [without_get, killAll_get, killAll_get, without_get]
        by_cases hi : nb = i
        · subst hi; simp [hnL]
        · simp [hi]
      cases h1 : without (killAll m' L) nb; cases h2 : killAll (without m' nb) L
      rw [h1, h2] at this
      simp only at this
      simp_all [without, killAll]
    rw [hc]
    exact pop h6

end StreamGen
end Equiv
