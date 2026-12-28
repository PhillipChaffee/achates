import Equiv.CookieText
import Equiv.NetHost
import Equiv.SimDict

/-!
# The memory of `mp_setup_av_network_options`

The function has one local, a buffer of 80 bytes, and one empty talloc
allocation; everything it asks of mpv is allocated under that and ends with
it. What stays of the call is the dictionary it was given.

* `Setup dicts m p d M`: the memory between two steps of a call from `m`;
* `Headers`: the same with the text the header lines are put together in;
* `OptsIn`: the options, in blocks the call made.
-/

namespace Equiv
open Achates

/-- The memory of `mp_setup_av_network_options`, called at `m`, between two
of its steps: the caller's memory but for the dictionary's pointer at `p`,
which stands for `d`; the buffer; the empty allocation; and allocations under
it. -/
structure Setup (dicts : Ptr → Dict → Prop) (m : Mem) (p : Ptr) (d : Dict) (M : Mem) : Prop where
  size : m.blocks.size + 2 ≤ M.blocks.size
  old : ∀ i (h : i < m.blocks.size), ∃ blk', M.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧ blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ [(p, 8)], ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?
  dict : DictAt dicts M p d
  here : ∃ b o, p = .obj b o ∧ b < m.blocks.size
  buf : ∃ blk, M.blocks[m.blocks.size]? = some blk ∧ blk.live = true ∧ blk.kind = .stack ∧
    blk.readonly = false ∧ blk.align = 1 ∧ blk.data.size = 80 ∧ blk.parent = none ∧ blk.dtor = none
  tmp : ∃ blk, M.blocks[m.blocks.size + 1]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.dtor = none ∧ blk.parent = none
  kids : Below (some (m.blocks.size + 1)) (m.blocks.size + 2) M.blocks.size M

/-- `p` is NULL and the port has no string, or it is the port's, in a block
of `K`. -/
def OptTextIn (K : Nat → Prop) (m : Mem) (p : Ptr) : Option (Aeneas.Std.Slice Aeneas.Std.U8) → Prop
  | none => p = .null
  | some s => ∃ b o, p = .obj b o ∧ K b ∧ IsCStr m p s

/-- A block from `lo` on and before `hi`. -/
def Mid (lo hi i : Nat) : Prop := lo ≤ i ∧ i < hi

/-- The options at `p`, a block from `lo` on and before `hi`, as are their
texts'. -/
def OptsIn (lo hi : Nat) (M : Mem) (p : Ptr) (y : rmpv_stream.network.MpNetworkOpts) : Prop :=
  ∃ c, p = .obj c 0 ∧ Mid lo hi c ∧ NetOptsAt (Mid lo hi) M p y

section
variable {dicts : Ptr → Dict → Prop} {m M M' : Mem} {p r : Ptr} {d d' : Dict} {lo hi hi' : Nat}

theorem DictAt.block (h : DictAt dicts m p d) : ∃ b o, p = .obj b o ∧ b < m.blocks.size := by
  obtain ⟨b, o, _, rfl, -, hf, -⟩ := h
  exact ⟨b, o, rfl, fieldIs_in_mem hf⟩

theorem DictAt.same (h : DictAt dicts M p d) {b : Nat} {o : Int} (hp : p = .obj b o)
    (hs : M'.blocks[b]? = M.blocks[b]?) : DictAt dicts M' p d := by
  obtain ⟨b', o', q, h1, h2, h3, h4⟩ := h
  cases hp.symm.trans h1
  subst h1
  refine ⟨b, o, q, rfl, ?_, fieldIs_unmoved h3 hs, h4⟩
  unfold AccessOk at h2 ⊢
  rw [hs]
  exact h2

theorem _root_.Equiv.Below.join {par : Option Nat} (h : Below par lo hi M)
    (hs : ∀ i, lo ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) (h' : Below par hi hi' M') (hl : lo ≤ hi)
    (hh : hi ≤ hi') : Below par lo hi' M' := by
  intro i blk h1 h2 hb hl
  by_cases e : i < hi
  · obtain ⟨g1, g2, g3⟩ := h i blk h1 e ((hs i h1 e).symm.trans hb) hl
    refine ⟨g1, g2, g3.imp id ?_⟩
    rintro ⟨j, x, e1, e2, e3, e4, e5⟩
    exact ⟨j, x, e1, e2, by omega, (hs j e2 e3).trans e4, e5⟩
  · obtain ⟨g1, g2, g3⟩ := h' i blk (by omega) h2 hb hl
    refine ⟨g1, g2, g3.imp id ?_⟩
    rintro ⟨j, x, e1, e2, e3, e4⟩
    exact ⟨j, x, e1, by omega, e3, e4⟩

/-- A block of the caller's that the dictionary's pointer is not in. -/
theorem Setup.other (h : Setup dicts m p d M) {i : Nat} (hi : i < m.blocks.size)
    (hp : ∀ o, p ≠ .obj i o) : M.blocks[i]? = m.blocks[i]? := by
  obtain ⟨blk, hb, he, hs, hd⟩ := h.old i hi
  obtain ⟨b, o, rfl, -⟩ := h.here
  have hdata : blk.data = m.blocks[i].data := by
    refine Array.ext_getElem? fun n => hd n fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact .inl fun e => hp o (by rw [e])
  rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]

/-- `global`'s first member, in a block the dictionary's pointer is not in. -/
theorem Setup.global_log {gp : Ptr} (h : Setup dicts m p d M)
    (hg : ∃ b lg, gp = .obj b 0 ∧ (∀ o, p ≠ .obj b o) ∧ FieldIs m gp 0 Ptr lg) :
    ∃ b lg, gp = .obj b 0 ∧ FieldIs M gp 0 Ptr lg := by
  obtain ⟨b, lg, rfl, hp, hf⟩ := hg
  obtain ⟨blk, hb, hrest⟩ := Tree.fieldIs_blk.mp hf
  exact ⟨b, lg, rfl, Tree.fieldIs_blk.mpr ⟨blk, (h.other (Array.getElem?_eq_some_iff.mp hb).1 hp).trans hb, hrest⟩⟩

theorem Setup.kept (h : Setup dicts m p d M) (hU : Host.KeptBlocks M M') {i : Nat} (hi : i < M.blocks.size) :
    M'.blocks[i]? = M.blocks[i]? := (hU.2 i hi).trans (Array.getElem?_eq_getElem hi).symm

/-- After a call that kept every block and left allocations under the empty
one. -/
theorem Setup.grow (h : Setup dicts m p d M) (hU : Host.KeptBlocks M M')
    (hb : Below (some (m.blocks.size + 1)) M.blocks.size M'.blocks.size M') : Setup dicts m p d M' := by
  have hs := h.size
  have hk : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => h.kept hU hi
  obtain ⟨b, o, hp, hb0⟩ := h.here
  refine ⟨Nat.le_trans hs hU.1, fun i hi => ?_, h.dict.same hp (hk b (by omega)), h.here,
    h.buf.imp fun _ h => ⟨(hk _ (by omega)).trans h.1, h.2⟩,
    h.tmp.imp fun _ h => ⟨(hk _ (by omega)).trans h.1, h.2⟩,
    h.kids.join (fun i _ hi => hk i hi) hb hs hU.1⟩
  rw [hk i (by omega)]
  exact h.old i hi

/-- What `mp_get_config_group` and `mp_get_user_path` leave. -/
theorem Setup.tree (h : Setup dicts m p d M) (hU : Host.KeptBlocks M M')
    (hT : Host.NewTree M M' (.obj (m.blocks.size + 1) 0) r) : Setup dicts m p d M' := by
  obtain ⟨b, x, rfl, h1, h2, h3, h4, h5⟩ := hT
  refine h.grow hU fun i blk hi hlt hb hl => ?_
  obtain ⟨g1, g2, g3⟩ := h5 i blk hi hb hl
  refine ⟨g1, g2, ?_⟩
  rcases g3 with rfl | g3
  · cases hb.symm.trans h2
    exact .inl h4
  · have hbl := (Array.getElem?_eq_some_iff.mp h2).1
    exact .inr ⟨b, x, g3, h1, hbl, h2, h3, (h5 b x h1 h2 h3).1, h4⟩

/-- What a function leaves that made one string or more under the empty
allocation. -/
theorem Setup.grown (h : Setup dicts m p d M) (hG : Grown M M' (.obj (m.blocks.size + 1) 0))
    (hd : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → blk.dtor = none) :
    Setup dicts m p d M' :=
  h.grow ⟨hG.1, hG.2.1⟩ fun i blk hi hlt hb hl => by
    obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨g1, g2⟩ := hG.2.2 i hlt' hi hl
    exact ⟨g1, hd i _ hi hb hl, .inl g2⟩

theorem Setup.quiet (h : Setup dicts m p d M) (hU : Unchanged M M') : Setup dicts m p d M' :=
  h.grow ⟨hU.1, hU.2.1⟩ fun i blk hi hlt hb hl => by
    rw [Cookies.dead_past hU i blk hi hlt hb] at hl
    cases hl

/-- After a call that changed no caller's block but the dictionary's
pointer, which stands for `d'` now. -/
theorem Setup.put (h : Setup dicts m p d M) (hP : DictPut dicts M M' p d') :
    Setup dicts m p d' M' ∧ ∀ i, m.blocks.size ≤ i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  have hs := h.size
  obtain ⟨b, o, hp, hb0⟩ := h.here
  have hk : ∀ i, m.blocks.size ≤ i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i h1 h2 =>
    hP.other h2 fun o' e => by rw [hp] at e; cases e; omega
  refine ⟨⟨Nat.le_trans hs hP.1.1, fun i hi => ?_, hP.2, h.here,
    h.buf.imp fun _ h => ⟨(hk _ (by omega) (by omega)).trans h.1, h.2⟩,
    h.tmp.imp fun _ h => ⟨(hk _ (by omega) (by omega)).trans h.1, h.2⟩,
    h.kids.keep (fun i h1 h2 => hk i (by omega) h2) hP.1.1 fun i blk h1 h2 hb => ?_⟩, hk⟩
  · obtain ⟨x, hx, hxe, hxs, hxd⟩ := h.old i hi
    have hi1 : i < M.blocks.size := by omega
    have hx' : M.blocks[i] = x := by
      rw [Array.getElem?_eq_getElem hi1] at hx
      exact Option.some.inj hx
    obtain ⟨y, hy, hye, hys, hyd⟩ := hP.1.2.1 i hi1
    rw [hx'] at hye hys hyd
    refine ⟨y, hy, ?_, hys.trans hxs, fun j hj => (hyd j hj).trans (hxd j hj)⟩
    rw [← hxe, ← hye]
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hP.1.2.2 i hlt h1

/-- After a call that wrote the buffer alone. -/
theorem Setup.filled (h : Setup dicts m p d M) (hU : UnchangedIn M M' [(.obj m.blocks.size 0, 80)]) :
    Setup dicts m p d M' ∧ ∀ i, i ≠ m.blocks.size → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  have hs := h.size
  have hk : ∀ i, i ≠ m.blocks.size → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i h1 h2 =>
    wrote_other hU h2 h1
  obtain ⟨b, o, hp, hb0⟩ := h.here
  refine ⟨⟨Nat.le_trans hs hU.1, fun i hi => ?_, h.dict.same hp (hk b (by omega) (by omega)), h.here, ?_,
    h.tmp.imp fun _ h => ⟨(hk _ (by omega) (by omega)).trans h.1, h.2⟩,
    h.kids.keep (fun i h1 h2 => hk i (by omega) h2) hU.1 fun i blk h1 h2 hb => ?_⟩, hk⟩
  · rw [hk i (by omega) (by omega)]
    exact h.old i hi
  · obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, h7⟩ := h.buf
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨y, hy, hye, hys, -⟩ := hU.2.1 _ hlt
    refine ⟨y, hy, ?_, ?_, ?_, ?_, hys.trans h5, ?_, ?_⟩
    · rw [← h1, ← hye]
    · rw [← h2, ← hye]
    · rw [← h3, ← hye]
    · rw [← h4, ← hye]
    · rw [← h6, ← hye]
    · rw [← h7, ← hye]
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i hlt h1

theorem Setup.parent (h : Setup dicts m p d M) : TallocParent M (.obj (m.blocks.size + 1) 0) := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h.tmp
  exact .inr ⟨_, blk, rfl, h1, h2, h3⟩

theorem Setup.parents (h : Setup dicts m p d M) (hm : ParentsIn m) : ParentsIn M :=
  Tags.parentsIn_iff.mpr fun i blk q hb hl hq => by
    have hs := h.size
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    by_cases e1 : i < m.blocks.size
    · obtain ⟨x, hx, hxe, -⟩ := h.old i e1
      cases hx.symm.trans hb
      have := hm i e1 (by rw [← hxe]; exact hl) q (by rw [← hxe]; exact hq)
      omega
    by_cases e2 : i = m.blocks.size
    · subst e2
      obtain ⟨x, hx, -, -, -, -, -, hxp, -⟩ := h.buf
      cases hx.symm.trans hb
      rw [hxp] at hq
      cases hq
    by_cases e3 : i = m.blocks.size + 1
    · subst e3
      obtain ⟨x, hx, -, -, -, hxp⟩ := h.tmp
      cases hx.symm.trans hb
      rw [hxp] at hq
      cases hq
    · obtain ⟨-, -, g | ⟨j, _, g, -, g2, -⟩⟩ := h.kids i blk (by omega) hlt hb hl <;>
      · rw [hq] at g
        cases g
        omega

theorem Setup.statics {init : Achates.M Unit} (h : Setup dicts m p d M) (hm : StaticsReady init m)
    (hp : NotStatic init p) : StaticsReady init M := by
  obtain ⟨m0, h0, hz, he⟩ := hm
  have hs := h.size
  refine ⟨m0, h0, by omega, fun i hi => ?_⟩
  rw [h.other (by omega) fun o e => by have := hp m0 h0 i o e; omega]
  exact he i hi

/-- The first two steps: the buffer, and `talloc_new (NULL)`. -/
theorem Setup.start (h : DictAt dicts m p d) : ∃ M1, (Mem.alloca 80 1).run m = .ok (.obj m.blocks.size 0, M1) ∧
    (Talloc.ta_new_context .null).run M1 = .ok (.obj (m.blocks.size + 1) 0, Cookies.withTmp M1) ∧
    Setup dicts m p d (Cookies.withTmp M1) := by
  refine ⟨_, s_alloca_lt 80 1 m (by decide), ?_⟩
  generalize hM : ({ m with blocks := m.blocks.push _ } : Mem) = M1
  have hsz : M1.blocks.size = m.blocks.size + 1 := by rw [← hM]; exact Array.size_push ..
  have hold : ∀ i, i < m.blocks.size → (Cookies.withTmp M1).blocks[i]? = m.blocks[i]? := fun i hi => by
    rw [Cookies.withTmp_old M1 (by omega), ← hM]
    exact (Array.getElem?_push ..).trans (if_neg (by omega))
  obtain ⟨b, o, hp, hb⟩ := h.block
  refine ⟨by rw [← hsz]; exact Cookies.run_tmp M1, by rw [Cookies.withTmp_size]; omega, fun i hi =>
    ⟨m.blocks[i], (hold i hi).trans (Array.getElem?_eq_getElem hi), rfl, rfl, fun _ _ => rfl⟩,
    h.same hp (hold b hb), ⟨b, o, hp, hb⟩, ⟨{ data := Array.replicate 80 .undef, align := 1, kind := .stack }, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩,
    ⟨_, (congrArg _ hsz.symm).trans (Cookies.withTmp_new M1), rfl, rfl, rfl, rfl⟩, fun i _ h1 h2 => ?_⟩
  · rw [Cookies.withTmp_old M1 (by omega), ← hM]
    exact (Array.getElem?_push ..).trans (if_pos rfl)
  · exact Array.size_replicate
  · rw [Cookies.withTmp_size] at h2
    omega

/-- The last two steps: `talloc_free` of the empty allocation, which ends
all under it, and the buffer's end. -/
theorem Setup.finish (h : Setup dicts m p d M) (hm : ParentsIn m) : ∃ M1 M2,
    (Talloc.ta_free (.obj (m.blocks.size + 1) 0)).run M = .ok ((), M1) ∧
      (Mem.popFrame [.obj m.blocks.size 0]).run M1 = .ok ((), M2) ∧ DictPut dicts m M2 p d := by
  generalize ht : m.blocks.size + 1 = t at *
  have hs := h.size
  obtain ⟨tb, htb, hl, hk, hd, hp⟩ := h.tmp
  rw [ht] at htb
  have hlt := (Array.getElem?_eq_some_iff.mp htb).1
  have hT : ∀ i, InTree M t i → t ≤ i := fun i hi => by
    induction hi with
    | root => omega
    | child hb hbl hbk hbp _ ih =>
      rename_i i q x _
      by_contra e
      by_cases e1 : i < m.blocks.size
      · obtain ⟨y, hy, hye, -⟩ := h.old i e1
        cases hy.symm.trans hb
        have := hm i e1 (by rw [← hye]; exact hbl) q (by rw [← hye]; exact hbp)
        omega
      · obtain rfl : i = m.blocks.size := by omega
        obtain ⟨y, hy, -, -, -, -, -, hyp, -⟩ := h.buf
        cases hy.symm.trans hb
        rw [hyp] at hbp
        cases hbp
  have hkids := h.kids
  rw [ht] at hkids
  have hall : ∀ i blk, t ≤ i → M.blocks[i]? = some blk → blk.live = true → InTree M t i :=
    fun i blk h1 hb hbl => by
    by_cases e : i = t
    · subst e
      exact .root
    · obtain ⟨g1, -, g | ⟨j, x, e1, e2, e3, e4, e5, e6, e7⟩⟩ := hkids i blk (by omega)
        (Array.getElem?_eq_some_iff.mp hb).1 hb hbl
      · exact .child hb hbl g1 g .root
      · exact .child hb hbl g1 e1 (.child e4 e5 e6 e7 .root)
  have hrun : (Talloc.ta_free (.obj t 0)).run M = .ok ((), killAll M (Talloc.descendants M t)) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨_, tb, rfl, htb, hl, hk⟩), except_bind_ok]
    refine run_freeBlocks _ fun i hi' x hx => ?_
    have hi' := (mem_descendants hlt).mp hi'
    obtain ⟨y, hy, hyl, -⟩ := inTree_block ⟨tb, htb, hl, hk⟩ hi'
    cases hx.symm.trans hy
    by_cases e : i = t
    · subst e
      cases htb.symm.trans hx
      exact hd
    · have := hT i hi'
      exact (hkids i x (by omega) (Array.getElem?_eq_some_iff.mp hx).1 hx hyl).2.1
  refine ⟨_, _, hrun, run_popFrame_map _ [m.blocks.size], ?_⟩
  have hget : ∀ i, i < m.blocks.size → (killAll (killAll M (Talloc.descendants M t)) [m.blocks.size]).blocks[i]? =
      M.blocks[i]? := fun i hi => by
    rw [killAll_get, if_neg (by simp; omega), killAll_get, if_neg fun h => by
      have := hT i ((mem_descendants hlt).mp h); omega]
  obtain ⟨b, o, hpb, hb0⟩ := h.here
  refine ⟨⟨by rw [killAll_size, killAll_size]; omega, fun i hi => by rw [hget i hi]; exact h.old i hi,
    fun i hi h1 => ?_⟩, h.dict.same hpb (hget b hb0)⟩
  have hb := Array.getElem?_eq_getElem hi
  generalize (killAll (killAll M (Talloc.descendants M t)) [m.blocks.size]).blocks[i] = x at hb ⊢
  rw [killAll_get] at hb
  split at hb
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    rfl
  · rename_i hne
    simp only [List.mem_singleton] at hne
    rw [killAll_get] at hb
    split at hb
    · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    · rename_i hn
      by_contra hc
      exact hn ((mem_descendants hlt).mpr (hall i x (by omega) hb (by simpa using hc)))

theorem OptsIn.keep {y : rmpv_stream.network.MpNetworkOpts} {lo' : Nat} (h : OptsIn lo hi M p y) (hl : lo' ≤ lo)
    (hh : hi ≤ hi') (hs : ∀ i, lo ≤ i → i < hi → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) :
    OptsIn lo' hi' M' p y := by
  obtain ⟨c, rfl, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hK : ∀ i, Mid lo hi i → i < M.blocks.size → Mid lo' hi' i := fun i h _ => ⟨by have := h.1; omega, by have := h.2; omega⟩
  have hS : ∀ i, Mid lo hi i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i h => hs i h.1 h.2
  have hcs := hS c hc (fieldIs_in_mem h1)
  have hO : ∀ {o : Int} {v}, (∃ q, FieldIs M (.obj c 0) o Ptr q ∧ OptStrIn (Mid lo hi) M q v) →
      ∃ q, FieldIs M' (.obj c 0) o Ptr q ∧ OptStrIn (Mid lo' hi') M' q v := fun h =>
    h.imp fun q h => ⟨fieldIs_unmoved h.1 hcs, h.2.keep hK hS⟩
  exact ⟨c, rfl, hK c hc (fieldIs_in_mem h1), fieldIs_unmoved h1 hcs, hO h2, hO h3, hO h4,
    h5.imp fun q h => ⟨fieldIs_unmoved h.1 hcs, h.2.keep hK hS⟩, fieldIs_unmoved h6 hcs, hO h7, hO h8, hO h9,
    fieldIs_unmoved h10 hcs, hO h11⟩

/-- The options `mp_get_config_group` gave. -/
theorem OptsIn.made {y : rmpv_stream.network.MpNetworkOpts} {tp : Ptr} (hT : Host.NewTree M M' tp r)
    (h : NetOptsAt (From M.blocks.size) M' r y) : OptsIn M.blocks.size M'.blocks.size M' r y := by
  obtain ⟨b, x, rfl, h1, h2, -⟩ := hT
  have hK : ∀ i, From M.blocks.size i → i < M'.blocks.size → Mid M.blocks.size M'.blocks.size i :=
    fun i h h' => ⟨h, h'⟩
  have hO : ∀ {o : Int} {v}, (∃ q, FieldIs M' (.obj b 0) o Ptr q ∧ OptStrIn (From M.blocks.size) M' q v) →
      ∃ q, FieldIs M' (.obj b 0) o Ptr q ∧ OptStrIn (Mid M.blocks.size M'.blocks.size) M' q v := fun h =>
    h.imp fun q h => ⟨h.1, h.2.keep hK fun _ _ _ => rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h
  exact ⟨b, rfl, ⟨h1, (Array.getElem?_eq_some_iff.mp h2).1⟩, g1, hO g2, hO g3, hO g4,
    g5.imp fun q h => ⟨h.1, h.2.keep hK fun _ _ _ => rfl⟩, g6, hO g7, hO g8, hO g9, g10, hO g11⟩

end

end Equiv
