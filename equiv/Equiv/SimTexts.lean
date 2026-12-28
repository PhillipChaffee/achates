import Equiv.AvOpt
import Equiv.SimMade
import Equiv.SimKnown
import Equiv.PrintPort

/-!
# A function that holds texts of the C library's

`read_icy` asks for two texts, each an allocation it ends itself, and makes
a tag list of them in between.

* `Texts m n L M`: the world of a function called at `m` with `n` locals
  that holds the texts `L`, each a block and the port's bytes: every other
  block made since the call is dead.
* `Ended M D M'`: `M` with the blocks `D` ended.
* `Tags.NewTags.left`: a tag list made in the world `Texts` is one made
  from `m`, once the texts and the locals have ended.
-/

namespace Equiv
open Achates
set_option linter.unusedVariables false

structure Texts (m : Mem) (n : Nat) (L : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))
    (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  new : ∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → blk.live = true →
    i ∈ L.map Prod.fst
  texts : ∀ x ∈ L, m.blocks.size + n ≤ x.1 ∧ TextAt M x.1 x.2
  bare : ∀ i blk, m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.live = true → blk.parent = none
  apart : (L.map Prod.fst).Nodup

section
variable {m M M' : Mem} {n j : Nat} {L : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
  {fr : List Slot}

theorem TextAt.same {b : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TextAt M b v)
    (hb : M'.blocks[b]? = M.blocks[b]?) : TextAt M' b v :=
  ⟨by rw [hb]; exact h.1, region_frame_at h.2 fun _ => hb⟩

theorem TextAt.lt {b : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TextAt M b v) :
    b < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h.1
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem TextAt.cstr {b : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TextAt M b v) :
    IsCStr M (.obj b 0) (Aeneas.Std.alloc.vec.Vec.deref v) := by
  unfold IsCStr
  rw [PrintPort.deref_val]
  exact h.2

theorem Texts.modify (h : Texts m n L M) (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Texts m n L { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hget : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  refine ⟨by simpa only [Array.size_modify] using h.size, fun i hi => ?_, fun i blk hi hb hl => ?_,
    fun x hx => ?_, fun i blk hi hb hl => ?_, h.apart⟩
  · exact (hget i (by omega)).trans (h.old i hi)
  · rw [show ({ M with blocks := M.blocks.modify (m.blocks.size + j) f } : Mem).blocks[i]? = _ from
      hget i (by omega)] at hb
    exact h.new i blk hi hb hl
  · have := h.texts x hx
    exact ⟨this.1, this.2.same (hget _ (by omega))⟩
  · by_cases hij : i = m.blocks.size + j
    · subst hij
      have hb : (M.blocks[m.blocks.size + j]?).map f = some blk := by
        rw [← hb]
        exact (by rw [Array.getElem?_modify, if_pos rfl] :
          (M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]? = _).symm
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      have e := hd b0 hb0
      have h1 := h.bare _ b0 hi hb0 ((congrArg Block.live e).symm.trans hl)
      exact (congrArg Block.parent e).trans h1
    · rw [show ({ M with blocks := M.blocks.modify (m.blocks.size + j) f } : Mem).blocks[i]? = _ from
        hget i hij] at hb
      exact h.bare i blk hi hb hl

theorem Texts.call (h : Texts m n L M) (hU : Unchanged M M') : Texts m n L M' := by
  have hold := unchanged_frame hU
  have hsz := h.size
  refine ⟨Nat.le_trans hsz hU.1, fun i hi => (hold i (by omega)).trans (h.old i hi),
    fun i blk hi hb hl => ?_, fun x hx => ?_, fun i blk hi hb hl => ?_, h.apart⟩
  · by_cases hM : i < M.blocks.size
    · exact h.new i blk hi ((hold i hM).symm.trans hb) hl
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU.2.2 i hlt (by omega)] at hl
      cases hl
  · have := h.texts x hx
    exact ⟨this.1, this.2.same (hold _ this.2.lt)⟩
  · by_cases hM : i < M.blocks.size
    · exact h.bare i blk hi ((hold i hM).symm.trans hb) hl
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU.2.2 i hlt (by omega)] at hl
      cases hl

instance : Quiet (Texts m n L) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.size, fun h => h.old, fun h hU => h.call hU⟩

/-- The start: no text yet. -/
theorem St.texts (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) :
    St (Texts m n []) m.blocks.size fr M := by
  have hW := hS.world
  have hsz := hW.size
  refine ⟨⟨by omega, hW.old, fun i blk hi hb hl => ?_, fun x hx => (nomatch hx),
    fun i blk hi hb _ => hW.bare i blk hi hb, List.nodup_nil⟩, hS.slots, fun _ _ _ hj hd h => h.modify (hn ▸ hj) hd⟩
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- The state after a callee that wrote a local and allocated the texts
`bs`. -/
theorem St.more_texts {N al : Nat} {Q Q' : Array MByte → Prop}
    {bs : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (hS : St (Texts m n L) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS N al Q))
    (hU : UnchangedInBut M M' [(.obj (m.blocks.size + j) 0, N)] (bs.map Prod.fst))
    (hbs : ∀ x ∈ bs, M.blocks.size ≤ x.1 ∧ TextAt M' x.1 x.2) (hbn : (bs.map Prod.fst).Nodup)
    (hQ : ∀ blk, M'.blocks[m.blocks.size + j]? = some blk → Q' blk.data) :
    St (Texts m n (bs ++ L)) m.blocks.size (fr.set j (slotS N al Q')) M' := by
  have hW := hS.world
  have hsz := hW.size
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨hU1, hU2, hU3⟩ := hU
  have hsame : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
    intro i hi hij
    obtain ⟨blk, hb, he, hs, hd⟩ := hU2 i hi
    have hdata : blk.data = M.blocks[i].data := by
      refine Array.ext_getElem? fun a => hd a fun r hr => ?_
      rw [List.mem_singleton.mp hr]
      exact .inl hij
    rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]
  refine ⟨⟨by omega, fun i hi => (hsame i (by omega) (by omega)).trans (hW.old i hi),
    fun i blk hi hb hl => ?_, fun x hx => ?_, fun i blk hi hb hl => ?_, ?_⟩, fun i s hs => ?_,
    fun _ _ _ hj' hd h => h.modify (by rw [List.length_set, hn] at hj'; exact hj') hd⟩
  · rw [List.map_append, List.mem_append]
    by_cases hM : i < M.blocks.size
    · exact .inr (hW.new i blk hi ((hsame i hM (by omega)).symm.trans hb) hl)
    · by_contra hc
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU3 i hlt (by omega) fun h => hc (.inl h)] at hl
      cases hl
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨by have := (hbs x hx).1; omega, (hbs x hx).2⟩
    · have := hW.texts x hx
      exact ⟨this.1, this.2.same (hsame _ this.2.lt (by omega))⟩
  · by_cases hM : i < M.blocks.size
    · by_cases hij : i = m.blocks.size + j
      · obtain ⟨blk', hb', he, -⟩ := hU2 i hM
        cases Option.some.inj (hb.symm.trans hb')
        have hp := hW.bare i M.blocks[i] hi (Array.getElem?_eq_getElem hM)
          ((congrArg Block.live he).symm.trans hl)
        exact (congrArg Block.parent he).trans hp
      · exact hW.bare i blk hi ((hsame i hM hij).symm.trans hb) hl
    · by_cases hi' : i ∈ bs.map Prod.fst
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi'
        obtain ⟨b1, hb1, -, -, hp⟩ := (hbs x hx).2.1
        cases Option.some.inj (hb.symm.trans hb1)
        exact hp
      · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        rw [hU3 i hlt (by omega) hi'] at hl
        cases hl
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hbn, hW.apart, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have := (hbs x hx).1
    have := (hW.texts y hy).2.lt
    omega
  · rw [List.getElem?_set] at hs
    split at hs
    · rename_i hij
      subst hij
      split at hs
      · cases hs
        obtain ⟨blk, hb, hl, hro, hal, hs', -⟩ := hS.slots j _ hj
        obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        obtain ⟨blk', hb', he, hsz', -⟩ := hU2 _ hlt
        exact ⟨blk', hb', (congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
          (congrArg Block.align he).trans hal, hsz'.trans hs', hQ _ hb'⟩
      · cases hs
    · rename_i hij
      obtain ⟨blk, hb, hs'⟩ := hS.slots i s hs
      have := (Array.getElem?_eq_some_iff.mp hb).1
      exact ⟨blk, (hsame _ this (by omega)).trans hb, hs'⟩

/-- `St.more_texts` for a text a callee left the start of in a local. -/
theorem St.new_text {Q : Array MByte → Prop} {b : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hS : St (Texts m n L) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 8 8 Q)) (hb : M.blocks.size ≤ b) (hT : TextAt M' b v)
    (hU : UnchangedInBut M M' [(.obj (m.blocks.size + j) 0, 8)] [b])
    (hF : FieldIs M' (.obj (m.blocks.size + j) 0) 0 Ptr (.obj b 0)) :
    St (Texts m n ((b, v) :: L)) m.blocks.size (fr.set j (valS Ptr (some (.obj b 0)))) M' := by
  refine hS.more_texts (bs := [(b, v)]) hn hj hU (fun x hx => ?_) (List.nodup_singleton _)
    fun blk hblk x hx => ?_
  · cases List.mem_singleton.mp hx
    exact ⟨hb, hT⟩
  · cases hx
    obtain ⟨blk', hb', -, -, h1, -, hd⟩ := Tree.fieldIs_blk.mp hF
    cases Option.some.inj (hblk.symm.trans hb')
    rw [size_ptr] at hd h1
    have hsz : blk.data.size = 8 := by
      obtain ⟨b0, hb0, -, -, -, hs, -⟩ := hS.slots j _ hj
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
      obtain ⟨b1, hb1, -, hs1, -⟩ := hU.2.1 _ hlt
      cases Option.some.inj (hblk.symm.trans hb1)
      exact hs1.trans hs
    exact (congrArg CVal.decode (extract_all blk.data 8 hsz)).symm.trans hd

/-- `St.more_texts` for a callee that left no text. -/
theorem St.no_text {Q : Array MByte → Prop}
    (hS : St (Texts m n L) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 8 8 Q))
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 8)]) :
    St (Texts m n L) m.blocks.size (fr.set j (rawS 8 8)) M' :=
  hS.more_texts (bs := []) (Q' := fun _ => True) hn hj
    ⟨hU.1, hU.2.1, fun i hi hk _ => hU.2.2 i hi hk⟩ (fun x hx => nomatch hx) List.nodup_nil
    fun _ _ => trivial

/-- The memory has the parents a tag list needs. -/
theorem St.texts_parents (hS : St (Texts m n L) m.blocks.size fr M) (hm : ParentsIn m) :
    ParentsIn M := by
  have hW := hS.world
  intro i hi hl p hp
  by_cases h : i < m.blocks.size
  · have e := hW.old i h
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem h, Option.some.injEq] at e
    rw [e] at hl hp
    have := hm i h hl p hp
    have := hW.size
    omega
  · rw [hW.bare i _ (by omega) (Array.getElem?_eq_getElem hi) hl] at hp
    cases hp

/-! ## The end of the texts -/

/-- `M'` is `M` with the blocks `D` ended. -/
def Ended (M : Mem) (D : Nat → Prop) (M' : Mem) : Prop :=
  M'.blocks.size = M.blocks.size ∧ (∀ i, ¬ D i → M'.blocks[i]? = M.blocks[i]?) ∧
    ∀ i blk, D i → M'.blocks[i]? = some blk → blk.live = false

theorem Ended.none (M : Mem) : Ended M (fun _ => False) M :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => h.elim⟩

/-- `av_free` of a pointer that is NULL or a text. -/
theorem Ended.free {D : Nat → Prop} {f : Ptr → Achates.M Unit} (hf : Host.avFreeText f)
    (h : Ended M D M') {b : Nat} (hb : ¬ D b) {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hT : TextAt M b v) :
    ∃ M2, (f (.obj b 0)).run M' = .ok ((), M2) ∧ Ended M (fun i => D i ∨ i = b) M2 := by
  obtain ⟨blk, hblk, hl, hk, -⟩ := hT.1
  have hblk' : M'.blocks[b]? = some blk := (h.2.1 b hb).trans hblk
  obtain ⟨M2, hrun, hsz, hget⟩ := run_popFrame M' b 1
  refine ⟨M2, ?_, hsz.trans h.1, fun i hi => ?_, fun i b' hi hb' => ?_⟩
  · rw [hf M' _ (.inr ⟨b, blk, rfl, hblk', hl, hk⟩)]
    unfold Libc.free
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hblk', hl, hk]
    exact hrun
  · rw [hget, if_neg (by omega)]
    exact h.2.1 i fun h' => hi (.inl h')
  · by_cases hib : i = b
    · subst hib
      rw [hget, if_pos (by omega), hblk'] at hb'
      cases hb'
      rfl
    · rw [hget, if_neg (by omega)] at hb'
      exact h.2.2 i b' (hi.resolve_right hib) hb'

theorem Ended.free_null {D : Nat → Prop} {f : Ptr → Achates.M Unit} (hf : Host.avFreeText f) :
    (f .null).run M' = .ok ((), M') := by
  rw [hf M' _ (.inl rfl)]
  rfl

/-- A local as it was, in a memory where other blocks ended. -/
theorem St.load_same {α : Type} [CVal α] {x : α} {W : Mem → Prop} {k : Nat} {M2 : Mem}
    (hS : St W k fr M) (hj : fr[j]? = some (valS α (some x)))
    (h : M2.blocks[k + j]? = M.blocks[k + j]?) :
    (Mem.load α (.obj (k + j) 0)).run M2 = .ok (x, M2) := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, hQ⟩ := hS.slots j _ hj
  refine run_load (h.trans hb) hl (Int.le_refl _) (by omega) (.inr ⟨Nat.zero_mod _, ?_⟩) ?_
  · rw [hal]
    exact Nat.mod_self _
  · have e : blk.data.extract (0 : Int).toNat ((0 : Int).toNat + CVal.size α) = blk.data :=
      extract_all _ _ (by rw [hsz]; exact (Nat.zero_add _).symm)
    rw [e]
    exact hQ x rfl

/-- The function's end. A tag list made at `M`, in the world `Texts`, is
one made at `m` once the texts and the locals have ended. -/
theorem St.left_texts {M5 : Mem} {D : Nat → Prop} {r : Ptr} {y : Option rmpv_stream.tags.MpTags}
    (hS : St (Texts m n L) m.blocks.size fr M) (hN : Tags.NewTags M r y M5) (h : Ended M5 D M')
    (hL : ∀ x ∈ L, D x.1) (hD : ∀ i, D i → m.blocks.size + n ≤ i ∧ i < M.blocks.size) :
    ∃ M2, (Mem.popFrame (localsOf m.blocks.size n)).run M' = .ok ((), M2) ∧
      Tags.NewTags m r y M2 := by
  have hW := hS.world
  have hsz := hW.size
  obtain ⟨M2, hrun, hsz2, hget⟩ := run_popFrame M' m.blocks.size n
  have hs2 : M2.blocks.size = M5.blocks.size := hsz2.trans h.1
  have hsame : ∀ i, ¬ D i → ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) →
      M2.blocks[i]? = M5.blocks[i]? := fun i h1 h2 => by
    rw [hget, if_neg h2]
    exact h.2.1 i h1
  have hM5 : M.blocks.size ≤ M5.blocks.size ∧
      ∀ i, i < M.blocks.size → M5.blocks[i]? = M.blocks[i]? := by
    cases y with
    | none => exact ⟨hN.2.1, unchanged_frame hN.2⟩
    | some v =>
      obtain ⟨t, -, ρ, h1, h2, -⟩ := hN
      exact ⟨by omega, h2⟩
  have hold : ∀ i, i < m.blocks.size → M2.blocks[i]? = m.blocks[i]? := fun i hi => by
    rw [hsame i (fun hd => by have := hD i hd; omega) (by omega), hM5.2 i (by omega), hW.old i hi]
  have hnew : ∀ i, M.blocks.size ≤ i → M2.blocks[i]? = M5.blocks[i]? := fun i hi =>
    hsame i (fun hd => by have := hD i hd; omega) (by omega)
  have hdead : ∀ i blk, m.blocks.size ≤ i → i < M.blocks.size → M2.blocks[i]? = some blk →
      blk.live = false := fun i blk h1 h2 hb => by
    by_cases hi : i < m.blocks.size + n
    · rw [hget, if_pos ⟨h1, hi⟩] at hb
      obtain ⟨b0, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    · rw [hget, if_neg (by omega)] at hb
      by_cases hd : D i
      · exact h.2.2 i blk hd hb
      · cases hl : blk.live with
        | false => rfl
        | true =>
          have hb' : M.blocks[i]? = some blk := by rw [← hM5.2 i h2, ← h.2.1 i hd]; exact hb
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hW.new i blk (by omega) hb' hl)
          exact absurd (hL x hx) hd
  refine ⟨M2, hrun, ?_⟩
  cases y with
  | none =>
    obtain ⟨hr, hU⟩ := hN
    refine ⟨hr, by omega, fun i hi => (hold i hi).trans (Array.getElem?_eq_getElem hi),
      fun i hi hk => ?_⟩
    have hb : M2.blocks[i]? = some M2.blocks[i] := Array.getElem?_eq_getElem hi
    by_cases hiM : i < M.blocks.size
    · exact hdead i _ hk hiM hb
    · rw [hnew i (by omega)] at hb
      obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [← e]
      exact hU.2.2 i hlt (by omega)
  | some v =>
    obtain ⟨t, hr, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hN
    have hlive : ∀ i blk, m.blocks.size ≤ i → M2.blocks[i]? = some blk → blk.live = true →
        M.blocks.size ≤ i ∧ M5.blocks[i]? = some blk := fun i blk hi hb hl => by
      by_cases hiM : i < M.blocks.size
      · rw [hdead i blk hi hiM hb] at hl
        cases hl
      · exact ⟨by omega, (hnew i (by omega)).symm.trans hb⟩
    have hrole : ∀ i, ρ i ≠ none → M.blocks.size ≤ i := fun i hi => by
      by_contra hc
      exact hi (h3 i (by omega))
    have ht : M.blocks.size ≤ t := hrole t (by rw [h7.2.root]; simp)
    refine ⟨t, hr, ρ, by omega, hold, fun i hi => h3 i (by omega), fun i blk hi hb hl => ?_,
      fun i hi => hi.elim, fun i hi hl p hp => ?_, ⟨h7.1, h7.2.keep (fun i hi => hnew i (hrole i hi))
        fun i blk p hb hl hp => ?_⟩, fun i blk hi hit hb => ?_⟩
    · obtain ⟨h9, h10⟩ := hlive i blk (by omega) hb hl
      exact h4 i blk (by omega) h10 hl
    · have hb : M2.blocks[i]? = some M2.blocks[i] := Array.getElem?_eq_getElem hi
      rw [hs2]
      by_cases him : i < m.blocks.size
      · have hb5 : M5.blocks[i]? = some M2.blocks[i] := by
          rw [h2 i (by omega), hW.old i him, ← hold i him]
          exact hb
        obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp hb5
        exact h6 i hlt (by rw [e]; exact hl) p (by rw [e]; exact hp)
      · obtain ⟨hlt, e⟩ := Array.getElem?_eq_some_iff.mp (hlive i _ (by omega) hb hl).2
        exact h6 i hlt (by rw [e]; exact hl) p (by rw [e]; exact hp)
    · by_cases him : i < m.blocks.size
      · have hb5 : M5.blocks[i]? = some blk := by
          rw [h2 i (by omega), hW.old i him, ← hold i him]
          exact hb
        exact h7.2.kids' i blk p hb5 hl hp
      · exact h7.2.kids' i blk p (hlive i blk (by omega) hb hl).2 hl hp
    · rcases hit with hit | rfl
      · omega
      · exact h8 i blk ht (.inr rfl) ((hnew i ht).symm.trans hb)

/-- A read of the caller's memory at an object's first member. -/
theorem St.load_first {α : Type} [CVal α] {x : α} {W : Mem → Prop} {k : Nat} [Quiet W m]
    (hS : St W k fr M) {c : Ptr} (h : FieldIs m c 0 α x) : (Mem.load α c).run M = .ok (x, M) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj hq
  simp only [Nat.cast_one, Int.mul_one, Int.add_zero] at hl
  have hb : b < m.blocks.size := by
    unfold AddOk at hok
    split at hok
    · rename_i blk hb
      exact (Array.getElem?_eq_some_iff.mp hb).1
    · exact hok.elim
  exact (PastIn.of_eq (Quiet.old hS.world b hb) : PastIn [] b m M).load (fun _ h => by cases h) hl

/-! ## A pointer to a text, or NULL -/

/-- `p` is NULL, for no text, or the start of the text the world gave,
which `L` holds. -/
def TextIn (p : Ptr) (L : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))
    (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  match o with
  | none => p = .null ∧ L = []
  | some v => ∃ b, p = .obj b 0 ∧ L = [(b, v)]

/-- The blocks of the texts `L`. -/
def InTexts (L : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (i : Nat) : Prop :=
  i ∈ L.map Prod.fst

theorem Ended.mono {D D' : Nat → Prop} (h : Ended M D M') (hD : ∀ i, D i ↔ D' i) : Ended M D' M' :=
  ⟨h.1, fun i hi => h.2.1 i fun h' => hi ((hD i).mp h'), fun i b hi => h.2.2 i b ((hD i).mpr hi)⟩

/-- `av_free` of what `av_opt_get` left. -/
theorem Ended.free_text {D : Nat → Prop} {f : Ptr → Achates.M Unit} (hf : Host.avFreeText f)
    (h : Ended M D M') {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (hp : TextIn p L o) (hT : ∀ x ∈ L, TextAt M x.1 x.2) (hD : ∀ i, InTexts L i → ¬ D i) :
    ∃ M2, (f p).run M' = .ok ((), M2) ∧ Ended M (fun i => D i ∨ InTexts L i) M2 := by
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨M', Ended.free_null hf (D := D), h.mono fun i => by simp [InTexts]⟩
  | some v =>
    obtain ⟨b, rfl, rfl⟩ := hp
    obtain ⟨M2, hrun, hE⟩ := h.free hf (hD b (by simp [InTexts])) (hT _ (List.mem_singleton.mpr rfl))
    exact ⟨M2, hrun, hE.mono fun i => by simp [InTexts]⟩

/-- A tag list made keeps the blocks that were there. -/
theorem Tags.NewTags.old {r : Ptr} {y : Option rmpv_stream.tags.MpTags} (h : Tags.NewTags M r y M') :
    M.blocks.size ≤ M'.blocks.size ∧ ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  cases y with
  | none => exact ⟨h.2.1, unchanged_frame h.2⟩
  | some v =>
    obtain ⟨t, -, ρ, h1, h2, -⟩ := h
    exact ⟨by omega, h2⟩

/-- A call that writes nothing, after. -/
theorem Tags.NewTags.same {r : Ptr} {y : Option rmpv_stream.tags.MpTags} {M2 : Mem}
    (h : Tags.NewTags M r y M') (hU : Unchanged M' M2) : Tags.NewTags M r y M2 := by
  cases y with
  | none => exact ⟨h.1, unchanged_trans h.2 hU⟩
  | some v =>
    obtain ⟨t, hr, hM⟩ := h
    exact ⟨t, hr, hM.same hU⟩

/-- The function's end, from the texts: both are freed, the locals end, and
the list is one made from the call. -/
theorem St.free_texts {f : Ptr → Achates.M Unit} (hf : Host.avFreeText f) {j1 j2 : Nat}
    {L1 L2 : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {p1 p2 : Ptr}
    {o1 o2 : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {r : Ptr}
    {y : Option rmpv_stream.tags.MpTags}
    (hS : St (Texts m n (L2 ++ L1)) m.blocks.size fr M) (hn : fr.length = n)
    (hj1 : fr[j1]? = some (valS Ptr (some p1))) (hj2 : fr[j2]? = some (valS Ptr (some p2)))
    (h1 : TextIn p1 L1 o1) (h2 : TextIn p2 L2 o2) (hN : Tags.NewTags M r y M') :
    ∃ M2 M3 M4, (Mem.load Ptr (.obj (m.blocks.size + j1) 0)).run M' = .ok (p1, M') ∧
      (f p1).run M' = .ok ((), M2) ∧
      (Mem.load Ptr (.obj (m.blocks.size + j2) 0)).run M2 = .ok (p2, M2) ∧
      (f p2).run M2 = .ok ((), M3) ∧
      (Mem.popFrame (localsOf m.blocks.size n)).run M3 = .ok ((), M4) ∧ Tags.NewTags m r y M4 := by
  have hW := hS.world
  have hsz := hW.size
  have hold := hN.old
  have hT : ∀ x ∈ L2 ++ L1, TextAt M' x.1 x.2 := fun x hx =>
    (hW.texts x hx).2.same (hold.2 _ (hW.texts x hx).2.lt)
  have hloc : ∀ i, InTexts (L2 ++ L1) i → m.blocks.size + n ≤ i ∧ i < M.blocks.size := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact ⟨(hW.texts x hx).1, (hW.texts x hx).2.lt⟩
  have hap := hW.apart
  rw [List.map_append] at hap
  have hj1n : j1 < n := hn ▸ (List.getElem?_eq_some_iff.mp hj1).1
  have hj2n : j2 < n := hn ▸ (List.getElem?_eq_some_iff.mp hj2).1
  obtain ⟨M2, hr2, hE2⟩ := (Ended.none M').free_text hf h1
    (fun x hx => hT x (List.mem_append_right _ hx)) fun _ _ h => h
  obtain ⟨M3, hr3, hE3⟩ := hE2.free_text hf h2 (fun x hx => hT x (List.mem_append_left _ hx))
    fun i hi hi' => (List.nodup_append.mp hap).2.2 i hi i (hi'.resolve_left id) rfl
  have hin : ∀ i, InTexts L1 i ∨ InTexts L2 i ↔ InTexts (L2 ++ L1) i := fun i => by
    unfold InTexts
    rw [List.map_append, List.mem_append, or_comm]
  obtain ⟨M4, hr4, hN4⟩ := hS.left_texts hN hE3
    (fun x hx => by
      have : InTexts (L2 ++ L1) x.1 := List.mem_map_of_mem hx
      rcases (hin _).mpr this with h | h
      · exact .inl (.inr h)
      · exact .inr h)
    fun i hi => hloc i ((hin i).mp (hi.imp (fun h => h.resolve_left id) id))
  refine ⟨M2, M3, M4, hS.load_same hj1 (hold.2 _ (by omega)), hr2, hS.load_same hj2 ?_, hr3, hr4, hN4⟩
  rw [hE2.2.1 _ fun h => ?_, hold.2 _ (by omega)]
  have := hloc _ ((hin _).mp (.inl (h.resolve_left id)))
  omega

/-- A view of a text, or an empty one. -/
def ViewIn (L : List (Nat × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (a : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  s.length ≠ 0 → ∃ b o, Agg.get Ptr a 0 = .ok (.obj b o) ∧ InTexts L b

/-- A text, or an empty one, after a call that writes nothing. -/
theorem BstrOrEmpty.same {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrOrEmpty M a s)
    (hU : Unchanged M M') : BstrOrEmpty M' a s := by
  refine ⟨h.1, h.2.1, fun hz => ?_⟩
  obtain ⟨hsz, p, hp, hl, hr⟩ := h.2.2 hz
  exact ⟨hsz, p, hp, hl, region_frame hr (unchanged_frame hU)⟩

/-- A view of a text, whatever else was written. -/
theorem BstrOrEmpty.in_text {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrOrEmpty M a s)
    (hv : ViewIn L a s) (hb : ∀ b, InTexts L b → M'.blocks[b]? = M.blocks[b]?) :
    BstrOrEmpty M' a s := by
  refine ⟨h.1, h.2.1, fun hz => ?_⟩
  obtain ⟨b, o, hp, hi⟩ := hv hz
  exact (h.2.2 hz).at_block hp (hb b hi)

/-- `St.storeAgg`, with every other block as it was. -/
theorem St.storeAgg_at {Q : Array MByte → Prop} {W : Mem → Prop} {k : Nat} {a : Agg}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q)) (ha : a.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj (k + j) 0) a 8).run M = .ok ((), M') ∧
      St W k (fr.set j (aggS a)) M' ∧ ∀ i, i ≠ k + j → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, h⟩ := hS.storeAgg hj ha
  refine ⟨M', hrun, h, fun i hi => ?_⟩
  have e := s_storeBytes (bs := a.bytes) (hS.access hj (le_refl _) (by rw [ha]; decide)
    (Or.inr ⟨rfl, rfl⟩) (a := 8))
  cases Except.ok.inj (hrun.symm.trans e)
  exact (Array.getElem?_modify ..).trans (if_neg fun h => hi h.symm)

/-- NULL is no list. -/
theorem Tags.NewTags.null_test {r : Ptr} {y : Option rmpv_stream.tags.MpTags}
    (h : Tags.NewTags M r y M') : (r != Ptr.null) = y.isSome := by
  cases y with
  | none => rw [h.1]; rfl
  | some v =>
    obtain ⟨t, rfl, -⟩ := h
    rfl

end
end Equiv
