import StreamEquiv.OpenSteps
import StreamEquiv.EatStart
import Equiv.FarHeap
import Equiv.RunEnds
import Equiv.AvioOpen
import Equiv.LavfOpenPort

/-!
# The steps of `stream_lavf.c`'s `open_f`

`open_f` fills the `struct stream` in the block `b`, and keeps the texts it
makes on the way in a talloc tree of its own (`HeapT`). This module has what
each of its steps does to that world.
-/

set_option maxRecDepth 8192

namespace Equiv.LavfOpen
open Achates Equiv Equiv.StreamGen
open rmpv_stream (avio.AvioContext stream_h.Stream)

/-- A store through one block leaves the others. -/
theorem store_other {α : Type} [CVal α] {M M' : Mem} {i : Nat} {o : Int} {x : α} {u : Unit}
    (h : (Mem.store (.obj i o) x).run M = .ok (u, M')) : ∀ k, k ≠ i → M'.blocks[k]? = M.blocks[k]? :=
  fun k hk => by rw [storeBytes_ok (store_ok h), Array.getElem?_modify, ite_eq_right (Ne.symm hk)]

section
variable {m M M' : Mem} {n b t : Nat} {F G : Nat → Prop} {E : List (Nat × Slot)} {fr : List Slot}
  {W : Mem → Prop} {k j : Nat} {dicts : Ptr → Dict → Prop} {d : Dict}

/-- A local that holds a value, as a member. -/
theorem val_field {α : Type} [CVal α] {x : α} (hS : St W k fr M) (hj : fr[j]? = some (valS α (some x))) :
    FieldIs M (.obj (k + j) 0) 0 α x := by
  obtain ⟨blk, hb, h1, -, h3, h4, h5⟩ := hS.slots _ _ hj
  refine Tree.fieldIs_blk.mpr ⟨blk, hb, h1, by simp, by simp [h4], .inr ⟨by simp, by rw [h3]; exact Nat.mod_self _⟩, ?_⟩
  simpa using (congrArg CVal.decode (extract_all blk.data _ h4)).trans (h5 x rfl)

/-- What a local holds, by the member it is. -/
theorem val_of_field {α : Type} [CVal α] {x : α} {blk : Block} (hF : FieldIs M (.obj k 0) 0 α x)
    (hb : M.blocks[k]? = some blk) (h1 : blk.live = true) (h2 : blk.readonly = false)
    (h3 : blk.align = CVal.align α) (h4 : blk.data.size = CVal.size α) : valS α (some x) blk := by
  refine ⟨h1, h2, h3, h4, fun y hy => ?_⟩
  cases hy
  obtain ⟨blk', hb', -, -, -, -, hd⟩ := Tree.fieldIs_blk.mp hF
  cases Option.some.inj (hb.symm.trans hb')
  exact (congrArg CVal.decode (extract_all blk.data _ h4)).symm.trans (by simpa using hd)

theorem dict_at {q : Ptr} (hS : St W k fr M) (hj : fr[j]? = some (valS Ptr (some q))) (hd : dicts q d) :
    DictAt dicts M (.obj (k + j) 0) d :=
  ⟨_, _, q, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), val_field hS hj, hd⟩

/-- A local whose bytes a callee may have written: it is a local still. -/
theorem slot_meta {N al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS N al Q))
    {blk' : Block} (hk : ∀ blk, M.blocks[k + j]? = some blk → { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size) :
    blk'.live = true ∧ blk'.readonly = false ∧ blk'.align = al ∧ blk'.data.size = N := by
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := hS.slots _ _ hj
  obtain ⟨he, hs⟩ := hk blk hb
  exact ⟨(congrArg Block.live he).trans h1, (congrArg Block.readonly he).trans h2,
    (congrArg Block.align he).trans h3, hs.trans h4⟩

/-- `av_dict_set` on the dictionary of a local, or more than one of them. -/
theorem t_dict {q : Ptr} (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (valS Ptr (some q))) (h : DictPut dicts M M' (.obj (m.blocks.size + j) 0) d) :
    ∃ q', dicts q' d ∧ St (HeapT m n b t F E) m.blocks.size (fr.set j (valS Ptr (some q'))) M' ∧
      ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨hU, _, _, q', he, -, hF, hd⟩ := h
  have hg := HeapGrew.unchangedIn (b := b) hU
  refine ⟨q', hd, hS.temp_grew_in hn hj hg fun blk hb => ?_, fun i hi hne => hg.same i hi hne⟩
  obtain ⟨blk0, hb0, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
  obtain ⟨blk', hb', he', hs', -⟩ := hU.2.1 _ hlt
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨h1, h2, h3, h4⟩ := slot_meta hS hj (blk' := blk') fun x hx => by
    obtain rfl := Option.some.inj (hb0.symm.trans hx)
    exact ⟨he', hs'⟩
  exact val_of_field hF hb h1 h2 h3 h4

/-- `avio_open2`, which writes the pointers in two locals. -/
theorem t_two {j' : Nat} {q q' : Ptr} (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (valS Ptr (some q))) (hj' : fr[j']? = some (valS Ptr (some q'))) (hne : j ≠ j')
    (h : WorldGrewIn M M' [(.obj (m.blocks.size + j) 0, 8), (.obj (m.blocks.size + j') 0, 8)])
    (hd : DictAt dicts M' (.obj (m.blocks.size + j') 0) d) :
    (∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → i ≠ m.blocks.size + j' →
      M'.blocks[i]? = M.blocks[i]?) ∧ ∃ p2, dicts p2 d ∧
      (∀ p1, FieldIs M' (.obj (m.blocks.size + j) 0) 0 Ptr p1 →
        St (HeapT m n b t F E) m.blocks.size ((fr.set j (valS Ptr (some p1))).set j' (valS Ptr (some p2))) M') ∧
      St (HeapT m n b t F E) m.blocks.size ((fr.set j (rawS 8 8)).set j' (valS Ptr (some p2))) M' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsame : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → i ≠ m.blocks.size + j' →
      M'.blocks[i]? = M.blocks[i]? := by
    intro i hi hij hij'
    obtain ⟨blk, hb, he, hs, hd⟩ := h2 i hi
    have hdata : blk.data = M.blocks[i].data := by
      refine Array.ext_getElem? fun a => hd a fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl hij
      · exact .inl hij'
    rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]
  have hg : HeapGrew b (fun i => i = m.blocks.size + j ∨ i = m.blocks.size + j') M M' := by
    refine ⟨h1, fun i hi hne => hsame i hi (fun h => hne (.inl h)) (fun h => hne (.inr h)), fun i blk hb => ?_,
      fun i blk hi hb hl => .inl (h3 i blk hi hb hl)⟩
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', he, -⟩ := h2 i hlt
    exact ⟨blk'.data, by rw [hb', ← he]⟩
  have hmeta : ∀ {l : Nat} {N al : Nat} {Q : Array MByte → Prop}, fr[l]? = some (slotS N al Q) →
      ∀ blk', M'.blocks[m.blocks.size + l]? = some blk' →
        blk'.live = true ∧ blk'.readonly = false ∧ blk'.align = al ∧ blk'.data.size = N := by
    intro l N al Q hl blk' hb'
    refine slot_meta hS hl fun blk hb => ?_
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk2, hb2, he, hs, -⟩ := h2 _ hlt
    obtain rfl := Option.some.inj (hb2.symm.trans hb')
    exact ⟨he, hs⟩
  obtain ⟨_, _, p2, he, -, hF, hd⟩ := hd
  cases he
  refine ⟨hsame, p2, hd, fun p1 hF1 => ?_, ?_⟩
  · refine hS.temp_grew_two hn hj hj' hg (fun blk hb => ?_) (fun blk hb => ?_)
    · obtain ⟨a1, a2, a3, a4⟩ := hmeta hj blk hb
      exact val_of_field hF1 hb a1 a2 a3 a4
    · obtain ⟨a1, a2, a3, a4⟩ := hmeta hj' blk hb
      exact val_of_field hF hb a1 a2 a3 a4
  · refine hS.temp_grew_two hn hj hj' hg (fun blk hb => ?_) (fun blk hb => ?_)
    · obtain ⟨a1, a2, a3, a4⟩ := hmeta hj blk hb
      exact ⟨a1, a2, a3, a4, trivial⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hmeta hj' blk hb
      exact val_of_field hF hb a1 a2 a3 a4

/-! ### The texts of the protocol -/

/-- The rim while the function holds a text of the C library's in the block
`x`, beside its own tree. -/
abbrev withText (b : Nat) (F : Nat → Prop) (x : Nat) : Rim := ⟨[b], fun i => F i ∨ i = x, fun _ => False⟩

/-- The state once `av_opt_get` has left a text in the block `x`. -/
theorem text_in {x : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {Q : Array MByte → Prop}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 8 8 Q)) (hx : M.blocks.size ≤ x) (hT : TextAt M' x v)
    (hU : UnchangedInBut M M' [(.obj (m.blocks.size + j) 0, 8)] [x])
    (hF : FieldIs M' (.obj (m.blocks.size + j) 0) 0 Ptr (.obj x 0)) :
    TempAt t F M' ∧ (∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]?) ∧
      St (Heap m n b (withText b F x) E) m.blocks.size (fr.set j (valS Ptr (some (.obj x 0)))) M' := by
  have hW := hS.world.heap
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
  have hFl := fun i hi => hW.far_new i hi
  obtain ⟨⟨blk, hb, hl, -, hp⟩, -⟩ := id hT
  have hlx := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨hS.world.temp.same fun i hi => hsame i (hFl i hi).2 (by have := (hFl i hi).1; omega), hsame, ?_, ?_, ?_⟩
  · refine hW.far_step hU1 (fun i blk hb _ => ?_) (fun i hi _ hne => hsame i hi (by omega))
      (fun i blk hi hb hl => ?_) (fun i hi => ?_) (fun i _ hi _ _ => .inl hi) (fun i blk' p hi hb' hl' hq => ?_)
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨blk', hb', he, -⟩ := hU2 i hlt
      exact ⟨blk'.data, by rw [hb', ← he]⟩
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      by_contra hc
      rw [hU3 i hlt hi fun h => hc (.inr (.inr (.inr (List.mem_singleton.mp h))))] at hl
      cases hl
    · rcases hi with hi | rfl
      · exact ⟨by have := (hFl i hi).2; omega, .inl hi⟩
      · exact ⟨hlx, .inr hx⟩
    · rcases hi with hi | rfl
      · rw [hsame i (hFl i hi).2 (by have := (hFl i hi).1; omega)] at hb'
        exact .inl (hW.far_up i blk' p hi hb' hl' hq)
      · cases Option.some.inj (hb.symm.trans hb')
        rw [hp] at hq
        cases hq
  · intro i s hs
    rw [List.getElem?_set] at hs
    split at hs
    · rename_i hij
      subst hij
      split at hs
      · cases hs
        obtain ⟨blk0, hb0, -⟩ := hS.slots j _ hj
        obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
        obtain ⟨blk', hb', he, hs', -⟩ := hU2 _ hlt
        obtain ⟨a1, a2, a3, a4⟩ := slot_meta hS hj (blk' := blk') fun x hx => by
          obtain rfl := Option.some.inj (hb0.symm.trans hx)
          exact ⟨he, hs'⟩
        exact ⟨blk', hb', val_of_field hF hb' a1 a2 a3 a4⟩
      · cases hs
    · rename_i hij
      obtain ⟨blk, hb, hs'⟩ := hS.slots i s hs
      have := (Array.getElem?_eq_some_iff.mp hb).1
      exact ⟨blk, (hsame _ this (by omega)).trans hb, hs'⟩
  · exact fun _ _ _ hj' hd h => h.modify_local (by rw [List.length_set, hn] at hj'; exact hj') hd

/-- `av_free` of the text. -/
theorem text_out {x : Nat} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {f : Ptr → Achates.M Unit}
    (hf : Host.avFreeText f) (hS : St (Heap m n b (withText b F x) E) m.blocks.size fr M) (hn : fr.length = n)
    (ht : TempAt t F M) (hF : ∀ i, F i → i ≠ x) (hT : TextAt M x v) :
    ∃ M', (f (.obj x 0)).run M = .ok ((), M') ∧ St (HeapT m n b t F E) m.blocks.size fr M' ∧
      ∀ i, i ≠ x → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨blk, hblk, hl, hk, -⟩ := hT.1
  have hW := hS.world
  have hsz := hW.size
  have hxn := hW.far_new x (.inr rfl)
  obtain ⟨M2, hrun, hsz2, hget⟩ := run_popFrame M x 1
  have hsame : ∀ i, i ≠ x → M2.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hget, ite_eq_right (by omega)]
  refine ⟨M2, ?_, ?_, hsame⟩
  · rw [hf M _ (.inr ⟨x, blk, rfl, hblk, hl, hk⟩)]
    unfold Libc.free
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hblk, hl, hk]
    exact hrun
  refine St.heapT hn ⟨hW.far_step (by omega) (fun i blk hb hi => ⟨blk.data, ?_⟩)
    (fun i hi hne _ => hsame i fun h => hne (.inr h)) (fun i blk hi hb _ => ?_) (fun i hi => ?_)
    (fun i blk hi hb hl => ?_) (fun i blk p hi hb hl hq => ?_), ht.same fun i hi => hsame i (hF i hi)⟩ fun j s hj => ?_
  · rw [hsame i fun h => hi (.inr h), hb]
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  · have := (hW.far_new i (.inl hi)).2
    exact ⟨by omega, .inl (.inl hi)⟩
  · refine hi.resolve_right fun h => ?_
    subst h
    rw [hget, ite_eq_left (by omega), hblk] at hb
    cases hb
    cases hl
  · rw [hsame i (hF i hi)] at hb
    rcases ht.2.2 i blk hi hb hl with rfl | ⟨-, -, h⟩
    · obtain ⟨tb, htb, -, -, -, hp⟩ := ht.2.1
      cases Option.some.inj (htb.symm.trans hb)
      rw [hp] at hq
      cases hq
    · cases Option.some.inj (h.symm.trans hq)
      exact ht.1
  · have := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨blk, hb, h⟩ := hS.slots j s hj
    exact ⟨blk, (hsame _ (by omega)).trans hb, h⟩

end

end Equiv.LavfOpen
