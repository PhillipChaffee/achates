import StreamEquiv.OpenSteps
import StreamEquiv.EatStart
import Equiv.FarHeap
import Equiv.RunEnds
import Equiv.AvioOpen
import Equiv.LavfOpenPort
import Equiv.Asprintf
import Equiv.StaticOnce
import Equiv.StaticRows
import Equiv.NetSetup
import Equiv.SimTexts
import Equiv.OpenLavf
import Equiv.SimWriteStr
import StreamEquiv.OpenPort

/-!
# The steps of `stream_lavf.c`'s `open_f`

`open_f` fills the `struct stream` in the block `b`, and keeps the texts it
makes on the way in a talloc tree of its own (`HeapT`). This module has what
each of its steps does to that world.
-/

set_option maxRecDepth 8192

namespace Equiv.LavfOpen
open Achates Equiv Equiv.StreamGen
open rmpv_stream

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

/-- `t_dict`, for a callee that may leave memory of the world's own. -/
theorem t_dict_or {q : Ptr} (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (valS Ptr (some q))) (h : DictPutOr dicts M M' (.obj (m.blocks.size + j) 0) d) :
    ∃ q', dicts q' d ∧ St (HeapT m n b t F E) m.blocks.size (fr.set j (valS Ptr (some q'))) M' ∧
      ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨⟨h1, h2, h3⟩, _, _, q', he, -, hF, hd⟩ := h
  cases he
  have hsame : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
    intro i hi hij
    obtain ⟨blk, hb, he, hs, hd⟩ := h2 i hi
    have hdata : blk.data = M.blocks[i].data := by
      refine Array.ext_getElem? fun a => hd a fun r hr => ?_
      rw [List.mem_singleton.mp hr]
      exact .inl hij
    rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]
  have hg : HeapGrew b (fun i => i = m.blocks.size + j) M M' := by
    refine ⟨h1, fun i hi hne => hsame i hi hne, fun i blk hb => ?_, fun i blk hi hb hl => .inl (h3 i blk hi hb hl)⟩
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', he, -⟩ := h2 i hlt
    exact ⟨blk'.data, by rw [hb', ← he]⟩
  refine ⟨q', hd, hS.temp_grew_in hn hj hg fun blk hb => ?_, hsame⟩
  obtain ⟨blk0, hb0, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
  obtain ⟨blk', hb', he', hs', -⟩ := h2 _ hlt
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨h1, h2, h3, h4⟩ := slot_meta hS hj (blk' := blk') fun x hx => by
    obtain rfl := Option.some.inj (hb0.symm.trans hx)
    exact ⟨he', hs'⟩
  exact val_of_field hF hb h1 h2 h3 h4

/-- A callee that wrote a local, which holds nothing known then. -/
theorem t_raw {N al : Nat} {Q : Array MByte → Prop} (hS : St (HeapT m n b t F E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : fr[j]? = some (slotS N al Q))
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, N)]) :
    St (HeapT m n b t F E) m.blocks.size (fr.set j (rawS N al)) M' := by
  refine hS.temp_grew_in hn hj (HeapGrew.unchangedIn hU) fun blk hb => ?_
  obtain ⟨blk0, hb0, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
  obtain ⟨blk', hb', he', hs', -⟩ := hU.2.1 _ hlt
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  obtain ⟨h1, h2, h3, h4⟩ := slot_meta hS hj (blk' := blk') fun x hx => by
    obtain rfl := Option.some.inj (hb0.symm.trans hx)
    exact ⟨he', hs'⟩
  exact ⟨h1, h2, h3, h4, trivial⟩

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

/-! ### The stream -/

section
variable {m M M' : Mem} {n b t : Nat} {F G : Nat → Prop} {T : List (Nat × Slot)} {fr : List Slot}
  {c c' : CStream} {ip gp : Ptr} {j' : Nat}

/-- A pointer member of the stream written, beside blocks of other trees. -/
theorem g_ptr {R : Rim} (hS : St (Heap m n b R ((b, streamS c (headCells ip gp)) :: T)) m.blocks.size fr M)
    (hn : fr.length = n) (o : Nat) {q y : Ptr} (hx : CVal.decode (CVal.encode q) = .ok q)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o q) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 8 = true)
    (h1 : o + 8 ≤ 224 ∧ o % 8 = 0) :
    ∃ M', (Mem.store (.obj b o) q).run M = .ok ((), M') ∧
      St (Heap m n b R ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M' ∧
      ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, h⟩ := hS.stream_ptr hn (j := 0) rfl o hx hc hc' ha h1
  exact ⟨M', hrun, h, store_other hrun⟩

/-- A pointer member of the stream written. -/
theorem t_ptr (hS : St (HeapT m n b t F ((b, streamS c (headCells ip gp)) :: T)) m.blocks.size fr M)
    (hn : fr.length = n) (o : Nat) {q y : Ptr} (hx : CVal.decode (CVal.encode q) = .ok q)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o q) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 8 = true)
    (h1 : o + 8 ≤ 224 ∧ o % 8 = 0) :
    ∃ M', (Mem.store (.obj b o) q).run M = .ok ((), M') ∧
      St (HeapT m n b t F ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M' ∧
      ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, h, hs⟩ := g_ptr (hS.heap_of hn) hn o hx hc hc' ha h1
  exact ⟨M', hrun, hS.with_temp hn h fun i hi => hs i fun e => hS.world.heap.root.2.2 (e ▸ hi), hs⟩

/-- The stream is the root of its tree. -/
theorem t_root {R : Rim} (hW : Heap m n b R ((b, streamS c (headCells ip gp)) :: T) M) :
    ∀ blk, M.blocks[b]? = some blk → blk.parent = none := fun blk hb => by
  obtain ⟨blk', hb', h⟩ := hW.ent (j := 0) rfl
  cases Option.some.inj (hb.symm.trans hb')
  exact h.2.2.2.2.2.2.1

/-- A flag of the stream written. -/
theorem t_bit (hS : St (HeapT m n b t F ((b, streamS c (headCells ip gp)) :: T)) m.blocks.size fr M)
    (hn : fr.length = n) (o : Nat) {y : UInt8}
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (bitsC o y)) {s v : Nat} (hs : s < 8)
    (hc' : (streamCells c ++ headCells ip gp).set j'
      (bitsC o (UInt8.ofNat (setBitsNat y.toNat s 1 v))) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 1 = true) (h1 : o + 1 ≤ 224) :
    ∃ M', (Mem.storeBits (.obj b o) s 1 v).run M = .ok (v % 2 ^ 1, M') ∧
      St (HeapT m n b t F ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M' ∧
      ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, h⟩ := (hS.heap_of hn).stream_bit hn (j := 0) rfl o hc hs hc' ha h1
  have hsame : ∀ i, i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
    obtain ⟨blk, hbk, h⟩ := hS.world.heap.ent (j := 0) rfl
    have hy : bytesAt M b o 1 = #[.byte y] := by
      have := h.2.2.2.2.2.2.2.get hc
      unfold bytesAt blockOf
      rw [hbk]
      simpa [bitsC] using this
    have hk : Mem.bitBytes s 1 = 1 := by unfold Mem.bitBytes; omega
    have hmask : ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255 :=
      (by decide : ∀ s < 8, ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255) s hs
    rw [run_storeBits_byte M b o s 1 v hk hmask ⟨y, hy⟩] at hrun
    split at hrun
    · cases hrun
      intro i hi
      rw [wr, ite_eq_left (by omega), Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
    · cases hrun
  exact ⟨M', hrun, hS.with_temp hn h fun i hi => hsame i fun e => hS.world.heap.root.2.2 (e ▸ hi), hsame⟩

/-- A copy of a text under the stream, and a pointer member that holds it. -/
theorem g_copy {R : Rim} {x : Nat} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {cf : Ptr → CStream}
    (hS : St (Heap m n b R ((b, streamS c (headCells ip gp)) :: T)) m.blocks.size fr M)
    (hn : fr.length = n) (hT : TextAt M x w) (hz : ∀ a ∈ w.val, a ≠ 0#u8) (hl : w.val.length < allocBound)
    (o : Nat) {y : Ptr}
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : ∀ q, (streamCells c ++ headCells ip gp).set j' (valC o q) = streamCells (cf q) ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 8 = true)
    (h1 : o + 8 ≤ 224 ∧ o % 8 = 0) :
    ∃ y M1 M', (Talloc.ta_xstrdup (.obj b 0) (.obj x 0)).run M = .ok (.obj y 0, M1) ∧
      (Mem.store (.obj b o) (.obj y 0 : Ptr)).run M1 = .ok ((), M') ∧
      St (Heap m n b R ((b, streamS (cf (.obj y 0)) (headCells ip gp)) :: (T ++
        [(y, txtS (some b) (w.val ++ [⟨0⟩]))]))) m.blocks.size fr M' ∧
      ∀ i, i < M.blocks.size → i ≠ b → M'.blocks[i]? = M.blocks[i]? := by
  have hp := hS.stream_parent (j := 0) rfl
  have hrun := Regrow.run_ta_xstrdup hp hT.2 hz hl
  have hS1 := hS.heap_push hn (p := b) .root (txtS_new (p := b) (bs := w.val ++ [⟨0⟩]) (al := 16)) rfl rfl rfl
  obtain ⟨M', hrun', hS2, hs⟩ := g_ptr hS1 hn o (CStr.decode_encode_obj _ _) hc (hc' _) ha h1
  refine ⟨_, _, M', hrun, hrun', hS2, fun i hi hne => (hs i hne).trans ?_⟩
  rw [Array.getElem?_push, ite_eq_right (by omega)]

end

/-! ### The block of the context -/

/-- The slot of an `AVIOContext`: memory of the world's, in no talloc tree. -/
def ctxS : Slot := fun blk => blk.live = true ∧ WorldBlock blk ∧ blk.parent = none

/-- What `avio_open2` left after the blocks there were. -/
theorem ctx_block {m m' : Mem} {rs : List (Ptr × Nat)} (h : WorldGrewIn m m' rs) {i : Nat}
    (hi : m.blocks.size ≤ i) {α : Type} [CVal α] {x : α} (hF : FieldIs m' (.obj i 0) 0 α x) :
    ∃ blk, m'.blocks[i]? = some blk ∧ ctxS blk := by
  obtain ⟨blk, hb, h1, -⟩ := Tree.fieldIs_blk.mp hF
  exact ⟨blk, hb, h1, h.2.2 i blk hi hb h1⟩

/-- A block that a callee left, as one more the proof knows. -/
theorem t_know {m M : Mem} {n b t : Nat} {F : Nat → Prop} {E : List (Nat × Slot)} {fr : List Slot}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) {i : Nat} {s : Slot}
    (hi : m.blocks.size + n ≤ i ∧ ¬ F i) (hE : ∀ e ∈ E, e.1 ≠ i) (hs : ∃ blk, M.blocks[i]? = some blk ∧ s blk) :
    St (HeapT m n b t F (E ++ [(i, s)])) m.blocks.size fr M :=
  St.heapT hn ⟨hS.world.heap.know hi hE hs, hS.world.temp⟩ hS.slots

/-! ### The end -/

section
variable {init : Achates.M Unit} {wd : StreamGen.World} {K : Nat → Prop} {m M : Mem} {b : Nat} {c c' : CStream}
  {ip gp : Ptr} {v v' : stream_h.Stream} {R : Rim} {T : List (Nat × Slot)}
  {names : Ptr → Aeneas.Std.U64 → Prop} {G P : List Nat}

/-- `p` is the text the port has, or NULL where it has none, and may be a
member of the stream in the block `b`: where it is a talloc allocation, it is
one under `b`. -/
def Text (K : Nat → Prop) (m : Mem) (b : Nat) (p : Ptr) (s : Option (List Aeneas.Std.U8)) : Prop :=
  OptStrAt K m p s ∧ ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i

theorem Text.mono {K' : Nat → Prop} {m' : Mem} {p : Ptr} {s : Option (List Aeneas.Std.U8)}
    (h : Text K m b p s) (hK : ∀ i, K i → K' i) (hm : ∀ i, K i → m'.blocks[i]? = m.blocks[i]?) :
    Text K' m' b p s :=
  ⟨h.1.mono hK hm, fun i o he => (h.2 i o he).same (hm i (h.1.block he))⟩

/-- `p` is the static C string `s`, in no talloc tree. -/
def LitAt (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  IsCStr m p s ∧ ∀ i o, p = .obj i o → ∃ blk, m.blocks[i]? = some blk ∧ blk.kind ≠ .talloc

theorem LitAt.of_block {m0 : Mem} {b : Nat} {d : Array MByte} {al ro kd par dt}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩)
    (hx : Extends m0 m) (hd : d.toList.take (s.val ++ [0#u8]).length = (s.val ++ [0#u8]).map byte)
    (hk : kd ≠ .talloc) : LitAt m (.obj b 0) s :=
  ⟨Region.of_block hb hx hd, fun i o he => by
    cases he
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨_, (hx.2 b hlt).trans ((Array.getElem?_eq_getElem hlt).symm.trans hb), hk⟩⟩

/-- `p` is the text the port has, or NULL where it has none: a text that was
there at the call, or one of the copies `T` that the function made. -/
def Held (K : Nat → Prop) (m : Mem) (b : Nat) (T : List (Nat × Slot)) (p : Ptr) :
    Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Prop
  | none => p = .null
  | some w => Text K m b p (some w.val) ∨ ∃ y, p = .obj y 0 ∧ (y, txtS (some b) (w.val ++ [⟨0⟩])) ∈ T

theorem Held.of_opt {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : Text K m b p (o.map (·.val))) : Held K m b T p o := by
  cases o with
  | none => exact h.1
  | some w => exact .inl h

theorem Held.more {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {e : Nat × Slot}
    (h : Held K m b T p o) : Held K m b (T ++ [e]) p o := by
  cases o with
  | none => exact h
  | some w => exact h.imp_right fun ⟨y, h1, h2⟩ => ⟨y, h1, List.mem_append_left _ h2⟩

/-- A literal of the program's, as a text of the stream's. -/
theorem lit_at (h : Newborn init wd K m b c ip gp v) {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hp : ∀ M, StaticsReady init M → LitAt M p s) : Text K m b p (some s.val) := by
  obtain ⟨-, m0, h0, h1, h2⟩ := h.kept
  obtain ⟨i, o, blk, rfl, hb, -⟩ := (hp m0 ⟨m0, h0, Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩).1
  obtain ⟨h3, h4⟩ := hp m ⟨m0, h0, h1⟩
  refine ⟨⟨i, o, rfl, h3, h2 i (Array.getElem?_eq_some_iff.mp hb).1⟩, fun j o' he => ?_⟩
  obtain ⟨blk', hb', hk⟩ := h4 j o' he
  exact ⟨blk', hb', fun _ h => absurd h hk⟩

/-- A text of the stream's at the call. -/
theorem text_of (h : StreamFits names K m b c v) {p : Ptr} {s : Option (List Aeneas.Std.U8)}
    (hs : OptStrAt K m p s) (hp : p ∈ c.texts) : Text K m b p s := ⟨hs, h.held p hp⟩

theorem in_caller (h : Newborn init wd K m b c ip gp v) : b < m.blocks.size :=
  let ⟨_, hb, _⟩ := h.holds
  (Array.getElem?_eq_some_iff.mp hb).1

/-- The stream with its members set and the texts `T` under it, where the
function returns `STREAM_OK`: a stream whose backend is an `AVIOContext`, the
block of `P`, or none. -/
theorem opened_leaf (h : Newborn init wd K m b c ip gp v)
    (hW : Heap m 0 b R ((b, streamS c' (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i)
    (hfits : ∀ (K' : Nat → Prop) (M' : Mem), (∀ i, K i → K' i) →
      (∀ i, K i → M'.blocks[i]? = m.blocks[i]?) →
      Text K' M' b c'.effective (v'.effective_url.map (·.val)) →
      Text K' M' b c'.mime (v'.mime_type.map (·.val)) → StreamFits wd.names K' M' b c' v')
    (he : Held K m b T c'.effective v'.effective_url) (hm : Held K m b T c'.mime v'.mime_type)
    (hbuf : c'.buffer = .null) (hvb : v'.buffer = v.buffer)
    (hn : (numsOf v', v'.requested_buffer_size, v'.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read))
    (hc : CloseFits v'.close v'.priv_) (hw : WriteFits v'.write_buffer v'.priv_)
    (hp : ∀ i o, c'.priv = .obj i o → v'.close = .LavfCloseF ∧ i ∈ P) (hP : P.Nodup) (hPT : ∀ i ∈ P, (i, ctxS) ∈ T)
    (hL : ∀ K' : Nat → Prop, (∀ i ∈ P, CtxAt M i) →
      Leaf wd K' M c'.priv v'.fill_buffer v'.seek v'.get_size v'.priv_ P) :
    OpenLeft init wd K G m b c ip gp v 1 M v' := by
  have hsame : ∀ i, K i → M.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW hR hi
  have hsz : m.blocks.size ≤ M.blocks.size := by have := hW.size; omega
  have hT : ∀ e ∈ T, m.blocks.size ≤ e.1 ∧ e.1 < M.blocks.size := by
    intro e he
    obtain ⟨⟨h1, -⟩, blk, hb, -⟩ := hW.ents e (List.mem_cons_of_mem _ he)
    refine ⟨?_, (Array.getElem?_eq_some_iff.mp hb).1⟩
    rcases h1 with h1 | h1
    · have hnd := hW.apart
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [hR, List.mem_singleton] at h1
      exact absurd (h1 ▸ List.mem_map_of_mem he) hnd.1
    · omega
  have hctx : ∀ i ∈ P, CtxAt M i ∧ ∀ {s : List Aeneas.Std.U8} {blk : Block}, txtS (some b) s blk → ∀ blk', M.blocks[i]? = some blk' → blk' ≠ blk := by
    intro i hi
    obtain ⟨-, blk, hb, h1, h2, h3⟩ := hW.ents _ (List.mem_cons_of_mem _ (hPT i hi))
    refine ⟨⟨⟨blk, hb, h1, h2, h3⟩, fun j x hj hl hk hp => ?_⟩, fun ht blk' hb' he => ?_⟩
    · have hi0 := (hT _ (hPT i hi)).1
      by_cases hj0 : j < m.blocks.size
      · by_cases hjb : j = b
        · subst hjb
          obtain ⟨y, hy, hs⟩ := hW.ent (j := 0) rfl
          obtain rfl := Option.some.inj (hj.symm.trans hy)
          rw [hs.2.2.2.2.2.2.1] at hp
          cases hp
        · rw [hW.old j hj0 (by rw [hR]; simpa using hjb)] at hj
          obtain ⟨hj1, rfl⟩ := Array.getElem?_eq_some_iff.mp hj
          have := h.parents j hj1 hl i hp
          omega
      · rcases hW.new j x (by omega) hj hl with ⟨-, h4⟩ | ⟨-, -, h4⟩ | h4
        · rw [h4] at hp; cases hp
        · cases h4 with
          | root =>
            obtain ⟨y, hy, hs⟩ := hW.ent (j := 0) rfl
            obtain rfl := Option.some.inj (hj.symm.trans hy)
            rw [hs.2.2.2.2.2.2.1] at hp
            cases hp
          | child k1 k2 k3 k4 k5 =>
            obtain rfl := Option.some.inj (hj.symm.trans k1)
            obtain rfl := Option.some.inj (hp.symm.trans k4)
            cases k5 with
            | root => exact absurd (hT _ (hPT _ hi)).1 (by have := in_caller h; omega)
            | child g1 g2 g3 =>
              obtain rfl := Option.some.inj (hb.symm.trans g1)
              rw [h2.1] at g3
              cases g3
        · exact hf j h4
    · obtain rfl := Option.some.inj (hb.symm.trans hb')
      subst he
      obtain ⟨-, -, -, h4, -⟩ := ht
      rw [h3] at h4
      cases h4
  have hstr : ∀ {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}, Held K m b T p o →
      Text (fun i => K i ∨ i ∈ T.map Prod.fst ∧ i ∉ P) M b p (o.map (·.val)) := by
    intro p o ho
    cases o with
    | none => exact ⟨ho, fun _ _ he => nomatch (show p = .null from ho).symm.trans he⟩
    | some w =>
      rcases ho with ho | ⟨y, rfl, hy⟩
      · exact ho.mono (fun i hi => .inl hi) hsame
      · obtain ⟨-, blk, hb, ht⟩ := hW.ents _ (List.mem_cons_of_mem _ hy)
        exact ⟨⟨y, 0, rfl, ht.region hb, .inr ⟨List.mem_map_of_mem (f := Prod.fst) hy, fun hi => (hctx y hi).2 ht blk hb rfl⟩⟩,
          fun _ _ he => by cases he; exact heldBy_of_txtS ⟨blk, hb, ht⟩⟩
  refine ⟨R, c', hR, ?_, ⟨fun i _ hi => absurd hi (hd i), hd b, fun i _ _ hi => absurd hi (hd i)⟩,
    fun _ => hf, fun _ => ⟨hbuf, hn, hvb, fun i => K i ∨ i ∈ T.map Prod.fst ∧ i ∉ P, 0, P, ?_,
      fun i hi => .inl hi, fun i hi => hi.imp_right fun hi => ?_,
      hfits _ _ (fun i hi => .inl hi) hsame (hstr he) (hstr hm), hL _ fun i hi => (hctx i hi).1, hP,
      fun i hi => ⟨.inl (hT _ (hPT i hi)).1, (hT _ (hPT i hi)).2, fun hk => hk.elim (fun hk => by
        have := h.kept.1 i hk; have := (hT _ (hPT i hi)).1; omega) fun hk => hk.2 hi⟩,
      ⟨hc, hw, fun i o he => ?_, fun i hi => absurd hi (hd i)⟩,
      fun i hi => absurd hi (hf i)⟩⟩
  · exact { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }
  · obtain ⟨-, m0, h0, h3, h4⟩ := h.kept
    refine ⟨fun i hi => ?_, m0, h0, ?_, fun i hi => .inl (h4 i hi)⟩
    · rcases hi with hi | hi
      · have := h.kept.1 i hi
        omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi.1
        exact (hT e he).2
    · obtain ⟨m1, h0', h5⟩ := h.statics hW hR
      obtain rfl : m1 = m0 := by
        rw [h0] at h0'
        cases h0'
        rfl
      exact h5
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi.1
    exact (hT e he).1
  · obtain ⟨h1, h2⟩ := hp i o he
    obtain ⟨⟨⟨blk, h3, -, h4, -⟩, -⟩, -⟩ := hctx i h2
    exact .inr ⟨h1, blk, h3, fun _ h => by rw [h4.1] at h; cases h⟩

/-- The C struct before the open of the URL. -/
def midC (c : CStream) (y : UInt8) (e t d l : Ptr) : CStream :=
  { c with seek := .null, bits0 := y, effective := e, mime := t, demuxer := d, lavf := l }

/-- The C struct after it. -/
def doneC (c : CStream) (y : UInt8) (e t d l q s : Ptr) : CStream :=
  { c with
    fill := fn_backend_FillBufferFn .LavfFillBuffer, write := fn_backend_WriteBufferFn .LavfWriteBuffer
    seek := s, size := fn_backend_GetSizeFn .LavfGetSize, control := fn_backend_ControlFn .LavfControl
    close := fn_backend_CloseFn .LavfCloseF, priv := q, bits0 := y, effective := e, mime := t
    demuxer := d, lavf := l }

/-- The texts of the stream that `open_f` leaves: three of them as they were. -/
theorem texts_held {K' : Nat → Prop} {M' : Mem} (h : StreamFits names K' M' b c v) (h1 : c'.url = c.url)
    (h2 : c'.path = c.path) (h3 : c'.server = c.server) {o1 o2 o3 o4 : Option (List Aeneas.Std.U8)}
    (h4 : Text K' M' b c'.effective o1) (h5 : Text K' M' b c'.mime o2) (h6 : Text K' M' b c'.demuxer o3)
    (h7 : Text K' M' b c'.lavf o4) : ∀ p ∈ c'.texts, ∀ i o, p = .obj i o → HeldBy M' (.obj b 0) i := by
  have h0 := h.held
  simp only [CStream.texts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    h1, h2, h3] at h0 ⊢
  exact ⟨h0.1, h0.2.1, h4.2, h5.2, h0.2.2.2.2.1, h6.2, h7.2⟩

theorem early_end (h : Newborn init wd K m b c ip gp v) {y : UInt8} {pd pl : Ptr}
    {d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net : Bool}
    (hW : Heap m 0 b R ((b, streamS (midC c y c.effective c.mime pd pl) (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hdt : ∀ i, ¬ R.dt i)
    (hy : FlagsAre y (flags0 (earlyV v d l net)))
    (hd : Text K m b pd (d.map (·.val))) (hl : Text K m b pl (l.map (·.val))) :
    OpenLeft init wd K G m b c ip gp v 1 M (earlyV v d l net) := by
  have hF := h.fits
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := h.plain
  refine opened_leaf h hW hR hf hdt (fun K' M' hK hm he ht => ?_)
    (Held.of_opt (text_of (p := c.effective) hF hF.effective (by simp [CStream.texts])))
    (Held.of_opt (text_of (p := c.mime) hF hF.mime (by simp [CStream.texts]))) h.no_ring rfl rfl ?_ ?_
    (fun i o he => nomatch h.no_priv.symm.trans he) List.nodup_nil (fun i hi => nomatch hi)
    (fun K' _ => .inl ⟨u1, rfl, u4, rfl, u7⟩)
  · exact { (hF.mono hK hm) with
      seek := rfl, bits0 := hy, effective := he.1, mime := ht.1
      demuxer := (hd.mono hK hm).1, lavf := (hl.mono hK hm).1
      held := texts_held (hF.mono hK hm) rfl rfl rfl he ht (hd.mono hK hm) (hl.mono hK hm) }
  · show CloseFits v.close v.priv_
    rw [u6, u7]
    trivial
  · show WriteFits v.write_buffer v.priv_
    rw [u2]
    trivial

theorem done_end (h : Newborn init wd K m b c ip gp v) {y : UInt8} {pe pt pd pl q : Ptr}
    {e t d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net seek : Bool} {pb : avio.AvioContext}
    (hW : Heap m 0 b R ((b, streamS (doneC c y pe pt pd pl q
      (fn_backend_SeekFn (if seek then .LavfSeek else .Null))) (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hdt : ∀ i, ¬ R.dt i)
    (hy : FlagsAre y (flags0 (openedV v e t d l pb seek net)))
    (he : Held K m b T pe e) (ht : Held K m b T pt t)
    (hd : Text K m b pd (d.map (·.val))) (hl : Text K m b pl (l.map (·.val)))
    {i : Nat} (hq : q = .obj i 0 ∧ (i, ctxS) ∈ T) (hn : wd.names q pb.id) :
    OpenLeft init wd K G m b c ip gp v 1 M (openedV v e t d l pb seek net) := by
  have hF := h.fits
  obtain ⟨rfl, hq⟩ := hq
  refine opened_leaf (P := [i]) h hW hR hf hdt (fun K' M' hK hm he ht => ?_) he ht h.no_ring rfl rfl trivial trivial
    (fun i o he => ?_) (by simp) (fun j hj => List.mem_singleton.mp hj ▸ hq)
    (fun K' hc => .inr (.inr (.inr (.inl ⟨i, pb, rfl, rfl, rfl, .inr rfl, ?_, .inr rfl, hc i (by simp), hn⟩))))
  · exact { (hF.mono hK hm) with
      fill := rfl, write := rfl, seek := rfl, size := rfl, control := rfl, close := rfl
      bits0 := hy, effective := he.1, mime := ht.1, demuxer := (hd.mono hK hm).1, lavf := (hl.mono hK hm).1
      held := texts_held (hF.mono hK hm) rfl rfl rfl he ht (hd.mono hK hm) (hl.mono hK hm) }
  · cases he
    exact ⟨rfl, by simp⟩
  · cases seek
    · exact .inl rfl
    · exact .inr rfl

end

/-! ### Schemes with other names -/

section
variable {m M M' : Mem} {n b t j : Nat} {F : Nat → Prop} {E : List (Nat × Slot)} {fr : List Slot}

/-- The state after a callee that wrote the `struct bstr` `a'` over a local. -/
theorem t_wrote {a a' : Agg} (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (aggS a)) (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 16)])
    (hby : bytesAt M' (m.blocks.size + j) 0 16 = a'.bytes) :
    St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' ∧
      ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
  have hg := HeapGrew.unchangedIn (b := b) hU
  refine ⟨hS.with_temp (by rw [List.length_set]; exact hn) ((hS.heap_of hn).heap_wrote_at hn hj hU hby)
    fun i hi => ?_, fun i hi hne => hg.same i hi hne⟩
  have := hS.world.heap.far_new i hi
  have := (List.getElem?_eq_some_iff.mp hj).1
  exact hg.same i (by omega) (by omega)

/-- A view that is the end of itself starts where it did. -/
theorem end_self {a a' : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {p : Ptr} (h : EndOf a s a' s)
    (hp : Agg.get Ptr a 0 = .ok p) : Agg.get Ptr a' 0 = .ok p := by
  obtain ⟨i, o, k, h1, h2, h3, h4⟩ := h
  have hk : k = 0 := by
    have := congrArg List.length h3
    rw [List.length_drop] at this
    omega
  subst hk
  rw [h2, ← hp, h1]
  simp

theorem spelled_plain {a : List VArg} {f u : List Aeneas.Std.U8} (h : Contract.Spelled M f a u) :
    ∀ s : List Aeneas.Std.U8, (∀ x ∈ s, x ≠ 0#u8 ∧ x ≠ 37#u8) → Contract.Spelled M (s ++ f) a (s ++ u)
  | [], _ => h
  | x :: s, hs => .plain (hs x (.head _)).1 (hs x (.head _)).2 (spelled_plain h s fun y hy => hs y (.tail _ hy))

/-- `ta_asprintf (t, "<scheme>%.*s", ..)` of what is after the scheme, in the
function's own tree. -/
theorem t_scheme {f : Ptr → Ptr → List VArg → Achates.M Ptr} (hc : Contract.taAsprintf f)
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) {p q : Ptr}
    {fm s y : Aeneas.Std.Slice Aeneas.Std.U8} (hp : IsCStr M p fm)
    (hf : fm.val = s.val ++ [37#u8, 46#u8, 42#u8, 115#u8]) (hs : ∀ x ∈ s.val, x ≠ 0#u8 ∧ x ≠ 37#u8)
    (hy : IsCStr M q y) (hz : NulFree y.val) (hl : s.val.length + y.val.length < allocBound) :
    ∃ w, stream_lavf.with_scheme s y = .ok w ∧ w.val = s.val ++ y.val ∧
      ∃ M', (f (.obj t 0) p [VArg.sint "int" (UInt.toS 32 (UInt.ofNat 64 y.length)), VArg.ptr "char" q]).run M =
        .ok (.obj M.blocks.size 0, M') ∧
      St (HeapT m n b t (fun i => F i ∨ i = M.blocks.size) E) m.blocks.size fr M' ∧
      IsCStr M' (.obj M.blocks.size 0) (Aeneas.Std.alloc.vec.Vec.deref w) ∧
      (∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) := by
  have hl' : s.val.length + y.val.length < 2 ^ 20 := hl
  obtain ⟨w, h1, h2⟩ := with_scheme_ok s y (by omega)
  have hsp : Contract.Spelled M fm.val
      [VArg.sint "int" (UInt.toS 32 (UInt.ofNat 64 y.length)), VArg.ptr "char" q] (s.val ++ (y.val ++ [])) := by
    rw [hf]
    refine spelled_plain ?_ _ hs
    have h3 : cut y.val y.val.length = y.val := cut_lit hz
    rw [← h3]
    exact spelled_whole (bs := y.val) (Printf.region_prefix hy) rfl (by show y.val.length < _; omega) .nil
  rw [List.append_nil] at hsp
  refine ⟨w, h1, h2, _, hc M _ p fm _ _ hS.world.parent hp hsp (by
    simp only [List.length_append, Mem.allocLimit]
    omega), ?_, ?_, fun i hi => ?_⟩
  · exact hS.temp_text hn rfl rfl rfl
  · rw [IsCStr, Tree.deref_val, h2]
    exact Regrow.region_new M _ _ rfl rfl
  · rw [Array.getElem?_push, ite_eq_right (by omega)]

end

/-! ### The places where ways meet -/

section
variable {H : Type}

/-- What `open_f` leaves where its block ends: `x` is what an early return
gives, with the locals still there and the function's own tree gone; with
`none`, the end is still to come: the dictionary and the tree to free, and
the local `res` that holds the result. -/
def OpenEnd (init : Achates.M Unit) (wd : StreamGen.World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b : Nat) (c : CStream)
    (ip gp : Ptr) (v : stream_h.Stream) (dicts : Ptr → Dict → Prop) (x : Option I32) (M : Mem)
    (r : Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∃ y c' T fr a, r = .ok y ∧ fr.length = 12 ∧ y.1 = i32 a ∧
    (∀ M', Heap m 0 b (openRim b) ((b, streamS c' (headCells ip gp)) :: T) M' →
      OpenLeft init wd K G m b c ip gp v a M' y.2.2) ∧
    match x with
    | some a' => a' = a ∧
      St (Heap m 12 b (openRim b) ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M
    | none => ∃ t F q d, dicts q d ∧ fr[1]? = some (valS I32 (some a)) ∧ fr[2]? = some (valS Ptr (some q)) ∧
      fr[3]? = some (valS Ptr (some (.obj t 0))) ∧
      St (HeapT m 12 b t F ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M

/-- A text of the caller's in an open. -/
theorem now {init : Achates.M Unit} {wd : StreamGen.World} {K : Nat → Prop} {m M : Mem} {n b : Nat}
    {c : CStream} {ip gp : Ptr} {v : stream_h.Stream} {R : Rim} {E : List (Nat × Slot)}
    (h : Newborn init wd K m b c ip gp v) (hW : Heap m n b R E M) (hR : R.own = [b]) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hp : StrAt K m p s.val) : IsCStr M p s := by
  obtain ⟨i, o, rfl, h1, h2⟩ := hp
  exact region_eq (h.same hW hR h2) h1

/-- The end of a text, past a prefix without a NUL. -/
theorem at_drop {K : Nat → Prop} {m : Mem} {p : Ptr} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat}
    (hp : StrAt K m p s.val) (hy : y.val = s.val.drop k) (hk : k ≤ s.val.length) :
    ∃ i o, p = .obj i o ∧ StrAt K m (.obj i (o + k)) y.val := by
  obtain ⟨i, o, rfl, h1, h2⟩ := hp
  refine ⟨i, o, rfl, i, _, rfl, ?_, h2⟩
  have := Loop.region_drop h1 k (by rw [List.length_append]; omega)
  rwa [List.drop_append_of_le_length hk, ← hy] at this

end

/-- `mp_url_escape` returns a new allocation. -/
theorem escape_new [Achates.Adjacency] (f k : Nat) (ctx url ok : Ptr) :
    Ends k (fun p => ∃ b o, p = .obj b o ∧ k ≤ b) (Stream.Stream.Stream_c.mp_url_escape f ctx url ok) := by
  unfold Stream.Stream.Stream_c.mp_url_escape
  refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun c4 _ => ?_
  refine Ends.bind (Q := fun p => ∃ b o, p = .obj b o ∧ k ≤ b) ?_ fun r hr =>
    Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => Ends.pure hr
  refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun t1 _ => ?_
  refine Ends.bind (Ends.alloc_size _ _) fun t2 h2 => ?_
  refine Ends.bind (Ends.set_loc _ _) fun t3 h3 => ?_
  subst h3
  refine Ends.bind (Q := fun p => p = t3) ?_ fun t4 h4 => ?_
  · unfold Stream.Ta.Ta_h.ta_oom_p
    refine Ends.ite ?_ ?_
    · exact Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => Ends.pure rfl
    · exact Ends.pure rfl
  subst h4
  refine Ends.ite ?_ ?_
  · refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    exact Ends.pure h2
  · refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    exact Ends.pure h2
/-- `normalize_url` returns the string it is given, or a new one. -/
theorem normalize_own [Achates.Adjacency] (f k : Nat) (ctx fl : Ptr) :
    Ends k (SameOrNew k fl) (@Stream.Stream.Stream_lavf_c.normalize_url _ ⟨Misc.Misc.Bstr_c.bstr_split_tok f⟩ ⟨Misc.Misc.Bstr_c.bstrcmp f⟩ f ctx fl) := by
  unfold Stream.Stream.Stream_lavf_c.normalize_url
  refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun c4 _ => ?_
  refine Ends.bind (Q := SameOrNew k fl) ?_ fun r hr =>
    Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => Ends.pure hr
  refine Ends.bind (Q := fun _ => True) ?_ fun t1 _ => ?_
  · ends_quiet
  refine Ends.bind (Q := fun _ => True) ?_ fun t2 _ => ?_
  · ends_quiet
  refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
  refine Ends.bind (Ends.forIn_fuel (I := fun s => ∀ r, s.1 = some r → SameOrNew k fl r) (by simp) fun s hs => ?_) fun s hs => ?_
  · refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
    refine Ends.ite (Ends.pure (by simp [Rounds])) ?_
    refine Ends.bind (Ends.forIn_once (I := fun s => ∀ r, s.1 = some r → SameOrNew k fl r) ?_) fun s hs => ?_
    · refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
      refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
      refine Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => ?_
      refine Ends.bind (Q := fun _ => True) ?_ fun _ _ => ?_
      · ends_quiet
      refine Ends.ite ?_ (Ends.pure (by simp [Rounds]))
      refine Ends.bind (escape_new _ _ _ _ _) fun e he => Ends.pure ?_
      intro r hr
      cases hr
      exact .inr he
    · dsimp only
      split
      · rename_i r hr
        exact Ends.pure fun r' hr' => by cases hr'; exact hs r hr
      · exact Ends.bind (Q := fun _ => True) (by ends_quiet) fun _ _ => Ends.pure (by simp [Rounds])
  · dsimp only
    split
    · rename_i r hr
      exact Ends.pure (hs r hr)
    · exact Ends.pure (.inl rfl)

/-- The theorem of `normalize_url` with that, and what it makes in the tree
of the stream. -/
theorem normalize_in [Achates.Adjacency] {β : Type} {R : Ptr → Mem → β → Prop} {b : Nat} {fl : Ptr} {M : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R (fun f => @Stream.Stream.Stream_lavf_c.normalize_url _ ⟨Misc.Misc.Bstr_c.bstr_split_tok f⟩ ⟨Misc.Misc.Bstr_c.bstrcmp f⟩ f (.obj b 0) fl) M r)
    (hb : b < M.blocks.size) (hR : ∀ a m' y, R a m' y → Grown M m' (.obj b 0)) :
    Equal (fun a m' y => (R a m' y ∧ NoDtorFrom M.blocks.size m') ∧ SameOrNew M.blocks.size fl a)
      (fun f => @Stream.Stream.Stream_lavf_c.normalize_url _ ⟨Misc.Misc.Bstr_c.bstr_split_tok f⟩ ⟨Misc.Misc.Bstr_c.bstrcmp f⟩ f (.obj b 0) fl) M r := by
  refine Equal.ends (Equal.weakened (Equal.kin (par := some b) (k := M.blocks.size) h (fun f => ?_) ?_ (le_refl _)) fun a m' y h => ?_)
    fun f => normalize_own f _ _ _
  · unfold Stream.Stream.Stream_lavf_c.normalize_url
    kin_run
  · intro x hx
    cases hx
    exact hb
  · have hG := hR _ _ _ h.1
    refine ⟨h.1, h.2.plain (fun i hi ⟨blk, h1, h2⟩ => ⟨blk, ?_, h2⟩) fun i blk hi hb' => ?_⟩
    · rw [hG.2.1 i hi, ← Array.getElem?_eq_getElem hi, h1]
    have := (Array.getElem?_eq_some_iff.mp hb').1
    omega

section
variable {M : Mem} {p q : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8}

theorem ncmp_run (hp : IsCStr M p s) (hq : IsCStr M q t) (n : U64) :
    (Libc.strncmp p q n).run M = .ok (imI32 (Moved.ncmpI s.val t.val n.toNat), M) :=
  Moved.run_strncmp hp hq fun _ _ => rfl

theorem ncmp_at (hp : IsCStr M p s) (hq : IsCStr M q t) {n : U64} {k : Nat} (hn : n.toNat = k) :
    (Libc.strncmp p q n).run M = .ok (imI32 (Moved.ncmpI s.val t.val k), M) :=
  hn ▸ ncmp_run hp hq n

theorem ncmp_test (x : Aeneas.Std.I32) : ((!(imI32 x != 0)) = true) ↔ x = 0#i32 := by
  rw [show (0 : Achates.I32) = imI32 0#i32 by decide, bne, img_sbeq32]
  simp

theorem len_run (hp : IsCStr M p s) (hz : ∀ x ∈ s.val, x ≠ 0#u8) :
    (Libc.strlen p).run M = .ok (UInt.ofNat 64 s.val.length, M) := by
  obtain ⟨i, o, rfl⟩ := region_obj hp
  rw [Loop.run_strlen_rg hp fun _ _ => rfl, Regrow.cnt_self hz]

theorem add_run {i : Nat} {o : Int} (hp : IsCStr M (.obj i o) s) {k : Nat} (hk : k ≤ s.val.length) :
    (Ptr.add (.obj i o) 1 k).run M = .ok (.obj i (o + k), M) := by
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := hp
  cases he
  rw [List.length_append] at hsz
  rw [List.length_singleton] at hsz
  have := run_add (off := o) (es := 1) (i := (k : Int)) hb hl (by omega) (by push_cast at hsz ⊢; omega)
  simpa using this

end

/-- A local is no static object. -/
theorem local_apart {init : Achates.M Unit} {m : Mem} (h : StaticsReady init m) (j : Nat) :
    NotStatic init (.obj (m.blocks.size + j) 0) := by
  obtain ⟨m0, h0, h1⟩ := h
  intro m1 h2 b o e
  cases e
  rw [h0] at h2
  cases h2
  exact Nat.le_trans h1.1 (Nat.le_add_right _ _)

/-! ### The `AVIOInterruptCB` -/

/-- A local of two pointers. -/
def pairS (p q : Ptr) : Slot := slotS 16 8 fun d =>
  CVal.decode (d.extract 0 8) = .ok p ∧ CVal.decode (d.extract 8 16) = .ok q

section
variable {W : Mem → Prop} {k j : Nat} {M : Mem} {fr : List Slot} {p q : Ptr}

/-- The two members set. -/
theorem pair_put {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (hp : CVal.decode (CVal.encode p) = .ok p) (hq : CVal.decode (CVal.encode q) = .ok q) :
    ∃ M1 M2, (Mem.store (.obj (k + j) 0) p).run M = .ok ((), M1) ∧
      (Ptr.add (.obj (k + j) 0) 1 8).run M1 = .ok (.obj (k + j) 8, M1) ∧
      (Mem.store (.obj (k + j) 8) q).run M1 = .ok ((), M2) ∧
      St W k (fr.set j (pairS p q)) M2 ∧ ∀ i, i ≠ k + j → M2.blocks[i]? = M.blocks[i]? := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨M1, h1, hS1⟩ := hS.store (Q' := fun d => CVal.decode (d.extract 0 8) = .ok p) (off := 0)
    (bs := CVal.encode p) (a := 8) hj (le_refl _) (by rw [CStr.size_encode_ptr]; decide) (.inr ⟨rfl, rfl⟩)
    fun d hd _ => by
      have := get_ptr_store hd hp
      rwa [agg_get] at this
  have hj1 : (fr.set j (slotS 16 8 fun d => CVal.decode (d.extract 0 8) = .ok p))[j]? = some (slotS 16 8 _) :=
    List.getElem?_set_self hjl
  obtain ⟨M2, h2, hS2⟩ := hS1.store (Q' := fun d => CVal.decode (d.extract 0 8) = .ok p ∧
      CVal.decode (d.extract 8 16) = .ok q) (off := 8)
    (bs := CVal.encode q) (a := 8) hj1 (by decide) (by rw [CStr.size_encode_ptr]; decide) (.inr ⟨rfl, rfl⟩)
    fun d hd h => by
      have hz := CStr.size_encode_ptr q
      refine ⟨?_, ?_⟩
      · rw [show (8 : Int).toNat = 8 from rfl, Loop.extract_write_other _ _ _ _ _ (by omega)]
        exact h
      · rw [show (8 : Int).toNat = 8 from rfl, Loop.extract_write_same _ _ _ _ (by omega) (by omega)]
        exact hq
  rw [List.set_set] at hS2
  refine ⟨M1, M2, by rw [store_ptr]; exact h1, hS1.add8 hj1, by rw [store_ptr]; exact h2, hS2, fun i hi => ?_⟩
  exact (store_other (x := q) (by rw [store_ptr]; exact h2) i hi).trans
    (store_other (x := p) (by rw [store_ptr]; exact h1) i hi)

theorem pair_fields (hS : St W k fr M) (hj : fr[j]? = some (pairS p q)) :
    FieldIs M (.obj (k + j) 0) 0 Ptr p ∧ FieldIs M (.obj (k + j) 0) 8 Ptr q := by
  obtain ⟨blk, hb, h1, -, h3, h4, h5, h6⟩ := hS.slots _ _ hj
  exact ⟨Tree.fieldIs_blk.mpr ⟨blk, hb, h1, by decide, by rw [h4]; decide, .inr ⟨rfl, by rw [h3]; rfl⟩, h5⟩,
    Tree.fieldIs_blk.mpr ⟨blk, hb, h1, by decide, by rw [h4]; decide, .inr ⟨rfl, by rw [h3]; rfl⟩, h6⟩⟩

end

/-- A block that runs once, at the end of the C side. -/
theorem once_end {α β γ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop} {M : Mem}
    {r : Aeneas.Std.Result γ} {init : β} {body : Nat → Unit → β → Achates.M (ForInStep β)} (_ : α)
    (h : Sim (fun x M r => P (roundVal x) M r) (fun f => body f () init) M r) :
    Sim P (fun f => forIn Once.mk init (body f)) M r :=
  Sim.tail (Sim.once (Sim.cut h fun _ _ ha => Sim.leaf ha))

theorem deref_eq (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Aeneas.Std.alloc.vec.Vec.deref v = v.slice :=
  (Aeneas.Std.Slice.eq_iff _ _).mpr (CtrPort.deref_slice v)

theorem deref_vecOf (s : Aeneas.Std.Slice Aeneas.Std.U8) : Aeneas.Std.alloc.vec.Vec.deref (vecOf s) = s := by
  refine (Aeneas.Std.Slice.eq_iff _ _).mpr ?_
  rw [CtrPort.deref_slice]
  rfl

section
variable {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m M : Mem} {n b t : Nat} {F : Nat → Prop}
  {E : List (Nat × Slot)} {fr : List Slot} {j : Nat} {a : Agg} {f : Aeneas.Std.Slice Aeneas.Std.U8}

/-- `rewrite_scheme`, then what follows it, one pair of schemes in a line. -/
theorem schemes_bind {β : Type} (f : Aeneas.Std.Slice Aeneas.Std.U8)
    (k : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Result β) :
    Aeneas.Std.bind (stream_lavf.rewrite_scheme f) k =
      Aeneas.Std.bind (stream_lavf.eatstart_either f sMms sMmshttp) fun x =>
      if x.1 then Aeneas.Std.bind (stream_lavf.with_scheme sMmsh x.2) k else
      Aeneas.Std.bind (stream_lavf.eatstart_either f sDav sWebdav) fun x =>
      if x.1 then Aeneas.Std.bind (stream_lavf.with_scheme sHttp x.2) k else
      Aeneas.Std.bind (stream_lavf.eatstart_either f sDavs sWebdavs) fun x =>
      if x.1 then Aeneas.Std.bind (stream_lavf.with_scheme sHttps x.2) k else k (vecOf f) := by
  rw [schemes_eq]
  unfold schemes
  refine (Aeneas.Std.bind_assoc _ _ _).trans (Equiv.LavfPort.step_congr _ fun ⟨b, r⟩ => ?_)
  cases b
  · refine (Aeneas.Std.bind_assoc _ _ _).trans (Equiv.LavfPort.step_congr _ fun ⟨b, r⟩ => ?_)
    cases b
    · refine (Aeneas.Std.bind_assoc _ _ _).trans (Equiv.LavfPort.step_congr _ fun ⟨b, r⟩ => ?_)
      cases b
      · exact Equiv.LavfPort.returned rfl
      · rfl
    · rfl
  · rfl

/-- What the function knows of its view of the URL. -/
structure Viewed (m : Mem) (j : Nat) (M : Mem) (p : Ptr) (f : Aeneas.Std.Slice Aeneas.Std.U8) (a : Agg) : Prop where
  view : IsBstr M a f
  start : Agg.get Ptr a 0 = .ok p
  text : IsCStr M p f
  other : OtherView (.obj (m.blocks.size + j) 0) a
  apart : ∀ i o, p = .obj i o → i < M.blocks.size ∧ i ≠ m.blocks.size + j

/-- `if (bstr_eatstart0 (&b, p1) || bstr_eatstart0 (&b, p2))`: the ways to it
meet, with what is after the scheme that was there. -/
theorem either_meet {J : Nat → Unit → Bool → Achates.M α} {p p1 p2 : Ptr} {l1 l2 : Aeneas.Std.Slice Aeneas.Std.U8}
    {rk : Bool × Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) (hj : fr[j]? = some (aggS a))
    (hv : Viewed m j M p f a) (hf : f.length < 2 ^ 31)
    (h1 : ∀ M', St (HeapT m n b t F E) m.blocks.size fr M' → IsCStr M' p1 l1)
    (h2 : ∀ M' a', St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' → IsCStr M' p2 l2)
    (hl1 : l1.length < 2 ^ 31) (hl2 : l2.length < 2 ^ 31)
    (hk : ∀ (found : Bool) (M' : Mem) (a' : Agg) (y : Aeneas.Std.Slice Aeneas.Std.U8),
      St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' →
      (found = false → y = f ∧ Viewed m j M' p f a') →
      (found = true → IsBstr M' a' y ∧ y.val.length ≤ f.val.length ∧ (∀ x ∈ y.val, x ∈ f.val) ∧ ∃ q, Agg.get Ptr a' 0 = .ok q ∧ q ≠ .null ∧ IsCStr M' q y) →
      Sim P (fun fu => J fu () found) M' (rk (found, y))) :
    Sim P (fun fu =>
      @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu (.obj (m.blocks.size + j) 0) p1 >>= fun t58 =>
        have t60 : Bool := true
        have jp : Unit → Bool → Achates.M α := J fu
        if (!(SInt.ofBool 32 t58 != 0)) = true then
          @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu (.obj (m.blocks.size + j) 0) p2 >>= fun t59 =>
            have t60 : Bool := SInt.ofBool 32 t59 != 0
            jp () t60
        else jp () t60) M (Aeneas.Std.bind (stream_lavf.eatstart_either f l1 l2) rk) := by
  have hb : ∀ x : Bool, (SInt.ofBool 32 x != 0) = x := by decide
  -- One of the two calls.
  have go : ∀ {M : Mem} {a : Agg} {fr : List Slot} {p1 : Ptr} {l1 : Aeneas.Std.Slice Aeneas.Std.U8}
      {k : Nat → Bool → Achates.M α} {rk : Bool × Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result γ},
      St (HeapT m n b t F E) m.blocks.size fr M → fr.length = n → fr[j]? = some (aggS a) → Viewed m j M p f a →
      IsCStr M p1 l1 → l1.length < 2 ^ 31 →
      (∀ (found : Bool) (M' : Mem) (a' : Agg) (y : Aeneas.Std.Slice Aeneas.Std.U8),
        St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' →
        (found = false → y = f ∧ Viewed m j M' p f a') →
        (found = true → IsBstr M' a' y ∧ y.val.length ≤ f.val.length ∧ (∀ x ∈ y.val, x ∈ f.val) ∧ ∃ q, Agg.get Ptr a' 0 = .ok q ∧ q ≠ .null ∧ IsCStr M' q y) →
        Sim P (fun fu => k fu found) M' (rk (found, y))) →
      Sim P (fun fu => @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu (.obj (m.blocks.size + j) 0) p1 >>= k fu) M
        (Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 f l1) rk) := by
    intro M a fr p1 l1 k rk hS hn hj hv h1 hl1 hk
    obtain ⟨hacc, hby⟩ := hS.agg_at hj
    refine Sim.call (eatstart0_end M _ a f hacc hby hv.view hv.other hf p1 l1 h1 hl1) (by sim_fuel_mono) ?_
    rintro _ M' ⟨found, y⟩ hy ⟨hU, rfl, a', -, hby', hv', ho', hend⟩
    obtain ⟨hS', hsame⟩ := t_wrote hS hn hj hU hby'
    have htext : IsCStr M' p f := by
      obtain ⟨i, o, h2, h3, -⟩ := id hend
      obtain ⟨i, o, rfl⟩ := region_obj hv.text
      have := hv.apart _ _ rfl
      exact region_eq (hsame _ this.1 this.2) hv.text
    refine hk found M' a' y hS' (fun e => ?_) (fun e => ⟨hv', ?_, ?_, hend.text hv.start htext⟩)
    · subst e
      obtain rfl := eat_none hy
      exact ⟨rfl, hv', end_self hend hv.start, htext, ho', fun i o e =>
        ⟨Nat.lt_of_lt_of_le (hv.apart i o e).1 hU.1, (hv.apart i o e).2⟩⟩
    · obtain ⟨_, _, k, -, -, h4, -⟩ := hend
      rw [h4, List.length_drop]
      omega
    · obtain ⟨_, _, k, -, -, h4, -⟩ := hend
      rw [h4]
      exact fun x hx => List.mem_of_mem_drop hx
  rw [either_eq]
  refine Sim.port (Aeneas.Std.bind_assoc _ _ _) ?_
  refine go hS hn hj hv (h1 _ hS) hl1 fun found M1 a1 y1 hS1 hf1 ht1 => ?_
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  cases found with
  | true =>
    refine Sim.ite (fun h => absurd h (by decide)) fun _ => ?_
    exact Sim.port (Equiv.LavfPort.returned rfl) (hk true M1 a1 y1 hS1 (fun h => nomatch h) ht1)
  | false =>
    obtain ⟨rfl, hv1⟩ := hf1 rfl
    refine Sim.ite (fun _ => ?_) fun h => absurd (by decide) h
    refine Sim.port (r' := Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 y1 l2) rk) rfl ?_
    refine go hS1 (by rw [List.length_set]; exact hn) (by rw [List.getElem?_set_self hjl]) hv1 (h2 _ _ hS1) hl2
      fun found M2 a2 y2 hS2 hf2 ht2 => ?_
    rw [List.set_set] at hS2
    show Sim P (fun fu => J fu () (SInt.ofBool 32 found != 0)) _ _
    rw [hb]
    exact hk found M2 a2 y2 hS2 hf2 ht2

/-- `filename = ta_asprintf (t, "<scheme>%.*s", BSTR_P (b))`, in one of the
ways to the open. -/
theorem scheme_meet {J : Nat → Unit → Achates.M α} {f : Ptr → Ptr → List VArg → Achates.M Ptr}
    (hc : Contract.taAsprintf f) {p nl : Ptr} {fm s y : Aeneas.Std.Slice Aeneas.Std.U8} {q : Ptr} {j3 j5 : Nat}
    {pv : Option Ptr} {rk : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) (hj : fr[j]? = some (aggS a))
    (h3 : fr[j3]? = some (valS Ptr (some (.obj t 0)))) (h5 : fr[j5]? = some (valS Ptr pv))
    (hp : IsCStr M p fm) (hf : fm.val = s.val ++ [37#u8, 46#u8, 42#u8, 115#u8])
    (hs : ∀ x ∈ s.val, x ≠ 0#u8 ∧ x ≠ 37#u8) (hv : IsBstr M a y) (hq : Agg.get Ptr a 0 = .ok q)
    (hqn : q ≠ .null) (hy : IsCStr M q y) (hz : NulFree y.val) (hl : s.val.length + y.val.length < allocBound)
    (hk : ∀ (M' : Mem) (F' : Nat → Prop) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (i : Nat),
      w.val = s.val ++ y.val → F' i →
      St (HeapT m n b t F' E) m.blocks.size (fr.set j5 (valS Ptr (some (.obj i 0)))) M' →
      IsCStr M' (.obj i 0) (Aeneas.Std.alloc.vec.Vec.deref w) → Sim P (fun fu => J fu ()) M' (rk w)) :
    Sim P (fun fu =>
      Mem.load Ptr (.obj (m.blocks.size + j3) 0) >>= fun t61 =>
      Ptr.add (.obj (m.blocks.size + j) 0) 1 8 >>= fun t62 =>
      Mem.load U64 t62 >>= fun t63 =>
      Mem.load Ptr (.obj (m.blocks.size + j) 0) >>= fun t64 =>
      have t66 : Ptr := default
      have jp : Unit → Ptr → Achates.M α := fun _ t66 =>
        f t61 p [VArg.sint "int" (UInt.toS 32 t63), VArg.ptr "char" t66] >>= fun t67 =>
        Stream.Ta.Ta_h.ta_oom_s fu t67 >>= fun t68 =>
        Mem.store (.obj (m.blocks.size + j5) 0) t68 >>= fun r => J fu r
      if (t64 != Ptr.null) = true then
        Mem.load Ptr (.obj (m.blocks.size + j) 0) >>= fun t65 =>
        have t66 : Ptr := t65
        jp () t66
      else
        have t66 := nl
        jp () t66) M (Aeneas.Std.bind (stream_lavf.with_scheme s y) rk) := by
  refine Sim.step (hS.load_val (j := j3) h3) ?_
  refine Sim.step (hS.add8 (j := j) hj) ?_
  refine Sim.step (hS.load_len_agg (j := j) hj hv.2.choose_spec.2.1) ?_
  refine Sim.step (hS.load_ptr_agg (j := j) hj hq) ?_
  refine Sim.ite (fun _ => ?_) fun h => absurd (by simpa using hqn) h
  refine Sim.step (hS.load_ptr_agg (j := j) hj hq) ?_
  obtain ⟨w, h1, h2, M', hrun, hS1, hw, -⟩ := t_scheme hc hS hn hp hf hs hy hz hl
  refine Sim.step hrun ?_
  refine Sim.step_all (a := Ptr.obj M.blocks.size 0) (fun _ => rfl) ?_
  obtain ⟨M2, hrun2, hS2⟩ := hS1.store_val (x := Ptr.obj M.blocks.size 0) (j := j5) h5 rfl rfl
    (CStr.decode_encode_obj _ _)
  refine Sim.step hrun2 ?_
  refine Sim.port ((show Aeneas.Std.bind _ rk = rk w by rw [h1, Aeneas.Std.bind_ok])) ?_
  refine hk M2 _ w _ h2 (.inr rfl) hS2 (region_eq (store_other hrun2 _ ?_) hw)
  have := hS.world.heap.size
  have := (List.getElem?_eq_some_iff.mp h5).1
  omega

end

section
variable {m M : Mem} {n b : Nat} {R : Rim} {T : List (Nat × Slot)} {fr : List Slot} {c : CStream} {ip gp : Ptr}

/-- A flag of the stream read. -/
theorem g_flag (hW : Heap m n b R ((b, streamS c (headCells ip gp)) :: T) M) {j' o : Nat} {y : UInt8}
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (bitsC o y)) (h1 : o + 1 ≤ 224) {s : Nat} (hs : s < 8) :
    (Mem.loadBits (.obj b o) s 1).run M = .ok ((y.toNat >>> s) % 2, M) := by
  obtain ⟨blk, hb, h⟩ := hW.ent (j := 0) rfl
  obtain ⟨q, h2, h3⟩ := (h.bits_iff hb hc h1 hs).mpr rfl
  have := (h.add hb (o := o) (by omega) (by exact_mod_cast (by omega : o ≤ 224))).symm.trans h2
  cases this
  exact h3

/-- A member of the stream, as one. -/
theorem g_field (hW : Heap m n b R ((b, streamS c (headCells ip gp)) :: T) M) {α : Type} [CVal α] {j' o : Nat} {x : α}
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o x)) (h1 : o + CVal.size α ≤ 224)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    FieldIs M (.obj b 0) o α x := by
  obtain ⟨blk, hb, h⟩ := hW.ent (j := 0) rfl
  exact h.field hb hc h1 ha

end

theorem field_block {α : Type} [CVal α] {M : Mem} {p : Ptr} {o : Int} {x : α} (h : FieldIs M p o α x) :
    ∃ i o' blk, p = .obj i o' ∧ M.blocks[i]? = some blk ∧ blk.live = true := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨i, o', rfl, -⟩ := run_add_ok_obj h1
  obtain ⟨blk, hb, hl, -⟩ := Tree.fieldIs_blk.mp ⟨q, h1, h2⟩
  exact ⟨i, o', blk, rfl, hb, hl⟩

theorem field_first {α : Type} [CVal α] {M : Mem} {i : Nat} {x : α} (h : FieldIs M (.obj i 0) 0 α x) :
    (Mem.load α (.obj i 0)).run M = .ok (x, M) := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨_, _, e, rfl, -⟩ := run_add_ok_obj h1
  cases e
  simpa using h2

/-- The first byte of a text of the C library's. -/
theorem first_byte {M : Mem} {x : Nat} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TextAt M x w) :
    (Mem.load U8 (.obj x 0)).run M = .ok (Loop.cU8 (Loop.cat w.val 0), M) := by
  have := write_load h.2 (j := 0) (Nat.zero_le _)
  simpa using this

theorem byte_test (x : Aeneas.Std.U8) : (Loop.cU8 x != 0) = (x != 0#u8) := by
  have h := write_zero x
  by_cases hx : x = 0#u8
  · subst hx
    rfl
  · rw [decide_eq_false hx, Bool.not_eq_false'] at h
    rw [h]
    exact (bne_iff_ne.mpr hx).symm

/-- C's test of a bit of the member `seekable`, and the port's. -/
theorem band_test (a : I32) : (SInt.band a 1 != 0) = (i32 a &&& 1#i32 != 0#i32) := by
  have h : SInt.band a 1 = imI32 (i32 a &&& 1#i32) := by rfl
  rw [h, show (0 : Achates.I32) = imI32 0#i32 by decide, bne, img_sbeq32]
  by_cases hx : i32 a &&& 1#i32 = 0#i32
  · rw [hx]
    rfl
  · rw [decide_eq_false hx]
    exact (bne_iff_ne.mpr hx).symm

theorem flag_ptr {n : Nat} {f : Bool} (h : n = f.toNat) :
    (if (SInt.ofBool 32 (n != 0) != 0) = true then Ptr.fn "Stream.Stream_lavf_c.seek" else Ptr.null) =
      fn_backend_SeekFn (if f then .LavfSeek else .Null) := by
  subst h
  cases f <;> rfl

theorem decode_seek (f : Bool) :
    CVal.decode (CVal.encode (fn_backend_SeekFn (if f then .LavfSeek else .Null))) =
      .ok (fn_backend_SeekFn (if f then .LavfSeek else .Null)) := by
  cases f
  · rfl
  · exact decode_encode_fn _

/-- What the world says of an open context, after the log of the options. -/
theorem unset_live {H : Type} {inst : host.Host H} {Live : H → avio.AvioContext → Bool → I32 → Prop}
    (hL : Host.AvioAnswers inst Live) {k : avio.AvioContext} {cl : Bool} {sk : I32} {h h' : H} {lg lv} {d : Dict}
    (h1 : Live h k cl sk) (hr : av_common.mp_avdict_print_unset inst h lg lv d = .ok h') : Live h' k cl sk := by
  unfold av_common.mp_avdict_print_unset at hr
  exact Avdict.print_live hL _ rfl h1 hr

set_option hygiene false in
/-- A value stored in the local `j`. -/
macro "put_local " j:num ppSpace α:term:max ppSpace x:term:max : tactic => `(tactic| (
  sim_head
  refine Equiv.Sim.step_ex ((hS.raw_val $α (j := $j) rfl).store_val (x := $x) (j := $j) rfl rfl rfl
    (by first | rfl | exact Equiv.CStr.decode_encode_obj _ _ | exact Equiv.decode_encode_fn _ | exact Equiv.decode_encode_i32 _))
    fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS
  dsimp only [List.set_cons_zero, List.set_cons_succ] at hS))

set_option hygiene false in
/-- The address of a member of the stream. -/
macro "stream_at" : tactic => `(tactic| (
  sim_head
  sim_by (hS.heap_of rfl).obj_add (j := 0) rfl (by decide) (by decide)))

set_option hygiene false in
/-- The member `j` of the stream, at the byte `o`, read. -/
macro "stream_get " j:num ppSpace o:num ppSpace x:term:max : tactic => `(tactic| (
  stream_at
  sim_by (hS.heap_of rfl).obj_load (j := 0) (j' := $j) (o := $o) (x := $x) rfl rfl (by decide) (by decide)))

/-- The two pointers of a static table of two. -/
theorem two_words {M m0 : Mem} {b al : Nat} {d : Array MByte} {ro : Bool} {kd : BlockKind} {par : Option Nat}
    {dt : Option Ptr} {P0 P1 G : Ptr} (hG : G = .obj b 0)
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 M) (ha : al % 8 = 0)
    (hw : Words d 16 [(0, [P0, P1])]) (h0 : wordKept P0 = true) (h1 : wordKept P1 = true) :
    FieldIs M G 0 Ptr P0 ∧ FieldIs M G 8 Ptr P1 := by
  subst hG
  exact ⟨static_field (n := 1) hb hx ha (by rw [hw.size]) (i := 0) (by decide) (hw.get 0 _ rfl h0),
    static_field (n := 1) hb hx ha (by rw [hw.size]) (i := 1) (by decide) (hw.get 1 _ rfl h1)⟩

/-- `sim_by` at the next operation. -/
macro "go_by " e:term : tactic => `(tactic| (sim_head; sim_by $e))

set_option hygiene false in
/-- The pointer `q` stored in the member `j` of the stream, at the byte `o`,
which makes the struct `c'`. -/
macro "stream_put " j:num ppSpace o:num ppSpace q:term:max ppSpace c':term:max : tactic => `(tactic| (
  stream_at
  sim_head
  refine Equiv.Sim.step_ex ((Equiv.LavfOpen.t_ptr (j' := $j) (q := $q) (c' := $c') hS rfl $o
    (by first | rfl | exact Equiv.CStr.decode_encode_obj _ _ | exact Equiv.decode_encode_fn _)
    rfl rfl rfl (by decide)).imp fun _ h => ⟨h.1, h.2.1⟩) fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS))

set_option hygiene false in
/-- The flag `s` of the stream set to `v`: the byte is `y'` then. -/
macro "stream_flag " s:num ppSpace v:term:max ppSpace f:term:max ppSpace hy:ident ppSpace y:term:max ppSpace c':term:max : tactic => `(tactic| (
  stream_at
  sim_head
  refine Equiv.Sim.step_ex ((Equiv.LavfOpen.t_bit (j' := 18) (y := $y) (s := $s) (v := $v)
    (c' := $c' (UInt8.ofNat (Equiv.setBitsNat (UInt8.toNat $y) $s 1 $v))) hS rfl 144 rfl (by decide)
    rfl rfl (by decide)).imp fun _ h => ⟨h.1, h.2.1⟩) fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS
  replace $hy := Equiv.StreamGen.flagsAre_set (s := $s) (v := $v) (f := $f) $hy (by decide) (by simp [Equiv.StreamGen.flags0])
    (by first | rfl | assumption)
  beta_reduce at hS
  revert $hy hS
  generalize UInt8.ofNat (Equiv.setBitsNat (UInt8.toNat $y) $s 1 $v) = y9
  intro hS $hy))

section
variable {H : Type} {init : Achates.M Unit} {wd : StreamGen.World} {K : Nat → Prop} {m M : Mem} {b : Nat}
  {c : CStream} {ip gp : Ptr} {v : stream_h.Stream} {dicts : Ptr → Dict → Prop} {t : Nat} {F : Nat → Prop}
  {T : List (Nat × Slot)} {fr : List Slot} {h : H} {G : List Nat}

/-- The end of an open that failed. -/
theorem fail_leaf (h_new : Newborn init wd K m b c ip gp v) {c' : CStream} {q : Ptr} {d : Dict} {v' : stream_h.Stream}
    (hS : St (HeapT m 12 b t F ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M) (hn : fr.length = 12)
    (h1 : fr[1]? = some (valS I32 (some 0))) (h2 : fr[2]? = some (valS Ptr (some q)))
    (h3 : fr[3]? = some (valS Ptr (some (.obj t 0)))) (hd : dicts q d) :
    OpenEnd init wd K G m b c ip gp v dicts none M (.ok (stream_h.STREAM_ERROR, h, v')) :=
  ⟨_, _, _, fr, 0, rfl, hn, open_error, fun _ hW => h_new.opened_failed (by decide) hW rfl (fun _ h => h) (fun _ h => h),
    t, F, q, d, hd, h1, h2, h3, hS⟩

/-- The end of an open that has its context. -/
theorem done_leaf (h_new : Newborn init wd K m b c ip gp v) {c' : CStream} {y : UInt8} {pe pt pd pl q : Ptr} {od : Dict} {i : Nat}
    {e t' d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net seek : Bool} {pb : avio.AvioContext}
    (hS : St (HeapT m 12 b t F ((b, streamS c' (headCells ip gp)) :: T)) m.blocks.size fr M) (hn : fr.length = 12)
    (h1 : fr[1]? = some (valS I32 (some 1))) (h2 : fr[2]? = some (valS Ptr (some q)))
    (h3 : fr[3]? = some (valS Ptr (some (.obj t 0)))) (hq : dicts q od)
    (hc : c' = doneC c y pe pt pd pl (.obj i 0) (fn_backend_SeekFn (if seek then .LavfSeek else .Null)))
    (hy : FlagsAre y (flags0 (openedV v e t' d l pb seek net)))
    (he : Held K m b T pe e) (ht : Held K m b T pt t')
    (hd : Text K m b pd (d.map (·.val))) (hl : Text K m b pl (l.map (·.val)))
    (hp : (i, ctxS) ∈ T) (hnm : wd.names (.obj i 0) pb.id) :
    OpenEnd init wd K G m b c ip gp v dicts none M (.ok (1#i32, h, openedV v e t' d l pb seek net)) := by
  subst hc
  exact ⟨_, _, _, fr, 1, rfl, hn, rfl,
    fun _ hW => done_end h_new hW rfl (fun _ h => h) (fun _ h => h) hy he ht hd hl ⟨rfl, hp⟩ hnm,
    t, F, q, od, hq, h1, h2, h3, hS⟩

/-- An early return, for a demuxer that opens the URL itself. -/
theorem early_leaf (h_new : Newborn init wd K m b c ip gp v) {y : UInt8} {pd pl : Ptr}
    {d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net : Bool}
    (hS : St (HeapT m 12 b t F ((b, streamS (midC c y c.effective c.mime pd pl) (headCells ip gp)) :: T))
      m.blocks.size fr M) (hn : fr.length = 12) (h3 : fr[3]? = some (valS Ptr (some (.obj t 0))))
    (hy : FlagsAre y (flags0 (earlyV v d l net)))
    (hd : Text K m b pd (d.map (·.val))) (hl : Text K m b pl (l.map (·.val))) :
    Sim (fun x M r => OpenEnd init wd K G m b c ip gp v dicts (roundVal x).1 M r)
      (fun _ => do
        let t55 ← Mem.load Ptr (.obj (m.blocks.size + 3) 0)
        Talloc.ta_free t55
        pure (ForInStep.done (some (1 : I32), ()))) M
      (.ok (stream_h.STREAM_OK, h, earlyV v d l net)) := by
  refine Sim.step (hS.load_val (j := 3) h3) ?_
  obtain ⟨M2, hrun, hS⟩ := hS.temp_free hn h_new.parents (t_root hS.world.heap)
  refine Sim.step hrun ?_
  exact Sim.leaf ⟨_, _, _, fr, 1, rfl, hn, by rw [show stream_h.STREAM_OK = 1#i32 by unfold stream_h.STREAM_OK; rfl]; rfl,
    fun M' hW => early_end h_new hW rfl (fun _ h => h) (fun _ h => h) hy hd hl, rfl, hS⟩

end

open Lean Elab Tactic Meta Equiv.SimTactic in
/-- `after_step f [args]`: `refine f (J := J) args ?_`, where `J` is the place
where the ways after the next step meet. -/
elab "after_step " f:ident " [" xs:term,* "]" : tactic => withMainContext do
  let args ← goalArgs
  let some (jF, _) ← lambdaBoundedTelescope args[3]! 1 fun xs c => do
      let k := c.headBeta.appArg!
      lambdaBoundedTelescope k 1 fun _ b => Equiv.Tags.joinParts xs b.headBeta
    | throwError "after_step: no place where two ways meet"
  let bJ ← Term.exprToSyntax jF
  evalTactic (← `(tactic| refine $f (J := $bJ) $xs.getElems* ?_))

end Equiv.LavfOpen
