import StreamEquiv.OpenSteps
import StreamEquiv.EatStart
import Equiv.FarHeap
import Equiv.RunEnds
import Equiv.AvioOpen
import Equiv.LavfOpenPort
import Equiv.Asprintf
import Equiv.NetSetup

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

/-! ### The end -/

section
variable {init : Achates.M Unit} {wd : StreamGen.World} {K : Nat → Prop} {m M : Mem} {b : Nat} {c c' : CStream}
  {ip gp : Ptr} {v v' : stream_h.Stream} {R : Rim} {T : List (Nat × Slot)}

/-- `p` is the text the port has, or NULL where it has none: a text that was
there at the call, or one of the copies `T` that the function made. -/
def Held (K : Nat → Prop) (m : Mem) (b : Nat) (T : List (Nat × Slot)) (p : Ptr) :
    Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Prop
  | none => p = .null
  | some w => StrAt K m p w.val ∨ ∃ y, p = .obj y 0 ∧ (y, txtS (some b) (w.val ++ [⟨0⟩])) ∈ T

theorem Held.of_opt {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : OptStrAt K m p (o.map (·.val))) : Held K m b T p o := by
  cases o with
  | none => exact h
  | some w => exact .inl h

theorem Held.more {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {e : Nat × Slot}
    (h : Held K m b T p o) : Held K m b (T ++ [e]) p o := by
  cases o with
  | none => exact h
  | some w => exact h.imp_right fun ⟨y, h1, h2⟩ => ⟨y, h1, List.mem_append_left _ h2⟩

/-- A literal of the program's, as a text of the stream's. -/
theorem lit_at (h : Newborn init wd K m b c ip gp v) {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hp : ∀ M, StaticsReady init M → IsCStr M p s) : StrAt K m p s.val := by
  obtain ⟨-, m0, h0, h1, h2⟩ := h.kept
  obtain ⟨i, o, blk, rfl, hb, -⟩ := hp m0 ⟨m0, h0, Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩
  exact ⟨i, o, rfl, hp m ⟨m0, h0, h1⟩, h2 i (Array.getElem?_eq_some_iff.mp hb).1⟩

/-- The stream with its members set and the texts `T` under it, where the
function returns `STREAM_OK`: a stream whose backend has no block of the
model's. -/
theorem opened_leaf (h : Newborn init wd K m b c ip gp v)
    (hW : Heap m 0 b R ((b, streamS c' (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i)
    (hfits : ∀ (K' : Nat → Prop) (M' : Mem), (∀ i, K i → K' i) →
      (∀ i, K i → M'.blocks[i]? = m.blocks[i]?) →
      OptStrAt K' M' c'.effective (v'.effective_url.map (·.val)) →
      OptStrAt K' M' c'.mime (v'.mime_type.map (·.val)) → StreamFits wd.names K' M' c' v')
    (he : Held K m b T c'.effective v'.effective_url) (hm : Held K m b T c'.mime v'.mime_type)
    (hbuf : c'.buffer = .null) (hn : numsOf v' = numsOf v) (hvb : v'.buffer = v.buffer)
    (hL : ∀ (K' : Nat → Prop) (M' : Mem),
      Leaf wd K' M' c'.priv v'.fill_buffer v'.seek v'.get_size v'.priv_ []) :
    OpenLeft init wd K m b c ip gp v 1 M v' := by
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
  have hstr : ∀ {p : Ptr} {o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}, Held K m b T p o →
      OptStrAt (fun i => K i ∨ i ∈ T.map Prod.fst) M p (o.map (·.val)) := by
    intro p o ho
    cases o with
    | none => exact ho
    | some w =>
      rcases ho with ho | ⟨y, rfl, hy⟩
      · exact StrAt.mono (fun i hi => .inl hi) hsame ho
      · obtain ⟨-, blk, hb, ht⟩ := hW.ents _ (List.mem_cons_of_mem _ hy)
        exact ⟨y, 0, rfl, ht.region hb, .inr (List.mem_map_of_mem (f := Prod.fst) hy)⟩
  refine ⟨R, c', hR, ?_, ⟨fun i _ hi => absurd hi (hd i), hd b, fun i _ _ hi => absurd hi (hd i)⟩,
    fun _ => hf, fun _ => ⟨hbuf, hn, hvb, fun i => K i ∨ i ∈ T.map Prod.fst, 0, [], ?_,
      fun i hi => .inl hi, fun i hi => hi.imp_right fun hi => ?_,
      hfits _ _ (fun i hi => .inl hi) hsame (hstr he) (hstr hm), hL _ _, List.nodup_nil,
      fun i hi => absurd hi List.not_mem_nil⟩⟩
  · exact { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }
  · obtain ⟨-, m0, h0, h3, h4⟩ := h.kept
    refine ⟨fun i hi => ?_, m0, h0, ?_, fun i hi => .inl (h4 i hi)⟩
    · rcases hi with hi | hi
      · have := h.kept.1 i hi
        omega
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
        exact (hT e he).2
    · obtain ⟨m1, h0', h5⟩ := h.statics hW hR
      obtain rfl : m1 = m0 := by
        rw [h0] at h0'
        cases h0'
        rfl
      exact h5
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
    exact (hT e he).1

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

theorem early_end (h : Newborn init wd K m b c ip gp v) {y : UInt8} {pd pl : Ptr}
    {d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net : Bool}
    (hW : Heap m 0 b R ((b, streamS (midC c y c.effective c.mime pd pl) (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hdt : ∀ i, ¬ R.dt i)
    (hy : FlagsAre y (flags0 (earlyV v d l net)))
    (hd : OptStrAt K m pd (d.map (·.val))) (hl : OptStrAt K m pl (l.map (·.val))) :
    OpenLeft init wd K m b c ip gp v 1 M (earlyV v d l net) := by
  have hF := h.fits
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := h.plain
  refine opened_leaf h hW hR hf hdt (fun K' M' hK hm he ht => ?_) (Held.of_opt hF.effective)
    (Held.of_opt hF.mime) h.no_ring rfl rfl (fun K' M' => .inl ⟨u1, rfl, u4, rfl⟩)
  exact { (hF.mono hK hm) with
    seek := rfl, bits0 := hy, effective := he, mime := ht
    demuxer := hd.mono hK hm, lavf := hl.mono hK hm }

theorem done_end (h : Newborn init wd K m b c ip gp v) {y : UInt8} {pe pt pd pl q : Ptr}
    {e t d l : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {net seek : Bool} {pb : avio.AvioContext}
    (hW : Heap m 0 b R ((b, streamS (doneC c y pe pt pd pl q
      (fn_backend_SeekFn (if seek then .LavfSeek else .Null))) (headCells ip gp)) :: T) M)
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hdt : ∀ i, ¬ R.dt i)
    (hy : FlagsAre y (flags0 (openedV v e t d l pb seek net)))
    (he : Held K m b T pe e) (ht : Held K m b T pt t)
    (hd : OptStrAt K m pd (d.map (·.val))) (hl : OptStrAt K m pl (l.map (·.val)))
    (hq : q ≠ .null) (hn : wd.names q pb.id) :
    OpenLeft init wd K m b c ip gp v 1 M (openedV v e t d l pb seek net) := by
  have hF := h.fits
  refine opened_leaf h hW hR hf hdt (fun K' M' hK hm he ht => ?_) he ht h.no_ring rfl rfl
    (fun K' M' => .inr (.inr (.inr (.inl ⟨pb, rfl, rfl, .inr rfl, ?_, .inr rfl, hq, hn⟩))))
  · exact { (hF.mono hK hm) with
      fill := rfl, write := rfl, seek := rfl, size := rfl, control := rfl, close := rfl
      bits0 := hy, effective := he, mime := ht, demuxer := hd.mono hK hm, lavf := hl.mono hK hm }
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

end Equiv.LavfOpen
