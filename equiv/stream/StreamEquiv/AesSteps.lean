import StreamEquiv.Wrapped
import StreamEquiv.AesPort
import StreamEquiv.KeptBare

/-!
# The `priv` of `stream_aes_ctr.c`: an allocation with a destructor

`open2` gives its `priv` the destructor `priv_destructor` as soon as it has
allocated it. `heirS` is the slot of such an allocation (`objS` is that of one
with none), and `St.heap_heir` the step that sets the destructor: from there
the block is the one of the rim that may have one (`Rim.dt`).

`St.heap_parsed` is the state after `parse_url`, which wrote the cipher and
the counter into `priv` and the path into the stream.
-/

set_option maxRecDepth 8192

namespace Equiv
open Achates

namespace StreamGen
open rmpv_stream

/-- An allocation of talloc's under `par` with the destructor of `stream_aes_ctr.c`. -/
def heirS (par : Option Nat) (n : Nat) (cs : List Cell) : Slot := fun blk =>
  blk.dtor = some aesPrivDtor ∧ objS par n cs { blk with dtor := none }

/-- The rim of the open: the struct is the function's, and `priv` may have a destructor. -/
abbrev heirRim (b q : Nat) : Rim := ⟨[b], fun _ => False, fun i => i = q⟩

/-- The cipher and the counter block, at byte 8 of the `priv`. -/
def aesC (a : Ptr) (iv : List Aeneas.Std.U8) : Cell :=
  ⟨8, 24, fun bs => CVal.decode (bs.extract 0 8) = .ok a ∧ ∀ i (h : i < iv.length), bs[8 + i]? = some (byte iv[i])⟩

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G N : List Nat} {m M M' : Mem} {n b d q z i k : Nat} {j j' : Nat}
  {R : Rim} {E : List (Nat × Slot)} {fr : List Slot} {cs : List Cell} {par : Option Nat} {blk : Block}
  {c c' : CStream} {ip gp : Ptr} {v v' : stream_h.Stream}

theorem heirS.kin (h : heirS par n cs blk) : blk.kind = .talloc ∧ blk.parent = par := ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem heirS.load {α : Type} [CVal α] (hb : M.blocks[i]? = some blk) (h : heirS par n cs blk)
    {j o : Nat} {x : α} (hj : cs[j]? = some (valC o x)) (h1 : o + CVal.size α ≤ n)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    (Mem.load α (.obj i o)).run M = .ok (x, M) := by
  have hc := h.2.2.2.2.2.2.2.2.get hj
  exact run_load hb h.2.1 (by omega) (by rw [h.2.2.2.2.1]; exact_mod_cast h1)
    (by rw [h.2.2.2.1]; simpa using ha) (by simpa [valC] using hc)

theorem heirS.access (hb : M.blocks[i]? = some blk) (h : heirS par n cs blk) {o : Int} {k al : Nat}
    {w : Bool} (h0 : 0 ≤ o) (h1 : o + k ≤ n) (ha : al ≤ 1 ∨ o.toNat % al = 0 ∧ 16 % al = 0) : AccessOk M i o k al w := by
  obtain ⟨-, hl, hr, hal, hs, -⟩ := h
  dsimp only at hl hr hal hs
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, by rw [hs]; exact h1, fun _ => hr, by rw [hal]; exact ha⟩

theorem heirS.add (hb : M.blocks[i]? = some blk) (h : heirS par n cs blk) {o : Int}
    (h0 : 0 ≤ o) (h1 : o ≤ n) : (Ptr.add (.obj i 0) 1 o).run M = .ok (.obj i o, M) := by
  have := run_add (off := 0) (es := 1) (i := o) hb h.2.1 (by omega) (by rw [h.2.2.2.2.1]; omega)
  simpa using this

theorem _root_.Equiv.St.heir_load {α : Type} [CVal α] (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hj : E[j]? = some (i, heirS par k cs)) {o : Nat} {x : α} (hc : cs[j']? = some (valC o x))
    (h1 : o + CVal.size α ≤ k)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    (Mem.load α (.obj i o)).run M = .ok (x, M) := by
  obtain ⟨blk, hb, h⟩ := hS.world.ent hj
  exact h.load hb hc h1 ha

/-- The state over a world with another rim. -/
theorem _root_.Equiv.St.rim {R' : Rim} {E' : List (Nat × Slot)} (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hW : Heap m n b R' E' M') (hloc : ∀ i, m.blocks.size ≤ i → i < m.blocks.size + n → M'.blocks[i]? = M.blocks[i]?) :
    St (Heap m n b R' E') m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rw [hloc _ (by omega) (by omega)]
    exact hS.slots j s hj, fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩

/-- `ta_set_destructor` on the `priv` just made. -/
theorem _root_.Equiv.St.heap_heir (hS : St (Heap m n b (openRim b) E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : E[j]? = some (q, objS par k cs)) (hqb : q ≠ b) :
    ∃ M', (Talloc.ta_set_destructor (.obj q 0) (.fn "Stream.Stream_aes_ctr_c.priv_destructor")).run M = .ok ((), M') ∧
      St (Heap m n b (heirRim b q) (E.set j (q, heirS par k cs))) m.blocks.size fr M' := by
  have h := hS.world
  obtain ⟨blk, hb, ho⟩ := h.ent hj
  have hi := h.ent_at hj
  have hq0 : m.blocks.size + n ≤ q := hi.1.resolve_left fun hc => hqb (List.mem_singleton.mp hc)
  let f : Block → Block := fun blk => { blk with dtor := some aesPrivDtor }
  have hget : ∀ i, i ≠ q → (M.blocks.modify q f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  have hq : (M.blocks.modify q f)[q]? = some (f blk) := by rw [Array.getElem?_modify, ite_eq_left rfl, hb]; rfl
  have hback : ∀ {i : Nat} {x : Block}, (M.blocks.modify q f)[i]? = some x →
      ∃ y, M.blocks[i]? = some y ∧ x.live = y.live ∧ x.kind = y.kind ∧ x.parent = y.parent ∧ (i ≠ q → x = y) := by
    intro i x hx
    by_cases hi : i = q
    · subst hi
      obtain rfl := Option.some.inj (hq.symm.trans hx)
      exact ⟨blk, hb, rfl, rfl, rfl, fun h => absurd rfl h⟩
    · exact ⟨x, (hget i hi).symm.trans hx, rfl, rfl, rfl, fun _ => rfl⟩
  have htree : ∀ {i}, InTree M b i → InTree { M with blocks := M.blocks.modify q f } b i := fun hi => inTree_congr (fun i y _ hy hl hk => by
    by_cases hiq : i = q
    · subst hiq
      obtain rfl := Option.some.inj (hb.symm.trans hy)
      exact ⟨_, hq, hl, hk, rfl⟩
    · exact ⟨y, (hget i hiq).trans hy, hl, hk, rfl⟩) hi
  refine ⟨{ M with blocks := M.blocks.modify q f }, ?_, hS.rim hn ?_ fun i _ h2 => hget i (by omega)⟩
  · have ht : TallocParent M (.obj q 0) := .inr ⟨q, blk, rfl, hb, ho.1, ho.2.2.2.2.1⟩
    unfold Talloc.ta_set_destructor
    simp only [StateT.run_bind, run_block ht, except_bind_ok]
    rfl
  refine ⟨by simpa using h.size, ⟨h.root.1, by simpa using h.root.2.1, h.root.2.2⟩, fun i hi => ?_, fun i hi hn' => ?_, fun e he => ?_, ?_,
    fun i x hi hx hl => ?_, fun i hi hl p hp => ?_, fun i x h1 h2 hx => ?_, fun i hi => hi.elim, fun i x p hi => hi.elim⟩
  · obtain rfl := List.mem_singleton.mp hi
    refine ⟨(h.own i hi).1, htree (h.own i hi).2.1, fun x hx => ?_⟩
    obtain ⟨y, hy, -, -, -, he⟩ := hback hx
    obtain rfl := he (Ne.symm hqb)
    exact ⟨((h.own i hi).2.2 x hy).1, ((h.own i hi).2.2 x hy).2.imp_right fun h => h.elim⟩
  · exact (hget i (by omega)).trans (h.old i hi hn')
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
    have hl' : l < E.length := by simpa using hl
    rw [List.getElem_set]
    split
    · exact ⟨hi, _, hq, rfl, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, rfl, ho.2.2.2.2.2.2⟩
    · rename_i hne
      have hne' := h.ent_ne hj (List.getElem?_eq_getElem hl') (Ne.symm hne)
      obtain ⟨h1, x, hx, h2⟩ := h.ents _ (List.getElem_mem hl')
      exact ⟨h1, x, (hget _ hne').trans hx, h2⟩
  · rw [List.map_set]
    have : (E.map Prod.fst)[j]? = some q := by simp [hj]
    rw [show (E.map Prod.fst).set j q = E.map Prod.fst from by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp this
      rw [← he]; exact List.set_getElem_self hlt]
    exact h.apart
  · obtain ⟨y, hy, e1, e2, e3, e4⟩ := hback hx
    rcases h.new i y hi hy (e1 ▸ hl) with k | k | k
    · refine .inl ⟨?_, e3.trans k.2⟩
      by_cases hiq : i = q
      · subst hiq
        obtain rfl := Option.some.inj (hb.symm.trans hy)
        have := k.1.1; rw [ho.2.2.2.2.1] at this; cases this
      · rw [e4 hiq]; exact k.1
    · refine .inr (.inl ⟨e2.trans k.1, ?_, htree k.2.2⟩)
      by_cases hiq : i = q
      · exact .inr hiq
      · rw [e4 hiq]; exact .inl (k.2.1.resolve_right fun h => h.elim)
    · exact k.elim
  · obtain ⟨y, hy, e1, -, e3, -⟩ := hback (Array.getElem?_eq_getElem hi)
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hy
    simpa using h.parents i hlt (e1 ▸ hl) p (e3 ▸ hp)
  · obtain ⟨y, hy, -, -, e3, -⟩ := hback hx
    exact e3.trans (h.stack i y h1 h2 hy)

/-- The `priv` of `stream_aes_ctr.c`, just made. -/
theorem objS_zeroed32 {p : Nat} : objS (some p) 32 [valC 0 Ptr.null, aesC .null (aesPriv.iv).val]
    { data := Array.replicate 32 (.byte 0), align := 16, kind := .talloc, parent := some p } := by
  refine ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rfl
  · have he : ∀ x : MByte, (Array.replicate 32 x).extract 8 (8 + 24) = Array.replicate 24 x ∧ (Array.replicate 24 x).extract 0 8 = Array.replicate 8 x := fun x => by simp [Array.extract_replicate]
    have h16 : (aesPriv.iv).val = List.replicate 16 0#u8 := by
      show (Aeneas.Std.Array.repeat 16#usize 0#u8).val = _
      simp [Aeneas.Std.Array.repeat]
    refine ⟨?_, fun i hi => ?_⟩
    · show CVal.decode (((Array.replicate 32 (MByte.byte 0)).extract 8 (8 + 24)).extract 0 8) = _
      rw [(he _).1, (he _).2]; rfl
    simp only [h16, List.length_replicate] at hi ⊢
    simp only [List.getElem_replicate, aesC]
    rw [Array.getElem?_extract, ite_eq_left (by simp; omega), Array.getElem?_replicate, ite_eq_left (by omega)]
    rfl

/-- What `priv_destructor` frees is no block of the memory. -/
theorem heirS.held {a : Ptr} {w : List Aeneas.Std.U8} (h : ∃ blk, M.blocks[q]? = some blk ∧ heirS par 32 cs blk) (hc : cs[1]? = some (aesC a w))
    (ha : Equiv.Outside a) : AesHeld M q ∧ FieldIs M (.obj q 0) 8 Ptr a := by
  obtain ⟨blk, hb, h⟩ := h
  have hg := (h.2.2.2.2.2.2.2.2.get hc).1
  have hx : (blk.data.extract 8 (8 + 24)).extract 0 8 = blk.data.extract 8 16 := by
    rw [Array.extract_extract]; rfl
  have hf : FieldIs M (.obj q 0) 8 Ptr a := by
    refine ⟨_, h.add hb (by omega) (by omega), run_load hb h.2.1 (by omega) (by rw [h.2.2.2.2.1]; decide) (.inr ⟨rfl, by rw [h.2.2.2.1]; rfl⟩) ?_⟩
    exact hx ▸ hg
  exact ⟨⟨a, hf, ha⟩, hf⟩

theorem heir_dtors {a : Ptr} {w : List Aeneas.Std.U8} (hqb : q ≠ b) (h : ∃ blk, M.blocks[q]? = some blk ∧ heirS par 32 cs blk)
    (hc : cs[1]? = some (aesC a w)) (ha : Equiv.Outside a) : DtorsOk (heirRim b q) b M := by
  refine ⟨fun i j hi hj => hi.trans hj.symm, fun h => hqb h.symm, fun i blk d hi hb hd => ?_⟩
  obtain rfl : i = q := hi
  refine ⟨?_, (heirS.held h hc ha).1⟩
  obtain ⟨x, hx, h1, -⟩ := h
  obtain rfl := Option.some.inj (hx.symm.trans hb)
  rw [h1] at hd; exact (Option.some.inj hd).symm

/-! ## After `parse_url` -/

/-- Bytes that differ in one place alone are a write there. -/
theorem written {d d' : Array MByte} {o z : Nat} (hz : d'.size = d.size) (h : ∀ j, j < o ∨ o + z ≤ j → d'[j]? = d[j]?) (hn : o + z ≤ d.size) :
    d' = write d o (d'.extract o (o + z)) ∧ (d'.extract o (o + z)).size = z := by
  have hs : (d'.extract o (o + z)).size = z := by simp; omega
  refine ⟨Array.ext_getElem? fun j => ?_, hs⟩
  rw [Loop.write_get, hs]
  split
  · rename_i hj
    rw [Array.getElem?_extract]
    rw [ite_eq_left (by omega)]
    congr 1; omega
  · rename_i hj
    by_cases hd : j < d.size
    · exact h j (by omega)
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem grownIn_else {ctx : Ptr} {ws : List (Ptr × Nat)} (h : GrownIn M M' ctx ws) {i : Nat} (hi : i < M.blocks.size)
    (hw : ∀ r ∈ ws, ∀ b o, r.1 = .obj b o → i ≠ b) : M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨blk', hb', he, -, hd⟩ := h.2.1 i hi
  have hdata : blk'.data = M.blocks[i].data := Array.ext_getElem? fun j => hd j fun r hr => by
    obtain ⟨p, z⟩ := r
    cases p with
    | obj b o => exact Or.inl (hw _ hr b o rfl)
    | _ => trivial
  rw [hb', Array.getElem?_eq_getElem hi, ← he, ← hdata]

/-- The state after `parse_url`: the cipher and the counter are in the
`priv`, and the path in the stream. -/
theorem _root_.Equiv.St.heap_parsed {a a0 p : Ptr} {iv w0 : List Aeneas.Std.U8}
    (hS : St (Heap m n b (heirRim b q) [(b, streamS c (headCells ip gp)), (q, heirS (some b) 32 [valC 0 Ptr.null, aesC a0 w0])]) m.blocks.size fr M)
    (hn : fr.length = n) (hG : GrownIn M M' (.obj b 0) [(.obj b 96, 8), (.obj q 8, 24)]) (hB : NoDtorFrom M.blocks.size M')
    (h8 : FieldIs M' (.obj q 0) 8 Ptr a) (h16 : Region M' (.obj q 16) iv) (hiv : iv.length = 16) (h96 : FieldIs M' (.obj b 0) 96 Ptr p) :
    St (Heap m n b (heirRim b q) [(b, streamS { c with path := p } (headCells ip gp)), (q, heirS (some b) 32 [valC 0 Ptr.null, aesC a iv])])
      m.blocks.size fr M' := by
  have h := hS.world
  have hsz := h.size
  obtain ⟨xb, hxb, hob⟩ := h.ent (j := 0) rfl
  obtain ⟨xq, hxq, hoq⟩ := h.ent (j := 1) rfl
  have hib := h.ent_at (j := 0) rfl
  have hiq := h.ent_at (j := 1) rfl
  have hqb : q ≠ b := h.ent_ne (j := 0) (j' := 1) rfl rfl (by decide)
  have hq0 : m.blocks.size + n ≤ q := hiq.1.resolve_left fun hc => hqb (List.mem_singleton.mp hc)
  have hbl : b < m.blocks.size := (h.own b (List.mem_singleton.mpr rfl)).1
  have hbM := (Array.getElem?_eq_some_iff.mp hxb).1
  have hqM := (Array.getElem?_eq_some_iff.mp hxq).1
  have helse : ∀ i, i < M.blocks.size → i ≠ b → i ≠ q → M'.blocks[i]? = M.blocks[i]? := fun i hi h1 h2 => grownIn_else hG hi fun r hr b' o' he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (cases he; assumption)
  -- the struct
  have h1 : ∃ blk, M'.blocks[b]? = some blk ∧ streamS { c with path := p } (headCells ip gp) blk := by
    obtain ⟨x, hx, he, hz, hd⟩ := hG.2.1 b hbM
    obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem hbM).symm.trans hxb)
    have hs : (M.blocks[b]).data.size = 224 := hob.2.2.2.1
    obtain ⟨e1, e2⟩ := written (o := 96) (z := 8) hz (fun j hj => hd j fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inr (by omega)
      · exact .inl (Ne.symm hqb)) (by omega)
    have hp := objS.put hob (j := 12) (c' := valC 96 p) (bs := x.data.extract 96 (96 + 8)) rfl ⟨rfl, e2.symm⟩ (by rw [e2]; rfl) (by rw [e2]; show 96 + 8 ≤ 224; decide) (valC_of_field hx h96)
    refine ⟨x, hx, ?_⟩
    have ex : x = { M.blocks[b] with data := write (M.blocks[b]).data 96 (x.data.extract 96 (96 + 8)) } := by
      rw [← e1]; exact (congrArg (fun y : Block => { y with data := x.data }) he)
    rw [ex]
    exact hp
  have h2 : ∃ blk, M'.blocks[q]? = some blk ∧ heirS (some b) 32 [valC 0 Ptr.null, aesC a iv] blk := by
    obtain ⟨x, hx, he, hz, hd⟩ := hG.2.1 q hqM
    obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem hqM).symm.trans hxq)
    have hs : (M.blocks[q]).data.size = 32 := hoq.2.2.2.2.1
    obtain ⟨e1, e2⟩ := written (o := 8) (z := 24) hz (fun j hj => hd j fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact .inl hqb
      · exact .inr (by omega)) (by omega)
    have his : (aesC a iv).is (x.data.extract 8 (8 + 24)) := by
      refine ⟨?_, fun i hi => ?_⟩
      · have := valC_of_field hx h8
        rw [Array.extract_extract]
        exact this
      · obtain ⟨b1, o1, y, he1, hy, -, -, -, hr⟩ := h16
        cases he1
        obtain rfl := Option.some.inj (hx.symm.trans hy)
        rw [Array.getElem?_extract, ite_eq_left (by omega)]
        have := hr i hi
        rw [show 8 + (8 + i) = 16 + i by omega]
        exact this
    have hp := objS.put hoq.2 (j := 1) (c' := aesC a iv) (bs := x.data.extract 8 (8 + 24)) rfl ⟨rfl, e2.symm⟩ (by rw [e2]; rfl) (by rw [e2]; show 8 + 24 ≤ 32; decide) his
    refine ⟨x, hx, ?_⟩
    have ex : x = { M.blocks[q] with data := write (M.blocks[q]).data 8 (x.data.extract 8 (8 + 24)) } := by
      rw [← e1]; exact (congrArg (fun y : Block => { y with data := x.data }) he)
    rw [ex]
    exact ⟨hoq.1, hp⟩
  refine hS.heap hn (h.step hG.1 (fun i blk hb => ?_) (fun i hi hn' => ?_) (fun e he => ?_) h.apart fun i blk hi hb hl => ?_) fun i h1 h2 => helse i (by omega) (by omega) (by omega)
  · obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨x, hx, he, -⟩ := hG.2.1 i hi
    exact ⟨x.data, hx.trans (congrArg some (congrArg (fun y : Block => { y with data := x.data }) he))⟩
  · exact helse i (by omega) (fun hc => hn' (List.mem_singleton.mpr hc)) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hib, h1⟩
    · exact ⟨hiq, h2⟩
  · obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨h2, h3⟩ := hG.2.2 i h1 hi hl
    exact .inr ⟨h2, hB i _ hi hb hl, b, h3, .root⟩

/-! ## The open stream -/

/-- The pointer to the stream it made, in the `priv`. -/
theorem Created.stored_heir {K1 : Nat → Prop} {x : Ptr} {z1 : Option stream_h.Stream} (h : Created init wd K1 G M q 0 M' z1)
    (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) (hj : E[j]? = some (q, heirS par k (valC 0 x :: cs)))
    (ha : apartBut (places (valC 0 x :: cs)) 0 0 8 = true) (h1 : 8 ≤ k) :
    ∃ p M1, St (Heap m n b R (E.set j (q, heirS par k (valC 0 p :: cs)))) m.blocks.size fr M1 ∧ Made init wd K1 G M1 M' p z1 ∧
      M1.blocks.size = M.blocks.size ∧ ∀ i, i ≠ q → M1.blocks[i]? = M.blocks[i]? := by
  obtain ⟨p, hm, hp⟩ := h.made
  obtain ⟨blk, hbk, ho⟩ := hS.world.ent hj
  have hacc : AccessOk M q 0 (CVal.encode p).size (CVal.align Ptr) true :=
    ho.access hbk (by omega) (by rw [CStr.size_encode_ptr]; omega) (.inr ⟨rfl, rfl⟩)
  have hrun : (Mem.store (.obj q 0) p).run M = .ok ((), wr M q 0 (CVal.encode p)) := by
    rw [run_store_if _ _ _ _ rfl, ite_eq_left hacc]
  refine ⟨p, _, ?_, hm, store_same rfl hrun⟩
  rw [wr, ite_eq_left (by omega)]
  exact hS.heap_put hn hj fun blk h => ⟨h.1, objS.put h.2 (j := 0) (c := valC 0 x) (c' := valC 0 p) rfl ⟨rfl, (CStr.size_encode_ptr p).symm⟩
    (by rw [CStr.size_encode_ptr]; exact ha) (by rw [CStr.size_encode_ptr]; exact h1) hp⟩

/-- An open that failed after it had made the `priv`. -/
theorem Newborn.opened_failed_heir (h : Newborn init wd K m b c ip gp v) {r : I32} (hr : r ≠ 1)
    (hW : Heap m 0 b R ((b, streamS c' (headCells ip gp)) :: E) M') (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : DtorsOk R b M') :
    OpenLeft init wd K G m b c ip gp v r M' v' :=
  ⟨R, c', hR, { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }, hd, fun _ => hf, fun h => absurd h hr⟩

/-- The struct with the backend's functions and its `priv`, the block `q`. -/
def aesFns (c : CStream) (q : Nat) : CStream :=
  { c with priv := .obj q 0, fill := .fn "Stream.Stream_aes_ctr_c.fill_buffer",
           size := .fn "Stream.Stream_aes_ctr_c.get_size", close := .fn "Stream.Stream_aes_ctr_c.s_close" }

theorem aes_fits {names : Ptr → Aeneas.Std.U64 → Prop} (h : StreamFits names K m b c v) (q : Nat) : StreamFits names K m b (aesFns c q) (aesV v aesPriv) :=
  { h with fill := rfl, size := rfl, close := rfl }

theorem opened_eq (v : stream_h.Stream) (p : stream_aes_ctr.Priv) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    CtrPort.opened (aesV v aesPriv) p w = withPath (aesV v p) w := rfl

/-- The path is a new text of the stream's own. -/
theorem fits_path {names : Ptr → Aeneas.Std.U64 → Prop} {K1 : Nat → Prop} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {p : Ptr} {pr : stream_aes_ctr.Priv}
    (h : StreamFits names K1 m b (aesFns c q) (aesV v aesPriv)) (hp : StrAt K1 m p w.val)
    (hh : ∀ i o, p = .obj i o → HeldBy m (.obj b 0) i) : StreamFits names K1 m b { aesFns c q with path := p } (withPath (aesV v pr) w) :=
  { h with
    path := hp
    held := held_set (j := 1) h.held rfl hh }

/-- The stream after the members it takes from the one it wraps: `sk`, `ff`, `st` and `net` are bits. -/
def aesDoneC (c : CStream) (sk ff st net : Bool) (o : I32) : CStream :=
  let c1 : CStream := if sk = true then { c with seek := .fn "Stream.Stream_aes_ctr_c.seek", bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1) } else c
  { c1 with
    bits0 := UInt8.ofNat (setBitsNat (UInt8.ofNat (setBitsNat (UInt8.ofNat (setBitsNat c1.bits0.toNat 2 1 ff.toNat)).toNat 0 1 st.toNat)).toNat 3 1 net.toNat)
    origin := o }

theorem aes_done_fits {names : Ptr → Aeneas.Std.U64 → Prop} {iv : stream_h.Stream} {sk ff st net : Bool} {o : I32} (h : StreamFits names K m b c v)
    (h1 : iv.seekable = sk) (h2 : iv.fast_skip = ff) (h3 : iv.streaming = st) (h4 : iv.is_network = net) (h5 : imI32 iv.stream_origin = o) :
    StreamFits names K m b (aesDoneC c sk ff st net o) (aesOver v iv) := by
  subst h1 h2 h3 h4 h5
  have ht : ∀ f : Bool, f.toNat % 2 = f.toNat := by decide
  have hb : ∀ {y : UInt8} {s f}, FlagsAre y [s, f, v.fast_skip, v.is_network, v.is_local_fs, v.is_directory, v.is_regular, v.access_references] →
      FlagsAre (UInt8.ofNat (setBitsNat (UInt8.ofNat (setBitsNat (UInt8.ofNat (setBitsNat y.toNat 2 1 iv.fast_skip.toNat)).toNat 0 1 iv.streaming.toNat)).toNat 3 1 iv.is_network.toNat))
        [iv.streaming, f, iv.fast_skip, iv.is_network, v.is_local_fs, v.is_directory, v.is_regular, v.access_references] := fun hy =>
    flagsAre_set (s := 3) (flagsAre_set (s := 0) (flagsAre_set (s := 2) hy (by decide) (Nat.le_refl 8) (ht _)) (by decide) (Nat.le_refl 8) (ht _)) (by decide) (Nat.le_refl 8) (ht _)
  unfold aesOver aesDoneC
  cases iv.seekable
  · exact { h with origin := rfl, bits0 := hb h.bits0 }
  · exact { h with
      origin := rfl
      seek := rfl
      bits0 := hb (flagsAre_set (s := 1) (v := 1) (f := true) h.bits0 (by decide) (Nat.le_refl 8) (by decide)) }

theorem aes_backing {a s : Ptr} {iv vo : stream_h.Stream} {p : stream_aes_ctr.Priv} (h1 : vo.priv_ = .AesCtr (.mk (some iv) p.aes p.iv))
    (h2 : vo.fill_buffer = .AesCtrFillBuffer) (h3 : vo.seek = .Null ∨ vo.seek = .AesCtrSeek)
    (h4 : vo.get_size = .AesCtrGetSize) (hk : wd.keys a p.aes ∧ Equiv.Outside a)
    (h : ∃ blk, M.blocks[q]? = some blk ∧ heirS (some b) 32 [valC 0 s, aesC a p.iv.val] blk)
    (hn : Node (Backing wd K M d) wd K M s iv N) :
    Backing wd K M (d + 1) (.obj q 0) vo.fill_buffer vo.seek vo.get_size vo.priv_ (q :: N) := by
  obtain ⟨blk, hb, ho⟩ := id h
  have h16 : (p.iv.val).length = 16 := p.iv.property
  rw [h1]
  refine .inr (.inr (.inl ⟨q, _, s, a, iv, N, rfl, rfl, rfl, .inr h2, h3, .inr h4, ⟨blk, hb, ho.2.1, ho.2.2.2.2.1, ho.2.2.2.1, ho.2.2.1, ho.kin.1⟩,
    ⟨_, ho.add hb (by omega) (by omega), ho.load hb (j := 0) rfl (by decide) (by decide)⟩, (heirS.held h rfl hk.2).2, hk, ?_, rfl, hn⟩))
  refine ⟨q, 16, blk, rfl, hb, ho.2.1, by omega, ?_, fun i hi => ?_⟩
  · have := ho.2.2.2.2.1
    dsimp only at this
    show (16 : Int) + ((p.iv.val).length : Int) ≤ _
    omega
  · have hg := (ho.2.2.2.2.2.2.2.2.get (j := 1) rfl).2 i hi
    replace hi : i < (p.iv.val).length := hi
    change (blk.data.extract 8 (8 + 24))[8 + i]? = _ at hg
    rw [Array.getElem?_extract, ite_eq_left (by have := ho.2.2.2.2.1; dsimp only at this; omega)] at hg
    rw [show 8 + (8 + i) = 16 + i by omega] at hg
    exact hg

/-! ## Members taken from the stream it wraps -/

/-- The other members of the stream made that `open2` reads. -/
theorem Tree.flags_read {s : Ptr} (hT : Tree wd K d M s v N) (hs : s = .obj i 0) :
    (Mem.loadBits (.obj i 144) 2 1).run M = .ok (v.fast_skip.toNat, M) ∧ (Mem.loadBits (.obj i 144) 0 1).run M = .ok (v.streaming.toNat, M) ∧
      (Mem.loadBits (.obj i 144) 3 1).run M = .ok (v.is_network.toNat, M) := by
  subst hs
  obtain ⟨b, r, pp, P, he, -, hA, -⟩ := hT.node
  cases he
  have hf := hA.fixed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -, -, h2, -⟩ := hf
  exact ⟨hA.load_fast_skip, BitsAre.load h1, BitsAre.load h2⟩

/-- The state of the open once it has the stream it wraps (`s`), its own members `c'`. -/
structure Layer (init : Achates.M Unit) (wd : World) (K1 : Nat → Prop) (m : Mem) (n b q d : Nat) (z : Nat) (ip gp : Ptr) (fr : List Slot) (sq : Slot) (s : Ptr)
    (iv : stream_h.Stream) (N : List Nat) (c0 : CStream) (vo : stream_h.Stream) (c' : CStream) (M : Mem) : Prop where
  st : St (Heap m n b (Rim.with (heirRim b q) M N) [(b, streamS c' (headCells ip gp)), (q, sq)]) m.blocks.size fr M
  tree : Tree wd K1 d M s iv N
  kept : KeptIn init K1 M
  fits : StreamFits wd.names K1 M b c0 vo
  size : z ≤ M.blocks.size
  apart : ¬ K1 b ∧ b ∉ N

section
variable {K1 : Nat → Prop} {sq : Slot} {s : Ptr} {iv vo : stream_h.Stream} {c0 : CStream}

theorem Layer.moved (h : Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo c M) (o : Int) (bs : Array MByte)
    (hS : St (Heap m n b (Rim.with (heirRim b q) M N) [(b, streamS c' (headCells ip gp)), (q, sq)]) m.blocks.size fr (wr M b o bs)) :
    Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo c' (wr M b o bs) := by
  obtain ⟨hT, hK⟩ := h.tree.wr_off h.kept h.apart o bs
  refine ⟨?_, hT, hK, h.fits.mono (fun _ hk => hk) fun i hi => ?_, by rw [wr_size]; exact h.size, h.apart⟩
  · simp only [Rim.with, farOf_wr]
    exact hS
  · have hne : b ≠ i := fun hc => h.apart.1 (hc ▸ hi)
    simp only [wr_getElem?, hne, and_false, ite_false]

/-! One member of the stream written: definitions of their own, so that a
stream written six times stays small. -/

def withBits (c : CStream) (s1 v1 : Nat) : CStream := { c with bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat s1 1 v1) }

def withSeek (c : CStream) (f : Ptr) : CStream := { c with seek := f }

def putOrigin (c : CStream) (o : I32) : CStream := { c with origin := o }

theorem Layer.bit (h : Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo c M) (hn : fr.length = n) {s1 v1 : Nat} (hs : s1 < 8) :
    ∃ M', (Mem.storeBits (.obj b ((144 : Nat) : Int)) s1 1 v1).run M = .ok (v1 % 2 ^ 1, M') ∧
      Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo (withBits c s1 v1) M' := by
  obtain ⟨M', e, hS⟩ := h.st.stream_bit hn (j := 0) (j' := 18) (c' := withBits c s1 v1) rfl 144 (y := c.bits0) rfl (s := s1) (v := v1)
    hs rfl rfl (by decide)
  obtain ⟨bs, rfl⟩ := storeBits_wr h.st (j := 0) rfl (j' := 18) (y := c.bits0) rfl hs e
  exact ⟨_, e, h.moved _ _ hS⟩

theorem Layer.seek (h : Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo c M) (hn : fr.length = n) {f : Ptr} (hf : CVal.decode (CVal.encode f) = .ok f) :
    ∃ M', (Mem.store (.obj b ((24 : Nat) : Int)) f).run M = .ok ((), M') ∧
      Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo (withSeek c f) M' := by
  obtain ⟨M', e, hS⟩ := h.st.stream_ptr hn (j := 0) (j' := 2) (c' := withSeek c f) rfl 24 hf rfl rfl rfl (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.moved _ _ hS⟩

theorem Layer.origin (h : Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo c M) (hn : fr.length = n) (x : Aeneas.Std.I32) :
    ∃ M', (Mem.store (.obj b ((72 : Nat) : Int)) (imI32 x)).run M = .ok ((), M') ∧
      Layer init wd K1 m n b q d z ip gp fr sq s iv N c0 vo (putOrigin c (imI32 x)) M' := by
  obtain ⟨M', e, hS⟩ := h.st.obj_store (α := I32) hn (j := 0) rfl (j' := 9) rfl (o := 72) (x := imI32 x) rfl rfl rfl (Equiv.decode_encode_i32 _) rfl (by decide) (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.moved _ _ hS⟩

end

/-- A bit as the C code writes it. -/
theorem bit_val (f : Bool) : (if (f.toNat != 0) = true then 1 else 0) = f.toNat := by cases f <;> rfl

end
end StreamGen
end Equiv
