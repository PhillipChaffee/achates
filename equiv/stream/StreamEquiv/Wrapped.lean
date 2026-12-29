import StreamEquiv.CallArgs
import StreamEquiv.FreeMade
import StreamEquiv.RangeSteps
import StreamEquiv.SlicePort

/-!
# An open that makes the stream it wraps

`open2` of `stream_slice.c` and `stream_aes_ctr.c` call
`stream_create_with_args` for the stream they wrap, with a pointer into their
own `priv` for the result (`Created`). `Created.made` puts that pointer in the
memory before the call, from where the call is one that makes a stream and
changes no block (`Made`). `Made.heap` adds the new stream's blocks to those
of the function (`Heap`), as blocks it does not write (`Rim.far`);
`Made.heap_none` is the case of no stream, or of one that was freed again.
`Heap.far_moved` is the state after a call that reads or seeks that stream.
-/

set_option maxRecDepth 8192

namespace Equiv
open Achates

namespace StreamGen
open rmpv_stream

/-- The blocks of the talloc trees of the streams `N`. -/
abbrev farOf (M : Mem) (N : List Nat) : Nat → Prop := fun i => ∃ r ∈ N, InTree M r i

/-- `R`, with the streams `N` as blocks the function does not write. -/
abbrev Rim.with (R : Rim) (M : Mem) (N : List Nat) : Rim := ⟨R.own, farOf M N, R.dt⟩

section
variable {init : Achates.M Unit} {wd : World} {K K' : Nat → Prop} {G N N' : List Nat} {m m' M M' : Mem} {n b d : Nat}
  {rb : Nat} {ro : Int} {R : Rim} {E : List (Nat × Slot)} {p s : Ptr} {o : Option stream_h.Stream}
  {v v' : stream_h.Stream} {fr : List Slot}

/-- What the call left, seen from the memory that has its result already. -/
theorem Created.made (h : Created init wd K G m rb ro m' o) :
    ∃ p, Made init wd K G (wr m rb ro (CVal.encode p)) m' p o ∧ CVal.decode (CVal.encode p) = .ok p := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨p, ⟨fun i hi => h1 i (by rwa [wr_size] at hi), by rw [wr_size]; exact h2, h3, ?_⟩, ?_⟩
  · cases o with
    | none => exact ⟨h4.1, by rw [wr_size]; exact h4.2⟩
    | some v => rw [wr_size]; exact h4
  · cases o with
    | none => rw [h4.1]; rfl
    | some v => obtain ⟨_, _, _, _, _, _, h5, -⟩ := h4; obtain ⟨⟨b, _, _, _, rfl, -⟩, -⟩ := h5; exact CStr.decode_encode_obj _ _

/-- A block of the caller's is in no tree of new blocks. -/
theorem tree_new (hp : ParentsIn M) (hs : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) {r i : Nat}
    (hr : M.blocks.size ≤ r) (ht : InTree M' r i) : M.blocks.size ≤ i := by
  induction ht with
  | root => exact hr
  | @child i j blk hb hl _ hq _ ih =>
    by_contra hc
    have hi : i < M.blocks.size := Nat.lt_of_not_le hc
    have he := (hs i hi).symm.trans hb
    rw [Array.getElem?_eq_getElem hi] at he
    cases he
    have := hp i hi hl j hq
    omega

/-- The parent of a block in the trees of a stream is in one of them. -/
theorem tree_up (hT : Tree wd K d M p v N) {i q : Nat} {blk : Block} (hi : farOf M N i) (hb : M.blocks[i]? = some blk)
    (hq : blk.parent = some q) : farOf M N q := by
  obtain ⟨r, hr, ht⟩ := hi
  obtain ⟨rs, g1, g2, -⟩ := hT.closable
  obtain ⟨r', hr', ht'⟩ := g2 r hr (hT.node.tals r hr)
  obtain ⟨g3, g1⟩ := g1 r' hr'
  rcases g1.symm with h | ⟨x, g4, -, -, g5⟩
  · rw [(h.world_own (inTree_trans ht' ht) hb).2] at hq; cases hq
  cases inTree_trans ht' ht with
  | root =>
    obtain rfl := Option.some.inj (g4.symm.trans hb)
    rw [g5] at hq; cases hq
  | child hb' _ _ hq' h =>
    obtain rfl := Option.some.inj (hb'.symm.trans hb)
    rw [hq] at hq'
    cases hq'
    exact ⟨r', g3, h⟩

/-- The world after a call that made only blocks of its own (`N`) or the world's. -/
theorem Heap.more (h : Heap m n b R E M) (hs : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?)
    (hsz : M.blocks.size ≤ M'.blocks.size) (hp : ParentsIn M') (hf : ∀ i, ¬ R.far i) (hN : ∀ r ∈ N, M.blocks.size ≤ r ∧ r < M'.blocks.size)
    (hO : OthersAre N M.blocks.size M')
    (hup : ∀ (i q : Nat) (blk : Block), farOf M' N i → M'.blocks[i]? = some blk → blk.parent = some q → farOf M' N q) :
    Heap m n b (Rim.with R M' N) E M' := by
  have hsz0 := h.size
  have hnew : ∀ i, farOf M' N i → M.blocks.size ≤ i := fun i ⟨r, hr, ht⟩ => tree_new h.parents hs (hN r hr).1 ht
  have htree : ∀ i, InTree M b i → InTree M' b i := fun i ht =>
    inTree_keep ht fun j blk hb _ => (hs j (Array.getElem?_eq_some_iff.mp hb).1).trans hb
  refine ⟨by omega, ⟨h.root.1, by have := h.root.2.1; omega, fun hc => by have := hnew _ hc; have := h.root.2.1; omega⟩,
    fun i hi => ⟨(h.own i hi).1, htree i (h.own i hi).2.1, fun blk hb => (h.own i hi).2.2 blk ((hs i (by have := (h.own i hi).1; omega)).symm.trans hb)⟩,
    fun i hi hn => (hs i (by omega)).trans (h.old i hi hn), fun e he => ?_, h.apart, fun i blk hi hb hl => ?_, hp,
    fun i blk k1 k2 hb => h.stack i blk k1 k2 ((hs i (by omega)).symm.trans hb), fun i hi => ?_, fun i blk q hi hb _ hq => hup i q blk hi hb hq⟩
  · obtain ⟨k1, blk, hb, k2⟩ := h.ents e he
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨⟨k1.1, fun hc => by have := hnew _ hc; omega⟩, blk, (hs _ hlt).trans hb, k2⟩
  · by_cases hM : i < M.blocks.size
    · rcases h.new i blk hi ((hs i hM).symm.trans hb) hl with k | k | k
      · exact .inl k
      · exact .inr (.inl ⟨k.1, k.2.1, htree i k.2.2⟩)
      · exact absurd k (hf i)
    · exact (hO i blk (Nat.le_of_not_lt hM) hb hl).imp_right .inr
  · refine ⟨by have := hnew i hi; omega, ?_⟩
    obtain ⟨r, hr, ht⟩ := hi
    exact ht.lt (hN r hr).2

theorem St.more {W' : Mem → Prop} {W : Mem → Prop} {k : Nat} (hS : St W k fr M) (hs : ∀ j, j < fr.length → M'.blocks[k + j]? = M.blocks[k + j]?)
    (hW : W' M') (hk : ∀ (M : Mem) (j : Nat) (f : Block → Block), j < fr.length →
      (∀ blk, M.blocks[k + j]? = some blk → { f blk with data := blk.data } = blk) → W' M →
      W' { M with blocks := M.blocks.modify (k + j) f }) : St W' k fr M' :=
  ⟨hW, fun j s hj => by
    obtain ⟨blk, h1, h2⟩ := hS.slots j s hj
    exact ⟨blk, (hs j (List.getElem?_eq_some_iff.mp hj).1).trans h1, h2⟩, hk⟩

/-- The callee made a stream. -/
theorem Made.heap (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) (hf : ∀ i, ¬ R.far i)
    (h : Made init wd K [] M M' p (some v)) :
    ∃ d K' N, KeptIn init K' M' ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ M.blocks.size ≤ i) ∧ Tree wd K' d M' p v N ∧
      (∀ i ∈ N, M.blocks.size ≤ i) ∧ (∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) ∧
      St (Heap m n b (Rim.with R M' N) E) m.blocks.size fr M' := by
  obtain ⟨h1, h2, h3, d, K', N, h4, h5, h6, h7, h8, h9⟩ := h
  have hN : ∀ i ∈ N, M.blocks.size ≤ i := fun i hi => (h8 i hi).resolve_right (by simp)
  have hsz := hS.world.size
  exact ⟨d, K', N, h4, h5, h6, h7, hN, h1, St.more hS (fun j hj => h1 _ (by omega))
    (Heap.more hS.world h1 h2 h3 hf (fun r hr => ⟨hN r hr, (h7.apart r hr).1⟩) h9 fun i q blk hi hb hq => tree_up h7 hi hb hq)
    fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩

/-- The callee made none, or it was freed. -/
theorem Made.heap_none (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) (hf : ∀ i, ¬ R.far i)
    (h : Made init wd K [] M M' p none) : St (Heap m n b (Rim.with R M' []) E) m.blocks.size fr M' := by
  obtain ⟨h1, h2, h3, -, h9⟩ := h
  have hsz := hS.world.size
  exact St.more hS (fun j hj => h1 _ (by omega))
    (Heap.more hS.world h1 h2 h3 hf (by simp) h9 fun i q blk ⟨r, hr, _⟩ => by cases hr)
    fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd

theorem Made.unchanged (h : Made init wd K [] M M' p o) (hu : Unchanged M' m') : Made init wd K [] M m' p o := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs := hu.1
  refine ⟨fun i hi => (hu.2.1 i (by omega) |>.trans (Array.getElem?_eq_getElem (by omega)).symm).trans (h1 i hi), by omega,
    h3.moved (moved_unchanged hu [] Nowhere), ?_⟩
  cases o with
  | none => exact ⟨h4.1, h4.2.unchanged hu⟩
  | some v =>
    obtain ⟨d, K', N, k1, k2, k3, k4, k5, k6⟩ := h4
    exact ⟨d, K', N, k1.moved (moved_unchanged hu [] Nowhere) (by simp) (fun _ _ h => h.elim), k2, k3,
      k4.moved (moved_unchanged hu [] Nowhere) (k1.off (by simp) fun _ _ h => h.elim) (fun _ _ => ⟨by simp, fun _ h => h⟩), k5, k6.unchanged hu⟩

/-- A call that had the stream, and left it as `v'`, with the blocks `N'`. -/
theorem Heap.far_moved (hS : St (Heap m n b (Rim.with R M N) E) m.blocks.size fr M) (hn : fr.length = n)
    (hT : Tree wd K d M p v N) (hm : Moved M M' N N' Nowhere) (hT' : Tree wd K' d M' s v' N') :
    St (Heap m n b (Rim.with R M' N') E) m.blocks.size fr M' := by
  have h := hS.world
  have hsz0 := h.size
  have hsz := hm.size
  have hnf : ∀ i, ¬ farOf M N i → i ∉ N := fun i hi hc => hi ⟨i, hc, .root⟩
  have hsame : ∀ i, i < M.blocks.size → ¬ farOf M N i → M'.blocks[i]? = M.blocks[i]? := fun i hi hf =>
    hm.same hi (hnf i hf) fun _ h => h
  have hlow : ∀ i, i < m.blocks.size + n → ¬ farOf M N i := fun i hi hc => by have := (h.far_new i hc).1; omega
  -- a block that was there is in a tree now only if it was
  have hback : ∀ {r i : Nat}, r ∈ N' → InTree M' r i → i < M.blocks.size → farOf M N i := by
    intro r i hr ht
    induction ht with
    | root => exact fun hi => ⟨r, (hm.own r hr).resolve_right (by omega), .root⟩
    | @child i j blk hb hl hk hq _ ih =>
      intro hi
      obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rcases hm.tall i hi' hl with ⟨_, k1, k2, k3, _⟩ | ⟨k, _⟩
      · obtain ⟨r', h1, h2⟩ := ih (h.parents i hi k1 j (k3 ▸ hq))
        exact ⟨r', h1, .child (Array.getElem?_eq_getElem hi) k1 (k2 ▸ hk) (k3 ▸ hq) h2⟩
      · omega
  have hnf' : ∀ i, i < M.blocks.size → ¬ farOf M N i → ¬ farOf M' N' i := fun i hi hf ⟨r, hr, ht⟩ => hf (hback hr ht hi)
  have htree : ∀ i, InTree M b i → InTree M' b i := fun i ht => by
    induction ht with
    | root => exact .root
    | child hb hl hk hq ht ih =>
      exact .child ((hsame _ (Array.getElem?_eq_some_iff.mp hb).1 (h.not_far (.child hb hl hk hq ht))).trans hb) hl hk hq ih
  refine St.more hS (fun j hj => hsame _ (by omega) (hlow _ (by omega))) ?_ fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd
  refine ⟨by omega, ⟨h.root.1, by have := h.root.2.1; omega, hnf' b h.root.2.1 h.root.2.2⟩,
    fun i hi => ⟨(h.own i hi).1, htree i (h.own i hi).2.1, fun blk hb => (h.own i hi).2.2 blk
      ((hsame i (by have := (h.own i hi).1; omega) (h.not_far (h.own i hi).2.1)).symm.trans hb)⟩,
    fun i hi hn' => (hsame i (by omega) (hlow i (by omega))).trans (h.old i hi hn'), fun e he => ?_, h.apart, fun i blk hi hb hl => ?_,
    h.parents.moved hm, fun i blk k1 k2 hb => h.stack i blk k1 k2 ((hsame i (by omega) (hlow i k2)).symm.trans hb), fun i hi => ?_,
    fun i blk q hi hb _ hq => tree_up hT' hi hb hq⟩
  · obtain ⟨k1, blk, hb, k2⟩ := h.ents e he
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨⟨k1.1, hnf' _ hlt k1.2⟩, blk, (hsame _ hlt k1.2).trans hb, k2⟩
  · obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    by_cases hM : i < M.blocks.size
    · by_cases hfi : farOf M N i
      · obtain ⟨r, hr, ht⟩ := hfi
        exact .inr (.inr (hm.follow (fun r hr => (hT.node.tals r hr).alone) hr ht hi' hl))
      · rcases h.new i _ hi ((hsame i hM hfi).symm.trans hb) hl with k | k | k
        · exact .inl k
        · exact .inr (.inl ⟨k.1, k.2.1, htree i k.2.2⟩)
        · exact absurd k hfi
    · by_cases hc : i ∈ N'
      · exact .inr (.inr ⟨i, hc, .root⟩)
      · rw [hm.fresh i hi' (Nat.le_of_not_lt hM) hc] at hl; cases hl
  · refine ⟨?_, ?_⟩
    · by_cases hM : i < M.blocks.size
      · obtain ⟨r, hr, ht⟩ := hi
        exact (h.far_new i (hback hr ht hM)).1
      · omega
    · obtain ⟨r, hr, ht⟩ := hi
      exact ht.lt (hT'.apart r hr).1

/-! ## What the call is handed -/

/-- The bytes of the caller's arguments, read whole. -/
theorem ArgsAt.agg {a : stream_h.StreamOpenArgs} {ap : Ptr} (h : ArgsAt wd K G m b ap a) (hW : Heap m n b R E M) (hR : R.own = [b]) :
    ∃ w gp cp up ip sp, (Mem.loadAgg ap 48 8).run M = .ok (w, M) ∧ w.bytes.size = 48 ∧
      CellsS (argCells gp cp up (imI32 a.flags) ip sp) w.bytes ∧ GlobalArg wd K m gp a.global ∧ Host.Named wd.names cp a.cancel.ptr ∧
      (ip = .null ↔ a.sinfo = none) ∧ SpecialAt wd K G m b sp a.special_arg := by
  obtain ⟨ab, gp, cp, up, ip, sp, rfl, hne, h1, hg, h2, hc, h3, -, h4, h5, hi, h6, hs⟩ := h
  have hsame : M.blocks[ab]? = m.blocks[ab]? := hW.old ab (fieldIs_lt h1) (by rw [hR]; simpa using hne)
  obtain ⟨blk, hb, hl, hsz, hal⟩ : ∃ blk, M.blocks[ab]? = some blk ∧ blk.live = true ∧ 48 ≤ blk.data.size ∧ blk.align % 8 = 0 := by
    have h := (fieldIs_obj_iff m ab 0 40 sp |>.mp h6).2
    rw [run_load_if] at h
    split at h
    · rename_i hacc
      unfold AccessOk at hacc
      split at hacc
      · rename_i blk hb
        obtain ⟨k1, -, k2, -, k3⟩ := hacc
        refine ⟨blk, hsame.trans hb, k1, ?_, k3.elim (fun h => absurd h (by decide)) (·.2)⟩
        have e : CVal.size Ptr = 8 := rfl
        rw [e] at k2
        omega
      · exact hacc.elim
    · cases h
  have hacc : AccessOk M ab 0 48 8 false := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, le_refl _, by simpa using hsz, nofun, .inr ⟨rfl, hal⟩⟩
  have hby : bytesAt M ab 0 48 = blk.data.extract 0 48 := by simp [bytesAt, blockOf_eq hb]
  have hcell : ∀ {α : Type} [CVal α] {o : Nat} {x : α}, FieldIs m (.obj ab 0) o α x → o + CVal.size α ≤ 48 →
      (valC o x).is ((bytesAt M ab 0 48).extract (valC o x).off ((valC o x).off + (valC o x).size)) := by
    intro α _ o x hx ho
    have := valC_of_field hb (fieldIs_of_block hsame hx)
    have e : (bytesAt M ab 0 48).extract o (o + CVal.size α) = blk.data.extract o (o + CVal.size α) := by
      rw [hby, Array.extract_extract]
      congr 1 <;> omega
    show CVal.decode _ = _
    dsimp only [valC]
    rw [e]
    exact this
  refine ⟨⟨bytesAt M ab 0 48⟩, gp, cp, up, ip, sp, by rw [run_loadAgg_if, if_pos hacc], ?_, ?_, hg, hc, hi, hs⟩
  · rw [hby]; simp; omega
  · intro c hc
    simp only [argCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hcell h1 (by decide), hcell h2 (by decide), hcell h3 (by decide), hcell h4 (by decide), hcell h5 (by decide), hcell h6 (by decide)]

/-- A struct copied into a local. -/
theorem _root_.Equiv.St.storeAgg_struct {W : Mem → Prop} {k j : Nat} {Q : Array MByte → Prop} {cs : List Cell} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n 8 Q)) {w : Agg} (hw : w.bytes.size = n) (hc : CellsS cs w.bytes) :
    ∃ M', (Mem.storeAgg (.obj (k + j) 0) w 8).run M = .ok ((), M') ∧ St W k (fr.set j (structS n cs)) M' :=
  hS.store hj (le_refl _) (by rw [hw]; omega) (Or.inr ⟨rfl, rfl⟩) fun d hd _ => by
    show CellsS cs (write d 0 w.bytes)
    rw [Loop.write_all d w.bytes (by rw [hw, hd])]
    exact hc

variable {c c' : CStream} {ip gp : Ptr} {q z : Nat} {cs : List Cell} {z1 : Option stream_h.Stream}

theorem Newborn.kept_at (h : Newborn init wd K m b c ip gp v) (hW : Heap m n b R E M) (hR : R.own = [b]) : KeptIn init K M := by
  obtain ⟨k1, m0, h0, -, h4⟩ := h.kept
  obtain ⟨m1, h0', h5⟩ := h.statics hW hR
  obtain rfl : m1 = m0 := by
    rw [h0] at h0'
    cases h0'
    rfl
  exact ⟨fun i hi => by have := k1 i hi; have := hW.size; omega, m1, h0, h5, h4⟩

/-- A new stream, with the `priv` its open has made. -/
theorem Newborn.backed (h : Newborn init wd K m b c ip gp v)
    (hS : St (Heap m n b R [(b, streamS c' (headCells ip gp)), (q, objS (some b) z cs)]) m.blocks.size fr M) (hR : R.own = [b])
    (hf : StreamFits wd.names K m b c' v') (hg : v'.global = v.global) (hu : v'.url = v.url) (hp : c'.priv = .obj q 0) :
    Backed init wd K M b q z cs c' ip gp v' := by
  have hW := hS.world
  have hsame : ∀ i, K i → M.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW hR hi
  refine ⟨h.kept_at hW hR, hW.parents, hW.ent (j := 0) rfl, hW.ent (j := 1) rfl, ⟨h.apart, fun hk => ?_⟩, hf.mono (fun _ h => h) hsame,
    hg ▸ h.global.moved (fun _ h => h) hsame, hu ▸ h.url_len, hp⟩
  have := h.kept.1 q hk
  have hnd := hW.apart
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd
  rcases (hW.ent_at (j := 1) rfl).1 with h' | h'
  · rw [hR, List.mem_singleton] at h'; exact hnd.1 h'.symm
  · omega

/-- The arguments of the stream that is wrapped: the caller's, with another
URL. `K'` has what is read of the caller's and the new URL. -/
theorem Newborn.inner_args {K1 : Nat → Prop} {a : stream_h.StreamOpenArgs} {up cp sp ip1 gp1 : Ptr} {j : Nat} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (h : Newborn init wd K m b c ip gp v)
    (hS : St (Heap m n b R E) m.blocks.size fr M) (hR : R.own = [b]) (hj : fr[j]? = some (structS 48 (argCells gp1 cp up (imI32 a.flags) ip1 sp)))
    (hq : m.blocks.size + j ≠ q) (hK : ∀ i, K i → K1 i) (hg : GlobalArg wd K m gp1 a.global) (hc : Host.Named wd.names cp a.cancel.ptr)
    (hu : StrAt K1 M up w.val) (hi : ip1 = .null ↔ a.sinfo = none) (hs : a.special_arg = .Null) (hsp : sp = .null) :
    ArgsAt wd K1 [] M q (.obj (m.blocks.size + j) 0) { a with url := w } :=
  ⟨_, gp1, cp, up, ip1, sp, rfl, hq, hS.local_field hj 0 rfl (by decide) (by decide),
    hg.moved hK fun i hi => h.same hS.world hR hi,
    hS.local_field hj 1 rfl (by decide) (by decide), hc, hS.local_field hj 2 rfl (by decide) (by decide), hu,
    hS.local_field hj 3 rfl (by decide) (by decide), hS.local_field hj 4 rfl (by decide) (by decide), hi,
    hS.local_field hj 5 rfl (by decide) (by decide), by rw [show ({ a with url := w } : stream_h.StreamOpenArgs).special_arg = .Null from hs]; exact ⟨hsp, rfl⟩⟩

/-! ## The end -/

/-- The objects `L` have ended, and nothing else changed. No live talloc
allocation is under one of them. -/
theorem moved_ended {L : List Nat} (hsz : M'.blocks.size = M.blocks.size) (hs : ∀ i, i ∉ L → M'.blocks[i]? = M.blocks[i]?)
    (hd : ∀ i ∈ L, ∀ h : i < M'.blocks.size, M'.blocks[i].live = false)
    (hk : ∀ i q (h : i < M.blocks.size), M.blocks[i].live = true → M.blocks[i].parent = some q → q ∉ L) : Moved M M' L [] Nowhere := by
  have hout : ∀ i (h : i < M'.blocks.size), i ∉ L → M'.blocks[i] = M.blocks[i]'(hsz ▸ h) := by
    intro i h hi
    have h1 := hs i hi
    rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (hsz ▸ h)] at h1
    exact Option.some.inj h1
  refine ⟨Nat.le_of_eq hsz.symm, fun i hi hn => ⟨M.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩, by simp,
    fun i hi _ h => hd i hi h, fun i h h_ge => absurd h (by omega), fun i h hl => ?_, fun i q hi hq hp _ hl _ h' hq' hd' => ?_⟩
  · rw [hs i hn, Array.getElem?_eq_getElem hi]
  · by_cases hi : i ∈ L
    · rw [hd i hi h] at hl; cases hl
    · rw [hout i h hi] at hl ⊢
      exact .inl ⟨hsz ▸ h, hl, rfl, rfl, rfl⟩
  · by_cases hiL : i ∈ L
    · exact hd i hiL h'
    · rw [hout i h' hiL]
      by_contra hc
      have := hk i q hi (by simpa using hc) hp
      rw [hout q hq' this, hl] at hd'; cases hd'

/-- Nothing is under a local. -/
theorem _root_.Equiv.Heap.no_kid (h : Heap m n b R E M) (hp : ParentsIn m) (hb : ∀ blk, M.blocks[b]? = some blk → blk.parent = none) {i q : Nat}
    (hi : i < M.blocks.size) (hl : M.blocks[i].live = true) (hq : M.blocks[i].parent = some q) : ¬ (m.blocks.size ≤ q ∧ q < m.blocks.size + n) := by
  have hsz := h.size
  have hget := Array.getElem?_eq_getElem hi
  have htree : ∀ k, InTree M b k → ¬ (m.blocks.size ≤ k ∧ k < m.blocks.size + n) := by
    intro k hk
    cases hk with
    | root => have := h.not_local h.root.1; omega
    | child hx _ _ hpar _ => exact fun ha => by rw [h.stack _ _ ha.1 ha.2 hx] at hpar; cases hpar
  have hin : InTree M b i → ¬ (m.blocks.size ≤ q ∧ q < m.blocks.size + n) := by
    intro ht
    cases ht with
    | root => rw [hb _ hget] at hq; cases hq
    | child hx _ _ hpar ht' =>
      obtain rfl := Option.some.inj (hget.symm.trans hx)
      rw [hq] at hpar
      cases hpar
      exact htree _ ht'
  by_cases h1 : i < m.blocks.size
  · by_cases ho : i ∈ R.own
    · exact hin (h.own i ho).2.1
    · have he := (hget.symm.trans (h.old i h1 ho)).trans (Array.getElem?_eq_getElem h1)
      rw [Option.some.inj he] at hl hq
      have := hp i h1 hl q hq
      omega
  · by_cases h2 : i < m.blocks.size + n
    · rw [h.stack i _ (by omega) h2 hget] at hq; cases hq
    · rcases h.new i _ (by omega) hget hl with k | k | k
      · rw [k.2] at hq; cases hq
      · exact hin k.2.2
      · have := (h.far_new q (h.far_up i _ q k hget hl hq)).1
        omega

/-- The end of a function that filled the allocation `b`, with what its
locals' end left of all else. -/
theorem _root_.Equiv.St.heap_left_moved {α γ : Type} {Q : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Heap m n b R E) m.blocks.size fr M) (hp : ParentsIn m)
    (hb : ∀ blk, M.blocks[b]? = some blk → blk.parent = none)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Heap m 0 b R E M' → Moved M M' ((List.range n).map (m.blocks.size + ·)) [] Nowhere → Q a M' y) : Left ps Q a M r := by
  subst hps
  obtain ⟨M', hrun, hW⟩ := hS.heap_pop
  obtain ⟨M1, hrun', hsz, hget⟩ := run_popFrame M m.blocks.size n
  obtain rfl : M1 = M' := by
    rw [hrun] at hrun'
    cases hrun'; rfl
  have hmem : ∀ i, i ∈ (List.range n).map (m.blocks.size + ·) ↔ m.blocks.size ≤ i ∧ i < m.blocks.size + n := fun i => by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨j, hj, e⟩ => by omega, fun h => ⟨i - m.blocks.size, by omega, by omega⟩⟩
  refine ⟨y, hr, _, hrun, h _ hW (moved_ended hsz (fun i hi => ?_) (fun i hi hlt => ?_) fun i q hi hl hq hc => ?_)⟩
  · rw [hget, if_neg ((hmem i).not.mp hi)]
  · have := hget i
    rw [if_pos ((hmem i).mp hi), Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (hsz ▸ hlt)] at this
    rw [Option.some.inj this]; rfl
  · exact hS.world.no_kid hp hb hi hl hq ((hmem q).mp hc)

/-- A tree of a stream made since the call is there once the locals have ended. -/
theorem farOf.ended (h : Heap m n b R E M) (hN : ∀ r ∈ N, m.blocks.size + n ≤ r)
    (hs : ∀ i, i < M.blocks.size → ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) → M'.blocks[i]? = M.blocks[i]?) {i : Nat} (hi : farOf M N i) : farOf M' N i := by
  obtain ⟨r, hr, ht⟩ := hi
  refine ⟨r, hr, ?_⟩
  induction ht with
  | root => exact .root
  | child hb hl hk hq _ ih =>
    exact .child ((hs _ (Array.getElem?_eq_some_iff.mp hb).1 fun ha => by rw [h.stack _ _ ha.1 ha.2 hb] at hq; cases hq).trans hb) hl hk hq ih

/-- The open of a stream that wraps the stream `s`, opened: the record of its
`priv` is `sq`. `K1` has what is only read. -/
theorem Newborn.opened_over {K1 : Nat → Prop} {H : Type} {h1 : H} {a : stream_h.StreamOpenArgs} {iv vo : stream_h.Stream}
    {ps : List Ptr} {sq : Slot} (h : Newborn init wd K m b c ip gp v)
    (hS : St (Heap m n b R [(b, streamS c' (headCells ip gp)), (q, sq)]) m.blocks.size fr M) (hkid : ∀ blk, sq blk → blk.kind = .talloc ∧ blk.parent = some b) (hR : R.own = [b])
    (hf : ∀ i, R.far i → farOf M N i) (hd : ∀ M', Heap m 0 b R [(b, streamS c' (headCells ip gp)), (q, sq)] M' → DtorsOk R b M')
    (hT : Tree wd K1 d M s iv N) (hK : KeptIn init K1 M) (hK1 : ∀ i, K i → K1 i)
    (hK2 : ∀ i, K1 i → K i ∨ m.blocks.size + n ≤ i) (hN : ∀ i ∈ N, m.blocks.size + n ≤ i) (hq : q ∉ N) (hq1 : ¬ K1 q)
    (hB : ∀ M', (∃ blk, M'.blocks[q]? = some blk ∧ sq blk) → Node (Backing wd K1 M' d) wd K1 M' s iv N →
      Backing wd K1 M' (d + 1) (.obj q 0) vo.fill_buffer vo.seek vo.get_size vo.priv_ (q :: N))
    (hp : c'.priv = .obj q 0) (hbuf : c'.buffer = .null)
    (hnums : (numsOf vo, vo.requested_buffer_size, vo.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read)) (hring : vo.buffer = v.buffer)
    (hfit : StreamFits wd.names K1 M b c' vo) (hc : CloseFits vo.close vo.priv_) (hw : WriteFits vo.write_buffer vo.priv_) (hheir : ∀ i, R.dt i → i = q ∧ ∃ w, vo.priv_ = .AesCtr w)
    (hps : ps = localsOf m.blocks.size n) :
    Left ps (fun r m' (y : Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) =>
        y.1 = i32 r ∧ y.2.2.2 = a ∧ OpenLeft init wd K G m b c ip gp v r m' y.2.2.1) 1 M
      (.ok (stream_h.STREAM_OK, h1, vo, a)) := by
  have hb0 : ∀ blk, M.blocks[b]? = some blk → blk.parent = none := fun blk hb => by
    obtain ⟨x, hx, hs⟩ := hS.world.ent (j := 0) rfl
    rw [Option.some.inj (hb.symm.trans hx)]
    exact hs.2.2.2.2.2.2.1
  refine hS.heap_left_moved h.parents hb0 hps rfl fun M' hW hm => ?_
  have hsz := hS.world.size
  have hloc : ∀ i, m.blocks.size + n ≤ i ∨ i < m.blocks.size → i ∉ (List.range n).map (m.blocks.size + ·) := fun i hi hc => by
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    omega
  have hmem : ∀ i, i ∈ (List.range n).map (m.blocks.size + ·) → m.blocks.size ≤ i ∧ i < m.blocks.size + n := fun i hc => by
    obtain ⟨j, hj, e⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    omega
  have hK3 : ∀ i, K1 i → i ∉ (List.range n).map (m.blocks.size + ·) := fun i hi =>
    hloc i ((hK2 i hi).elim (fun hk => .inr (h.kept.1 i hk)) .inl)
  have hoff : Off K1 M ((List.range n).map (m.blocks.size + ·)) Nowhere := fun i hi => ⟨hK.1 i hi, hK3 i hi, fun _ h => h⟩
  have hT' := hT.moved hm hoff fun i hi => ⟨hloc i (.inl (hN i hi)), fun _ h => h⟩
  have hsame : ∀ i, i < M.blocks.size → i ∉ (List.range n).map (m.blocks.size + ·) → M'.blocks[i]? = M.blocks[i]? :=
    fun i hi hn => hm.same hi hn fun _ h => h
  have hq0 : m.blocks.size ≤ q := by
    have hnd := hW.apart
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd
    rcases (hW.ent_at (j := 1) rfl).1 with h' | h'
    · rw [hR, List.mem_singleton] at h'; exact absurd h'.symm hnd.1
    · omega
  have hent := hW.ent (j := 1) rfl
  refine ⟨by rw [show stream_h.STREAM_OK = i32 1 by unfold stream_h.STREAM_OK; rfl], rfl, R, c', hR, { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }, hd M' hW, fun h => absurd rfl h, fun _ => ⟨hbuf, hnums, hring, K1, d + 1, q :: N, ?_, hK1,
        fun i hi => (hK2 i hi).imp_right (by omega), hfit.mono (fun _ h => h) fun i hi => hsame i (hK.1 i hi) (hK3 i hi), ?_, ?_, fun i hi => ?_,
        ⟨hc, hw, fun i o he => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩
  · exact hK.moved hm (fun i hi hk => hK3 i hk hi) fun _ _ h => h.elim
  · rw [hp]; exact hB M' hent hT'.node
  · exact List.nodup_cons.mpr ⟨hq, hT.nodup⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨blk, hb, -⟩ := hent
      exact ⟨.inl hq0, (Array.getElem?_eq_some_iff.mp hb).1, hq1⟩
    · exact ⟨.inl (by have := hN i hi; omega), hT'.apart i hi⟩
  · rw [hp] at he; cases he; obtain ⟨blk, hb, hs⟩ := hent; exact .inl ⟨blk, hb, fun _ => hkid blk hs⟩
  · obtain ⟨rfl, hw⟩ := hheir i hi
    exact ⟨hp, hw⟩
  · obtain ⟨r, hr, ht⟩ := farOf.ended (M' := M') hS.world hN (fun i hlt hi => hsame i hlt fun hc => hi (hmem i hc)) (hf i hi)
    exact ⟨r, List.mem_cons_of_mem _ hr, ht⟩

/-! ## The steps around the call -/

theorem storeBytes_same {x : Nat} {o : Int} {bs : Array MByte} {al : Nat} (h : (Mem.storeBytes (.obj x o) bs al).run M = .ok ((), M')) :
    M'.blocks.size = M.blocks.size ∧ ∀ i, i ≠ x → M'.blocks[i]? = M.blocks[i]? := by
  rw [run_storeBytes_if] at h
  split at h
  · cases h
    exact ⟨wr_size _ _ _ _, fun i hi => by rw [wr_getElem?, ite_eq_right (fun hc => hi hc.2.symm)]⟩
  · cases h

theorem store_same {α : Type} [CVal α] {x : Nat} {o : Int} {y : α} (hb : CVal.noBytes y = none) (h : (Mem.store (.obj x o) y).run M = .ok ((), M')) :
    M'.blocks.size = M.blocks.size ∧ ∀ i, i ≠ x → M'.blocks[i]? = M.blocks[i]? := by
  rw [run_store_if _ _ _ _ hb] at h
  split at h
  · cases h
    exact ⟨wr_size _ _ _ _, fun i hi => by rw [wr_getElem?, ite_eq_right (fun hc => hi hc.2.symm)]⟩
  · cases h

theorem KeptIn.same_on (h : KeptIn init K M) (hsz : M.blocks.size ≤ M'.blocks.size) (hs : ∀ i, K i → M'.blocks[i]? = M.blocks[i]?) :
    KeptIn init K M' := by
  obtain ⟨k1, m0, h0, h3, h4⟩ := h
  exact ⟨fun i hi => Nat.lt_of_lt_of_le (k1 i hi) hsz, m0, h0, ⟨Nat.le_trans h3.1 hsz, fun i hi => (hs i (h4 i hi)).trans (h3.2 i hi)⟩, h4⟩

/-- The pointer to the stream it made, in the caller's allocation `q`. -/
theorem Created.stored {K1 : Nat → Prop} {par : Option Nat} {j j' k o : Nat} {x : Ptr} (h : Created init wd K1 G M q o M' z1)
    (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) (hj : E[j]? = some (q, objS par k cs))
    (hc : cs[j']? = some (valC o x)) (ha : apartBut (places cs) j' o 8 = true) (h1 : o + 8 ≤ k ∧ o % 8 = 0) :
    ∃ p M1, St (Heap m n b R (E.set j (q, objS par k (cs.set j' (valC o p))))) m.blocks.size fr M1 ∧ Made init wd K1 G M1 M' p z1 ∧
      M1.blocks.size = M.blocks.size ∧ ∀ i, i ≠ q → M1.blocks[i]? = M.blocks[i]? := by
  obtain ⟨p, hm, hp⟩ := h.made
  obtain ⟨M1, hrun, hS1⟩ := hS.obj_store hn hj hc (o := o) (x := p) rfl rfl (CStr.size_encode_ptr p) hp ha h1.1 (.inr ⟨h1.2, rfl⟩)
  have hs := store_same rfl hrun
  rw [run_store_if _ _ _ _ rfl] at hrun
  split at hrun
  · cases hrun
    exact ⟨p, _, hS1, hm, hs⟩
  · cases hrun

/-- The `priv` of `stream_slice.c`, just made. -/
theorem objS_zeroed {p : Nat} : objS (some p) 24 [valC 0 (0 : I64), valC 8 (0 : I64), valC 16 Ptr.null]
    { data := Array.replicate 24 (.byte 0), align := 16, kind := .talloc, parent := some p } := by
  refine ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> rfl

/-! ## `stream_slice.c` -/

/-- The struct with the backend's functions and its `priv`, the block `q`. -/
def sliceC (c : CStream) (q : Nat) : CStream :=
  { c with priv := .obj q 0, fill := .fn "Stream.Stream_slice_c.fill_buffer", seek := .fn "Stream.Stream_slice_c.seek",
           size := .fn "Stream.Stream_slice_c.get_size", close := .fn "Stream.Stream_slice_c.s_close" }

theorem slice_fits {names : Ptr → Aeneas.Std.U64 → Prop} (h : StreamFits names K m b c v) (q : Nat) : StreamFits names K m b (sliceC c q) (sliceV v) :=
  { h with fill := rfl, seek := rfl, size := rfl, close := rfl }

theorem i32_ne_ok {r : I32} (h : r ≠ 1) : i32 r ≠ stream_h.STREAM_OK := by
  intro h'
  apply h
  have : i32 r = i32 1 := h'.trans (by unfold stream_h.STREAM_OK; rfl)
  have h2 := congrArg imI32 this
  exact h2

theorem i32_is_ok : ¬ i32 1 ≠ stream_h.STREAM_OK := by
  unfold stream_h.STREAM_OK; exact fun h => h rfl

theorem ArgsBack.plain {a a' : stream_h.StreamOpenArgs} (h : ArgsBack a a') (h1 : a.special_arg = .Null) : a' = a := by
  rcases h.2 with ⟨ss, h2⟩ | h2
  · rw [h1] at h2; cases h2
  · exact h2

/-- The members of the stream made that `open2` reads. -/
theorem Tree.reads (hT : Tree wd K d M p v N) :
    ∃ i, p = .obj i 0 ∧ (∀ o : Nat, o ≤ 224 → (Ptr.add (.obj i 0) 1 (o : Int)).run M = .ok (.obj i o, M)) ∧
      (Mem.loadBits (.obj i 144) 5 1).run M = .ok (v.is_directory.toNat, M) ∧
      (Mem.loadBits (.obj i 144) 1 1).run M = .ok (v.seekable.toNat, M) ∧
      (Mem.load I32 (.obj i 72)).run M = .ok (imI32 v.stream_origin, M) ∧
      ∃ u, (Mem.load Ptr (.obj i 88)).run M = .ok (u, M) ∧ IsCStr M u (Aeneas.Std.alloc.vec.Vec.deref v.url) := by
  obtain ⟨b, r, pp, P, rfl, -, hA, -⟩ := hT.node
  have ha : ∀ o : Nat, o ≤ 224 → (Ptr.add (.obj b 0) 1 (o : Int)).run M = .ok (.obj b o, M) := fun o ho => hA.struct.add o ⟨by omega, by omega⟩
  have at_o : ∀ {α : Type} [CVal α] {o : Nat} {x : α}, o ≤ 224 → FieldIs M (.obj b 0) o α x → (Mem.load α (.obj b o)).run M = .ok (x, M) := by
    intro α _ o x ho ⟨q, e, hl⟩
    rw [ha o ho] at e
    cases e
    exact hl
  obtain ⟨-, -, -, -, -, -, -, ho, ⟨ub, ui, hu, hr, -⟩, -⟩ := hA.fixed
  exact ⟨b, rfl, ha, hA.load_is_directory, hA.load_seekable, at_o (by decide) ho, _, at_o (by decide) hu, by rw [IsCStr, Tree.deref_val]; exact hr⟩

/-! ## Writes to the struct over the stream it wraps -/

theorem store_wr {α : Type} [CVal α] {x : Nat} {o : Int} {y : α} (hb : CVal.noBytes y = none) (h : (Mem.store (.obj x o) y).run M = .ok ((), M')) :
    ∃ bs, M' = wr M x o bs := by
  rw [run_store_if _ _ _ _ hb] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem storeBits_wr {i j j' k : Nat} {par : Option Nat} {o : Nat} {y : UInt8} {w s x : Nat} (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hj : E[j]? = some (i, objS par k cs)) (hc : cs[j']? = some (bitsC o y)) (hs : s < 8)
    (h : (Mem.storeBits (.obj i o) s 1 w).run M = .ok (x, M')) : ∃ bs, M' = wr M i o bs := by
  obtain ⟨blk, hbk, hb⟩ := hS.world.ent hj
  have hy : bytesAt M i o 1 = #[.byte y] := by
    have := hb.2.2.2.2.2.2.2.get hc
    unfold bytesAt blockOf
    rw [hbk]
    simpa [bitsC] using this
  have hk : Mem.bitBytes s 1 = 1 := by unfold Mem.bitBytes; omega
  have hmask : ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255 :=
    (by decide : ∀ s < 8, ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255) s hs
  rw [run_storeBits_byte M i o s 1 w hk hmask ⟨y, hy⟩] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem inTree_meta (hs : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → ∃ blk' : Block, M'.blocks[i]? = some blk' ∧ blk'.live = blk.live ∧ blk'.kind = blk.kind ∧
    blk'.parent = blk.parent) {r i : Nat} (h : InTree M r i) : InTree M' r i := by
  induction h with
  | root => exact .root
  | child hb hl hk hq _ ih =>
    obtain ⟨x, h1, h2, h3, h4⟩ := hs _ _ hb
    exact .child h1 (h2.trans hl) (h3.trans hk) (h4.trans hq) ih

theorem farOf_wr (b : Nat) (o : Int) (bs : Array MByte) : farOf (wr M b o bs) N = farOf M N := by
  funext i
  refine propext ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, inTree_meta (fun j blk hb => ?_) h⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, inTree_meta (fun j blk hb => ?_) h⟩⟩
  · rw [wr_getElem?] at hb
    split at hb
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ⟨x, hx, rfl, rfl, rfl⟩
    · exact ⟨blk, hb, rfl, rfl, rfl⟩
  · rw [wr_getElem?]
    split
    · exact ⟨_, congrArg (Option.map _) hb, rfl, rfl, rfl⟩
    · exact ⟨blk, hb, rfl, rfl, rfl⟩

/-- A write to the struct leaves the stream it wraps. -/
theorem Tree.wr_off (h : Tree wd K d M p v N) (hK : KeptIn init K M) (hb : ¬ K b ∧ b ∉ N) (o : Int) (bs : Array MByte) :
    Tree wd K d (wr M b o bs) p v N ∧ KeptIn init K (wr M b o bs) :=
  have hm := moved_wr (m := M) (A := [b]) List.mem_cons_self o bs Nowhere
  ⟨h.moved hm (fun i hi => ⟨hK.1 i hi, fun hc => hb.1 (List.mem_singleton.mp hc ▸ hi), fun _ h => h⟩)
      (fun i hi => ⟨fun hc => hb.2 (List.mem_singleton.mp hc ▸ hi), fun _ h => h⟩),
    hK.moved hm (fun i hi hk => hb.1 (List.mem_singleton.mp hi ▸ hk)) fun _ _ h => h.elim⟩

theorem slice_backing {s e : I64} {ip : Ptr} {iv vo : stream_h.Stream} {w : stream_slice.Priv} (hi : CVal.decode (CVal.encode ip) = .ok ip)
    (h1 : vo.priv_ = .Slicing w) (h2 : w = .mk (i64 s) (i64 e) (some iv)) (h3 : vo.fill_buffer = .SliceFillBuffer) (h4 : vo.seek = .SliceSeek)
    (h5 : vo.get_size = .SliceGetSize) (h : ∃ blk, M.blocks[q]? = some blk ∧ objS (some b) 24 [valC 0 s, valC 8 e, valC 16 ip] blk)
    (hn : Node (Backing wd K M d) wd K M ip iv N) :
    Backing wd K M (d + 1) (.obj q 0) vo.fill_buffer vo.seek vo.get_size vo.priv_ (q :: N) := by
  subst h2
  obtain ⟨blk, hb, ho⟩ := id h
  exact .inr (.inl ⟨q, _, ip, iv, N, rfl, rfl, h1, .inr h3, .inr h4, .inr h5, StructAt.of_objS h,
    ⟨ho.field hb (j := 0) rfl (by decide) (by decide), ho.field hb (j := 1) rfl (by decide) (by decide)⟩,
    ho.field hb (j := 2) rfl (by decide) (by decide), rfl, hn⟩)

/-- The struct of an open slice. -/
def sliceDoneC (c : CStream) (q : Nat) (p : Ptr) (o : I32) : CStream :=
  { sliceC c q with path := p, bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1), origin := o }

theorem slice_done_fits {names : Ptr → Aeneas.Std.U64 → Prop} {c : CStream} {v iv : stream_h.Stream} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {s e : Aeneas.Std.I64} {o : Aeneas.Std.I32} (h : StreamFits names K m b { sliceC c q with path := p } (withPath (sliceV v) w)) :
    StreamFits names K m b (sliceDoneC c q p (imI32 o)) (sliceDone (withPath (sliceV v) w) o iv s e) :=
  { h with
    origin := rfl
    bits0 := flagsAre_set (s := 1) (v := 1) (f := true) h.bits0 (by decide) (Nat.le_refl 8) (by decide) }

/-- An `if` whose condition is a known bit. -/
theorem sim_cond {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ} {c : Bool} (b : Bool)
    {x y : Nat → Achates.M α} (h : c = b) :
    Sim P (fun f => if c = true then x f else y f) m r ↔ Sim P (if b = true then x else y) m r := by
  subst h; cases c <;> rfl

end
end StreamGen
end Equiv
