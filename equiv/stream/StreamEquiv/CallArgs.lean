import StreamEquiv.CreateFuel

/-!
# A function that makes the arguments of an open itself

`stream_create`, `stream_memory_open` and `stream_concat_open` have a `struct
stream_open_args` and the pointer to the new stream as locals, fill the first
and call `stream_create_with_args`. `OnlyLocals m n` is their memory: the caller's
is as it was, and nothing else is there but the `n` locals. A local struct is
known by its members (`structS`). `Made` is what they return: a stream, or
NULL.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-! ## A local struct by its members -/

/-- A local struct of `n` bytes of which `cs` holds. -/
abbrev structS (n : Nat) (cs : List Cell) : Slot := slotS n 8 (CellsS cs)

/-- The members of a `struct stream_open_args` that nothing was stored in. -/
def newArgs : List Cell := [anyC 0 8, anyC 8 8, anyC 16 8, anyC 24 4, anyC 32 8, anyC 40 8]

/-- And with all of them. -/
def argCells (gp cp up : Ptr) (fl : I32) (ip sp : Ptr) : List Cell :=
  [valC 0 gp, valC 8 cp, valC 16 up, valC 24 fl, valC 32 ip, valC 40 sp]

section
variable {W : Mem → Prop} {k : Nat} {fr : List Slot} {M : Mem} {j i n : Nat} {cs cs' : List Cell} {c : Cell}

theorem _root_.Equiv.St.raw_struct {al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS n al Q))
    (hal : al = 8) (hcs : ∀ c ∈ cs, ∀ d, c.is d) : St W k (fr.set j (structS n cs)) M := by
  subst hal
  exact hS.retype hj fun _ _ ⟨hl, hro, ha, hsz, _⟩ => ⟨hl, hro, ha, hsz, fun c hc => hcs c hc _⟩

/-- Bytes stored over one member. -/
theorem _root_.Equiv.St.put_bytes (hS : St W k fr M) (hj : fr[j]? = some (structS n cs)) (hi : cs[i]? = some c)
    {bs : Array MByte} {c' : Cell} {a : Nat} (hc : c'.off = c.off ∧ c'.size = bs.size) (his : c'.is bs)
    (ha : apartBut (places cs) i c.off bs.size = true) (hn : c.off + bs.size ≤ n) (hal : a ≤ 1 ∨ (c.off % a = 0 ∧ 8 % a = 0)) :
    ∃ M', (Mem.storeBytes (.obj (k + j) c.off) bs a).run M = .ok ((), M') ∧
      St W k (fr.set j (structS n (cs.set i c'))) M' :=
  hS.store hj (Int.natCast_nonneg _) (by exact_mod_cast hn) (by simpa using hal) fun d hd h => by
    rw [Int.toNat_natCast]
    exact h.put hi hc ha (by rw [hd]; exact hn) his

/-- A value stored in one member. -/
theorem _root_.Equiv.St.put_val {α : Type} [CVal α] (hS : St W k fr M) (hj : fr[j]? = some (structS n cs)) (i : Nat) {x : α}
    (hx : CVal.decode (CVal.encode x) = .ok x) {o : Nat} (hi : ∃ P, cs[i]? = some ⟨o, CVal.size α, P⟩)
    (hnb : CVal.noBytes x = none) (hsz : (CVal.encode x).size = CVal.size α)
    (ha : apartBut (places cs) i o (CVal.size α) = true) (hn : o + CVal.size α ≤ n)
    (hal : o % CVal.align α = 0 ∧ 8 % CVal.align α = 0) :
    ∃ M', (Mem.store (.obj (k + j) (o : Nat)) x).run M = .ok ((), M') ∧
      St W k (fr.set j (structS n (cs.set i (valC o x)))) M' := by
  obtain ⟨P, hi⟩ := hi
  rw [show Mem.store (.obj (k + j) (o : Nat)) x = Mem.storeBytes (.obj (k + j) (o : Nat)) (CVal.encode x) (CVal.align α) by
    unfold Mem.store; rw [hnb]]
  exact hS.put_bytes hj hi (c' := valC o x) ⟨rfl, hsz.symm⟩ hx (by rw [hsz]; exact ha) (by rw [hsz]; exact hn) (.inr hal)

/-- NULL in one member, by the initializer of the struct. -/
theorem _root_.Equiv.St.put_zero (hS : St W k fr M) (hj : fr[j]? = some (structS n cs)) (i : Nat) {o : Nat}
    (hi : ∃ P, cs[i]? = some ⟨o, 8, P⟩) (ha : apartBut (places cs) i o 8 = true) (hn : o + 8 ≤ n) :
    ∃ M', (Mem.zero (.obj (k + j) (o : Nat)) 8).run M = .ok ((), M') ∧
      St W k (fr.set j (structS n (cs.set i (valC o Ptr.null)))) M' := by
  obtain ⟨P, hi⟩ := hi
  exact hS.put_bytes hj hi (c' := valC o Ptr.null) (bs := Array.replicate 8 (.byte 0)) ⟨rfl, rfl⟩ rfl ha hn (.inl (Nat.le_refl _))

/-- The place of a member. -/
theorem _root_.Equiv.St.at_member {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS n 8 Q)) (o : Nat) (hn : o ≤ n) :
    (Ptr.add (.obj (k + j) 0) 1 o).run M = .ok (.obj (k + j) o, M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  simpa using run_add (off := 0) (es := 1) (i := (o : Int)) hb hl (by omega) (by rw [hsz]; omega)

/-- What a callee reads of a member. -/
theorem _root_.Equiv.St.local_field {α : Type} [CVal α] (hS : St W k fr M) (hj : fr[j]? = some (structS n cs)) (i : Nat) {o : Nat} {x : α}
    (hi : cs[i]? = some (valC o x)) (hn : o + CVal.size α ≤ n) (hal : o % CVal.align α = 0 ∧ 8 % CVal.align α = 0) :
    FieldIs M (.obj (k + j) 0) o α x := by
  refine ⟨_, hS.at_member hj o (by omega), hS.load hj (Int.natCast_nonneg _) (by exact_mod_cast hn) (.inr (by simpa using hal)) fun d hd h => ?_⟩
  rw [Int.toNat_natCast]
  exact h.get hi

end

/-! ## The memory of the caller of `stream_create_with_args` -/

/-- Nothing is there but the memory `m` of the caller and `n` locals. -/
structure OnlyLocals (m : Mem) (n : Nat) (M : Mem) : Prop where
  still : Still m n M
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.parent = none
  tame : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.dtor = none ∧ blk.kind = .stack

/-- `Begin`, whose locals have no destructor. -/
structure ArgLocals (m : Mem) (fr : List Slot) (M : Mem) : Prop where
  start : Begin m fr M
  tame : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.dtor = none ∧ blk.kind = .stack

theorem ArgLocals.nil (m : Mem) : ArgLocals m [] m :=
  ⟨Begin.nil m, fun i blk hi hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega⟩

theorem ArgLocals.alloca {m M : Mem} {fr : List Slot} (h : ArgLocals m fr M) {j : Nat}
    (hj : fr.length = j) {n al : Nat} (hn : n < Mem.allocLimit) :
    ∃ M', (Mem.alloca n al).run M = .ok (.obj (m.blocks.size + j) 0, M') ∧ ArgLocals m (fr ++ [rawS n al]) M' := by
  obtain ⟨M', e, hB⟩ := h.start.alloca hj (al := al) hn
  refine ⟨M', e, hB, fun i blk hi hb => ?_⟩
  rw [s_alloca n al M hn] at e
  obtain rfl := congrArg Prod.snd (Except.ok.inj e)
  rw [Array.getElem?_push] at hb
  split at hb
  · cases hb
    exact ⟨rfl, rfl⟩
  · exact h.tame i blk hi hb

theorem ArgLocals.fresh {m M : Mem} {fr : List Slot} (h : ArgLocals m fr M) {n : Nat} (hn : fr.length = n) :
    St (OnlyLocals m n) m.blocks.size fr M := by
  have hS := h.start.st hn
  refine ⟨⟨hS.world, h.start.bare, h.tame⟩, hS.slots, fun M' j f hj hf hW => ⟨hS.keep M' j f hj hf hW.still, fun i blk hi hb => ?_, fun i blk hi hb => ?_⟩⟩
  all_goals simp only [Array.getElem?_modify] at hb
  · split at hb
    · rename_i he
      subst he
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      have := congrArg Block.parent (hf b hb')
      exact this.trans (hW.bare _ b hi hb')
    · exact hW.bare i blk hi hb
  · split at hb
    · rename_i he
      subst he
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ⟨(congrArg Block.dtor (hf b hb')).trans (hW.tame _ b hi hb').1,
        (congrArg Block.kind (hf b hb')).trans (hW.tame _ b hi hb').2⟩
    · exact hW.tame i blk hi hb

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {n j : Nat} {o : Option stream_h.Stream}

theorem OnlyLocals.parents (h : OnlyLocals m n M) (hp : ParentsIn m) : ParentsIn M := by
  intro i hi hl q hq
  by_cases him : i < m.blocks.size
  · have he := h.still.old i him
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem him] at he
    have he := Option.some.inj he
    have := h.still.size
    exact Nat.lt_of_lt_of_le (hp i him (he ▸ hl) q (he ▸ hq)) (by omega)
  · rw [h.bare i _ (Nat.le_of_not_lt him) (Array.getElem?_eq_getElem hi)] at hq
    cases hq

theorem OnlyLocals.kept (h : OnlyLocals m n M) (hK : KeptIn init K m) : KeptIn init K M := by
  obtain ⟨h1, m0, h2, h3, h4⟩ := hK
  have := h.still.size
  exact ⟨fun i hi => Nat.lt_of_lt_of_le (h1 i hi) (by omega), m0, h2, ⟨Nat.le_trans h3.1 (by omega), fun i hi =>
    (h.still.old i (Nat.lt_of_lt_of_le hi h3.1)).trans (h3.2 i hi)⟩, h4⟩

/-- What a function returns that makes a stream, called at `m`: `p`, the
stream of the port, or NULL. No byte of the caller's is changed, and all that
is new and live is the stream's or the world's. -/
def Made (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (G : List Nat) (m m' : Mem) (p : Ptr) (o : Option stream_h.Stream) : Prop :=
  (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧ m.blocks.size ≤ m'.blocks.size ∧ ParentsIn m' ∧
    match o with
    | none => p = .null ∧ OthersAre [] m.blocks.size m'
    | some v => ∃ d K' N, KeptIn init K' m' ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧
        Tree wd K' d m' p v N ∧ (∀ i ∈ N, m.blocks.size ≤ i ∨ i ∈ G) ∧ OthersAre N m.blocks.size m'

/-- The end of such a function: its locals end, and what the callee left
through a pointer to one of them is what it returns. -/
theorem Created.pop (hF : OnlyLocals m n M) (hj : j < n) (hG : ∀ g ∈ G, g < m.blocks.size) (hK : ∀ i, K i → i < m.blocks.size)
    (hr : AccessOk M (m.blocks.size + j) 0 8 8 true) (h : Created init wd K G M (m.blocks.size + j) 0 M' o) :
    ∃ p, (Mem.load Ptr (.obj (m.blocks.size + j) 0)).run M' = .ok (p, M') ∧ (p = .null ↔ o = none) ∧
      ∃ M3, (Mem.popFrame (localsOf m.blocks.size n)).run M' = .ok ((), M3) ∧ Made init wd K G m M3 p o := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  have hsz := hF.still.size
  have hdec : CVal.decode (CVal.encode p) = .ok p := by
    cases o with
    | none => rw [h4.1]; rfl
    | some v => obtain ⟨_, _, _, _, _, _, h5, -⟩ := h4; obtain ⟨⟨b, _, _, _, rfl, -⟩, -⟩ := h5; exact CStr.decode_encode_obj _ _
  have hL : ∀ i, i ∈ (List.range n).map (m.blocks.size + ·) ↔ m.blocks.size ≤ i ∧ i < m.blocks.size + n := fun i => by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨a, h, e⟩ => by omega, fun h => ⟨i - m.blocks.size, by omega, by omega⟩⟩
  generalize hLe : (List.range n).map (m.blocks.size + ·) = L at hL
  have hget : ∀ i, i ∉ L → (killAll M' L).blocks[i]? = M'.blocks[i]? := fun i hi => by rw [killAll_get, if_neg hi]
  have hlive : ∀ (i : Nat) (blk : Block), (killAll M' L).blocks[i]? = some blk → blk.live = true → i ∉ L := by
    intro i blk hb hl hi
    rw [killAll_get, if_pos hi] at hb
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    cases hl
  have hbare : ∀ (i : Nat) (blk : Block), i ∈ L → M'.blocks[i]? = some blk → blk.parent = none := by
    intro i blk hi hb
    rw [h1 i (by have := (hL i).1 hi; omega), wr_getElem?] at hb
    have := (hL i).1 hi
    split at hb
    · obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      exact hF.bare i b this.1 hb'
    · exact hF.bare i blk this.1 hb
  have hins : ∀ r i, InTree M' r i → InTree (killAll M' L) r i := fun r i h => inTree_keep h fun i blk hb hp => by
    rw [hget i (fun hi => hp (hbare i blk hi hb))]; exact hb
  have hoth : ∀ N, OthersAre N M.blocks.size M' → OthersAre N m.blocks.size (killAll M' L) := by
    intro N hN i blk hi hb hl
    have hi' := hlive i blk hb hl
    rw [hget i hi'] at hb
    have h_ge : m.blocks.size + n ≤ i := Nat.le_of_not_lt fun h => hi' ((hL i).2 ⟨hi, h⟩)
    by_cases hM : i < M.blocks.size
    · rw [h1 i hM, wr_getElem?, if_neg (fun hc => by omega)] at hb
      rw [hF.still.past i blk h_ge hb] at hl
      cases hl
    · exact (hN i blk (Nat.le_of_not_lt hM) hb hl).imp_right fun ⟨r, hr, ht⟩ => ⟨r, hr, hins r i ht⟩
  refine ⟨p, ?_, ?_, killAll M' L, ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [run_load_local (h1 _ (by omega)), run_load_wr_same M _ 0 (CVal.encode p) p (by rw [CStr.size_encode_ptr]; exact hr)
      (CStr.size_encode_ptr p) hdec]
    rfl
  · cases o with
    | none => simpa using h4.1
    | some v => obtain ⟨_, _, _, _, _, _, h5, -⟩ := h4; obtain ⟨⟨b, _, _, _, rfl, -⟩, -⟩ := h5; simp
  · rw [← run_popFrame_map, ← hLe, List.map_map]
    rfl
  · rw [hget i (fun h => by have := (hL i).1 h; omega), h1 i (by omega), wr_getElem?, if_neg (fun hc => by omega)]
    exact hF.still.old i hi
  · rw [killAll_size]; omega
  · intro i hi hl q hq
    have hb := Array.getElem?_eq_getElem hi
    have hn := hlive i _ hb hl
    rw [hget i hn] at hb
    obtain ⟨h5, h6⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [killAll_size]
    exact h3 i h5 (by rw [h6]; exact hl) q (by rw [h6]; exact hq)
  · cases o with
    | none => exact ⟨h4.1, hoth _ h4.2⟩
    | some v =>
      obtain ⟨d, K', N, k1, k2, k3, k4, k5, k6⟩ := h4
      have hm := moved_killAll (m := M') (L := L) (A := L) (A' := []) (fun _ h => h) (by simp) (fun _ h _ => h)
        (fun i hi hlt _ => ?_) Nowhere
      swap
      · have hb := Array.getElem?_eq_getElem hlt
        rw [h1 i (by have := (hL i).1 hi; omega), wr_getElem?] at hb
        have := (hL i).1 hi
        split at hb
        · obtain ⟨b, hb', he⟩ := Option.map_eq_some_iff.mp hb
          rw [← he]
          exact (hF.tame i b this.1 hb').2
        · exact (hF.tame i _ this.1 hb).2
      have hKL : ∀ i, K' i → i ∉ L := fun i hi h => by
        have := (hL i).1 h
        rcases k3 i hi with h' | h'
        · have := hK i h'; omega
        · omega
      refine ⟨d, K', N, k1.moved hm (fun i hi h => hKL i h hi) (fun _ _ h => h.elim), k2, fun i hi => (k3 i hi).imp_right (by omega),
        k4.moved hm (fun i hi => ⟨k1.1 i hi, hKL i hi, fun _ h => h.elim⟩) (fun i hi => ⟨fun h => ?_, fun _ h => h.elim⟩),
        fun i hi => (k5 i hi).imp_left (by omega), hoth _ k6⟩
      have := (hL i).1 h
      rcases k5 i hi with h' | h'
      · omega
      · have := hG i h'; omega

/-! ## What the callee is handed -/

/-- A string as far as C reads it. -/
theorem StrAt.cnt {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : StrAt K m p s.val) : StrAt K m p (Loop.cnt s.val) := by
  obtain ⟨b, i, rfl, hr, hb⟩ := h
  exact ⟨b, i, rfl, cnt_region hr, hb⟩

theorem OnlyLocals.same (h : OnlyLocals m n M) (hK : KeptIn init K m) : ∀ i, K i → M.blocks[i]? = m.blocks[i]? :=
  fun i hi => h.still.old i (hK.1 i hi)

/-- The arguments, all stored. -/
theorem args_ready {fr : List Slot} {ja jr : Nat} {gp cp up ip sp : Ptr} {fl : I32} {a : stream_h.StreamOpenArgs}
    (hS : St (OnlyLocals m n) m.blocks.size fr M) (hj : fr[ja]? = some (structS 48 (argCells gp cp up fl ip sp))) (hne : ja ≠ jr)
    (hK : KeptIn init K m) (hg : GlobalArg wd K m gp a.global) (hc : Host.Named wd.names cp a.cancel.ptr)
    (hu : StrAt K m up a.url.val) (hf : fl = imI32 a.flags) (hi : ip = .null ↔ a.sinfo = none)
    (hs : SpecialAt wd K G M (m.blocks.size + jr) sp a.special_arg) :
    ArgsAt wd K G M (m.blocks.size + jr) (.obj (m.blocks.size + ja) 0) a := by
  subst hf
  have hs0 := hS.world.same hK
  exact ⟨_, gp, cp, up, ip, sp, rfl, by omega, hS.local_field hj 0 rfl (by decide) (by decide), hg.moved (fun _ h => h) hs0,
    hS.local_field hj 1 rfl (by decide) (by decide), hc, hS.local_field hj 2 rfl (by decide) (by decide), hu.mono (fun _ h => h) hs0,
    hS.local_field hj 3 rfl (by decide) (by decide), hS.local_field hj 4 rfl (by decide) (by decide), hi,
    hS.local_field hj 5 rfl (by decide) (by decide), hs⟩

/-- A stream of the caller's is as it was. -/
theorem OnlyLocals.moved (h : OnlyLocals m n M) : ∃ A', Moved m M [] A' Nowhere := by
  have hsz := h.still.size
  refine ⟨(List.range M.blocks.size).filter (m.blocks.size ≤ ·), by omega,
    fun i hi _ => ⟨_, (h.still.old i hi).trans (Array.getElem?_eq_getElem hi), rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => ?_, fun i hi _ => (nomatch hi), fun i hi hs hn => ?_, fun i hi hl => ?_,
    fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
  · exact .inr (by simpa using (List.mem_filter.mp hi).2)
  · exact (hn (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hs⟩)).elim
  · by_cases hm : i < m.blocks.size
    · have := h.still.old i hm
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hm] at this
      have he := Option.some.inj this
      rw [he] at hl ⊢
      exact .inl ⟨hm, hl, rfl, rfl, rfl⟩
    · refine .inr ⟨by omega, (h.tame i _ (by omega) (Array.getElem?_eq_getElem hi)).1, fun q hq => ?_⟩
      rw [h.bare i _ (by omega) (Array.getElem?_eq_getElem hi)] at hq
      cases hq
  · have := h.still.old q hq
    rw [Array.getElem?_eq_getElem hq', Array.getElem?_eq_getElem hq] at this
    rw [Option.some.inj this, hl] at hd; cases hd

end

end Equiv.StreamGen
