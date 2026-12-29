import StreamEquiv.ConcatSteps
import StreamEquiv.ConcatPort
import StreamEquiv.ConcatSize
import StreamEquiv.CbSteps
import Equiv.TreeGrow

/-!
# The stream over a list of streams, opened

`Scan.opened` is what `open2` of `stream_concat.c` leaves once every stream
is in its array. The array is the one allocation the backend only reads, so
it joins the blocks of `K`; the given streams' blocks become the new
stream's.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {b q d k : Nat} {ps : List Ptr} {Ns : List (List Nat)}
  {c c' : CStream} {sz : I64} {ap : Ptr} {dt : Array MByte} {l : List stream_h.Stream} {ip gp : Ptr} {v v' vo : stream_h.Stream}

/-- A pointer in the array. -/
theorem array_ptr {blk : Block} {a p : Nat} {x : Ptr} (hb : M.blocks[a]? = some blk) (h : ChildOf p dt blk) {j : Nat} (hj : 8 * j + 8 ≤ dt.size)
    (hx : CVal.decode (dt.extract (8 * j) (8 * j + 8)) = .ok x) : FieldIs M (.obj a 0) ((8 * j : Nat) : Int) Ptr x := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  subst c7
  refine ⟨.obj a ((8 * j : Nat) : Int), ?_, ?_⟩
  · have := s_add (m := M) (b := a) (off := 0) (es := 1) (i := ((8 * j : Nat) : Int)) (by unfold AddOk; rw [hb]; exact ⟨c1, by omega, by omega⟩)
    simpa using this
  · have hacc : AccessOk M a ((8 * j : Nat) : Int) (CVal.size Ptr) (CVal.align Ptr) false := by
      unfold AccessOk
      rw [hb]
      exact ⟨c1, by omega, by show ((8 * j : Nat) : Int) + 8 ≤ _; omega, nofun, .inr ⟨by show ((8 * j : Nat) : Int).toNat % 8 = 0; omega, by rw [c3]; rfl⟩⟩
    rw [run_load_if, ite_eq_left hacc]
    have : bytesAt M a ((8 * j : Nat) : Int) (CVal.size Ptr) = blk.data.extract (8 * j) (8 * j + 8) := by
      unfold bytesAt; rw [blockOf_eq hb]; rfl
    rw [this, hx]

theorem Scan.opened (h : Newborn init wd K m b c ip gp v) (hL : Lent K m b ps Ns)
    (hS : Scan wd K d m b q (headCells ip gp) ps Ns c' ps.length sz ap dt l M) (h0 : 0 < ps.length)
    (hG : Ns.flatten = G) (hnd : G.Nodup) (hGK : ∀ i ∈ G, ¬ K i) (hp : c'.priv = .obj q 0) (hbuf : c'.buffer = .null)
    (hnums : (numsOf vo, vo.requested_buffer_size, vo.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read)) (hring : vo.buffer = v.buffer)
    (hfit : StreamFits wd.names K m b c' vo) {w : stream_concat.Priv} (hw : vo.priv_ = .Concat w) (hws : w.streams.val = l) (hwz : w.size = i64 sz)
    (hwc : w.cur = 0#i32) (hf : vo.fill_buffer = .ConcatFillBuffer) (hs : vo.seek = .Null ∨ vo.seek = .ConcatSeek) (hg : vo.get_size = .ConcatGetSize)
    (hcl : vo.close = .ConcatClose) (hwr : vo.write_buffer = .Null) : OpenLeft init wd K G m b c ip gp v 1 M vo := by
  have hn := hS.q_new
  rcases hS.array with ⟨-, -, h1⟩ | ⟨a, rfl⟩
  · omega
  have ha := hS.arr_new
  have hW := hS.st.world
  have hsz : m.blocks.size ≤ M.blocks.size := hW.size
  have hq := hW.ent (j := 1) rfl
  obtain ⟨ab, hab, hao⟩ := id (hW.ent (j := 2) (s := ChildOf q dt) rfl)
  obtain ⟨qb, hqb, hqo⟩ := id hq
  have haM := (Array.getElem?_eq_some_iff.mp hab).1
  have hsame : ∀ i, K i → M.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW rfl hi
  have hk := h.kept_at hW rfl
  have hroom := hS.room
  have hlen := hL.len
  have hsm := hL.small
  have hll := hS.len
  have hwl : w.streams.val.length = ps.length := by rw [hws, hll]
  let K' : Nat → Prop := fun i => K i ∨ i = a
  have hKK : ∀ i, K i → K' i := fun _ h => .inl h
  have hkid : ∀ {i z cs}, (∃ blk, M.blocks[i]? = some blk ∧ objS (some b) z cs blk) → Kid M b i := kid_of_objS
  have hmem : ∀ i ∈ G, i < m.blocks.size ∧ i ≠ b := fun i hi => by
    rw [← hG] at hi
    obtain ⟨N, hN, hi⟩ := List.mem_flatten.mp hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hN
    exact hL.apart j hj i hi
  refine ⟨openRim b, c', rfl, { hW with ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self), apart := by simp },
    ⟨fun i _ hi => hi.elim, fun hi => hi, fun i _ _ hi => hi.elim⟩, fun h => absurd rfl h, fun _ => ⟨hbuf, hnums, hring, K', d + 1, q :: Ns.flatten,
      ?_, hKK, fun i hi => hi.imp_right fun h => by rw [h]; exact ha.1, hfit.mono hKK hsame, ?_, ?_, fun i hi => ?_, ⟨?_, by rw [hwr]; trivial, fun i o he => ?_, fun i hi => hi.elim⟩, fun i hi => hi.elim⟩⟩
  · obtain ⟨k1, m0, k2, k3, k4⟩ := hk
    exact ⟨fun i hi => hi.elim (k1 i) (fun h => h ▸ haM), m0, k2, k3, fun i hi => .inl (k4 i hi)⟩
  · rw [hp, hw]
    refine .inr (.inr (.inr ⟨q, w, a, ps, Ns, rfl, rfl, rfl, .inr hf, hs, .inr hg, StructAt.of_objS hq,
      ⟨?_, ?_⟩, hqo.field hqb (j := 0) rfl (by decide) (by decide), ⟨.inr rfl, ab, hab, fun _ _ => ⟨q, 0, rfl, hao.2.2.2.2.1⟩⟩, ?_, ?_, ?_, by omega, by omega, by omega, fun j hv hpj hN => ⟨?_, ?_⟩⟩))
    · rw [hwz]; exact hqo.field hqb (j := 2) rfl (by decide) (by decide)
    · rw [hwc]; exact hqo.field hqb (j := 3) rfl (by decide) (by decide)
    · rw [hwc]; decide
    · rw [hwc, hwl]; show (0 : Int) < _; exact_mod_cast h0
    · rw [hws, hll]; exact hqo.field hqb (j := 1) rfl (by decide) (by decide)
    · exact array_ptr hab hao (by omega) (hS.held j hpj hpj)
    · subst hws
      have hT := hS.trees j hv hpj hN
      refine (hT.mono (K' := K') hKK fun i hi hc => ?_).node
      rcases hc with hc | hc
      · exact (hT.apart i hi).2 hc
      · have := (hL.apart j hN i hi).1; omega
  · rw [hG]
    exact List.nodup_cons.mpr ⟨fun hc => by have := (hmem q hc).1; omega, hnd⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨.inl hn.1, (Array.getElem?_eq_some_iff.mp hqb).1, fun hc => hc.elim (fun hc => by have := h.kept.1 _ hc; omega) fun hc => ha.2.2 hc.symm⟩
    · rw [hG] at hi
      have := hmem i hi
      exact ⟨.inr hi, by omega, fun hc => hc.elim (hGK i hi) fun hc => by omega⟩
  · rw [hcl, hw]; trivial
  · rw [hp] at he; cases he; exact .inl (hkid hq)

/-! ## The struct while the list is read -/

/-- The flags and the origin are what the streams of the list make of them. -/
def concatC (c : CStream) (q : Nat) (y : UInt8) (o : I32) : CStream :=
  { c with priv := .obj q 0, fill := .fn "Stream.Stream_concat_c.fill_buffer", size := .fn "Stream.Stream_concat_c.get_size",
           close := .fn "Stream.Stream_concat_c.s_close", bits0 := y, origin := o }

theorem concat_done_fits {names : Ptr → Aeneas.Std.U64 → Prop} {y : UInt8} {sk : Bool} {o : Aeneas.Std.I32} {w : stream_concat.Priv} (h : StreamFits names K m b c v)
    (hy : FlagsAre y (flags0 (concatV v sk o))) :
    StreamFits names K m b (if sk = true then { concatC c q y (imI32 o) with seek := .fn "Stream.Stream_concat_c.seek" } else concatC c q y (imI32 o)) (concatDone v sk o w) := by
  unfold concatDone
  cases sk
  · exact { h with fill := rfl, size := rfl, close := rfl, origin := rfl, bits0 := hy }
  · exact { h with fill := rfl, seek := rfl, size := rfl, close := rfl, origin := rfl, bits0 := hy }

theorem flags_seek {y : UInt8} {sk : Bool} {o : Aeneas.Std.I32} (hy : FlagsAre y (flags0 (concatV v sk o))) (f : Bool) (o' : Aeneas.Std.I32) :
    FlagsAre (UInt8.ofNat (setBitsNat y.toNat 1 1 f.toNat)) (flags0 (concatV v f o')) :=
  flagsAre_set (s := 1) hy (by decide) (Nat.le_refl 8) (by cases f <;> rfl)

/-- What the caller's memory held, still there. -/
theorem _root_.Equiv.Heap.seen {n : Nat} {R : Rim} {E : List (Nat × Slot)} {i : Nat} {o : Int} {α : Type} [CVal α] {x : α} (hW : Heap m n b R E M) (hR : R.own = [b])
    (h : FieldIs m (.obj i 0) o α x) (hi : i ≠ b) : FieldIs M (.obj i 0) o α x := by
  obtain ⟨p, hp, -⟩ := id h
  obtain ⟨b', off', he, rfl, hok⟩ := run_add_ok_obj hp
  cases he
  exact fieldIs_of_block (hW.old i (addOk_lt hok) (by rw [hR]; simpa using hi)) h

/-! ## The list, and the memory before the first round -/

/-- What the caller gave: no list, or the pointers to its streams. -/
theorem SpecialAt.given {sp : Ptr} {sa : backend.SpecialArg} (h : SpecialAt wd K G m b sp sa) (hn : Newborn init wd K m b c ip gp v) (hl : ∀ w, sa ≠ .Bstr w) :
    ∃ (ps : List Ptr) (Ns : List (List Nat)) (d : Nat) (l : List stream_h.Stream), Lent K m b ps Ns ∧ l.length = ps.length ∧
      (∀ (j : Nat) (hv : j < l.length) (hp : j < ps.length) (hN : j < Ns.length), Tree wd K d m ps[j] l[j] Ns[j]) ∧
      ((sa = .Null ∧ sp = .null ∧ ps = []) ∨ ∃ i ab ss, sa = .Concat ss ∧ ss.val = l ∧ sp = .obj i 0 ∧ i ≠ b ∧ ab ≠ b ∧
        FieldIs m (.obj i 0) 0 Ptr (.obj ab 0) ∧ FieldIs m (.obj i 0) 8 I32 (SInt.ofInt 32 ps.length) ∧
        (∀ (j : Nat) (hp : j < ps.length), FieldIs m (.obj ab 0) (8 * j : Nat) Ptr ps[j]) ∧ Ns.flatten = G ∧ G.Nodup ∧ ∀ i ∈ G, ¬ K i) := by
  have hb : ¬ K b ∧ b < m.blocks.size := by
    obtain ⟨blk, hb, -⟩ := hn.holds
    exact ⟨hn.apart, (Array.getElem?_eq_some_iff.mp hb).1⟩
  cases sa with
  | Bstr w => exact absurd rfl (hl w)
  | Null => exact ⟨[], [], 0, [], ⟨hb, hn.kept.1, rfl, by decide, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), .inl ⟨rfl, h.1, rfl⟩⟩
  | Concat ss =>
    obtain ⟨hbG, i, rfl, ab, ps, Ns, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    have hap : ∀ (j : Nat) (hN : j < Ns.length), ∀ i ∈ Ns[j], i < m.blocks.size ∧ ¬ K i := fun j hN => (h11 j (by omega) (by omega) hN).2.apart
    refine ⟨ps, Ns, d, ss.val, ⟨hb, hn.kept.1, by omega, by omega, fun j hN i hi => ⟨(hap j hN i hi).1, fun hc => hbG ?_⟩⟩, h7.symm, fun j hv hp hN => (h11 j hv hp hN).2,
      .inr ⟨i, ab, ss, rfl, rfl, rfl, h1, h2, h4, by rw [h7]; exact h5, fun j hp => (h11 j (by omega) hp (by omega)).1, h9, h10, fun i hi => ?_⟩⟩
    · rw [← h9, ← hc]
      exact List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hi⟩
    · rw [← h9] at hi
      obtain ⟨N, hN, hi⟩ := List.mem_flatten.mp hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hN
      exact (hap j hj i hi).2

/-- `priv` just made. -/
theorem Scan.begin (h : Newborn init wd K m b c ip gp v) (hL : Lent K m b ps Ns) (hl : l.length = ps.length)
    (hT : ∀ (j : Nat) (hv : j < l.length) (hp : j < ps.length) (hN : j < Ns.length), Tree wd K d m ps[j] l[j] Ns[j]) :
    Scan wd K d m b m.blocks.size (headCells ip gp) ps Ns c 0 0 .null #[] l
      { m with blocks := m.blocks.push { data := Array.replicate 32 (.byte 0), align := 16, kind := .talloc, parent := some b } } := by
  have hS := (h.begin (.nil m) rfl).heap_push rfl (p := b) .root (objS_zeroed_concat (p := b)) rfl rfl rfl
  refine ⟨hS, fun i blk hi hb hv => .inl ?_, .inl ⟨rfl, rfl, rfl⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _), hl, Nat.zero_le _, fun j hv hp hN => ?_⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · exact trees_moved hL (Nat.le_refl _) (moved_push (A := [b]) (q := b) List.mem_cons_self hL.struct.2 rfl rfl Nowhere) (fun i hi => .inl (List.mem_singleton.mp hi)) (hT j hv hp hN)

/-- A pointer member of the struct written. -/
theorem Scan.ptr (h : Scan wd K d m b q (headCells ip gp) ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (j' o : Nat) (c' : CStream) {f y : Ptr}
    (hf : CVal.decode (CVal.encode f) = .ok f) (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o f) = streamCells c' ++ headCells ip gp)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 8 = true) (h1 : o + 8 ≤ 224 ∧ o % 8 = 0) :
    ∃ M', (Mem.store (.obj b (o : Int)) f).run M = .ok ((), M') ∧ Scan wd K d m b q (headCells ip gp) ps Ns c' k sz ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.stream_ptr rfl (j := 0) (j' := j') (c' := c') rfl o hf hc hc' ha h1
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.wrote hL (.inl rfl) hS h.bare0 h.room h.le h.held⟩

/-! ## The array's new size -/

theorem array_ptrs (n : Nat) (h : n < 2 ^ 21) (m : Mem) :
    (Talloc.ta_calc_array_size 8 ((UInt.ofNat 64 n + 1) * 2)).run m = .ok ((8 : U64) * ((UInt.ofNat 64 n + 1) * 2), m) := by
  unfold Talloc.ta_calc_array_size
  have h8 : (8 : U64).toNat = 8 := rfl
  simp only [h8, Tree.prealloc_size n h]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem array_ptrs_size (n : Nat) (h : n < 2 ^ 21) : ((8 : U64) * ((UInt.ofNat 64 n + 1) * 2)).toNat = 16 * (n + 1) := by
  show (BitVec.ofNat 64 8 * ((BitVec.ofNat 64 n + BitVec.ofNat 64 1) * BitVec.ofNat 64 2)).toNat = _
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The test of `MP_TARRAY_GROW`. -/
theorem array_full (n x : Nat) (h : n < 2 ^ 31) (hx : x < 2 ^ 31) (r : Mem) :
    (liftM (UInt.div (UInt.ofNat 64 x) (8 : U64)) : Achates.M U64).run r = .ok (UInt.ofNat 64 (x / 8), r) ∧
      (UInt.ofNat 64 n ≥ UInt.ofNat 64 (x / 8) ↔ x / 8 ≤ n) := by
  constructor
  · unfold UInt.div
    have h8 : (8 : U64).toNat = 8 := rfl
    rw [ite_eq_right (by rw [h8]; decide), h8, Tree.toNat_ofNat64, Nat.mod_eq_of_lt (by omega)]
    rfl
  · show (UInt.ofNat 64 (x / 8)).toNat ≤ (UInt.ofNat 64 n).toNat ↔ _
    rw [Tree.toNat_ofNat64, Tree.toNat_ofNat64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## The numbers of a round -/

theorem imI32_nat {x : Aeneas.Std.I32} {n : Nat} (h : x.val = (n : Int)) : imI32 x = SInt.ofInt 32 (n : Int) := by
  show (⟨x.bv⟩ : I32) = ⟨BitVec.ofInt 32 (n : Int)⟩
  rw [← h]
  congr 1
  exact (BitVec.ofInt_toInt).symm

theorem num_nat {s : Aeneas.Std.Slice stream_h.Stream} {n : Nat} (h : s.val.length = n) (hn : n < 2 ^ 31) :
    (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s) : Aeneas.Std.I32).val = (n : Int) := by
  have h1 : (Aeneas.Std.Slice.len s).val = n := by rw [Aeneas.Std.Slice.len_val]; exact h
  rw [hcast_small (by omega), h1]

/-- The C side's test for an empty list. -/
theorem len_zero {n : Nat} (hn : n < 2 ^ 31) : ((!(SInt.ofInt 32 (n : Int) : I32) != 0) = true) ↔ n = 0 := by
  have h := Tree.toInt_ofInt32 n hn
  constructor
  · intro hc
    have : (SInt.ofInt 32 (n : Int) : I32) = 0 := by simpa using hc
    rw [this] at h
    have : (0 : Int) = n := h
    omega
  · rintro rfl; decide

theorem i32_pred {a : Aeneas.Std.I32} (h : 0 < a.val) : ∃ c : Aeneas.Std.I32, (a - 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok c ∧ c.val = a.val - 1 := by
  have hhi : a.val < 2 ^ 31 := by have := BitVec.toInt_lt (x := a.bv); simpa using this
  have h1 : (1#i32 : Aeneas.Std.I32).val = 1 := rfl
  have hr : -2 ^ 31 ≤ a.val - 1 ∧ a.val - 1 < 2 ^ 31 := by omega
  refine ⟨⟨BitVec.ofInt 32 (a.val - 1)⟩, r_itryMk_ok (sty := .I32) (a.val - 1) hr, ?_⟩
  change (BitVec.ofInt 32 (a.val - 1)).toInt = _
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  omega

theorem zero64 : (SInt.toS 64 (0 : I32)).toInt = 0 := by decide

theorem size_neg (x : I64) : x < SInt.toS 64 (0 : I32) ↔ i64 x < 0#i64 := by
  show x.toInt < (SInt.toS 64 (0 : I32)).toInt ↔ x.toInt < 0
  rw [zero64]

theorem size_pos (x : I64) : x ≥ SInt.toS 64 (0 : I32) ↔ i64 x ≥ 0#i64 := by
  show (SInt.toS 64 (0 : I32)).toInt ≤ x.toInt ↔ 0 ≤ x.toInt
  rw [zero64]

/-- The test before the message about a stream of no known size. -/
theorem warn_iff {n la : Aeneas.Std.I32} {x : I64} :
    (imI32 n != imI32 la && decide (x < SInt.toS 64 (0 : I32))) = true ↔ (n != la) = true ∧ i64 x < 0#i64 := by
  rw [Bool.and_eq_true, decide_eq_true_iff, size_neg, bne_iff_ne, bne_iff_ne]
  refine and_congr_left fun _ => not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  exact congrArg i32 h

theorem next_nat {q : I32} {n : Nat} (h : SInt.toInt q = ((n : Nat) : Int)) : q = SInt.ofInt 32 ((n : Nat) : Int) := by
  obtain ⟨b⟩ := q
  have h' : b.toInt = ((n : Nat) : Int) := h
  show (⟨b⟩ : I32) = ⟨BitVec.ofInt 32 (n : Int)⟩
  rw [← h', BitVec.ofInt_toInt]

/-- An operation of several steps, by what the rest needs of it. -/
theorem Sim.within {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ} {c : Nat → Achates.M β}
    {k : Nat → β → Achates.M α} (h : ∀ Q : β → Mem → Aeneas.Std.Result γ → Prop,
      (∀ a m' r', Equiv.Sim P (fun f => k f a) m' r' → Q a m' r') → Equiv.Sim Q c m r) : Equiv.Sim P (fun f => c f >>= k f) m r :=
  Equiv.Sim.cut (h _ fun _ _ _ h => h) fun _ _ h => h

/-- A member at the start of an object. -/
theorem load_zero {α : Type} [CVal α] {x : α} {p : Ptr} (h : FieldIs M p 0 α x) : (Mem.load α p).run M = .ok (x, M) := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨rfl, -⟩ := add_zero_run h1
  exact h2

/-- The one argument of the two messages about a stream. -/
theorem sub_args {n : Aeneas.Std.I32} : Host.ArgsAre M [VArg.sint "int" (imI32 n)] (subArgs n).val := by
  have e : (subArgs n).val = [rmpv_misc.cprintf.CArg.Int n] := by unfold subArgs; simp
  rw [e]
  exact ⟨⟨rfl, rfl⟩, trivial⟩

/-- `seekable` of the struct. -/
theorem Scan.seekable {y : UInt8} {o : I32} {o' : Aeneas.Std.I32} {sk : Bool} (h : Scan wd K d m b q (headCells ip gp) ps Ns (concatC c q y o) k sz ap dt l M)
    (hy : FlagsAre y (flags0 (concatV v sk o'))) : (Mem.loadBits (.obj b ((144 : Nat) : Int)) 1 1).run M = .ok (sk.toNat, M) := by
  obtain ⟨blk, hb, ho⟩ := h.st.world.ent (j := 0) rfl
  obtain ⟨p, h1, h2⟩ := (objS.bits_iff hb ho (j := 18) (o := 144) (y := y) rfl (by decide) (s := 1) (k := sk.toNat) (by decide)).mpr (hy 1 sk rfl)
  rw [ho.add hb (by decide) (by decide)] at h1
  cases h1
  exact h2

end
end Equiv.StreamGen
