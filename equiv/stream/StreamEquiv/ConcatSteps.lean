import StreamEquiv.Wrapped
import StreamEquiv.TreeWhole
import Equiv.SimParts

/-!
# The open that gathers the streams it was given

`open2` of `stream_concat.c` makes no stream. It copies the pointers of the
caller's list, one a round, into an array under its own `priv`, which
`talloc_realloc_size` moves when it is full. `Scan` is the memory at the start
of a round: the struct, `priv`, the array with its first `k` pointers, and the
given streams, which are the caller's blocks and stay where they are. No other
allocation the function made is live, so the array has no child when it moves.
-/

set_option maxRecDepth 8192

namespace Equiv
open Achates

section
variable {m M M' : Mem} {n b q a : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot} {dt : Array MByte} {blk : Block}

/-- With no child of `a`, the move is a new allocation and the end of the old one. -/
theorem regrown_leaf (ha : M.blocks[a]? = some blk) (hq : blk.parent ≠ some a) (z : Nat)
    (hk : ∀ (k : Nat) (x : Block), M.blocks[k]? = some x → x.live = true → x.parent ≠ some a) :
    regrown M.blocks a blk z = (M.blocks.modify a kill).push (moved blk z) := by
  have halt := (Array.getElem?_eq_some_iff.mp ha).1
  refine Array.ext_getElem? fun i => ?_
  rw [regrown_getElem?, Array.getElem?_push, Array.size_modify, Array.getElem?_modify]
  by_cases h1 : i = M.blocks.size
  · rw [ite_eq_left h1, ite_eq_left h1, reparent_ne (blk := moved blk z) fun _ => hq]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : a = i
    · rw [ite_eq_left h2, ite_eq_left h2]
      cases hx : M.blocks[i]? with
      | none => rfl
      | some x => simp only [Option.map_some, reparent_ne (hk i x hx)]
    · rw [ite_eq_right h2, ite_eq_right h2]
      cases hx : M.blocks[i]? with
      | none => rfl
      | some x => simp only [Option.map_some, reparent_ne (hk i x hx)]

/-- `talloc_realloc_size` of the last allocation the proof knows, one with no
child, to another size. -/
theorem St.heap_regrow (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n) {j : Nat}
    (hj : E[j]? = some (a, ChildOf q dt)) (hab : a ≠ b) (hao : a ∉ R.own) (hqa : q ≠ a)
    (hk : ∀ (k : Nat) (x : Block), M.blocks[k]? = some x → x.live = true → x.parent ≠ some a)
    (hq : ∀ M' : Mem, Heap m n b R (E.take j) M' → InTree M' b q)
    {ctx : Ptr} {size : U64} (h0 : size.toNat ≠ 0) (h1 : size.toNat ≠ dt.size) (h2 : size.toNat < Mem.allocLimit) :
    ∃ M', (Talloc.ta_xrealloc_size ctx (.obj a 0) size).run M = .ok (.obj M.blocks.size 0, M') ∧
      M'.blocks = (M.blocks.modify a kill).push (moved (blockOf M a) size.toNat) ∧
      St (Heap m n b R (E.take j ++ [(M.blocks.size, ChildOf q (moved (blockOf M a) size.toNat).data)])) m.blocks.size fr M' ∧
      (blockOf M a).data = dt := by
  obtain ⟨blk, hb, hc⟩ := hS.world.ent hj
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := id hc
  have hbo : blockOf M a = blk := blockOf_eq hb
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hleaf : TaLeaf M a := by
    refine ⟨by rw [hbo]; exact c4, by rw [hbo]; exact c6, fun k hk' hl _ q' hq' => ⟨hS.world.parents k hk' hl q' hq', fun he => ?_⟩⟩
    exact hk k _ (Array.getElem?_eq_getElem hk') hl (by rw [hq', he])
  obtain ⟨M1, e1, -, -, hS1⟩ := hS.heap_free hn hj hab hao (fun x hx => ⟨hx.1, hx.2.2.2.1, hx.2.2.2.2.2.1⟩) hk
  rw [run_ta_free_leaf hleaf hlt (by rw [(Array.getElem?_eq_some_iff.mp hb).2]; exact c1)] at e1
  cases e1
  have hp := hS1.heap_push hn (p := q) (hq _ hS1.world) (x := moved blk size.toNat) (s := ChildOf q (moved blk size.toNat).data)
    ⟨rfl, rfl, rfl, rfl, c5, c6, rfl⟩ rfl c6 c5
  simp only [Array.size_modify] at hp
  rw [hbo]
  refine ⟨_, run_ta_realloc_obj hb c1 c4 size h0 h2 (by rw [c7]; exact Ne.symm h1), ?_, ?_, c7⟩
  · exact regrown_leaf hb (by rw [c5]; simpa using hqa) _ hk
  · rw [regrown_leaf hb (by rw [c5]; simpa using hqa) _ hk]
    exact hp

end

namespace StreamGen
open rmpv_stream

/-- The members of `struct priv` of `stream_concat.c`: the array, its length, and the size of the whole. -/
def concatP (ap : Ptr) (k : I32) (sz : I64) : List Cell := [valC 0 ap, valC 8 k, valC 16 sz, valC 24 (0 : I32)]

theorem objS_zeroed_concat {p : Nat} : objS (some p) 32 (concatP .null 0 0)
    { data := Array.replicate 32 (.byte 0), align := 16, kind := .talloc, parent := some p } := by
  refine ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [concatP, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> rfl

/-- The array, where there is one yet. -/
def arrE (q : Nat) (dt : Array MByte) : Ptr → List (Nat × Slot)
  | .obj a _ => [(a, ChildOf q dt)]
  | _ => []

/-- What the function knows of its allocations. -/
def scanE (b q : Nat) (hc : List Cell) (c : CStream) (cp : Ptr) (k : I32) (sz : I64) (ap : Ptr) (dt : Array MByte) : List (Nat × Slot) :=
  (b, streamS c hc) :: (q, objS (some b) 32 (concatP cp k sz)) :: arrE q dt ap

/-- What stays true of the given streams' blocks: `ps` point to them, `Ns` are the blocks of each. -/
structure Lent (K : Nat → Prop) (m : Mem) (b : Nat) (ps : List Ptr) (Ns : List (List Nat)) : Prop where
  struct : ¬ K b ∧ b < m.blocks.size
  kept : ∀ i, K i → i < m.blocks.size
  len : Ns.length = ps.length
  small : ps.length < 2 ^ 20
  apart : ∀ (j : Nat) (hN : j < Ns.length), ∀ i ∈ Ns[j], i < m.blocks.size ∧ i ≠ b

/-- The memory of `open2` of `stream_concat.c` with the first `k` pointers copied, and the port's list `l`. -/
structure Scan (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (b q : Nat) (hc : List Cell) (ps : List Ptr) (Ns : List (List Nat))
    (c : CStream) (k : Nat) (sz : I64) (ap : Ptr) (dt : Array MByte) (l : List stream_h.Stream) (M : Mem) : Prop where
  st : St (Heap m 0 b (openRim b) (scanE b q hc c ap (SInt.ofInt 32 k) sz ap dt)) m.blocks.size [] M
  sole : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk → blk.live = true → i = q ∨ parentOf ap = some i
  array : (ap = .null ∧ dt = #[] ∧ k = 0) ∨ ∃ a, ap = .obj a 0
  room : 8 * k ≤ dt.size ∧ dt.size ≤ 2 ^ 25
  held : ∀ (j : Nat) (hp : j < ps.length), j < k → CVal.decode (dt.extract (8 * j) (8 * j + 8)) = .ok ps[j]
  len : l.length = ps.length
  le : k ≤ ps.length
  trees : ∀ (j : Nat) (hv : j < l.length) (hp : j < ps.length) (hN : j < Ns.length), Tree wd K d M ps[j] l[j] Ns[j]

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {b q d k : Nat} {hc : List Cell} {ps : List Ptr} {Ns : List (List Nat)}
  {c c' : CStream} {sz sz' : I64} {ap cp : Ptr} {dt dt' : Array MByte} {l : List stream_h.Stream} {ip gp : Ptr} {v v' : stream_h.Stream}

theorem Scan.q_new (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) : m.blocks.size ≤ q ∧ q ≠ b := by
  have h1 := h.st.world.ent_ne (j := 0) (j' := 1) rfl rfl (by decide)
  have h2 := (h.st.world.ent_at (j := 1) rfl).1
  exact ⟨by simpa using h2.resolve_left fun hc => h1 (List.mem_singleton.mp hc), h1⟩

/-- The array's block, once there is one. -/
theorem Scan.arr_new {a : Nat} (h : Scan wd K d m b q hc ps Ns c k sz (.obj a 0) dt l M) : m.blocks.size ≤ a ∧ a ≠ b ∧ a ≠ q := by
  have h1 := h.st.world.ent_ne (j := 0) (j' := 2) rfl rfl (by decide)
  have h2 := h.st.world.ent_ne (j := 1) (j' := 2) rfl rfl (by decide)
  have h3 := (h.st.world.ent_at (j := 2) rfl).1
  exact ⟨by simpa using h3.resolve_left fun hc => h1 (List.mem_singleton.mp hc), h1, h2⟩

/-- The given streams after a step that wrote none of their blocks. -/
theorem trees_moved {A A' : List Nat} (hL : Lent K m b ps Ns) (hsz : m.blocks.size ≤ M.blocks.size) (hm : Moved M M' A A' Nowhere)
    (hA : ∀ i ∈ A, i = b ∨ m.blocks.size ≤ i) {p : Ptr} {j : Nat} {hN : j < Ns.length} (hT : Tree wd K d M p v Ns[j]) :
    Tree wd K d M' p v Ns[j] := by
  refine hT.moved hm (fun i hi => ⟨Nat.lt_of_lt_of_le (hL.kept i hi) hsz, fun hc => ?_, fun _ h => h⟩) fun i hi => ⟨fun hc => ?_, fun _ h => h⟩
  · rcases hA i hc with rfl | hc
    · exact hL.struct.1 hi
    · have := hL.kept i hi; omega
  · have := hL.apart j hN i hi
    rcases hA i hc with rfl | hc
    · exact this.2 rfl
    · omega

/-- A store to the struct, to `priv` or to the array. -/
theorem Scan.wrote (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) {x : Nat} {o : Int} {bs : Array MByte}
    {k' : Nat} (hx : x = b ∨ m.blocks.size ≤ x) (hS : St (Heap m 0 b (openRim b) (scanE b q hc c' ap (SInt.ofInt 32 k') sz' ap dt')) m.blocks.size [] (wr M x o bs))
    (ha : ap = .null → dt' = #[] ∧ k' = 0) (hr : 8 * k' ≤ dt'.size ∧ dt'.size ≤ 2 ^ 25) (hk : k' ≤ ps.length)
    (hh : ∀ (j : Nat) (hp : j < ps.length), j < k' → CVal.decode (dt'.extract (8 * j) (8 * j + 8)) = .ok ps[j]) :
    Scan wd K d m b q hc ps Ns c' k' sz' ap dt' l (wr M x o bs) := by
  refine ⟨hS, fun i blk hi hb hl => ?_, ?_, hr, hh, h.len, hk, fun j hv hp hN => ?_⟩
  · rw [wr_getElem?] at hb
    split at hb
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact h.sole i y hi hy hl
    · exact h.sole i blk hi hb hl
  · rcases h.array with ⟨h1, -, -⟩ | h1
    · exact .inl ⟨h1, ha h1⟩
    · exact .inr h1
  · exact trees_moved hL h.st.world.size (moved_wr (A := [x]) List.mem_cons_self o bs Nowhere) (by simpa using hx) (h.trees j hv hp hN)

/-- A call that changed no block. The port may have another value of a stream after it. -/
theorem Scan.still {l' : List stream_h.Stream} (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hU : Unchanged M M') (hl' : l'.length = l.length)
    (hT : ∀ (j : Nat) (hv : j < l'.length) (hp : j < ps.length) (hN : j < Ns.length), Tree wd K d M' ps[j] l'[j] Ns[j]) :
    Scan wd K d m b q hc ps Ns c k sz ap dt l' M' := by
  refine ⟨h.st.heap_grew rfl (.unchanged hU), fun j blk hi hb hl => ?_, h.array, h.room, h.held, hl'.trans h.len, h.le, hT⟩
  obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  by_cases hM : j < M.blocks.size
  · have := (hU.2.1 j hM).symm.trans hb
    exact h.sole j _ hi ((Array.getElem?_eq_getElem hM).trans this) hl
  · rw [hU.2.2 j h1 (Nat.le_of_not_lt hM)] at hl; cases hl

theorem Scan.quiet (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (hU : Unchanged M M') :
    Scan wd K d m b q hc ps Ns c k sz ap dt l M' :=
  h.still hU rfl fun j hv hp hN => trees_moved hL h.st.world.size (moved_unchanged hU [] Nowhere) (by simp) (h.trees j hv hp hN)

/-- A call about the stream `i`. -/
theorem Scan.asked (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (hU : Unchanged M M') {i : Nat}
    (hT : ∀ (hp : i < ps.length) (hN : i < Ns.length), Tree wd K d M' ps[i] v' Ns[i]) :
    Scan wd K d m b q hc ps Ns c k sz ap dt (l.set i v') M' := by
  refine h.still hU (List.length_set ..) fun j hv hp hN => ?_
  rw [List.length_set] at hv
  rw [List.getElem_set]
  split
  · subst i; exact hT hp hN
  · exact trees_moved hL h.st.world.size (moved_unchanged hU [] Nowhere) (by simp) (h.trees j hv hp hN)

/-! ### Members written -/

theorem Scan.bit (h : Scan wd K d m b q (headCells ip gp) ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) {s1 v1 : Nat} (hs : s1 < 8) :
    ∃ M', (Mem.storeBits (.obj b ((144 : Nat) : Int)) s1 1 v1).run M = .ok (v1 % 2 ^ 1, M') ∧
      Scan wd K d m b q (headCells ip gp) ps Ns { c with bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat s1 1 v1) } k sz ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.stream_bit rfl (j := 0) (j' := 18) (c' := { c with bits0 := UInt8.ofNat (setBitsNat c.bits0.toNat s1 1 v1) }) rfl 144 (y := c.bits0) rfl (s := s1) (v := v1)
    hs rfl rfl (by decide)
  obtain ⟨bs, rfl⟩ := storeBits_wr h.st (j := 0) rfl (j' := 18) (y := c.bits0) rfl hs e
  exact ⟨_, e, h.wrote hL (.inl rfl) hS (fun ha => by rcases h.array with ⟨-, h1⟩ | ⟨a, h1⟩; exacts [h1, by rw [h1] at ha; cases ha]) h.room h.le h.held⟩

theorem Scan.bare0 (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (ha : ap = .null) : dt = #[] ∧ k = 0 := by
  rcases h.array with ⟨-, h1⟩ | ⟨a, h1⟩
  · exact h1
  · rw [h1] at ha; cases ha

theorem Scan.seek (h : Scan wd K d m b q (headCells ip gp) ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) {f : Ptr} (hf : CVal.decode (CVal.encode f) = .ok f) :
    ∃ M', (Mem.store (.obj b ((24 : Nat) : Int)) f).run M = .ok ((), M') ∧
      Scan wd K d m b q (headCells ip gp) ps Ns { c with seek := f } k sz ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.stream_ptr rfl (j := 0) (j' := 2) (c' := { c with seek := f }) rfl 24 hf rfl rfl rfl (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.wrote hL (.inl rfl) hS h.bare0 h.room h.le h.held⟩

theorem Scan.origin (h : Scan wd K d m b q (headCells ip gp) ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (x : Aeneas.Std.I32) :
    ∃ M', (Mem.store (.obj b ((72 : Nat) : Int)) (imI32 x)).run M = .ok ((), M') ∧
      Scan wd K d m b q (headCells ip gp) ps Ns { c with origin := imI32 x } k sz ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.obj_store (α := I32) rfl (j := 0) rfl (j' := 9) rfl (o := 72) (x := imI32 x) rfl rfl rfl (Equiv.decode_encode_i32 _) rfl (by decide) (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.wrote hL (.inl rfl) hS h.bare0 h.room h.le h.held⟩

theorem Scan.total (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (x : I64) :
    ∃ M', (Mem.store (.obj q ((16 : Nat) : Int)) x).run M = .ok ((), M') ∧ Scan wd K d m b q hc ps Ns c k x ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.obj_store (α := I64) rfl (j := 1) rfl (j' := 2) rfl (o := 16) (x := x) rfl rfl (CStr.size_encode_sint x) (Equiv.Loop.decode_encode_sint (by decide) _) rfl (by decide) (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  exact ⟨_, e, h.wrote hL (.inr h.q_new.1) hS h.bare0 h.room h.le h.held⟩

/-- One pointer more is in the array. -/
theorem Scan.count (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (hk : k < ps.length) (hr : 8 * (k + 1) ≤ dt.size)
    (hp : CVal.decode (dt.extract (8 * k) (8 * k + 8)) = .ok ps[k]) :
    ∃ M', (Mem.store (.obj q ((8 : Nat) : Int)) (SInt.ofInt 32 ((k + 1 : Nat) : Int) : I32)).run M = .ok ((), M') ∧
      Scan wd K d m b q hc ps Ns c (k + 1) sz ap dt l M' := by
  obtain ⟨M', e, hS⟩ := h.st.obj_store (α := I32) rfl (j := 1) rfl (j' := 1) rfl (o := 8) (x := SInt.ofInt 32 ((k + 1 : Nat) : Int)) rfl rfl (CStr.size_encode_sint _) (Equiv.Loop.decode_encode_sint (by decide) _) rfl (by decide) (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e
  refine ⟨_, e, h.wrote hL (.inr h.q_new.1) (k' := k + 1) hS (fun ha => ?_) ⟨hr, h.room.2⟩ hk fun j hj hlt => ?_⟩
  · have := (h.bare0 ha).1
    subst this
    simp at hr
  · rcases Nat.lt_or_ge j k with h1 | h1
    · exact h.held j hj h1
    · obtain rfl : j = k := by omega
      exact hp

/-- The next pointer stored. -/
theorem Scan.put (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (hr : 8 * (k + 1) ≤ dt.size)
    {p : Ptr} (hp : CVal.decode (CVal.encode p) = .ok p) :
    ∃ a M' dt', ap = .obj a 0 ∧ (Ptr.add ap 8 ((k : Nat) : Int)).run M = .ok (.obj a ((k : Nat) * 8 : Int), M) ∧
      (Mem.store (.obj a ((k : Nat) * 8 : Int)) p).run M = .ok ((), M') ∧
      Scan wd K d m b q hc ps Ns c k sz ap dt' l M' ∧ dt'.size = dt.size ∧ CVal.decode (dt'.extract (8 * k) (8 * k + 8)) = .ok p := by
  have hsz := CStr.size_encode_ptr p
  rcases h.array with ⟨-, h1, -⟩ | ⟨a, rfl⟩
  · subst h1; simp at hr
  obtain ⟨blk, hb, c1, c2, c3, c4, c5, c6, c7⟩ := h.st.world.ent (j := 2) (s := ChildOf q dt) rfl
  subst c7
  have hacc : AccessOk M a ((k : Nat) * 8 : Int) (CVal.encode p).size (CVal.align Ptr) true := by
    unfold AccessOk
    rw [hb, hsz]
    exact ⟨c1, by omega, by omega, fun _ => c2, .inr ⟨by show ((k : Int) * 8).toNat % 8 = 0; omega, by rw [c3]; rfl⟩⟩
  have hrun : (Mem.store (.obj a ((k : Nat) * 8 : Int)) p).run M = .ok ((), wr M a ((k : Nat) * 8 : Int) (CVal.encode p)) := by
    rw [run_store_if _ _ _ _ rfl, ite_eq_left hacc]
  have hadd := s_add (m := M) (b := a) (off := 0) (es := 8) (i := (k : Int)) (by unfold AddOk; rw [hb]; exact ⟨c1, by omega, by omega⟩)
  rw [Int.zero_add] at hadd
  have htn : ((k : Nat) * 8 : Int).toNat = 8 * k := by omega
  have hget : ∀ x, (write blk.data (8 * k) (CVal.encode p))[x]? = if 8 * k ≤ x ∧ x < 8 * k + 8 then (CVal.encode p)[x - 8 * k]? else blk.data[x]? := fun x => by
    rw [Loop.write_get, hsz]
    simp only [show (8 * k ≤ x ∧ x < 8 * k + 8 ∧ x < blk.data.size) ↔ (8 * k ≤ x ∧ x < 8 * k + 8) by omega]
  have hS : St (Heap m 0 b (openRim b) (scanE b q hc c (.obj a 0) (SInt.ofInt 32 k) sz (.obj a 0) (write blk.data (8 * k) (CVal.encode p)))) m.blocks.size []
      (wr M a ((k : Nat) * 8 : Int) (CVal.encode p)) := by
    have := h.st.heap_put rfl (j := 2) (s := ChildOf q blk.data) (s' := ChildOf q (write blk.data (8 * k) (CVal.encode p))) rfl (d := fun x => write x.data (8 * k) (CVal.encode p))
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, by show write x.data _ _ = _; rw [hx.2.2.2.2.2.2]⟩
    rw [wr, ite_eq_left (by omega), htn]
    exact this
  refine ⟨a, _, write blk.data (8 * k) (CVal.encode p), rfl, hadd, hrun, h.wrote hL (.inr h.arr_new.1) hS nofun ⟨by rw [Loop.size_write]; exact h.room.1, by rw [Loop.size_write]; exact h.room.2⟩ h.le fun j hj hlt => ?_, Loop.size_write _ _ _, ?_⟩
  · rw [← h.held j hj hlt]
    congr 1
    refine Array.ext_getElem? fun x => ?_
    simp only [Array.getElem?_extract, Loop.size_write]
    split
    · rw [hget, ite_eq_right (by omega)]
    · rfl
  · rw [← hp]
    congr 1
    refine Array.ext_getElem? fun x => ?_
    simp only [Array.getElem?_extract, Loop.size_write]
    split
    · rw [hget, ite_eq_left (by omega), show 8 * k + x - 8 * k = x by omega]
    · rw [Array.getElem?_eq_none (by omega)]

/-! ### The array moved -/

theorem Scan.parents (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hm : ParentsIn m) (hb0 : ∃ blk, m.blocks[b]? = some blk ∧ blk.parent = none)
    {a : Nat} (ha : ap = .obj a 0) : ∀ (i : Nat) (x : Block), M.blocks[i]? = some x → x.live = true → x.parent ≠ some a := by
  subst ha
  have hn := h.arr_new
  have hq := h.q_new
  intro i x hx hl hp
  by_cases hi : i < m.blocks.size
  · by_cases hib : i = b
    · subst hib
      obtain ⟨y, hy, ho⟩ := h.st.world.ent (j := 0) rfl
      cases hx.symm.trans hy
      rw [ho.2.2.2.2.2.2.1] at hp; cases hp
    · have := h.st.world.old i hi (by simpa using hib)
      rw [hx, Array.getElem?_eq_getElem hi] at this
      cases this
      have := hm i hi hl a hp
      omega
  · rcases h.sole i x (by omega) hx hl with rfl | h1
    · obtain ⟨y, hy, ho⟩ := h.st.world.ent (j := 1) rfl
      cases hx.symm.trans hy
      rw [ho.2.2.2.2.2.2.1] at hp; cases hp
      exact hn.2.1 rfl
    · cases h1
      obtain ⟨y, hy, ho⟩ := h.st.world.ent (j := 2) (s := ChildOf q dt) rfl
      cases hx.symm.trans hy
      rw [ho.2.2.2.2.1] at hp; cases hp
      exact hn.2.2 rfl

/-- `priv` is under the struct. -/
theorem priv_under {R : Rim} {s : Slot} {cs : List Cell} {z : Nat} {E : List (Nat × Slot)} (h : Heap m 0 b R ((b, s) :: (q, objS (some b) z cs) :: E) M) : InTree M b q := by
  obtain ⟨y, hy, ho⟩ := h.ent (j := 1) rfl
  exact .child hy ho.1 ho.2.2.2.2.1 ho.2.2.2.2.2.2.1 .root

/-- The size of the array, by `talloc_get_size`. -/
theorem Scan.size (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) : (Talloc.ta_get_size ap).run M = .ok (UInt.ofNat 64 dt.size, M) := by
  rcases h.array with ⟨rfl, rfl, -⟩ | ⟨a, rfl⟩
  · rfl
  · obtain ⟨blk, hb, c1, c2, c3, c4, c5, c6, c7⟩ := h.st.world.ent (j := 2) (s := ChildOf q dt) rfl
    rw [run_ta_get_size_obj hb c1 c4, c7]

/-- The full array made larger, and the pointer to it stored. -/
theorem Scan.grow (h : Scan wd K d m b q hc ps Ns c k sz ap dt l M) (hL : Lent K m b ps Ns) (hm : ParentsIn m) (hb0 : ∃ blk, m.blocks[b]? = some blk ∧ blk.parent = none)
    {size : U64} (h1 : dt.size < size.toNat) (h2 : size.toNat ≤ 2 ^ 25) :
    ∃ q' M1 M2 dt', (Talloc.ta_xrealloc_size (.obj q 0) ap size).run M = .ok (q', M1) ∧ (∀ loc, (Talloc.ta_dbg_set_loc q' loc).run M1 = .ok (q', M1)) ∧
      (Mem.store (.obj q 0) q').run M1 = .ok ((), M2) ∧ Scan wd K d m b q hc ps Ns c k sz q' dt' l M2 ∧ dt'.size = size.toNat := by
  have hlim : size.toNat < Mem.allocLimit := Nat.lt_of_le_of_lt h2 (by decide)
  have hq := h.q_new
  have hsz : m.blocks.size ≤ M.blocks.size := h.st.world.size
  obtain ⟨qb, hqb, hqo⟩ := h.st.world.ent (j := 1) rfl
  have hqM := (Array.getElem?_eq_some_iff.mp hqb).1
  -- the move, with the old pointer still in `priv`
  obtain ⟨M1, dt', e1, hloc, hS1, hd', hsame, honly, A, A', hmv, hA⟩ : ∃ M1 dt', (Talloc.ta_xrealloc_size (.obj q 0) ap size).run M = .ok (.obj M.blocks.size 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
      St (Heap m 0 b (openRim b) (scanE b q hc c ap (SInt.ofInt 32 k) sz (.obj M.blocks.size 0) dt')) m.blocks.size [] M1 ∧ dt'.size = size.toNat ∧
      (∀ j, j < dt.size → dt'[j]? = dt[j]?) ∧
      (∀ (i : Nat) (x : Block), m.blocks.size ≤ i → M1.blocks[i]? = some x → x.live = true → i = q ∨ i = M.blocks.size) ∧
      ∃ A A', Moved M M1 A A' Nowhere ∧ ∀ i ∈ A, i = b ∨ m.blocks.size ≤ i := by
    rcases h.array with ⟨rfl, rfl, -⟩ | ⟨a, rfl⟩
    · refine ⟨_, _, run_ta_realloc_null (.inr ⟨q, qb, rfl, hqb, hqo.1, hqo.2.2.2.2.1⟩) size (by simpa using Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h1)) hlim, fun loc =>
        run_ta_dbg_set_loc (.inr ⟨_, _, rfl, Array.getElem?_push_size, rfl, rfl⟩) loc,
        h.st.heap_push rfl (p := q) (priv_under h.st.world) (s := ChildOf q (Array.replicate size.toNat .undef)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl,
        Array.size_replicate, fun j hj => absurd hj (Nat.not_lt_zero _), fun i x hi hx hl => ?_, [q], _, moved_push (A := [q]) (q := q) List.mem_cons_self hqM rfl rfl Nowhere, fun i hi => .inr (by rw [List.mem_singleton.mp hi]; exact hq.1)⟩
      rw [Array.getElem?_push] at hx
      split at hx
      · exact .inr (by assumption)
      · exact .inl ((h.sole i x hi hx hl).resolve_right nofun)
    · have hn := h.arr_new
      have hkids := h.parents hm hb0 rfl
      obtain ⟨blk, hb, c1, c2, c3, c4, c5, c6, c7⟩ := h.st.world.ent (j := 2) (s := ChildOf q dt) rfl
      have hbM := (Array.getElem?_eq_some_iff.mp hb).1
      obtain ⟨M1, e1, hbl, hS1, hdt⟩ := h.st.heap_regrow rfl (j := 2) (a := a) (q := q) (dt := dt) rfl hn.2.1 (by simpa using hn.2.1) (Ne.symm hn.2.2) hkids
        (fun M' hW => priv_under hW) (ctx := .obj q 0) (by omega) (Nat.ne_of_gt h1) hlim
      have hbo : blockOf M a = blk := blockOf_eq hb
      rw [hbo] at hbl hS1 hdt
      have hnew : M1.blocks[M.blocks.size]? = some (moved blk size.toNat) := by
        rw [hbl, Array.getElem?_push, ite_eq_left (by simp)]
      have hold : ∀ i, i < M.blocks.size → i ≠ a → M1.blocks[i]? = M.blocks[i]? := fun i hi hia => by
        rw [hbl, Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify, ite_eq_right (Ne.symm hia)]
      have hdead : ∀ x, M1.blocks[a]? = some x → x.live = false := fun x hx => by
        rw [hbl, Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_modify, ite_eq_left rfl, hb] at hx
        cases hx; rfl
      refine ⟨M1, _, e1, fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc, hS1, moved_size _ _, fun j hj => ?_, fun i x hi hx hl => ?_,
        _, _, moved_grow (A := [a]) (ctx := .obj q 0) (x := moved blk size.toNat) (by rw [hbl]; simp) (fun i hi hia => hold i hi (by simpa using hia)) (fun i hi h' => ?_) (by simpa using hbM) hnew c5 c6
          (fun p hp => by cases hp; exact ⟨hqM, by simpa using Ne.symm hn.2.2⟩) (fun p hp i hi _ hpar => ?_) Nowhere, fun i hi => ?_⟩
      · show (write (Array.replicate size.toNat .undef) 0 (blk.data.extract 0 (min blk.data.size size.toNat)))[j]? = _
        rw [hdt] at *
        rw [Loop.write_get, ite_eq_left (by simp only [Array.size_extract, Array.size_replicate]; omega),
          Array.getElem?_extract, ite_eq_left (by omega)]
        simp
      · have hiM := (Array.getElem?_eq_some_iff.mp hx).1
        rw [hbl] at hiM
        simp only [Array.size_push, Array.size_modify] at hiM
        by_cases hin : i = M.blocks.size
        · exact .inr hin
        · by_cases hia : i = a
          · subst hia; rw [hdead x hx] at hl; cases hl
          · refine .inl ((h.sole i x hi ((hold i (by omega) hia).symm.trans hx) hl).resolve_right fun hc => hia ?_)
            cases hc; rfl
      · obtain rfl := List.mem_singleton.mp hi
        exact hdead _ (Array.getElem?_eq_getElem h')
      · obtain rfl := List.mem_singleton.mp hp
        by_contra hl
        exact hkids i _ (Array.getElem?_eq_getElem hi) (by simpa using hl) hpar
      · simp only [parentOf, Option.toList, List.mem_append, List.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact .inr hn.1
        · exact .inr hq.1
  obtain ⟨M2, e2, hS2⟩ := hS1.obj_store (α := Ptr) rfl (j := 1) rfl (j' := 0) rfl (o := 0) (x := Ptr.obj M.blocks.size 0) rfl rfl (CStr.size_encode_ptr _) (CStr.decode_encode_obj _ _) rfl (by decide) (by decide)
  obtain ⟨bs, rfl⟩ := store_wr rfl e2
  have hroom := h.room
  refine ⟨_, M1, _, dt', e1, hloc, e2, ⟨hS2, fun i blk hi hb hl => ?_, .inr ⟨_, rfl⟩, ⟨by omega, by omega⟩, fun j hj hlt => ?_, h.len, h.le, fun j hv hp hN => ?_⟩, hd'⟩
  · rw [wr_getElem?] at hb
    have : i = q ∨ i = M.blocks.size := by
      split at hb
      · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact honly i y hi hy hl
      · exact honly i blk hi hb hl
    exact this.imp_right fun h => by rw [h]; rfl
  · rw [← h.held j hj hlt]
    congr 1
    refine Array.ext_getElem? fun x => ?_
    simp only [Array.getElem?_extract]
    split
    · rw [ite_eq_left (by omega)]; exact hsame _ (by omega)
    · rw [ite_eq_right (by omega)]
  · exact trees_moved hL hS1.world.size (moved_wr (A := [q]) List.mem_cons_self _ bs Nowhere) (fun i hi => .inr (by rw [List.mem_singleton.mp hi]; exact hq.1))
      (trees_moved hL hsz hmv hA (h.trees j hv hp hN))

end
end StreamGen
end Equiv
