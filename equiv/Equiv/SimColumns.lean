import Equiv.SimKnown
import Equiv.Columns
import Equiv.CursorLoop
import Equiv.TreeBuild
import Equiv.InRange

/-!
# A line cut into columns

`parse_line (char **ptr, char *cols[7])` moves the cursor `*ptr` over a
line and stores where each column starts. The state of the function is that
of one that leaves its caller's memory as it is, over a memory `C` that is
the caller's but for the two regions the function writes (`Cut`). A store
through the caller's pointers moves `C` (`St.store_old`).
-/

namespace Equiv
open Achates

/-! ## A store into the caller's memory -/

section
variable {C M : Mem} {n k : Nat} {fr : List Slot}

/-- A store into a block of the caller's: the function's locals are as
they were, over the caller's memory after the store. -/
theorem St.store_old (hS : St (Still C n) k fr M) (hk : k = C.blocks.size)
    (hf : fr.length ≤ n) {b : Nat} {o : Int}
    {bs : Array MByte} (hb : b < C.blocks.size) :
    St (Still (wr C b o bs) n) k fr (wr M b o bs) := by
  have hw := hS.world
  have hz := hw.size
  have e : C.blocks[b]? = some C.blocks[b] := Array.getElem?_eq_getElem hb
  refine ⟨⟨by simpa using hz, fun i hi => ?_, fun i blk hi hg => ?_, hw.dead⟩, fun j s hj => ?_,
    fun M' j f hj h => ?_⟩
  · rw [wr_size] at hi
    rw [wr_getElem?, wr_getElem?, hw.old i hi]
  · rw [wr_size] at hi
    rw [wr_getElem?, if_neg (by omega)] at hg
    exact hw.past i blk hi hg
  · obtain ⟨blk, hg, hs⟩ := hS.slots j s hj
    refine ⟨blk, ?_, hs⟩
    rw [wr_getElem?, if_neg (by omega)]
    exact hg
  · have hn : j < n := Nat.lt_of_lt_of_le hj hf
    have h2 := h.modify hn f
    rw [wr_size, ← hk] at h2
    exact h2

/-- A member of the caller's, read inside the function. -/
theorem St.load_old {α : Type} [CVal α] (hS : St (Still C n) k fr M) {b : Nat} {o : Int} {x : α}
    (h : FieldIs C (.obj b o) 0 α x) : (Mem.load α (.obj b o)).run M = .ok (x, M) := by
  have hb := fieldIs_old h b o rfl
  exact (fieldIs_zero.mp (fieldIs_kept (fun b' o' he => by
    cases he
    exact hS.world.old b hb) h)).2

/-- `p[i]`'s address, for an array of the caller's. -/
theorem St.add_old (hS : St (Still C n) k fr M) {b : Nat} {o : Int} {N : Nat}
    (h : AccessOk C b o (8 * N) 8 true) {c : I32} {i : Nat} (hc : SInt.toInt c = (i : Int))
    (hi : i ≤ N) : (Ptr.add (.obj b o) 8 (SInt.toInt c)).run M =
      .ok (.obj b (o + ((8 * i : Nat) : Int)), M) := by
  have h1 : AddOk C b o 8 (i : Int) := by
    unfold AccessOk at h
    unfold AddOk
    split at h
    · obtain ⟨hl, h0, hn, -, -⟩ := h
      exact ⟨hl, by push_cast; omega, by push_cast at hn ⊢; omega⟩
    · exact h.elim
  rw [hc, s_add ((addOk_local (hS.world.old b (addOk_lt h1)) _ _ _).mpr h1)]
  have e : (i : Int) * ((8 : Nat) : Int) = ((8 * i : Nat) : Int) := by push_cast; omega
  rw [e]

end

theorem ApartAt.flip {p q : Ptr} {n i : Nat} (h : ApartAt p n q i) : ApartAt q i p n := by
  cases p <;> cases q <;> first | trivial | skip
  simp only [ApartAt] at h ⊢
  omega

/-! ## The line and its columns -/

/-- The caller's memory `C` while the function cuts the string `s` at `q`:
that of its call, `m`, but for the cursor at `p`, which stands at the byte
`a`, and the array `c` of `N` pointers, which holds what the port's array
`y` says of the array `x` it was given (`ColumnsAre`). -/
structure Cut (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Nat) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize) (C : Mem) (a : Nat)
    (y : List Aeneas.Std.Usize) : Prop where
  size : C.blocks.size = m.blocks.size
  rest : UnchangedIn m C [(.obj bp op, 8), (.obj bc oc, 8 * N)]
  str : IsCStr C (.obj b o) s
  place : FieldIs C (.obj bp op) 0 Ptr (.obj b (o + (a : Int)))
  room : AccessOk C bc oc (8 * N) 8 true
  cols : ColumnsAre m C (.obj bc oc) b o x y
  len : y.length = N
  apart : ApartAt (.obj bp op) 8 (.obj bc oc) (8 * N)
  away : ApartAt (.obj bc oc) (8 * N) (.obj b o) (s.val.length + 1)

section
variable {m C M : Mem} {bp bc b N n k a : Nat} {op oc o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
  {x y : List Aeneas.Std.Usize} {fr : List Slot}

theorem Cut.start (hs : IsCStr m (.obj b o) s) {p : Aeneas.Std.Usize}
    (hp : FieldIs m (.obj bp op) 0 Ptr (.obj b (o + (p.val : Int))))
    (hc : AccessOk m bc oc (8 * N) 8 true) (hx : x.length = N)
    (h1 : ApartAt (.obj bp op) 8 (.obj bc oc) (8 * N))
    (h2 : ApartAt (.obj bc oc) (8 * N) (.obj b o) (s.val.length + 1)) :
    Cut m bp op bc oc N b o s x m p.val x :=
  ⟨rfl, unchangedIn_refl _ _, hs, hp, hc, fun i u v hu hv =>
    .inr ⟨Option.some.inj (hv.symm.trans hu), fun _ h => h⟩, hx, h1, h2⟩

/-- `**ptr`, and any other byte of the string. -/
theorem Cut.load (h : Cut m bp op bc oc N b o s x C a y) (hS : St (Still C n) k fr M) {i : Nat}
    (hi : i ≤ s.val.length) : (Mem.load I8 (.obj b (o + (i : Int)))).run M =
      .ok (Loop.cI8 (Loop.cat s.val i), M) :=
  Loop.walk_load h.str hS.world.old i hi

/-- `*ptr + 1`. -/
theorem Cut.next (h : Cut m bp op bc oc N b o s x C a y) (hS : St (Still C n) k fr M) {i : Nat}
    (hi : i ≤ s.val.length) : (Ptr.add (.obj b (o + (i : Int))) 1 1).run M =
      .ok (.obj b (o + ((i + 1 : Nat) : Int)), M) := by
  obtain ⟨blk, hb, hl, h0, hz, -⟩ := Loop.region_blk h.str hS.world.old
  simp only [List.length_append, List.length_singleton] at hz
  rw [run_add hb hl (by push_cast; omega) (by push_cast at hz ⊢; omega)]
  have e : o + (i : Int) + 1 * ((1 : Nat) : Int) = o + ((i + 1 : Nat) : Int) := by push_cast; omega
  rw [e]

/-- `(*ptr) - 1`. -/
theorem Cut.back (h : Cut m bp op bc oc N b o s x C a y) (hS : St (Still C n) k fr M) {i : Nat}
    (hi : i ≤ s.val.length) : (Ptr.add (.obj b (o + ((i + 1 : Nat) : Int))) 1
      (SInt.toInt (SInt.ofInt 32 (-1)))).run M = .ok (.obj b (o + (i : Int)), M) := by
  obtain ⟨blk, hb, hl, h0, hz, -⟩ := Loop.region_blk h.str hS.world.old
  simp only [List.length_append, List.length_singleton] at hz
  rw [show SInt.toInt (SInt.ofInt 32 (-1)) = -1 from by decide]
  rw [run_add hb hl (by push_cast; omega) (by push_cast at hz ⊢; omega)]
  have e : o + ((i + 1 : Nat) : Int) + -1 * ((1 : Nat) : Int) = o + (i : Int) := by push_cast; omega
  rw [e]

/-- `*ptr = q`, for a place in the string: defined where `ptr`'s bytes may
be written. -/
theorem Cut.move (h : Cut m bp op bc oc N b o s x C a y) (hS : St (Still C n) k fr M)
    (hk : k = C.blocks.size) (hf : fr.length ≤ n) (i : Nat) :
    (∃ v M', (Mem.store (.obj bp op) (Ptr.obj b (o + (i : Int)))).run M = .ok (v, M') ∧
      ∃ C', Cut m bp op bc oc N b o s x C' i y ∧ St (Still C' n) k fr M' ∧ k = C'.blocks.size) ∨
      ∃ e, (Mem.store (.obj bp op) (Ptr.obj b (o + (i : Int)))).run M = .error e ∧ Undefined e := by
  have hb := fieldIs_old h.place bp op rfl
  have h8 : (CVal.encode (Ptr.obj b (o + (i : Int)))).size = 8 := CStr.size_encode_ptr _
  rw [run_store_if M bp op _ rfl]
  split
  · rename_i hacc
    rw [h8] at hacc
    have hacc : AccessOk C bp op 8 8 true := by
      unfold AccessOk at hacc ⊢
      rw [hS.world.old bp hb] at hacc
      exact hacc
    refine .inl ⟨_, _, rfl, _, ⟨?_, ?_, ?_, ?_, ?_, ?_, h.len, h.apart, h.away⟩,
      hS.store_old hk hf hb, by rw [wr_size]; exact hk⟩
    · rw [wr_size]; exact h.size
    · exact unchangedIn_wr_of h.rest (.inl ⟨rfl, le_refl _, by rw [h8]⟩)
    · refine region_wr_apart h.str ?_
      rw [h8]
      exact Cursor.apart_of_load (fieldIs_zero.mp h.place).2 h.str (by simp)
    · exact Tree.fieldIs_wr_encode (k := 0) hacc rfl (by omega) (le_refl _) (by decide)
        (.inr ⟨by decide, rfl, rfl⟩) (by rw [h8]; rfl) (CStr.decode_encode_obj _ _)
    · exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.room
    · intro j u v hu hv
      have hj : j < N := h.len ▸ (List.getElem?_eq_some_iff.mp hv).1
      have ha := h.apart
      simp only [ApartAt] at ha
      have hw : ∀ {q : Ptr}, FieldIs C (.obj bc oc) ((8 * j : Nat) : Int) Ptr q →
          FieldIs (wr C bp op (CVal.encode (Ptr.obj b (o + (i : Int))))) (.obj bc oc)
            ((8 * j : Nat) : Int) Ptr q := fun hq => Tree.fieldIs_wr_apart hq (by
        rw [h8, show CVal.size Ptr = 8 from rfl]
        rcases ha with ha | ha | ha
        · exact .inl ha
        · right; right; push_cast at ha ⊢; omega
        · right; left; push_cast at ha ⊢; omega)
      rcases h.cols j u v hu hv with h1 | ⟨h1, h2⟩
      · exact .inl (hw h1)
      · exact .inr ⟨h1, fun q hq => hw (h2 q hq)⟩
  · exact .inr ⟨_, rfl, trivial⟩

/-- `cols[i] = q`, for a place in the string. -/
theorem Cut.put (h : Cut m bp op bc oc N b o s x C a y) (hS : St (Still C n) k fr M)
    (hk : k = C.blocks.size) (hf : fr.length ≤ n) {i : Nat} (hi : i < N) (v : Aeneas.Std.Usize) :
    ∃ M', (Mem.store (.obj bc (oc + ((8 * i : Nat) : Int))) (Ptr.obj b (o + (v.val : Int)))).run M =
        .ok ((), M') ∧
      ∃ C', Cut m bp op bc oc N b o s x C' a (y.set i v) ∧ St (Still C' n) k fr M' ∧
        k = C'.blocks.size := by
  have h8 : (CVal.encode (Ptr.obj b (o + (v.val : Int)))).size = 8 := CStr.size_encode_ptr _
  have hb : bc < C.blocks.size := accessOk_lt h.room
  have hr := h.room
  have hacc : AccessOk M bc (oc + ((8 * i : Nat) : Int)) 8 8 true := by
    have h1 := Tree.accessOk_slot (n' := 8) (al' := 8) h.room (k := ((8 * i : Nat) : Int)) (by omega)
      (by push_cast; omega) (.inr ⟨by decide, rfl, by omega⟩)
    unfold AccessOk at h1 hr ⊢
    rw [hS.world.old bc hb]
    split at h1
    · rename_i blk hg
      rw [hg] at hr
      exact ⟨h1.1, h1.2.1, h1.2.2.1, hr.2.2.2.1, h1.2.2.2.2⟩
    · exact h1.elim
  rw [run_store_if M bc _ _ rfl, h8, show CVal.align Ptr = 8 from rfl, if_pos hacc]
  have ha := h.apart
  have hw := h.away
  simp only [ApartAt] at ha hw
  refine ⟨_, rfl, _, ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [List.length_set]; exact h.len, h.apart,
    h.away⟩, hS.store_old hk hf hb, by rw [wr_size]; exact hk⟩
  · rw [wr_size]; exact h.size
  · exact unchangedIn_wr_of h.rest (.inr (.inl ⟨rfl, by omega, by rw [h8]; push_cast; omega⟩))
  · refine region_wr_apart h.str ?_
    rw [h8]
    simp only [ApartAt, List.length_append, List.length_singleton]
    rcases hw with hw | hw | hw
    · exact .inl fun he => hw he.symm
    · right; right; push_cast at hw ⊢; omega
    · right; left; push_cast at hw ⊢; omega
  · refine Tree.fieldIs_wr_apart h.place ?_
    rw [h8, show CVal.size Ptr = 8 from rfl]
    rcases ha with ha | ha | ha
    · exact .inl fun he => ha he.symm
    · right; left; push_cast at ha ⊢; omega
    · right; right; push_cast at ha ⊢; omega
  · exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.room
  · intro j u w hu hv
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self (by rw [h.len]; exact hi)] at hv
      cases hv
      exact .inl (Tree.fieldIs_wr_encode h.room rfl rfl (by omega)
        (by rw [show CVal.size Ptr = 8 from rfl]; push_cast; omega)
        (.inr ⟨by decide, rfl, by rw [show CVal.align Ptr = 8 from rfl]; omega⟩)
        (by rw [h8]; rfl) (CStr.decode_encode_obj _ _))
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hv
      have hq : ∀ {q : Ptr}, FieldIs C (.obj bc oc) ((8 * j : Nat) : Int) Ptr q →
          FieldIs (wr C bc (oc + ((8 * i : Nat) : Int)) (CVal.encode (Ptr.obj b (o + (v.val : Int)))))
            (.obj bc oc) ((8 * j : Nat) : Int) Ptr q := fun hq => Tree.fieldIs_wr_apart hq (by
        rw [h8, show CVal.size Ptr = 8 from rfl]
        right
        push_cast
        omega)
      rcases h.cols j u w hu hv with h1 | ⟨h1, h2⟩
      · exact .inl (hq h1)
      · exact .inr ⟨h1, fun q hq' => hq (h2 q hq')⟩

/-- The state of the function: `Cut` for the caller's memory, over which
its one local holds `v`. -/
def Cutting (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Nat) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize) (v : Slot) (M : Mem) (a : Nat)
    (y : List Aeneas.Std.Usize) : Prop :=
  a ≤ s.val.length ∧
    ∃ C, Cut m bp op bc oc N b o s x C a y ∧ St (Still C 1) m.blocks.size [v] M

variable {v : Slot}

theorem Cutting.start {p : Aeneas.Std.Usize} (h : Cut m bp op bc oc N b o s x m p.val x)
    (hS : St (Still m 1) m.blocks.size [v] M) (hp : p.val ≤ s.length) :
    Cutting m bp op bc oc N b o s x v M p.val x := ⟨hp, m, h, hS⟩

theorem Cutting.place (h : Cutting m bp op bc oc N b o s x v M a y) :
    (Mem.load Ptr (.obj bp op)).run M = .ok (.obj b (o + (a : Int)), M) := by
  obtain ⟨-, C, hC, hS⟩ := h
  exact hS.load_old hC.place

theorem Cutting.byte (h : Cutting m bp op bc oc N b o s x v M a y) :
    (Mem.load I8 (.obj b (o + (a : Int)))).run M = .ok (Loop.cI8 (Loop.cat s.val a), M) := by
  obtain ⟨ha, C, hC, hS⟩ := h
  exact hC.load hS ha

theorem Cutting.next (h : Cutting m bp op bc oc N b o s x v M a y) :
    (Ptr.add (.obj b (o + (a : Int))) 1 1).run M = .ok (.obj b (o + ((a + 1 : Nat) : Int)), M) := by
  obtain ⟨ha, C, hC, hS⟩ := h
  exact hC.next hS ha

/-- The byte before the cursor. -/
theorem Cutting.back (h : Cutting m bp op bc oc N b o s x v M (a + 1) y) :
    (Ptr.add (.obj b (o + ((a + 1 : Nat) : Int))) 1 (SInt.toInt (SInt.ofInt 32 (-1)))).run M =
      .ok (.obj b (o + (a : Int)), M) := by
  obtain ⟨ha, C, hC, hS⟩ := h
  exact hC.back hS (by omega)

theorem Cutting.last (h : Cutting m bp op bc oc N b o s x v M (a + 1) y) :
    (Mem.load I8 (.obj b (o + (a : Int)))).run M = .ok (Loop.cI8 (Loop.cat s.val a), M) := by
  obtain ⟨ha, C, hC, hS⟩ := h
  exact hC.load hS (by omega)

theorem Cutting.move (h : Cutting m bp op bc oc N b o s x v M a y) {i : Nat}
    (hi : i ≤ s.val.length) :
    (∃ r M', (Mem.store (.obj bp op) (Ptr.obj b (o + (i : Int)))).run M = .ok (r, M') ∧
      Cutting m bp op bc oc N b o s x v M' i y) ∨
      ∃ e, (Mem.store (.obj bp op) (Ptr.obj b (o + (i : Int)))).run M = .error e ∧ Undefined e := by
  obtain ⟨ha, C, hC, hS⟩ := h
  rcases hC.move hS hC.size.symm (le_refl 1) i with ⟨r, M', h1, C', h2, h3, -⟩ | h1
  · exact .inl ⟨r, M', h1, hi, C', h2, h3⟩
  · exact .inr h1

theorem Cutting.entry (h : Cutting m bp op bc oc N b o s x v M a y) {c : I32} {i : Nat}
    (hc : SInt.toInt c = (i : Int)) (hi : i ≤ N) : (Ptr.add (.obj bc oc) 8 (SInt.toInt c)).run M =
      .ok (.obj bc (oc + ((8 * i : Nat) : Int)), M) := by
  obtain ⟨-, C, hC, hS⟩ := h
  exact hS.add_old hC.room hc hi

theorem Cutting.put (h : Cutting m bp op bc oc N b o s x v M a y) {i : Nat} (hi : i < N)
    {p : Aeneas.Std.Usize} (hp : p.val = a) :
    ∃ M', (Mem.store (.obj bc (oc + ((8 * i : Nat) : Int))) (Ptr.obj b (o + (a : Int)))).run M =
        .ok ((), M') ∧ Cutting m bp op bc oc N b o s x v M' a (y.set i p) := by
  obtain ⟨ha, C, hC, hS⟩ := h
  obtain ⟨M', h1, C', h2, h3, -⟩ := hC.put hS hC.size.symm (le_refl 1) hi p
  rw [hp] at h1
  exact ⟨M', h1, ha, C', h2, h3⟩

theorem Cutting.get {c : I32} (h : Cutting m bp op bc oc N b o s x (valS I32 (some c)) M a y) :
    (Mem.load I32 (.obj (m.blocks.size + 0) 0)).run M = .ok (c, M) := by
  obtain ⟨-, C, -, hS⟩ := h
  exact hS.load_val (j := 0) rfl

theorem Cutting.set {w : Option I32} (h : Cutting m bp op bc oc N b o s x (valS I32 w) M a y)
    (c : I32) : ∃ M', (Mem.store (.obj (m.blocks.size + 0) 0) c).run M = .ok ((), M') ∧
      Cutting m bp op bc oc N b o s x (valS I32 (some c)) M' a y := by
  obtain ⟨ha, C, hC, hS⟩ := h
  obtain ⟨M', h1, h2⟩ := hS.store_val (x := c) (j := 0) rfl rfl (Loop.size_encode_sint c)
    (decode_encode_i32 c)
  exact ⟨M', h1, ha, C, hC, h2⟩

/-- The local as `int col;` leaves it. -/
theorem Cutting.raw (h : Cutting m bp op bc oc N b o s x (rawS 4 4) M a y) :
    Cutting m bp op bc oc N b o s x (valS I32 none) M a y := by
  obtain ⟨ha, C, hC, hS⟩ := h
  exact ⟨ha, C, hC, hS.raw_val I32 (j := 0) rfl⟩

/-- The end of the function. -/
theorem Cutting.left (h : Cutting m bp op bc oc N b o s x v M a y) {r : I32} {γ : Type}
    {R : I32 → Mem → γ → Prop} {ps : List Ptr} {z : γ} {t : Aeneas.Std.Result γ}
    (hps : ps = localsOf m.blocks.size 1) (ht : t = .ok z)
    (hR : ∀ M', UnchangedIn m M' [(.obj bp op, 8), (.obj bc oc, 8 * N)] →
      FieldIs M' (.obj bp op) 0 Ptr (.obj b (o + (a : Int))) →
      ColumnsAre m M' (.obj bc oc) b o x y → R r M' z) : Left ps R r M t := by
  obtain ⟨ha, C, hC, hS⟩ := h
  rw [← hC.size] at hS hps
  refine hS.left hps ht fun M' hU => ?_
  have hb : ∀ {q : Ptr} {k : Int} {w : Ptr}, FieldIs C q k Ptr w → FieldIs M' q k Ptr w :=
    fun hq => fieldIs_kept (fun b' o' he => by
      have hlt := fieldIs_old hq b' o' he
      rw [hU.2.1 b' hlt, Array.getElem?_eq_getElem hlt]) hq
  refine hR M' (unchangedIn_unchanged hC.rest hU) (hb hC.place) fun i u w hu hw => ?_
  rcases hC.cols i u w hu hw with h1 | ⟨h1, h2⟩
  · exact .inl (hb h1)
  · exact .inr ⟨h1, fun q hq => hb (h2 q hq)⟩

end

/-- Where a round of the function's loop starts: the port has the cursor,
its array, and the next column. -/
def Cutting.Turn (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Aeneas.Std.Usize)
    (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize)
    (p : Option I32 × Unit) (M : Mem)
    (q : Aeneas.Std.Usize × Aeneas.Std.Array Aeneas.Std.Usize N × Aeneas.Std.Usize) : Prop :=
  p.1 = none ∧ q.2.2.val ≤ N.val ∧ ∃ c, SInt.toInt c = (q.2.2.val : Int) ∧
    Cutting m bp op bc oc N.val b o s x (valS I32 (some c)) M q.1.val q.2.1.val

/-- After the loop: the C side has returned what the port has, or goes on
to `return 1`. -/
def Cutting.Done (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Aeneas.Std.Usize)
    (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize)
    (p : Option I32 × Unit) (M : Mem) (t : Aeneas.Std.Result
      (Aeneas.Std.I32 × Aeneas.Std.Usize × Aeneas.Std.Array Aeneas.Std.Usize N)) : Prop :=
  ∃ (r : I32) (a : Aeneas.Std.Usize) (y : Aeneas.Std.Array Aeneas.Std.Usize N) (v : Slot),
    (p.1 = some r ∨ p.1 = none ∧ r = 1) ∧ t = .ok (i32 r, a, y) ∧
      Cutting m bp op bc oc N.val b o s x v M a.val y.val

/-- Where a round of the loop over one column starts. -/
def Cutting.Inner (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Nat)
    (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize)
    (v : Slot) (y : List Aeneas.Std.Usize) (_ : PUnit) (M : Mem) (a : Aeneas.Std.Usize) : Prop :=
  Cutting m bp op bc oc N b o s x v M a.val y

/-- After that loop: the port goes on from the byte the cursor stands at. -/
def Cutting.Skipped {γ : Type} (m : Mem) (bp : Nat) (op : Int) (bc : Nat) (oc : Int) (N : Nat)
    (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8) (x : List Aeneas.Std.Usize)
    (v : Slot) (y : List Aeneas.Std.Usize) (rk : Aeneas.Std.Usize → Aeneas.Std.Result γ)
    (_ : PUnit) (M : Mem) (t : Aeneas.Std.Result γ) : Prop :=
  ∃ a : Aeneas.Std.Usize, t = rk a ∧ Cutting m bp op bc oc N b o s x v M a.val y

/-- The loop over one column, whose port is a call that the port goes on
after. -/
theorem Cutting.skip {α γ : Type} {m : Mem} {bp bc b N : Nat} {op oc o : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {x y : List Aeneas.Std.Usize} {v : Slot} {M : Mem}
    {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {rg : Aeneas.Std.Usize → Aeneas.Std.Result Aeneas.Std.Usize}
    {rk : Aeneas.Std.Usize → Aeneas.Std.Result γ}
    {body : Nat → Unit → PUnit → Achates.M (ForInStep PUnit)} {k : Nat → PUnit → Achates.M α}
    {a : Aeneas.Std.Usize} (h : Cutting m bp op bc oc N b o s x v M a.val y)
    (hbody : ∀ M (a : Aeneas.Std.Usize), Cutting m bp op bc oc N b o s x v M a.val y →
      Sim (Round (Cutting.Skipped m bp op bc oc N b o s x v y rk) (fun q => rg q >>= rk)
        (Cutting.Inner m bp op bc oc N b o s x v y) (fun q : Aeneas.Std.Usize => s.val.length - q.val)
        (s.val.length - a.val)) (fun f => body f () PUnit.unit) M (rg a >>= rk))
    (hk : ∀ M (a : Aeneas.Std.Usize), Cutting m bp op bc oc N b o s x v M a.val y →
      Sim P (fun f => k f PUnit.unit) M (rk a)) :
    Sim P (fun f => forIn (Fuel.mk f) PUnit.unit (body f) >>= k f) M (rg a >>= rk) := by
  refine Sim.loop_bind (Cutting.Inner m bp op bc oc N b o s x v y) (fun q : Aeneas.Std.Usize => s.val.length - q.val)
    (Cutting.Skipped m bp op bc oc N b o s x v y rk) h (fun _ M a h => hbody M a h) ?_
  rintro _ M ⟨a, ht, h⟩
  rw [ht]
  exact hk M a h

/-! ## The port's side -/

/-- The byte goes on the column: C's test and the port's. -/
theorem above_test (c : Aeneas.Std.U8) :
    (!decide (SInt.toS 32 (Loop.cI8 c) > (31 : I32))) = true ↔
      ¬ (Aeneas.Std.UScalar.hcast .I8 c > 31#i8) := by
  have e : (SInt.toS 32 (Loop.cI8 c)).toInt = c.bv.toInt := Loop.toS_cI8_toInt c
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  refine not_congr ?_
  show (31 : I32).toInt < (SInt.toS 32 (Loop.cI8 c)).toInt ↔ (31 : Int) < c.bv.toInt
  rw [e]
  exact Iff.rfl

/-- Such a byte is not the string's NUL. -/
theorem above_lt {l : List Aeneas.Std.U8} {a : Nat}
    (h : Aeneas.Std.UScalar.hcast .I8 (Loop.cat l a) > 31#i8) : a < l.length := by
  by_contra hc
  rw [Loop.cat_ge (Nat.le_of_not_lt hc)] at h
  exact absurd h (by decide)

/-- C's test for the string's end, and the port's. -/
theorem stop_test (c : Aeneas.Std.U8) :
    (SInt.toS 32 (Loop.cI8 c) == (0 : I32)) = true ↔ c = 0#u8 := by
  have h := Loop.toS_cI8_beq_lit c 0 (by decide)
  rw [show ((0 : I32)) = (OfNat.ofNat 0 : I32) from rfl, h, decide_eq_true_iff]
  exact ⟨fun h => Aeneas.Std.UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩

/-- C's test for the tab, and the port's. -/
theorem tab_test (c : Aeneas.Std.U8) :
    (SInt.toS 32 (Loop.cI8 c) != (9 : I32)) = true ↔ (c != 9#u8) = true := by
  rw [Cursor.toS_cI8_bne_lit c 9 (by decide), bne_iff_ne, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact not_congr ⟨fun h => Aeneas.Std.UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩

/-- `col < N`, and the port's test. -/
theorem column_test {c : I32} {n : Nat} {i : Aeneas.Std.Usize} (h : SInt.toInt c = (i.val : Int))
    {l : I32} {u : Aeneas.Std.Usize} (hl : SInt.toInt l = (n : Int)) (hu : u.val = n) :
    (!decide (c < l)) = true ↔ ¬ i < u := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  refine not_congr ?_
  show SInt.toInt c < SInt.toInt l ↔ i.val < u.val
  rw [h, hl, hu]
  omega

/-- The port's `ptr + 1`, for a place before the string's end. -/
theorem place_next {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : s.length < Aeneas.Std.Usize.max)
    {p : Aeneas.Std.Usize} (hp : p.val ≤ s.length) :
    ∃ q : Aeneas.Std.Usize, (p + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok q ∧
      q.val = p.val + 1 := by
  obtain ⟨q, h1, h2⟩ := Equiv.succ_ok p (by omega)
  exact ⟨q, h1, h2⟩

/-- The port's `ptr - 1` after it. -/
theorem place_back {p q : Aeneas.Std.Usize} (h : q.val = p.val + 1) :
    (q - 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok p := by
  obtain ⟨r, h1, h2⟩ := spec_exists (Aeneas.Std.Usize.sub_spec (x := q) (y := 1#usize) (by
    show 1 ≤ q.val
    omega))
  rw [h1]
  congr 1
  apply Aeneas.Std.UScalar.eq_of_val_eq
  have h3 : (1#usize : Aeneas.Std.Usize).val = 1 := rfl
  omega

theorem column_put {N : Aeneas.Std.Usize} (y : Aeneas.Std.Array Aeneas.Std.Usize N)
    {i : Aeneas.Std.Usize} (h : i.val < N.val) (p : Aeneas.Std.Usize) :
    Aeneas.Std.Array.update y i p = .ok (y.set i p) := by
  obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.Array.update_spec y i p (by simpa using h))
  rw [hz, hzv]

open Lean in
set_option hygiene false in
/-- A line cut into `n` columns. The cursor is the string `s` at `b` and
`o` and the place `pos` in it, with what its hypotheses say (`str`, `pos`,
`fits`, `at`). The array is `x`, whose bytes are `room`, apart from the
string's (`away`) and from the cursor's (`apart`). The rest are the port's:
`skip`, whose loop is `sloop`, moves over one column; `above` is its test of
a byte; `byte` reads one; and `rloop` is the loop of the function `r`. -/
macro "sim_columns " &"cursor " b:ident o:ident s:ident pos:ident hs:ident hpos:ident hfits:ident
    hp:ident &" columns " n:num x:ident hc:ident hcs:ident hcp:ident &" skip " skip:ident
    &" loop " sloop:ident &" above " above:ident &" byte " at_:ident &" port " r:ident
    &" loop " rloop:ident : tactic => do
  let loopEq := mkIdent (rloop.getId ++ `eq_1)
  let skipEq := mkIdent (sloop.getId ++ `eq_1)
  `(tactic| (
    have h_at : ∀ (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize),
        $at_ s i = .ok (Equiv.Loop.cat s.val i.val) := by
      rw [show @$at_ = @rmpv_misc.clib.cstr_at by with_unfolding_all rfl]
      exact Equiv.Loop.cstr_at_eq
    refine Equiv.Sim.equal ?_
    obtain ⟨bp, op, rfl⟩ := Equiv.Cursor.obj_of_fieldIs $hp
    obtain ⟨bc, oc, rfl, h_room⟩ := $hc
    sim_unfold
    sim_begin
    sim_norm
    have h0 := Equiv.Cut.start (N := $n) $hs $hp h_room ($x).property (Equiv.ApartAt.flip $hcp) $hcs
    refine Equiv.Sim.step_ex (hS.undefine (j := 0) rfl) (fun M hS => ?_)
    replace h0 := Equiv.Cutting.start h0 hS $hpos
    clear hS
    sim_port [$r:ident, Equiv.column_put (N := $n#usize) _ (i := 0#usize) (by decide)]
    refine Equiv.Sim.step (h0.entry (i := 0) rfl (by decide)) ?_
    refine Equiv.Sim.step h0.place ?_
    refine Equiv.Sim.step_ex (h0.put (i := 0) (by decide) rfl) (fun M h1 => ?_)
    replace h1 := h1.raw
    refine Equiv.Sim.step_ex (h1.set 1) (fun M h2 => ?_)
    refine Equiv.Sim.loop_end
      (rf := fun q : Aeneas.Std.Usize × Aeneas.Std.Array Aeneas.Std.Usize $n#usize × Aeneas.Std.Usize =>
        $rloop $s q.1 q.2.1 q.2.2)
      (s := ($pos, ($x).set 0#usize $pos, 1#usize))
      (Equiv.Cutting.Turn m bp op bc oc $n#usize $b $o $s ($x).val)
      (fun q => $n - q.2.2.val)
      (Equiv.Cutting.Done m bp op bc oc $n#usize $b $o $s ($x).val)
      ⟨rfl, show (1:ℕ) ≤ $n by decide, 1, rfl, by rw [Aeneas.Std.Array.set_val_eq]; exact h2⟩ ?_ ?_
    · clear h0 h1 h2 hS
      rintro ⟨r, u⟩ M ⟨a, y, i⟩ ⟨rfl, hi, c, h_col, h1⟩
      simp only [] at hi h_col h1
      rw [$loopEq:ident $s a y i]
      refine Equiv.Sim.step h1.get ?_
      sim_norm
      sim_if (Equiv.column_test h_col (l := $n) (u := $n#usize) rfl rfl)
      · exact Equiv.Sim.leaf (Equiv.Round.done ⟨1, a, y, _, .inr ⟨rfl, rfl⟩, rfl, h1⟩)
      · have h_lt : i.val < $n := hq
        sim_step
        refine Equiv.Sim.assoc ?_
        sim_flat [$skip:ident, h_at]
        refine Equiv.Cutting.skip (rg := fun q => $sloop $s q) h1 ?_ ?_
        · clear h1
          intro M a h1
          rw [$skipEq:ident $s a]
          refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
          refine Equiv.Sim.step (Equiv.Cutting.byte h1) ?_
          sim_flat [h_at, $above:ident, decide_eq_true_eq]
          sim_if (Equiv.above_test _)
          · exact Equiv.Sim.leaf (Equiv.Round.done ⟨a, rfl, h1⟩)
          · have hlt := Equiv.above_lt hq
            sim_step
            refine Equiv.Sim.val ?_
            sim_norm
            obtain ⟨a1, ha1, ha1v⟩ := Equiv.place_next $hfits (Nat.le_of_lt hlt)
            refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
            refine Equiv.Sim.step (Equiv.Cutting.next h1) ?_
            refine Equiv.Sim.step_or (Equiv.Cutting.move h1 hlt) ?_
            intro _ M h1
            sim_flat [ha1]
            exact Equiv.Sim.leaf (Equiv.Round.yield a1 rfl (by unfold Equiv.Cutting.Inner; rw [ha1v]; exact h1) (by omega))
        · clear h1
          intro M a h1
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (Equiv.Cutting.byte h1) ?_
          sim_flat [h_at]
          sim_if (Equiv.stop_test _)
          · refine Equiv.Sim.val ?_
            sim_norm
            exact Equiv.Sim.leaf (Equiv.Round.done ⟨0, a, y, _, .inl rfl, rfl, h1⟩)
          · have hlt := Equiv.Loop.cat_lt_of_ne hq
            obtain ⟨a1, ha1, ha1v⟩ := Equiv.place_next $hfits (Nat.le_of_lt hlt)
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step (Equiv.Cutting.next h1) ?_
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step_or (Equiv.Cutting.move h1 hlt) ?_
            intro _ M h1
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step (Equiv.Cutting.back h1) ?_
            refine Equiv.Sim.assoc ?_
            refine Equiv.Sim.step (Equiv.Cutting.last h1) ?_
            sim_flat [ha1, Equiv.place_back ha1v, h_at]
            sim_if (Equiv.tab_test _)
            · refine Equiv.Sim.val ?_
              sim_norm
              exact Equiv.Sim.leaf (Equiv.Round.done ⟨0, a1, y, _, .inl rfl, rfl, ha1v ▸ h1⟩)
            · refine Equiv.Sim.assoc ?_
              refine Equiv.Sim.step h1.get ?_
              refine Equiv.Sim.assoc ?_
              refine Equiv.Sim.step (h1.entry h_col hi) ?_
              refine Equiv.Sim.assoc ?_
              refine Equiv.Sim.step (Equiv.Cutting.place h1) ?_
              refine Equiv.Sim.assoc ?_
              refine Equiv.Sim.step_ex (h1.put h_lt ha1v) (fun M h1 => ?_)
              refine Equiv.Sim.val ?_
              sim_norm
              refine Equiv.Sim.step h1.get ?_
              obtain ⟨c1, hc1, hc1v⟩ := Equiv.i32_next h_col (by omega)
              obtain ⟨i1, hi1, hi1v⟩ := Equiv.usize_next_lt h_lt (by decide)
              refine Equiv.Sim.lift_ok hc1 ?_
              refine Equiv.Sim.step_ex (h1.set c1) (fun M h1 => ?_)
              sim_norm
              sim_flat [Equiv.column_put y (show i.val < ($n#usize).val from h_lt), hi1]
              exact Equiv.Sim.leaf (Equiv.Round.yield (a1, y.set i a1, i1) rfl
                ⟨rfl, by show i1.val ≤ $n; omega, c1, by rw [hc1v, hi1v], by
                  rw [Aeneas.Std.Array.set_val_eq, ha1v]; exact h1⟩ (by show $n - i1.val < $n - i.val; omega))
    · clear h0 h1 h2 hS
      rintro ⟨r, u⟩ M ⟨r1, a, y, v, hr, ht, h1⟩
      rcases hr with hr | ⟨hr, rfl⟩ <;> simp only [] at hr <;> subst hr <;> sim_norm <;>
        exact Equiv.Sim.leaf (h1.left rfl ht fun M' hU hp hy => ⟨hU, rfl, hp, hy⟩)))

end Equiv
