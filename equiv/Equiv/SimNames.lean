import Equiv.HeldNames
import Equiv.SimKnown

/-!
# The steps of a function that fills a list of names

What a function does whose memory is `NamesHeld` (`Equiv/HeldNames.lean`), as
rules for `Sim`: a callee's list, a walk over an array of pointers, two
names compared, a name appended (`MP_TARRAY_APPEND`), a list freed.
`held_step` looks at the operation the C side does next and applies the
one rule for it, as `sim_step` does for a function with locals in memory.
-/

namespace Equiv
open Achates Tree

section
variable {α β γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m M : Mem}
  {r : Aeneas.Std.Result γ}

/-! ## Blocks that run once -/

/-- A loop whose first round is its last: `do .. while (0)`. -/
theorem Sim.turn {init : β} {body : Nat → Unit → β → Achates.M (ForInStep β)}
    {k : Nat → β → Achates.M α}
    (h : Sim (fun x m r => ∃ b, x = .done b ∧ Sim P (fun f => k f b) m r)
      (fun f => body f () init) m r) :
    Sim P (fun f => forIn (Fuel.mk f) init (body f) >>= k f) m r :=
  Sim.loop_alone (σ := Unit) (s := ()) (Inv := fun b M _ => b = init ∧ M = m) (μ := fun _ => 0)
    (Q := fun b m r => Sim P (fun f => k f b) m r) ⟨rfl, rfl⟩
    (by
      rintro b M s ⟨rfl, rfl⟩
      refine h.mono ?_
      rintro _ m' ⟨b, rfl, hb⟩
      exact Round.done hb)
    fun _ _ h => h

/-! ## Arrays of pointers read -/

/-- `p + k` for an array of pointers at `p`. -/
def ptrAt (p : Ptr) (k : Nat) : Ptr :=
  match p with
  | .obj b o => .obj b (o + (k : Int) * 8)
  | p => p

theorem StrList.add_ptr {p : Ptr} {l : List NameVec} (h : StrList M p l) {q : I32} {k : Nat}
    (hq : SInt.toInt q = (k : Int)) (hk : k ≤ l.length) :
    (Ptr.add p 8 (SInt.toInt q)).run M = .ok (ptrAt p k, M) := by
  obtain ⟨b, o, rfl⟩ := h.obj
  exact h.add_at (fun _ _ => rfl) hq hk

theorem StrList.load_ptr {p : Ptr} {l : List NameVec} (h : StrList M p l) {k : Nat}
    (hk : k ≤ l.length) : (Mem.load Ptr (ptrAt p k)).run M = .ok (strAt M p k, M) := by
  obtain ⟨b, o, rfl⟩ := h.obj
  exact h.load_at (fun _ _ => rfl) hk

/-- The name at place `k`, as the port reads it. -/
theorem StrList.name {p : Ptr} {l : List NameVec} (h : StrList M p l) {k : Nat}
    (hk : k < l.length) : IsCStr M (strAt M p k) (Aeneas.Std.alloc.vec.Vec.deref l[k]) :=
  h.cstr (fun _ _ => rfl) k k rfl hk

/-- The array at `p` holds a pointer to each list of `rows`, then NULL. -/
def RowsAt (m : Mem) (p : Ptr) (rows : List (Aeneas.Std.alloc.vec.Vec NameVec)) : Prop :=
  (∀ i (h : i < rows.length), ∃ q, FieldIs m p ((8 * i : Nat) : Int) Ptr q ∧
    StrList m q rows[i].val) ∧
  FieldIs m p ((8 * rows.length : Nat) : Int) Ptr .null

theorem FieldIs.frame {δ : Type} [CVal δ] {p : Ptr} {k : Int} {x : δ} (h : FieldIs m p k δ x)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) : FieldIs M p k δ x := by
  obtain ⟨t, ht, hl⟩ := id h
  obtain ⟨b, o, rfl, -, hok⟩ := run_add_ok_obj ht
  obtain ⟨blk, hb, -⟩ := addOk_live hok
  exact strList_fieldIs_on (hf b (getElem?_lt hb)) h

theorem RowsAt.frame {p : Ptr} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt m p rows) (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) :
    RowsAt M p rows :=
  ⟨fun i hi => by
    obtain ⟨q, hq, hl⟩ := h.1 i hi
    exact ⟨q, hq.frame hf, hl.frame hf⟩, h.2.frame hf⟩

theorem RowsAt.row {p : Ptr} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt M p rows) {k : Nat} (hk : k < rows.length) : StrList M (strAt M p k) rows[k].val := by
  obtain ⟨q, hq, hl⟩ := h.1 k hk
  rw [strAt_of_fieldIs hq]
  exact hl

theorem RowsAt.field {p : Ptr} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt M p rows) {k : Nat} (hk : k ≤ rows.length) :
    FieldIs M p ((8 * k : Nat) : Int) Ptr (strAt M p k) := by
  rcases Nat.lt_or_ge k rows.length with hlt | hnl
  · obtain ⟨q, hq, -⟩ := h.1 k hlt
    rw [strAt_of_fieldIs hq]
    exact hq
  · obtain rfl : k = rows.length := by omega
    rw [strAt_of_fieldIs h.2]
    exact h.2

/-- A pointer read at byte `8 * k` is read at `p + k`. -/
theorem FieldIs.ptr_runs {p x : Ptr} {k : Nat} (h : FieldIs M p ((8 * k : Nat) : Int) Ptr x)
    (h0 : ∃ b, p = .obj b 0) : (Ptr.add p 8 (k : Int)).run M = .ok (ptrAt p k, M) ∧
      (Mem.load Ptr (ptrAt p k)).run M = .ok (x, M) := by
  obtain ⟨b, rfl⟩ := h0
  obtain ⟨hok, hl⟩ := (strList_fieldIs_iff M b 0 _ x).mp h
  have he : (0 + ((8 * k : Nat) : Int)) = 0 + (k : Int) * 8 := by omega
  rw [he] at hl
  refine ⟨s_add ?_, hl⟩
  unfold AddOk at hok ⊢
  split at hok
  · rename_i blk hb
    obtain ⟨h1, h2, h3⟩ := hok
    push_cast at h2 h3
    exact ⟨h1, by omega, by push_cast; omega⟩
  · exact hok.elim

theorem RowsAt.add_ptr {b : Nat} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt M (.obj b 0) rows) {q : I32} {k : Nat} (hq : SInt.toInt q = (k : Int))
    (hk : k ≤ rows.length) :
    (Ptr.add (.obj b 0) 8 (SInt.toInt q)).run M = .ok (ptrAt (.obj b 0) k, M) := by
  rw [hq]
  exact ((h.field hk).ptr_runs ⟨b, rfl⟩).1

theorem RowsAt.load_ptr {b : Nat} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt M (.obj b 0) rows) {k : Nat} (hk : k ≤ rows.length) :
    (Mem.load Ptr (ptrAt (.obj b 0) k)).run M = .ok (strAt M (.obj b 0) k, M) :=
  ((h.field hk).ptr_runs ⟨b, rfl⟩).2

theorem usize_lt_len {δ : Type} {V : Aeneas.Std.alloc.vec.Vec δ} {n : Aeneas.Std.Usize} :
    n < Aeneas.Std.alloc.vec.Vec.len V ↔ n.val < V.val.length := by
  have h2 : (Aeneas.Std.alloc.vec.Vec.len V).val = V.val.length := by simp
  rw [← h2]
  exact Iff.rfl

theorem usize_lt_slice {δ : Type} {V : Aeneas.Std.alloc.vec.Vec δ} {n : Aeneas.Std.Usize} :
    n < Aeneas.Std.Slice.len (Aeneas.Std.alloc.vec.Vec.deref V) ↔ n.val < V.val.length := by
  have h2 : (Aeneas.Std.Slice.len (Aeneas.Std.alloc.vec.Vec.deref V)).val = V.val.length := by
    simp [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  rw [← h2]
  exact Iff.rfl

/-- C's test for the NULL at the end of an array, by the array's length. -/
theorem StrList.end_iff {p : Ptr} {l : List NameVec} (h : StrList M p l) {k : Nat}
    (hk : k ≤ l.length) : (!(strAt M p k != Ptr.null)) = true ↔ ¬ k < l.length := by
  rw [h.bne_null _ hk]
  simp

theorem RowsAt.end_iff {p : Ptr} {rows : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : RowsAt M p rows) {k : Nat} (hk : k ≤ rows.length) :
    (!(strAt M p k != Ptr.null)) = true ↔ ¬ k < rows.length := by
  rcases Nat.lt_or_ge k rows.length with hlt | hnl
  · obtain ⟨b, o, he⟩ := (h.row hlt).obj
    rw [he]
    simp [hlt]
  · obtain rfl : k = rows.length := by omega
    rw [strAt_of_fieldIs h.2]
    simp

/-! ## Two names compared -/

theorem Sim.strcmp {p q : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat → I32 → Achates.M α}
    {rk : Aeneas.Std.I32 → Aeneas.Std.Result γ} (hp : IsCStr M p s) (hq : IsCStr M q t)
    (hk : ∀ y, Sim P (fun f => k f (cI32 y)) M (rk y)) :
    Sim P (fun f => Libc.strcmp p q >>= k f) M (rmpv_misc.clib.strcmp s t >>= rk) := by
  obtain ⟨y, hy, hr⟩ := strcmp_eq hp hq
  refine Sim.step hr ?_
  rw [hy, result_bind_ok]
  exact hk y

theorem cI32_zero_iff (y : Aeneas.Std.I32) : (cI32 y == (0 : I32)) = true ↔ y = 0#i32 := by
  rw [cI32_beq_zero]
  simp

theorem cI32_nonzero_iff (y : Aeneas.Std.I32) : (cI32 y != (0 : I32)) = true ↔ ¬ y = 0#i32 := by
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, cI32_zero_iff]

theorem not_cI32_zero_iff (y : Aeneas.Std.I32) : (!(cI32 y == (0 : I32))) = true ↔ ¬ y = 0#i32 := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, cI32_zero_iff]

/-! ## The list filled -/

/-- The function has put the names of `v` in its array: `num` of them, at
`p`. The callees' lists are `qs`. -/
structure NamesFilled (m : Mem) (qs : List (Nat × List NameVec)) (num : I32) (p : Ptr) (M : Mem)
    (v : Aeneas.Std.alloc.vec.Vec NameVec) : Prop where
  held : ∃ n, NamesHeld m p v.val n false qs M
  count : SInt.toInt num = (v.val.length : Int)
  short : ∀ s ∈ v.val, s.val.length < 2 ^ 12
  noNul : NoNul v.val

/-- A name as a C string that `talloc_strdup` copies whole. -/
structure Named (M : Mem) (q : Ptr) (v : NameVec) : Prop where
  at_ : IsCStr M q v.slice
  short : v.val.length < 2 ^ 12
  noNul : ∀ x ∈ v.val, x ≠ ⟨0⟩

theorem StrList.named {k : Nat} {p : Ptr} {l : List NameVec} (h : StrList M p l)
    (hs : Names k l) {i : Nat} (hi : i < l.length) : Named M (strAt M p i) l[i] :=
  ⟨(h.at i hi).2, hs.2.1 _ (List.getElem_mem hi), hs.2.2 _ (List.getElem_mem hi)⟩

/-- A string literal of both sides. -/
theorem Named.of {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {v : NameVec} (h : IsCStr M q s)
    (hv : v.val = s.val) (hl : s.val.length < 2 ^ 12) (hz : ∀ x ∈ s.val, x ≠ ⟨0⟩) : Named M q v :=
  ⟨by
    unfold IsCStr at h ⊢
    rw [show v.slice.val = s.val from hv]
    exact h, by rw [hv]; exact hl, by rw [hv]; exact hz⟩

/-- A string literal of the C side against the vector the port pushes. -/
theorem Named.lit {q : Ptr} {v : NameVec} (h : IsCStr M q v.slice)
    (hl : v.slice.val.length < 2 ^ 12 ∧ ∀ x ∈ v.slice.val, x ≠ ⟨0⟩) : Named M q v :=
  .of h rfl hl.1 hl.2

theorem NamesFilled.start {qs : List (Nat × List NameVec)} {v : Aeneas.Std.alloc.vec.Vec NameVec}
    (h : NamesHeld m .null [] 0 false qs M) (hv : v.val = []) : NamesFilled m qs (0 : I32) .null M v :=
  ⟨⟨0, by rw [hv]; exact h⟩, by rw [hv]; rfl, by rw [hv]; simp, by rw [hv]; intro s hs; cases hs⟩

/-- The middle of an append: the array has room, and the copy is made. -/
structure Dupped (m : Mem) (qs : List (Nat × List NameVec)) (b : Nat) (q : Ptr)
    (M : Mem) (v : Aeneas.Std.alloc.vec.Vec NameVec) (x : NameVec) : Prop where
  held : NamesHeld m (.obj b 0) v.val (v.val.length + 1) false qs M
  under : Under M b q x
  shortx : x.val.length < 2 ^ 12
  noNulx : ∀ y ∈ x.val, y ≠ ⟨0⟩

/-- `MP_TARRAY_GROW`, after which the array is there with room for one
more. -/
theorem Sim.room {qs : List (Nat × List NameVec)} {num : I32} {p loc : Ptr}
    {v : Aeneas.Std.alloc.vec.Vec NameVec} {k : Nat → Ptr → Achates.M α}
    (h : NamesFilled m qs num p M v) (hl : v.val.length < 2 ^ 20)
    (hk : ∀ b M', NamesHeld m (.obj b 0) v.val (v.val.length + 1) false qs M' →
      Sim P (fun f => k f (.obj b 0)) M' r) :
    Sim P (fun f => roomC loc f p num >>= k f) M r := by
  obtain ⟨n, hn⟩ := h.held
  obtain ⟨b, M', hr, hH⟩ := hn.room h.count hl loc
  refine Sim.cut (c := fun f => roomC loc f p num) (Q := fun a m' _ => a = .obj b 0 ∧ m' = M')
    (.inl ⟨1, _, _, fun f hf => ?_, rfl, rfl⟩) ?_
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    exact hr f'
  · rintro _ _ ⟨rfl, rfl⟩
    exact hk b _ hH

theorem Sim.dup {qs : List (Nat × List NameVec)} {b : Nat} {q : Ptr}
    {v : Aeneas.Std.alloc.vec.Vec NameVec} {x : NameVec} {k : Nat → Ptr → Achates.M α}
    (h : NamesHeld m (.obj b 0) v.val (v.val.length + 1) false qs M) (hx : Named M q x)
    (hk : ∀ q' M', Dupped m qs b q' M' v x → Sim P (fun f => k f q') M' r) :
    Sim P (fun f => Talloc.ta_xstrdup (.obj b 0) q >>= k f) M r := by
  obtain ⟨q', M', hr, hH, hU⟩ := h.dup hx.at_ hx.noNul hx.short
  exact Sim.step hr (hk _ _ ⟨hH, hU, hx.short, hx.noNul⟩)

/-- `Sim.dup` where the port's push of the copy is next, which says what
the string is. -/
theorem Sim.dup_push {qs : List (Nat × List NameVec)} {b : Nat} {q : Ptr}
    {v : Aeneas.Std.alloc.vec.Vec NameVec} {x : NameVec} {k : Nat → Ptr → Achates.M α}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec → Aeneas.Std.Result γ}
    (h : NamesHeld m (.obj b 0) v.val (v.val.length + 1) false qs M) (hx : Named M q x)
    (hk : ∀ q' M', Dupped m qs b q' M' v x →
      Sim P (fun f => k f q') M' (Aeneas.Std.alloc.vec.Vec.push v x >>= rk)) :
    Sim P (fun f => Talloc.ta_xstrdup (.obj b 0) q >>= k f) M
      (Aeneas.Std.alloc.vec.Vec.push v x >>= rk) := Sim.dup h hx hk

/-- The pointer to the copy goes into the array, the port's push. -/
theorem Sim.put {qs : List (Nat × List NameVec)} {b : Nat} {q : Ptr}
    {v : Aeneas.Std.alloc.vec.Vec NameVec} {x : NameVec} {k : Nat → Unit → Achates.M α}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec → Aeneas.Std.Result γ}
    (h : Dupped m qs b q M v x) (hs : ∀ s ∈ v.val, s.val.length < 2 ^ 12)
    (hz : NoNul v.val) (hl : v.val.length < 2 ^ 20)
    (hk : ∀ w M', (∀ num', SInt.toInt num' = ((v.val.length + 1 : Nat) : Int) →
        NamesFilled m qs num' (.obj b 0) M' w) → w.val.length = v.val.length + 1 →
      Sim P (fun f => k f ()) M' (rk w)) :
    Sim P (fun f => Mem.store (.obj b ((8 * v.val.length : Nat) : Int)) q >>= k f) M
      (Aeneas.Std.alloc.vec.Vec.push v x >>= rk) := by
  obtain ⟨M', hr, hH⟩ := h.held.put (Nat.le_refl _) h.under
  obtain ⟨w, hw, hwv⟩ := fill_push v x (by omega)
  refine Sim.step hr ?_
  rw [hw, result_bind_ok]
  have hwl : w.val.length = v.val.length + 1 := by
    rw [hwv, List.length_append, List.length_singleton]
  refine hk w M' (fun num' hn => ⟨⟨_, by rw [hwv]; exact hH⟩, by rw [hwl]; exact hn, ?_, ?_⟩) hwl
  · intro s hs'
    rw [hwv] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · exact hs s hs'
    · cases List.mem_singleton.mp hs'
      exact h.shortx
  · intro s hs'
    rw [hwv] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · exact hz s hs'
    · cases List.mem_singleton.mp hs'
      exact h.noNulx

/-- The NULL at the end of the array. -/
theorem Sim.close {qs : List (Nat × List NameVec)} {b n : Nat} {l : List NameVec}
    {k : Nat → Unit → Achates.M α} (h : NamesHeld m (.obj b 0) l n false qs M) (hn : l.length + 1 ≤ n)
    (hk : ∀ M', NamesHeld m (.obj b 0) l n true qs M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => Mem.store (.obj b ((8 * l.length : Nat) : Int)) Ptr.null >>= k f) M r := by
  obtain ⟨M', hr, hH⟩ := h.close hn
  exact Sim.step hr (hk _ hH)

/-- `num++`. -/
theorem Sim.next {q : I32} {n : Nat} {k : Nat → I32 → Achates.M α}
    (hq : SInt.toInt q = (n : Int)) (hn : n + 1 < 2 ^ 31)
    (hk : ∀ q', SInt.toInt q' = ((n + 1 : Nat) : Int) → Sim P (fun f => k f q') M r) :
    Sim P (fun f => (liftM (SInt.add q 1) : Achates.M I32) >>= k f) M r := by
  obtain ⟨q', h1, h2⟩ := i32_next hq hn
  exact Sim.lift_ok h1 (hk q' h2)

/-! ## The callees' lists -/

theorem Sim.names_call {kn : Nat} {p : Ptr} {l : List NameVec} {n : Nat} {e : Bool}
    {qs : List (Nat × List NameVec)} {H : Type} {c : Nat → Achates.M Ptr}
    {k : Nat → Ptr → Achates.M α}
    {rc : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec × H)}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec × H → Aeneas.Std.Result γ}
    (h : NamesHeld m p l n e qs M)
    (hc : Equal (fun r m' y => NewNames kn M m' r y.1.val) c M rc) (hf : FuelMono c)
    (hk : ∀ b M' y h', NamesHeld m p l n e ((b, y.val) :: qs) M' → Names kn y.val →
      Sim P (fun f => k f (.obj b 0)) M' (rk (y, h'))) :
    Sim P (fun f => c f >>= k f) M (rc >>= rk) := by
  refine Sim.call (R := fun r m' y => NewNames kn M m' r y.1.val) hc hf ?_
  rintro a M' ⟨y, h'⟩ - hN
  obtain ⟨b, rfl, hH, hy⟩ := h.call hN
  exact hk b M' y h' hH hy

theorem Sim.names_free {p : Ptr} {l : List NameVec} {n b : Nat} {e : Bool} {y : List NameVec}
    {xs ys : List (Nat × List NameVec)} {k : Nat → Unit → Achates.M α}
    (h : NamesHeld m p l n e (xs ++ (b, y) :: ys) M)
    (hk : ∀ M', NamesHeld m p l n e (xs ++ ys) M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => Talloc.ta_free (.obj b 0) >>= k f) M r := by
  obtain ⟨M', hr, hH⟩ := h.free
  exact Sim.step hr (hk _ hH)

/-! ## A loop that fills the list -/

/-- A loop of both sides that appends names, against a loop function of the
port that returns the list. `val` is the count and the array in the C
side's state. -/
theorem Sim.fill_loop {σ : Type} {rg : σ → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec)}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec → Aeneas.Std.Result γ}
    {qs : List (Nat × List NameVec)} (K : Nat) (num : β → I32) (arr : β → Ptr)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s →
      Sim (Round (fun b M r => ∃ w, r = rk w ∧ NamesFilled m qs (num b) (arr b) M w ∧ w.val.length ≤ K)
        (fun s => rg s >>= rk) Inv μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M w, NamesFilled m qs (num b) (arr b) M w → w.val.length ≤ K →
      Sim P (fun f => k f b) M (rk w)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind Inv μ _ hI hbody fun b M h => by
    obtain ⟨w, hw, h1, h2⟩ := h
    rw [hw]
    exact hk b M w h1 h2

/-- The port's last call, as one with something after it. -/
theorem Sim.port_end {c : Nat → Achates.M α} (h : Sim P c M (r >>= Aeneas.Std.Result.ok)) :
    Sim P c M r := by
  have h1 : r >>= Aeneas.Std.Result.ok = r := bind_pure r
  rwa [h1] at h

/-- `Sim.fill_loop` where the port's loop gives back the world too, of type
`W`. -/
theorem Sim.fill_loop_world {σ W : Type}
    {rg : σ → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec × W)}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec × W → Aeneas.Std.Result γ}
    {qs : List (Nat × List NameVec)} (K : Nat) (num : β → I32) (arr : β → Ptr)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s →
      Sim (Round (fun b M r => ∃ w h, r = rk (w, h) ∧ NamesFilled m qs (num b) (arr b) M w ∧
          w.val.length ≤ K)
        (fun s => rg s >>= rk) Inv μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M w h, NamesFilled m qs (num b) (arr b) M w → w.val.length ≤ K →
      Sim P (fun f => k f b) M (rk (w, h))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind Inv μ _ hI hbody fun b M h => by
    obtain ⟨w, h, hw, h1, h2⟩ := h
    rw [hw]
    exact hk b M w h h1 h2

/-- A loop of both sides that looks for something and changes nothing,
against a loop function of the port that says whether it was found. `val`
is the answer in the C side's state. -/
theorem Sim.find_loop {σ : Type} {rg : σ → Aeneas.Std.Result Bool}
    {rk : Bool → Aeneas.Std.Result γ} (val : β → Bool) (Inv : β → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hI : Inv b s)
    (hbody : ∀ b s, Inv b s →
      Sim (Round (fun b M' r => r = rk (val b) ∧ M' = M) (fun s => rg s >>= rk)
        (fun b M' s => Inv b s ∧ M' = M) μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b, Sim P (fun f => k f b) M (rk (val b))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind (fun b M' s => Inv b s ∧ M' = M) μ (fun b M' r => r = rk (val b) ∧ M' = M)
    ⟨hI, rfl⟩
    (fun b M' s h => by
      obtain ⟨h, h1⟩ := h
      rw [h1]
      exact hbody b s h)
    fun b _ h => by
      rw [h.1, h.2]
      exact hk b

/-! ## The port's side -/

theorem row_index {δ : Type} (V : Aeneas.Std.alloc.vec.Vec δ) (i : Aeneas.Std.Usize)
    (h : i.val < V.val.length) :
    Aeneas.Std.Slice.index_usize (Aeneas.Std.alloc.vec.Vec.deref V) i = .ok V.val[i.val] := by
  have hd : (Aeneas.Std.alloc.vec.Vec.deref V).val = V.val := Tree.deref_val V
  obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.Slice.index_usize_spec
    (Aeneas.Std.alloc.vec.Vec.deref V) i (by
      rw [Aeneas.Std.Slice.length, hd]
      exact h))
  rw [hz, hzv]
  congr 1
  exact List.getElem_of_eq hd _

/-- The port's copy of a string. -/
theorem clone_name (v : NameVec) :
    Aeneas.Std.alloc.vec.CloneVec.clone Aeneas.Std.core.clone.CloneU8 v = .ok v := by
  unfold Aeneas.Std.alloc.vec.CloneVec.clone
  simp only [Aeneas.Std.Slice.clone, list_clone_u8, Aeneas.Std.bind_ok, result_bind_ok]
  congr 1
  refine (Aeneas.Std.alloc.vec.Vec.eq_iff _ _).mpr ?_
  exact Aeneas.Std.Slice.from_val _ _

theorem list_index_zero {δ : Type} (V : Aeneas.Std.alloc.vec.Vec δ) (h : 0 < V.val.length) :
    Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice δ) V 0#usize =
      .ok V.val[0] := list_index V 0#usize h

end

end Equiv

/-- `sim_norm`, with the first operation of a block taken out of it. -/
macro "names_norm" : tactic => `(tactic| (
  sim_norm
  repeat (
    first
      | with_reducible refine Equiv.Sim.assoc ?_
      | with_reducible refine Equiv.Sim.val ?_
    sim_norm)))

/-- The reads of arrays of pointers that are next: the arrays are
hypotheses (`StrList`, `RowsAt`) of the goal's memory, the index is known
by a hypothesis on its value, and its bound by another. -/
macro "names_reads" : tactic => `(tactic| repeat (
  first
    | refine Equiv.Sim.step (Equiv.StrList.add_ptr (by assumption) (by assumption) (by assumption)) ?_
    | refine Equiv.Sim.step (Equiv.StrList.load_ptr (by assumption) (by assumption)) ?_
    | refine Equiv.Sim.step (Equiv.RowsAt.add_ptr (by assumption) (by assumption) (by assumption)) ?_
    | refine Equiv.Sim.step (Equiv.RowsAt.load_ptr (by assumption) (by assumption)) ?_
    | refine Equiv.Sim.step (Equiv.StrList.add_ptr (k := 0) (by assumption) rfl (Nat.zero_le _)) ?_
    | refine Equiv.Sim.step (Equiv.StrList.load_ptr (k := 0) (by assumption) (Nat.zero_le _)) ?_
  names_norm))

/-- `omega` on the parts of a loop's state. -/
macro "names_omega" : tactic => `(tactic| ((try dsimp only); omega))

open Lean in
set_option hygiene false in
/-- `MP_TARRAY_GROW` and the address of the new entry, at the start of
`MP_TARRAY_APPEND`: `hF` is the list so far, `hl` its bound, and `hH` says
what the memory `M` with the grown array holds. -/
macro "names_room " hF:ident hl:term:max : tactic => `(tactic| (
  try (refine Equiv.Sim.once ?_; names_norm)
  refine Equiv.Sim.turn ?_
  names_norm
  refine Equiv.Sim.once ?_
  names_norm
  refine Equiv.Sim.room $hF $hl (fun b M hH => ?_)
  names_norm
  refine Equiv.Sim.step (Equiv.NamesHeld.slot hH ($hF).count (by omega)) ?_
  names_norm))

open Lean in
set_option hygiene false in
/-- The rest of `MP_TARRAY_APPEND` after the copy of the string, which `hD`
is about. -/
macro "names_put " hF:ident hl:term:max : tactic => `(tactic| (
  names_norm
  refine Equiv.Sim.put hD ($hF).short ($hF).noNul $hl (fun w M hF' hw => ?_)
  names_norm
  refine Equiv.Sim.next ($hF).count (by omega) (fun num' hn' => ?_)
  replace $hF := hF' num' hn'
  clear hF' hD hH
  names_norm
  refine Equiv.Sim.leaf ⟨_, rfl, ?_⟩
  names_norm))

open Lean in
set_option hygiene false in
/-- `MP_TARRAY_APPEND(.., p, num, talloc_strdup(p, x))` against the port's
`push`: `hF` and `hl` as in `names_room`, `x` that the string is a C string
of the memory `M` in which it is copied. `facts` are what the goal's reads
of `x` need in that memory, from `hH`. The new list is `hF` again and its
length `hw`. -/
macro "names_append " hF:ident hl:term:max &" string " x:term:max &" facts " t:tacticSeq : tactic => `(tactic| (
  names_room $hF $hl
  ($t)
  names_reads
  refine Equiv.Sim.dup hH $x (fun q M hD => ?_)
  names_put $hF $hl))

open Lean in
set_option hygiene false in
/-- `names_append` for a string literal: the port pushes the bytes of a
constant array, and `t` proves what the C string is (`static_text`). -/
macro "names_literal " hF:ident hl:term:max &" text " t:tacticSeq : tactic => `(tactic| (
  names_room $hF $hl
  refine Equiv.Sim.dup_push hH (Equiv.Named.lit (hH.cstr (by ($t))) (by decide +kernel))
    (fun q M hD => ?_)
  names_put $hF $hl))

open Lean in
set_option hygiene false in
/-- `MP_TARRAY_APPEND(.., p, num, NULL)`: the list `hF` ends, and `hH` holds
it. -/
macro "names_close " hF:ident hl:term:max : tactic => `(tactic| (
  names_room $hF $hl
  refine Equiv.Sim.close hH (Nat.le_refl _) (fun M hH => ?_)
  names_norm
  refine Equiv.Sim.next ($hF).count (by omega) (fun _ _ => ?_)
  names_norm
  refine Equiv.Sim.leaf ⟨_, rfl, ?_⟩
  names_norm))

open Lean in
set_option hygiene false in
/-- The theorem of a callee that returns a new list, one of `hs`, in a
memory that `hH` describes. -/
macro "names_theorem " "[" hs:ident,* "]" : tactic => do
  let ts ← hs.getElems.mapM fun h => `(tacticSeq| (
    apply $h <;> first
      | assumption
      | exact hH.statics h_statics
      | exact hH.parents))
  `(tactic| first $[| $ts]*)
