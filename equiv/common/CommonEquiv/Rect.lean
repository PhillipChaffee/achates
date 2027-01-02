import CommonRec
import Equiv.SimHeld
import Equiv.Tags
import Equiv.BstrRef
import Equiv.SimTags
import Equiv.SimWidth
import Equiv.MatchPort
import Equiv.Image

/-!
# Rectangles read and written in place

`struct mp_rect` is four `int`s. A function of `common/common.c` reads and
writes them one by one, in its caller's memory and in locals that start
without a value.

* `Cells M b o f`: the rectangle at byte `o` of block `b`, of which `f` says
  which members have a value and which.
* `Work m n rs M`: a function called at `m` with `n` locals has written only
  the regions `rs` of its caller's memory.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Rect

abbrev Members := Nat → Option I32

/-- The port's rectangle as the four members. -/
def full (v : rmpv_common.common.MpRect) : Members
  | 0 => some ⟨v.x0.bv⟩
  | 1 => some ⟨v.y0.bv⟩
  | 2 => some ⟨v.x1.bv⟩
  | 3 => some ⟨v.y1.bv⟩
  | _ => none

/-- `f` with the member `k` being `x`. -/
def set (f : Members) (k : Nat) (x : I32) : Members := fun i => if i = k then some x else f i

def Cells (M : Mem) (b : Nat) (o : Int) (f : Members) : Prop :=
  ∀ k, k < 4 → AddOk M b o 1 ((4 * k : Nat) : Int) ∧ ∀ x, f k = some x → FieldIs M (.obj b o) ((4 * k : Nat) : Int) I32 x

structure Work (m : Mem) (n : Nat) (rs : List (Ptr × Nat)) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i (h : i < m.blocks.size), ∃ blk', M.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧ blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?
  new : ∀ i (h : i < M.blocks.size), m.blocks.size + n ≤ i → M.blocks[i].live = false

section
variable {m M M' : Mem} {n b b' : Nat} {o o' : Int} {f : Members} {rs rs' : List (Ptr × Nat)}

theorem Work.start : Work m 0 rs m :=
  ⟨Nat.le_refl _, fun i h => ⟨_, Array.getElem?_eq_getElem h, rfl, rfl, fun _ _ => rfl⟩, fun i h h' => by omega⟩

/-- One more local. -/
theorem Work.local (h : Work m n rs M) (hs : M.blocks.size = m.blocks.size + n) (size : Nat) (hz : size < Mem.allocLimit) :
    ∃ M', (Mem.alloca size 4).run M = .ok (.obj (m.blocks.size + n) 0, M') ∧ Work m (n + 1) rs M' ∧
      M'.blocks.size = m.blocks.size + (n + 1) ∧ (∀ i, i < m.blocks.size + n → M'.blocks[i]? = M.blocks[i]?) ∧
      AccessOk M' (m.blocks.size + n) 0 size 4 true := by
  refine ⟨_, by rw [← hs]; exact s_alloca_lt size 4 M hz, ⟨?_, fun i hi => ?_, fun i hi h' => ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · simp only [Array.size_push]; omega
  · obtain ⟨blk', h1, rest⟩ := h.old i hi
    refine ⟨blk', ?_, rest⟩
    show (M.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
    exact h1
  · simp only [Array.size_push] at hi; omega
  · simp only [Array.size_push]; omega
  · show (M.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · unfold AccessOk
    rw [← hs, show ({ M with blocks := M.blocks.push _ } : Mem).blocks[M.blocks.size]? = some _ from Array.getElem?_push_size]
    exact ⟨rfl, le_refl _, by simp, fun _ => rfl, Or.inr ⟨by simp, by simp⟩⟩

/-- A store, or a callee's. -/
theorem Work.write (h : Work m n rs M) (hu : UnchangedIn M M' rs') (hw : ∀ i, i < m.blocks.size → Within i rs' rs) :
    Work m n rs M' := by
  have hs := h.size
  refine ⟨Nat.le_trans hs hu.1, fun i hi => ?_, fun i hi h' => ?_⟩
  · obtain ⟨b1, h1, h2, h3, h4⟩ := h.old i hi
    obtain ⟨b2, k1, k2, k3, k4⟩ := unchangedIn_some hu h1
    refine ⟨b2, k1, ?_, k3.trans h3, fun j hj => (k4 j (hw i hi j hj)).trans (h4 j hj)⟩
    rw [← h2, ← k2]
  · by_cases hlt : i < M.blocks.size
    · obtain ⟨b2, k1, k2, -, -⟩ := unchangedIn_some hu (Array.getElem?_eq_getElem hlt)
      have := h.new i hlt h'
      rw [Array.getElem?_eq_getElem hi] at k1
      cases k1
      rw [← this, ← k2]
    · exact hu.2.2 i hi (by omega)

/-- The function's end. -/
theorem Work.pop (h : Work m n rs M) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ UnchangedIn m M' rs ∧
      ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hs := h.size
  have hsame : ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by rw [hget, ite_eq_right (by omega)]
  refine ⟨M', hrun, ⟨by omega, fun i hi => ?_, fun i hi h' => ?_⟩, hsame⟩
  · rw [hsame i hi]; exact h.old i hi
  · have h1 := hget i
    rw [Array.getElem?_eq_getElem hi] at h1
    have hlt : i < M.blocks.size := by omega
    rw [Array.getElem?_eq_getElem hlt] at h1
    split at h1
    · cases h1' : M'.blocks[i]
      rw [h1'] at h1
      cases Option.some.inj h1
      rfl
    · rw [Option.some.inj h1]
      exact h.new i hlt (by omega)

theorem Work.done (h : Work m 0 rs M) : UnchangedIn m M rs :=
  ⟨h.size, h.old, fun i hi h' => h.new i hi h'⟩

/-! ## Members read and written -/

theorem Cells.add (h : Cells M b o f) {k : Nat} (hk : k < 4) :
    (Ptr.add (.obj b o) 1 ((4 * k : Nat) : Int)).run M = .ok (.obj b (o + ((4 * k : Nat) : Int)), M) := by
  rw [s_add (h k hk).1]
  simp

theorem Cells.load (h : Cells M b o f) {k : Nat} (hk : k < 4) {x : I32} (hx : f k = some x) :
    (Mem.load I32 (.obj b (o + ((4 * k : Nat) : Int)))).run M = .ok (x, M) :=
  (Tree.FieldIs.runs ((h k hk).2 x hx)).2

/-- The first member is at the rectangle's own address. -/
theorem Cells.load0 (h : Cells M b o f) {x : I32} (hx : f 0 = some x) : (Mem.load I32 (.obj b o)).run M = .ok (x, M) := by
  have := h.load (k := 0) (by decide) hx
  simpa using this

theorem Cells.of {x0 y0 x1 y1 : I32} (h : FieldIs M (.obj b o) 0 I32 x0 ∧ FieldIs M (.obj b o) 4 I32 y0 ∧ FieldIs M (.obj b o) 8 I32 x1 ∧
    FieldIs M (.obj b o) 12 I32 y1) (hf : f 0 = some x0 ∧ f 1 = some y0 ∧ f 2 = some x1 ∧ f 3 = some y1) : Cells M b o f := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨f0, f1, f2, f3⟩ := hf
  have key : ∀ (k : Nat) (x : I32), FieldIs M (.obj b o) ((4 * k : Nat) : Int) I32 x → f k = some x →
      AddOk M b o 1 ((4 * k : Nat) : Int) ∧ ∀ y, f k = some y → FieldIs M (.obj b o) ((4 * k : Nat) : Int) I32 y :=
    fun k x h e => ⟨((fieldIs_obj_iff ..).mp h).1, fun y hy => by rw [e] at hy; cases hy; exact h⟩
  intro k hk
  match k, hk with
  | 0, _ => exact key 0 _ h0 f0
  | 1, _ => exact key 1 _ h1 f1
  | 2, _ => exact key 2 _ h2 f2
  | 3, _ => exact key 3 _ h3 f3

theorem Cells.fields (h : Cells M b o f) {x0 y0 x1 y1 : I32}
    (hf : f 0 = some x0 ∧ f 1 = some y0 ∧ f 2 = some x1 ∧ f 3 = some y1) :
    FieldIs M (.obj b o) 0 I32 x0 ∧ FieldIs M (.obj b o) 4 I32 y0 ∧ FieldIs M (.obj b o) 8 I32 x1 ∧
      FieldIs M (.obj b o) 12 I32 y1 :=
  ⟨(h 0 (by decide)).2 _ hf.1, (h 1 (by decide)).2 _ hf.2.1, (h 2 (by decide)).2 _ hf.2.2.1, (h 3 (by decide)).2 _ hf.2.2.2⟩

theorem wr_in (ho : 0 ≤ o) (bs : Array MByte) : UnchangedIn M (wr M b o bs) [(.obj b o, bs.size)] := by
  refine ⟨by rw [wr_size], fun i hi => ?_, fun i hi h' => by rw [wr_size] at hi; omega⟩
  rw [wr_getElem?, Array.getElem?_eq_getElem hi]
  split
  · refine ⟨_, rfl, rfl, Loop.size_write .., fun j hj => ?_⟩
    rename_i e
    have := hj _ (List.mem_singleton_self _)
    simp only [ApartAt] at this
    show (write _ _ _)[j]? = _
    rw [Loop.write_get, ite_eq_right (by omega)]
  · exact ⟨_, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A region that is part of another. -/
theorem within_part {p : Ptr} {k k' : Nat} {d : Int} (h0 : 0 ≤ d) (h1 : d + k' ≤ k) (i : Nat) (hp : p = .obj b (o + d)) :
    Within i [(p, k')] [(.obj b o, k)] := by
  subst hp
  intro j hj r hr
  cases List.mem_singleton.mp hr
  have := hj _ (List.mem_singleton_self _)
  simp only [ApartAt] at this ⊢
  omega

theorem Cells.lt (h : Cells M b o f) : b < M.blocks.size := by
  have := (h 0 (by decide)).1
  unfold AddOk at this
  split at this
  · rename_i hb; exact (Array.getElem?_eq_some_iff.mp hb).1
  · cases this

/-- The same rectangle where its block is the same. -/
theorem Cells.kept (h : Cells M b o f) (hb : M'.blocks[b]? = M.blocks[b]?) : Cells M' b o f := fun k hk =>
  ⟨(PastIn.of_eq (rs := []) hb).addOk (h k hk).1, fun x hx => Tree.fieldIs_local hb ((h k hk).2 x hx)⟩

/-- The same rectangle after a write apart from it. -/
theorem Cells.other (h : Cells M b o f) (hu : UnchangedIn M M' [(.obj b' o', n)])
    (ha : b ≠ b' ∨ o + 16 ≤ o' ∨ o' + n ≤ o) : Cells M' b o f := by
  intro k hk
  refine ⟨(PastIn.of_unchangedIn hu b).addOk (h k hk).1, fun x hx => ?_⟩
  refine (PastIn.of_unchangedIn hu b).fieldIs (fun r hr => ?_) ((h k hk).2 x hx)
  cases List.mem_singleton.mp hr
  simp only [ApartAt, CVal.size]
  omega

/-- A member stored, where the memory may be written. -/
theorem Cells.store (h : Cells M b o f) {k : Nat} (hk : k < 4) (x : I32) :
    (∃ u M', (Mem.store (.obj b (o + ((4 * k : Nat) : Int))) x).run M = .ok (u, M') ∧
      Cells M' b o (set f k x) ∧ UnchangedIn M M' [(.obj b o, 16)] ∧ M'.blocks.size = M.blocks.size ∧
      ∀ n al, AccessOk M b o n al true → AccessOk M' b o n al true) ∨
    ∃ e, (Mem.store (.obj b (o + ((4 * k : Nat) : Int))) x).run M = .error e ∧ Undefined e := by
  have hsz : (CVal.encode x).size = 4 := CStr.size_encode_sint x
  rw [run_store_if _ _ _ _ rfl]
  by_cases hacc : AccessOk M b (o + ((4 * k : Nat) : Int)) (CVal.encode x).size (CVal.align I32) true
  · left
    have h0 := (accessOk_facts hacc).1
    have hin : UnchangedIn M (wr M b (o + ((4 * k : Nat) : Int)) (CVal.encode x)) [(.obj b o, 16)] := by
      have := Work.write (m := M) (n := 0) Work.start (wr_in (M := M) (b := b) h0 (CVal.encode x)) fun i _ =>
        within_part (b := b) (o := o) (k := 16) (by omega) (by rw [hsz]; omega) i rfl
      exact this.done
    refine ⟨(), _, ite_eq_left hacc, fun j hj => ⟨(PastIn.of_unchangedIn hin b).addOk (h j hj).1, fun y hy => ?_⟩, hin, wr_size ..,
      fun n al => (PastIn.of_unchangedIn hin b).accessOk⟩
    unfold set at hy
    by_cases e : j = k
    · subst e
      rw [ite_eq_left rfl] at hy
      cases hy
      obtain ⟨blk, hb, h1, h2, h3, h4⟩ : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧
          0 ≤ o + ((4 * j : Nat) : Int) ∧ o + ((4 * j : Nat) : Int) + 4 ≤ blk.data.size ∧
          ((o + ((4 * j : Nat) : Int)).toNat % 4 = 0 ∧ blk.align % 4 = 0) := by
        rw [hsz] at hacc
        unfold AccessOk at hacc
        split at hacc
        · rename_i blk hb
          refine ⟨blk, hb, hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.2.resolve_left (by decide)⟩
        · cases hacc
      refine Tree.fieldIs_blk.mpr ⟨{ blk with data := write blk.data (o + ((4 * j : Nat) : Int)).toNat (CVal.encode x) },
        (wr_getElem? ..).trans (by rw [ite_eq_left ⟨h2, rfl⟩, hb, Option.map_some]), h1, h2, ?_, .inr h4, ?_⟩
      · show _ ≤ ((write _ _ _).size : Int)
        rw [Loop.size_write]
        exact h3
      · show CVal.decode ((write _ _ _).extract _ _) = _
        rw [extract_write_in _ _ _ _ _ (by omega) (by rw [hsz]; simp only [CVal.size]; omega) (by simp only [CVal.size]; omega), Nat.sub_self,
          Array.extract_eq_self_of_le (by rw [hsz]; simp only [CVal.size]; omega)]
        exact decode_encode_i32 x
    · rw [ite_eq_right e] at hy
      refine Tree.fieldIs_wr_apart ((h j hj).2 y hy) (.inr ?_)
      rw [hsz]
      simp only [CVal.size]
      omega
  · exact .inr ⟨_, ite_eq_right hacc, trivial⟩

theorem Cells.store0 (h : Cells M b o f) (x : I32) :
    (∃ u M', (Mem.store (.obj b o) x).run M = .ok (u, M') ∧
      Cells M' b o (set f 0 x) ∧ UnchangedIn M M' [(.obj b o, 16)] ∧ M'.blocks.size = M.blocks.size ∧
      ∀ n al, AccessOk M b o n al true → AccessOk M' b o n al true) ∨
    ∃ e, (Mem.store (.obj b o) x).run M = .error e ∧ Undefined e := by
  have := h.store (k := 0) (by decide) x
  simpa using this
/-! ## The same steps as the C side writes them -/

theorem Cells.at4 (h : Cells M b o f) : (Ptr.add (.obj b o) 1 4).run M = .ok (.obj b (o + 4), M) := h.add (k := 1) (by decide)
theorem Cells.at8 (h : Cells M b o f) : (Ptr.add (.obj b o) 1 8).run M = .ok (.obj b (o + 8), M) := h.add (k := 2) (by decide)
theorem Cells.at12 (h : Cells M b o f) : (Ptr.add (.obj b o) 1 12).run M = .ok (.obj b (o + 12), M) := h.add (k := 3) (by decide)
theorem Cells.load4 (h : Cells M b o f) {x : I32} (hx : f 1 = some x) : (Mem.load I32 (.obj b (o + 4))).run M = .ok (x, M) :=
  h.load (k := 1) (by decide) hx
theorem Cells.load8 (h : Cells M b o f) {x : I32} (hx : f 2 = some x) : (Mem.load I32 (.obj b (o + 8))).run M = .ok (x, M) :=
  h.load (k := 2) (by decide) hx
theorem Cells.load12 (h : Cells M b o f) {x : I32} (hx : f 3 = some x) : (Mem.load I32 (.obj b (o + 12))).run M = .ok (x, M) :=
  h.load (k := 3) (by decide) hx

/-- What a store into the rectangle leaves: the rectangle with the new
member, its other bytes' blocks as they were, and it can still be written. -/
def Stored (M : Mem) (b : Nat) (o : Int) (f : Members) (M' : Mem) : Prop :=
  Cells M' b o f ∧ UnchangedIn M M' [(.obj b o, 16)] ∧ M'.blocks.size = M.blocks.size ∧
    ∀ n al, AccessOk M b o n al true → AccessOk M' b o n al true

theorem Cells.put0 (h : Cells M b o f) (x : I32) : (∃ u M', (Mem.store (.obj b o) x).run M = .ok (u, M') ∧
    Stored M b o (set f 0 x) M') ∨ ∃ e, (Mem.store (.obj b o) x).run M = .error e ∧ Undefined e := h.store0 x
theorem Cells.put4 (h : Cells M b o f) (x : I32) : (∃ u M', (Mem.store (.obj b (o + 4)) x).run M = .ok (u, M') ∧
    Stored M b o (set f 1 x) M') ∨ ∃ e, (Mem.store (.obj b (o + 4)) x).run M = .error e ∧ Undefined e :=
  h.store (k := 1) (by decide) x
theorem Cells.put8 (h : Cells M b o f) (x : I32) : (∃ u M', (Mem.store (.obj b (o + 8)) x).run M = .ok (u, M') ∧
    Stored M b o (set f 2 x) M') ∨ ∃ e, (Mem.store (.obj b (o + 8)) x).run M = .error e ∧ Undefined e :=
  h.store (k := 2) (by decide) x
theorem Cells.put12 (h : Cells M b o f) (x : I32) : (∃ u M', (Mem.store (.obj b (o + 12)) x).run M = .ok (u, M') ∧
    Stored M b o (set f 3 x) M') ∨ ∃ e, (Mem.store (.obj b (o + 12)) x).run M = .error e ∧ Undefined e :=
  h.store (k := 3) (by decide) x

/-- The struct `mp_rect` at `p` is the port's `v`. -/
def At (m : Mem) (p : Ptr) (v : rmpv_common.common.MpRect) : Prop :=
  FieldIs m p 0 I32 ⟨v.x0.bv⟩ ∧ FieldIs m p 4 I32 ⟨v.y0.bv⟩ ∧ FieldIs m p 8 I32 ⟨v.x1.bv⟩ ∧ FieldIs m p 12 I32 ⟨v.y1.bv⟩

theorem At.cells {p : Ptr} {v : rmpv_common.common.MpRect} (h : At m p v) :
    ∃ b o, p = .obj b o ∧ Cells m b o (full v) := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := id h
  obtain ⟨b, o, e, -, -⟩ := run_add_ok_obj hq
  exact ⟨b, o, e, Cells.of (e ▸ h) ⟨rfl, rfl, rfl, rfl⟩⟩

theorem At.cells' {v : rmpv_common.common.MpRect} (h : At M (.obj b o) v) : Cells M b o (full v) :=
  Cells.of h ⟨rfl, rfl, rfl, rfl⟩
end

/-- The next step of the C side, where it reads one of the rectangles `h` and
`h'` are about. -/
macro "rect_read" h:term:max h':term:max : tactic => `(tactic| first
  | sim_by (Equiv.Rect.Cells.at4 $h) | sim_by (Equiv.Rect.Cells.at8 $h) | sim_by (Equiv.Rect.Cells.at12 $h)
  | sim_by (Equiv.Rect.Cells.at4 $h') | sim_by (Equiv.Rect.Cells.at8 $h') | sim_by (Equiv.Rect.Cells.at12 $h')
  | sim_by (Equiv.Rect.Cells.load0 $h rfl) | sim_by (Equiv.Rect.Cells.load4 $h rfl)
  | sim_by (Equiv.Rect.Cells.load8 $h rfl) | sim_by (Equiv.Rect.Cells.load12 $h rfl)
  | sim_by (Equiv.Rect.Cells.load0 $h' rfl) | sim_by (Equiv.Rect.Cells.load4 $h' rfl)
  | sim_by (Equiv.Rect.Cells.load8 $h' rfl) | sim_by (Equiv.Rect.Cells.load12 $h' rfl))

end Equiv.Rect
