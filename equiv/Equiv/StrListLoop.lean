import Equiv.StrList
import Equiv.LoopTactic
import Equiv.Write
/-!
# A walk over a NULL-terminated array of C strings

The loop of `bstr.c`'s `bstr_find_in_list0`, `for (int n = 0; list &&
list[n]; n++)`, against the port's walk of its slice of vectors with an
index. In a memory that keeps the list's blocks (the list is the caller's,
and the loop only reads it), the C side's `list + n` and its load are the
pointer at place `n` of the array (`strAt`), which is NULL exactly at the
end, and a C string with the bytes of the port's `n`-th vector before it.

Only the theorems whose script walks such a list import this module.
-/

namespace Equiv
open Achates

/-- The pointer at place `i` of the array at `p` in `m`, or NULL where the
read is not defined. -/
def strAt (m : Mem) (p : Ptr) (i : Nat) : Ptr :=
  match (do let q ← Ptr.add p 1 ((8 * i : Nat) : Int); Mem.load Ptr q : M Ptr).run m with
  | .ok (q, _) => q
  | .error _ => .null

/-- A field of an object, as the room for its offset and the read there
(`Locals.lean`'s `fieldIs_obj_iff`, which imports the world). -/
theorem strList_fieldIs_iff {α : Type} [CVal α] (m : Mem) (b : Nat) (o k : Int) (v : α) :
    FieldIs m (.obj b o) k α v ↔
      AddOk m b o 1 k ∧ (Mem.load α (.obj b (o + k))).run m = .ok (v, m) := by
  unfold FieldIs
  rw [run_add_if]
  constructor
  · rintro ⟨q, hq, hl⟩
    split at hq
    · rename_i hok
      simp only [Except.ok.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, -⟩ := hq
      simp only [Nat.cast_one, Int.mul_one] at hl
      exact ⟨hok, hl⟩
    · cases hq
  · rintro ⟨hok, hl⟩
    refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
    · simp only [hok, ite_true]
    · simpa only [Nat.cast_one, Int.mul_one] using hl

theorem strAt_of_fieldIs {m : Mem} {p q : Ptr} {i : Nat} (h : FieldIs m p ((8 * i : Nat) : Int) Ptr q) :
    strAt m p i = q := by
  obtain ⟨t, ht, hl⟩ := h
  unfold strAt
  simp only [StateT.run_bind, ht, Equiv.except_bind_ok, hl]

theorem StrList.obj {m : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) : ∃ b o, p = .obj b o := by
  obtain ⟨t, ht, -⟩ := h.2
  obtain ⟨b, o, rfl, -, -⟩ := run_add_ok_obj ht
  exact ⟨b, o, rfl⟩

theorem StrList.at {m : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) (i : Nat) (hi : i < l.length) :
    FieldIs m p ((8 * i : Nat) : Int) Ptr (strAt m p i) ∧ IsCStr m (strAt m p i) l[i].slice := by
  obtain ⟨q, hf, hc⟩ := h.1 i hi
  rw [strAt_of_fieldIs hf]
  exact ⟨hf, hc⟩

theorem StrList.last {m : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) : strAt m p l.length = .null :=
  strAt_of_fieldIs h.2

/-- The array's offsets up to its NULL are in its block. -/
theorem StrList.addOk {m : Mem} {b : Nat} {o : Int} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m (.obj b o) l) {k : Int} (h0 : 0 ≤ k) (h1 : k ≤ l.length) : AddOk m b o 8 k := by
  have hlast := h.2
  rw [strList_fieldIs_iff] at hlast
  obtain ⟨hok, -⟩ := hlast
  have ho : 0 ≤ o := by
    rcases Nat.eq_zero_or_pos l.length with hz | hp
    · unfold AddOk at hok
      split at hok
      · rw [hz] at hok; simp at hok; omega
      · exact hok.elim
    · obtain ⟨q, hf, -⟩ := h.1 0 hp
      rw [strList_fieldIs_iff] at hf
      obtain ⟨hok0, -⟩ := hf
      unfold AddOk at hok0
      split at hok0
      · simp at hok0; omega
      · exact hok0.elim
  unfold AddOk at hok ⊢
  split at hok
  · rename_i blk hb
    obtain ⟨hl, -, hs⟩ := hok
    refine ⟨hl, by omega, ?_⟩
    push_cast at hs
    omega
  · exact hok.elim

/-- The list's array is in a block of the memory. -/
theorem StrList.block_lt {m : Mem} {b : Nat} {o : Int}
    {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : StrList m (.obj b o) l) :
    b < m.blocks.size := by
  obtain ⟨_, hq, -⟩ := h.2
  obtain ⟨_, _, he, -, hok⟩ := run_add_ok_obj hq
  cases he
  unfold AddOk at hok
  split at hok
  · rename_i blk hb; exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact hok.elim

theorem StrList.add {m m' : Mem} {b : Nat} {o : Int} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m (.obj b o) l) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ l.length) :
    (Ptr.add (.obj b o) 8 k).run m' = .ok (.obj b (o + k * 8), m') := by
  have hok := h.addOk h0 h1
  apply s_add
  unfold AddOk at hok ⊢
  split at hok
  · rename_i blk hb
    have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    rw [hf b hlt, hb]
    exact hok
  · exact hok.elim

/-- A field read in a block the new memory kept as it was
(`FrameSteps.lean`'s `fieldIs_on`, whose module brings the steps of
`Fill` and `Measure` to every theorem that imports this one). -/
theorem strList_fieldIs_on {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o k : Int} {x : α}
    (h : m'.blocks[b]? = m.blocks[b]?) (hf : FieldIs m (.obj b o) k α x) :
    FieldIs m' (.obj b o) k α x := by
  obtain ⟨q, hq, hl⟩ := hf
  obtain ⟨_, _, he, rfl, hok⟩ := run_add_ok_obj hq
  cases he
  have hok' : AddOk m' b o 1 k := by
    unfold AddOk at hok ⊢
    rw [h]
    exact hok
  refine ⟨_, s_add hok', ?_⟩
  rw [run_load_if] at hl ⊢
  split at hl
  · rename_i ha
    have ha' : AccessOk m' b (o + k * ((1 : Nat) : Int)) (CVal.size α) (CVal.align α) false := by
      unfold AccessOk at ha ⊢
      rw [h]
      exact ha
    have hbo : bytesAt m' b (o + k * ((1 : Nat) : Int)) (CVal.size α) =
        bytesAt m b (o + k * ((1 : Nat) : Int)) (CVal.size α) := by
      simp only [bytesAt, blockOf, h]
    simp only [ha', ↓reduceIte, hbo]
    split at hl
    · cases hl
      rfl
    · cases hl
  · cases hl

theorem StrList.load {m m' : Mem} {b : Nat} {o : Int} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m (.obj b o) l) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ l.length) :
    (Mem.load Ptr (.obj b (o + k * 8))).run m' = .ok (strAt m (.obj b o) k.toNat, m') := by
  have hfi : FieldIs m (.obj b o) ((8 * k.toNat : Nat) : Int) Ptr (strAt m (.obj b o) k.toNat) := by
    rcases Nat.lt_or_ge k.toNat l.length with hlt | h_ge
    · exact (h.at k.toNat hlt).1
    · have he : k.toNat = l.length := by omega
      rw [he, h.last]
      exact h.2
  have hfi' := strList_fieldIs_on (hf b h.block_lt) hfi
  rw [strList_fieldIs_iff] at hfi'
  have hk : (((8 * k.toNat : Nat) : Int)) = k * 8 := by omega
  rw [hk] at hfi'
  exact hfi'.2

theorem StrList.bne_null {m : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) (i : Nat) (hi : i ≤ l.length) :
    (strAt m p i != Ptr.null) = decide (i < l.length) := by
  rcases Nat.lt_or_ge i l.length with hlt | h_ge
  · obtain ⟨-, hc⟩ := h.at i hlt
    obtain ⟨b, o, he⟩ := region_obj hc
    rw [he]
    simp [hlt]
  · have he : i = l.length := by omega
    subst he
    rw [h.last]
    simp

/-- The port's view of a vector's bytes holds them. -/
theorem vec_deref_val (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    (Aeneas.Std.alloc.vec.Vec.deref v).val = v.slice.val := by
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  rfl

theorem StrList.cstr {m m' : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?)
    (i j : Nat) (hij : i = j) (hj : j < l.length) :
    IsCStr m' (strAt m p i) (Aeneas.Std.alloc.vec.Vec.deref l[j]) := by
  subst hij
  have hc := (h.at i hj).2
  unfold IsCStr at hc ⊢
  rw [vec_deref_val]
  exact region_frame hc hf

/-- The list in a memory that kept the blocks of `m`: as a callee's
argument, where the caller has pushed its locals. -/
theorem StrList.frame {m m' : Mem} {p : Ptr} {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p l) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    StrList m' p l := by
  obtain ⟨b, o, rfl⟩ := h.obj
  have hb := h.block_lt
  refine ⟨fun i hi => ?_, strList_fieldIs_on (hf b hb) h.2⟩
  obtain ⟨q, hq, hc⟩ := h.1 i hi
  refine ⟨q, strList_fieldIs_on (hf b hb) hq, ?_⟩
  unfold IsCStr at hc ⊢
  exact region_frame hc hf

open Lean Elab Tactic Meta in
/-- Fails unless a hypothesis is a `StrList`: the guard of this module's
steps, which every theorem that imports it tries first at each step. -/
elab "strlist_in_scope" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Equiv.StrList 3 then return
  throwError "strlist_in_scope: no StrList hypothesis"

/-- Names the block `h_b` and offset `h_o` of the list a `StrList`
hypothesis `h` is about, and writes the pointer as `.obj h_b h_o`. -/
macro "strlist_cases " h:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (h.getId.toString ++ s))
  `(tactic| (
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_eq")⟩ := Equiv.StrList.obj $h
      subst $(mk "_eq")))

/-- The walk's steps on the C side: `list + n`, the load there, and the
test of the pointer loaded against NULL, in a memory that kept the list's
blocks (`loop_frame`) and with `n` within the list (`loop_arith`). -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (
      strlist_in_scope
      first
        | (rw [Equiv.StrList.add ?r ?f _ ?h0 ?h1]
           case r => assumption
           case f => loop_frame
           case h0 => loop_arith
           case h1 => loop_arith)
        | (rw [Equiv.StrList.load ?r ?f _ ?h0 ?h1]
           case r => assumption
           case f => loop_frame
           case h0 => loop_arith
           case h1 => loop_arith)
        | (rw [Equiv.StrList.bne_null ?r _ ?h]
           case r => assumption
           case h => loop_arith)))

/-- The pointer at place `n` of the list as a callee's C string argument:
the port's `n`-th vector, its index as the port computes it. -/
macro_rules
  | `(tactic| cstr_arg) => `(tactic| (
      strlist_in_scope
      refine Equiv.StrList.cstr (by assumption) ?f _ _ ?hij ?hj
      case f => loop_frame
      all_goals loop_arith))

/-- The caller's list as a callee's argument (`bstr_in_list0` passes its
list to `bstr_find_in_list0`). -/
macro_rules
  | `(tactic| strlist_arg) => `(tactic| (
      strlist_in_scope
      refine Equiv.StrList.frame (by assumption) ?_
      loop_frame))

end Equiv
