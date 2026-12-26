import Equiv.Freed
import Equiv.LoopStore
import Equiv.SimCStr
import Equiv.SimHandOn
import Equiv.SimSplit
import Equiv.SplitPort
import Equiv.StrListLoop
import Equiv.TreeGrow

/-!
# A function that keeps the parts of a string in a talloc array of its own

`mp_match_lang` takes a string apart at `-`, one part after another, and
appends each part, a `struct bstr`, to an array under a talloc context it
made itself (`MP_TARRAY_APPEND`). It then compares the parts with those of
each string of a list, and frees the context, and the array with it. The
port keeps the parts as pairs of a start and a length.

* `Parts m n c q d` is the world of such a function: the caller's blocks
  are as they were, and past the `n` locals two blocks are live, the
  context `c` and the array `q` under it, whose bytes are `d`.
  `St.parts_begin` makes the context, `St.parts_grow` moves the array to a
  larger block, `St.parts_put` and `St.parts_at` write and read an element,
  and `St.parts_free` frees the context, which leaves the caller's memory
  as it was.
* `PartsAt m s l d`: the first elements of `d` are the views of the
  caller's memory that the pairs `l` cut out of `s`.

`Equiv/SimMatch.lean` has the script that uses them.
-/

namespace Equiv
open Achates

/-- A step whose operation is given the fuel and does not run on it. -/
theorem Sim.step_fuel {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m m' : Mem}
    {r : Aeneas.Std.Result γ} {x : Nat → M β} {k : Nat → β → M α} {a : β}
    (hx : ∀ f, (x f).run m = .ok (a, m')) (h : Sim P (fun f => k f a) m' r) :
    Sim P (fun f => x f >>= k f) m r :=
  Sim.cut (Q := fun b M _ => b = a ∧ M = m') (.inl ⟨0, a, m', fun f _ => hx f, rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact h)

/-- A loop that ends with its first round (`do { .. } while (0)`), against
no step of the port: `Q` holds of the memory after it. -/
theorem Sim.loop_one {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {r : Aeneas.Std.Result γ} {body : Nat → Unit → PUnit → M (ForInStep PUnit)}
    {k : Nat → PUnit → M α} (Q : Mem → Prop)
    (hbody : Sim (fun x M (_ : Aeneas.Std.Result γ) => x = .done ⟨⟩ ∧ Q M)
      (fun f => body f () ⟨⟩) m r)
    (hk : ∀ M, Q M → Sim P (fun f => k f ⟨⟩) M r) :
    Sim P (fun f => forIn (Fuel.mk f) ⟨⟩ (body f) >>= k f) m r := by
  refine Sim.loop_alone (σ := Unit) (fun _ M _ => M = m) (fun _ => 0) (fun _ M _ => Q M)
    (s := ()) rfl ?_ fun _ M h => hk M h
  rintro _ _ _ rfl
  refine hbody.mono ?_
  rintro _ M ⟨rfl, h⟩
  exact h

/-! ## The world of the function -/

/-- An allocation under the block `c` whose bytes are `d`. -/
def ChildOf (c : Nat) (d : Array MByte) (blk : Block) : Prop :=
  blk.live = true ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.kind = .talloc ∧
    blk.parent = some c ∧ blk.dtor = none ∧ blk.data = d

/-- The memory `M` inside a function called at `m`, with `n` locals, that
holds a talloc context `c` of its own and an array `q` under it with the
bytes `d`, or no array yet. -/
structure Parts (m : Mem) (n c : Nat) (q : Ptr) (d : Array MByte) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  bare : ∀ j blk, j < n → M.blocks[m.blocks.size + j]? = some blk → blk.parent = none
  later : m.blocks.size + n ≤ c
  ctx : ∃ blk, M.blocks[c]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.parent = none ∧ blk.dtor = none
  arr : (q = .null ∧ d = #[]) ∨ ∃ a blk, q = .obj a 0 ∧ m.blocks.size + n ≤ a ∧ a ≠ c ∧
    M.blocks[a]? = some blk ∧ ChildOf c d blk
  past : ∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → i ≠ c → parentOf q ≠ some i →
    blk.live = false

section
variable {m M M' : Mem} {n c j k : Nat} {q : Ptr} {d : Array MByte} {fr : List Slot}

theorem Parts.modify (h : Parts m n c q d M) (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Parts m n c q d { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hc := h.later
  have hne : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  refine ⟨by simpa only [Array.size_modify] using h.size, fun i hi => ?_, fun i blk hi hb => ?_, hc,
    ?_, ?_, fun i blk hi hb => ?_⟩
  · exact (hne i (by omega)).trans (h.old i hi)
  · by_cases he : i = j
    · subst he
      simp only [Array.getElem?_modify, ite_true] at hb
      cases hM : M.blocks[m.blocks.size + i]? with
      | none => rw [hM] at hb; cases hb
      | some blk0 =>
        rw [hM] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        exact (congrArg Block.parent (hd blk0 hM)).trans (h.bare i blk0 hi hM)
    · exact h.bare i blk hi ((hne _ (by omega)).symm.trans hb)
  · obtain ⟨blk, hb, hp⟩ := h.ctx
    exact ⟨blk, (hne _ (by omega)).trans hb, hp⟩
  · rcases h.arr with h1 | ⟨a, blk, h1, h2, h3, hb, h4⟩
    · exact .inl h1
    · exact .inr ⟨a, blk, h1, h2, h3, (hne _ (by omega)).trans hb, h4⟩
  · exact h.past i blk hi ((hne _ (by omega)).symm.trans hb)

theorem Parts.trans (h : Parts m n c q d M) (hU : Unchanged M M') : Parts m n c q d M' := by
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  have hsz := h.size
  refine ⟨Nat.le_trans hsz hU.1, fun i hi => ?_, fun i blk hi hb => ?_, h.later, ?_, ?_,
    fun i blk hi hb h1 h2 => ?_⟩
  · rw [hold i (by omega), h.old i hi]
  · exact h.bare i blk hi ((hold _ (by omega)).symm.trans hb)
  · obtain ⟨blk, hb, hp⟩ := h.ctx
    exact ⟨blk, Loop.unchanged_get hU hb, hp⟩
  · rcases h.arr with h1 | ⟨a, blk, h1, h2, h3, hb, h4⟩
    · exact .inl h1
    · exact .inr ⟨a, blk, h1, h2, h3, Loop.unchanged_get hU hb, h4⟩
  · by_cases hlt : i < M.blocks.size
    · exact h.past i blk hi ((hold i hlt).symm.trans hb) h1 h2
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact hU.2.2 i hlt' (by omega)

instance : Quiet (Parts m n c q d) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.size, fun h => h.old, fun h hU => h.trans hU⟩

/-- The state in another such world, from a memory with the same locals. -/
theorem St.parts_to {W : Mem → Prop} (hS : St W m.blocks.size fr M) (hn : fr.length = n)
    {q' : Ptr} {d' : Array MByte} {c' : Nat} (hW : Parts m n c' q' d' M')
    (hl : ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]?) :
    St (Parts m n c' q' d') m.blocks.size fr M' := by
  subst hn
  refine ⟨hW, fun j s hj => ?_, fun M' j f hj hd hW => hW.modify hj hd⟩
  obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
  exact ⟨blk, (hl j (List.getElem?_eq_some_iff.mp hj).1).trans hb, hs⟩

/-! ## The context -/

/-- `talloc_new (NULL)` as the function's first call. -/
theorem St.parts_begin (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) :
    ∃ M', (Talloc.ta_new_context .null).run M = .ok (.obj (m.blocks.size + n) 0, M') ∧
      St (Parts m n (m.blocks.size + n) .null #[]) m.blocks.size fr M' := by
  have hW := hS.world
  have hsz := hW.size
  refine ⟨_, by unfold Talloc.ta_new_context
                rw [← hsz]
                exact run_ta_alloc_size (.inl rfl) 0 (by decide), ?_⟩
  refine hS.parts_to hn ?_ fun j hj => Array.getElem?_push_lt (by omega) |>.trans
    (Array.getElem?_eq_getElem (by omega)).symm
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun j blk hj hb => ?_, le_refl _,
    ⟨_, by rw [← hsz]; exact Array.getElem?_push_size, rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩,
    fun i blk hi hb hne => ?_⟩
  · rw [Array.getElem?_push, ite_eq_right (by omega)]
    exact hW.old i hi
  · rw [Array.getElem?_push, ite_eq_right (by omega)] at hb
    exact hW.bare _ blk (by omega) hb
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega

/-- The blocks `talloc_free` of the context frees. -/
theorem Parts.tree (h : Parts m n c q d M) (hm : ParentsIn m) {i : Nat} (hi : InTree M c i) :
    i = c ∨ parentOf q = some i := by
  induction hi with
  | root => exact .inl rfl
  | @child i j blk hb hl hk hp _ ih =>
    by_cases h1 : i = c
    · exact .inl h1
    by_cases h2 : parentOf q = some i
    · exact .inr h2
    exfalso
    have hjl : m.blocks.size + n ≤ j := by
      rcases ih with rfl | h3
      · exact h.later
      · rcases h.arr with ⟨rfl, -⟩ | ⟨a, -, rfl, ha, -⟩
        · cases h3
        · cases h3
          exact ha
    by_cases h3 : i < m.blocks.size
    · rw [h.old i h3, Array.getElem?_eq_getElem h3] at hb
      have := hm i h3 ((congrArg Block.live (Option.some.inj hb)).trans hl) j ((congrArg Block.parent (Option.some.inj hb)).trans hp)
      omega
    by_cases h4 : i < m.blocks.size + n
    · have := h.bare (i - m.blocks.size) blk (by omega)
        (by rw [show m.blocks.size + (i - m.blocks.size) = i by omega]; exact hb)
      rw [this] at hp
      cases hp
    · rw [h.past i blk (by omega) hb h1 h2] at hl
      cases hl

/-- `talloc_free` of the context, which frees the array too: nothing the
function made is left but its locals. -/
theorem St.parts_free (hS : St (Parts m n c q d) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) : ∃ M', (Talloc.ta_free (.obj c 0)).run M = .ok ((), M') ∧
      St (Still m n) m.blocks.size fr M' := by
  have hW := hS.world
  obtain ⟨cb, hcb, hcl, hck, hcp, hcd⟩ := hW.ctx
  have hlt := (Array.getElem?_eq_some_iff.mp hcb).1
  have hsz := hW.size
  have htree : ∀ i, i ∈ Talloc.descendants M c → i = c ∨ parentOf q = some i := fun i hi =>
    hW.tree hm ((mem_descendants hlt).mp hi)
  have hpast : ∀ i ∈ Talloc.descendants M c, m.blocks.size + n ≤ i := fun i hi => by
    rcases htree i hi with rfl | h
    · exact hW.later
    · rcases hW.arr with ⟨rfl, -⟩ | ⟨a, -, rfl, ha, -⟩
      · cases h
      · cases h
        exact ha
  refine ⟨killAll M (Talloc.descendants M c), ?_, ?_⟩
  · unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨c, cb, rfl, hcb, hcl, hck⟩), except_bind_ok,
      parentOf, StateT.run_get, except_pure]
    refine run_freeBlocks _ fun i hi blk hb => ?_
    rcases htree i hi with rfl | h
    · rw [hcb] at hb
      cases hb
      exact hcd
    · rcases hW.arr with ⟨rfl, -⟩ | ⟨a, ab, rfl, -, -, hab, hc⟩
      · cases h
      · cases h
        rw [hab] at hb
        cases hb
        exact hc.2.2.2.2.2.1
  · have hkeep : ∀ i, i < m.blocks.size + n →
        (killAll M (Talloc.descendants M c)).blocks[i]? = M.blocks[i]? := fun i hi => by
      rw [killAll_get, ite_eq_right fun h => absurd (hpast i h) (by omega)]
    subst hn
    refine ⟨⟨by rw [killAll_size]; exact hsz, fun i hi => (hkeep i (by omega)).trans (hW.old i hi),
      fun i blk hi hb => ?_, fun _ h => h⟩, fun j s hj => ?_, fun M' j f hj _ hW => hW.modify hj f⟩
    · rw [killAll_get] at hb
      split at hb
      · cases hM : M.blocks[i]? with
        | none => rw [hM] at hb; cases hb
        | some blk0 =>
          rw [hM] at hb
          cases hb
          rfl
      · rename_i hni
        have hroot : c ∈ Talloc.descendants M c := (mem_descendants hlt).mpr .root
        refine hW.past i blk hi hb (fun h => hni (h ▸ hroot)) fun h => hni ?_
        rcases hW.arr with ⟨rfl, -⟩ | ⟨a, ab, rfl, -, -, hab, hc⟩
        · cases h
        · cases h
          exact (mem_descendants hlt).mpr (.child hab hc.1 hc.2.2.2.1 hc.2.2.2.2.1 .root)
    · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
      exact ⟨blk, (hkeep _ (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)).trans hb, hs⟩

/-! ## The array -/

theorem St.parts_size (hS : St (Parts m n c q d) k fr M) :
    (Talloc.ta_get_size q).run M = .ok (UInt.ofNat 64 d.size, M) := by
  rcases hS.world.arr with ⟨rfl, rfl⟩ | ⟨a, blk, rfl, -, -, hb, hl, -, -, hk, -, -, rfl⟩
  · rfl
  · exact run_ta_get_size_obj hb hl hk

/-- The pointer to the array reads back as itself. -/
theorem St.parts_code (hS : St (Parts m n c q d) k fr M) :
    CVal.decode (CVal.encode q) = .ok q := by
  rcases hS.world.arr with ⟨rfl, -⟩ | ⟨a, -, rfl, -⟩
  · exact decode_encode_null
  · exact CStr.decode_encode_obj _ _

/-- `talloc_realloc_size` of the array to a larger size: it moves to a new
block, which starts with the bytes it had. -/
theorem St.parts_grow (hS : St (Parts m n c q d) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) {size : U64} (h1 : d.size < size.toNat) (h2 : size.toNat < Mem.allocLimit) :
    ∃ q' M', (Talloc.ta_xrealloc_size (.obj c 0) q size).run M = .ok (q', M') ∧
      (∀ loc, (Talloc.ta_dbg_set_loc q' loc).run M' = .ok (q', M')) ∧
      ∃ d', St (Parts m n c q' d') m.blocks.size fr M' ∧ d'.size = size.toNat ∧
        ∀ j, j < d.size → d'[j]? = d[j]? := by
  have hW := hS.world
  have hsz := hW.size
  obtain ⟨cb, hcb, hcl, hck, hcp, hcd⟩ := hW.ctx
  have hlt := (Array.getElem?_eq_some_iff.mp hcb).1
  have hctx : TallocParent M (.obj c 0) := .inr ⟨c, cb, rfl, hcb, hcl, hck⟩
  rcases hW.arr with ⟨rfl, rfl⟩ | ⟨a, blk, rfl, ha, hac, hb, hl, hro, hal, hk, hpar, hdt, rfl⟩
  · refine ⟨_, _, run_ta_realloc_null hctx size (by omega) h2, fun loc =>
      run_ta_dbg_set_loc (.inr ⟨_, _, rfl, Array.getElem?_push_size, rfl, rfl⟩) loc,
      Array.replicate size.toNat .undef, ?_, Array.size_replicate,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have hne : ∀ i, i < M.blocks.size → ∀ x : Block,
        (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi x => by
      rw [Array.getElem?_push, ite_eq_right (by omega)]
    refine hS.parts_to hn ?_ fun j hj => hne _ (by omega) _
    refine ⟨by simp only [Array.size_push]; omega, fun i hi => (hne i (by omega) _).trans (hW.old i hi),
      fun j blk hj hb => hW.bare j blk hj ((hne _ (by omega) _).symm.trans hb), hW.later,
      ⟨cb, (hne c hlt _).trans hcb, hcl, hck, hcp, hcd⟩,
      .inr ⟨_, _, rfl, hsz, by omega, Array.getElem?_push_size, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun i blk hi hb h3 h4 => ?_⟩
    have hi' := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at hi'
    have : i ≠ M.blocks.size := fun h => h4 (by rw [h]; rfl)
    exact hW.past i blk hi ((hne i (by omega) _).symm.trans hb) h3 (by simp [parentOf])
  · have hal' := (Array.getElem?_eq_some_iff.mp hb).1
    have hnew : (regrown M.blocks a blk size.toNat)[M.blocks.size]? = some (moved blk size.toNat) := by
      rw [regrown_getElem?, ite_eq_left rfl, Tree.reparent_other]
      show blk.parent ≠ some a
      rw [hpar]
      simp only [ne_eq, Option.some.injEq]
      omega
    have hsame : ∀ i b1, i ≠ a → M.blocks[i]? = some b1 → (b1.live = true → b1.parent ≠ some a) →
        (regrown M.blocks a blk size.toNat)[i]? = some b1 := fun i b1 hi hb1 hp => by
      have := (Array.getElem?_eq_some_iff.mp hb1).1
      rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_right (Ne.symm hi), hb1, Option.map_some,
        reparent_ne hp]
    refine ⟨_, _, run_ta_realloc_obj hb hl hk size (by omega) h2 (by omega), fun loc =>
      run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hnew, rfl, rfl⟩) loc, (moved blk size.toNat).data, ?_,
      moved_size _ _, fun j hj => ?_⟩
    · have hloc : ∀ j, j < n → (regrown M.blocks a blk size.toNat)[m.blocks.size + j]? =
          M.blocks[m.blocks.size + j]? := fun j hj => by
        have hjb : M.blocks[m.blocks.size + j]? = some M.blocks[m.blocks.size + j] :=
          Array.getElem?_eq_getElem (by omega)
        rw [hjb]
        exact hsame _ _ (by omega) hjb (fun _ => by rw [hW.bare j _ hj hjb]; exact nofun)
      refine hS.parts_to hn ?_ hloc
      refine ⟨by simp only [regrown_size]; omega, fun i hi => ?_,
        fun j blk hj hb => hW.bare j blk hj ((hloc j hj).symm.trans hb), hW.later,
        ⟨cb, hsame c cb (Ne.symm hac) hcb (fun _ => by rw [hcp]; exact nofun), hcl, hck, hcp, hcd⟩,
        .inr ⟨_, _, rfl, hsz, by omega, hnew, rfl, rfl, rfl, rfl, hpar, hdt, rfl⟩,
        fun i b1 hi hb1 h3 h4 => ?_⟩
      · have ho := hW.old i hi
        rw [Array.getElem?_eq_getElem hi]
        refine hsame i _ (by omega) (ho.trans (Array.getElem?_eq_getElem hi)) fun hl' hp => ?_
        have := hm i hi hl' a hp
        omega
      · have hi' := (Array.getElem?_eq_some_iff.mp hb1).1
        simp only [regrown_size] at hi'
        have hine : i ≠ M.blocks.size := fun h => h4 (by rw [h]; rfl)
        have hib : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem (by omega)
        rw [regrown_getElem?, ite_eq_right hine, hib] at hb1
        by_cases hia : a = i
        · rw [ite_eq_left hia] at hb1
          cases hb1
          rfl
        · rw [ite_eq_right hia] at hb1
          cases hb1
          rw [reparent_live]
          exact hW.past i _ hi hib h3 (by simpa [parentOf] using hia)
    · show (write (Array.replicate size.toNat .undef) 0 (blk.data.extract 0 (min blk.data.size size.toNat)))[j]? = _
      rw [Loop.write_get, ite_eq_left (by simp only [Array.size_extract, Array.size_replicate]; omega),
        Array.getElem?_extract, ite_eq_left (by omega)]
      simp

/-- The address of element `i` of the array. -/
theorem St.parts_ptr (hS : St (Parts m n c q d) k fr M) {i : I32} (h0 : 0 ≤ i.toInt)
    (h1 : 16 * (i.toInt + 1) ≤ d.size) :
    ∃ a, q = .obj a 0 ∧ (Ptr.add q 16 i.toInt).run M = .ok (.obj a (i.toInt * 16), M) := by
  rcases hS.world.arr with ⟨-, rfl⟩ | ⟨a, blk, rfl, -, -, hb, hl, -, -, -, -, -, rfl⟩
  · simp only [List.size_toArray, List.length_nil] at h1
    omega
  · refine ⟨a, rfl, ?_⟩
    have := s_add (m := M) (b := a) (off := 0) (es := 16) (i := i.toInt)
      (by unfold AddOk; rw [hb]; exact ⟨hl, by omega, by omega⟩)
    rw [this, Int.zero_add]
    rfl

/-- Element `i` of the array, read. -/
theorem St.parts_at (hS : St (Parts m n c q d) k fr M) {a : Nat} (hq : q = .obj a 0) {i : I32}
    (h0 : 0 ≤ i.toInt) (h1 : 16 * (i.toInt + 1) ≤ d.size) :
    (Mem.loadAgg (.obj a (i.toInt * 16)) 16 8).run M =
      .ok (⟨d.extract (16 * i.toInt.toNat) (16 * i.toInt.toNat + 16)⟩, M) := by
  rcases hS.world.arr with ⟨rfl, -⟩ | ⟨a, blk, rfl, -, -, hb, hl, -, hal, -, -, -, rfl⟩
  · cases hq
  cases hq
  have hacc : AccessOk M a (i.toInt * 16) 16 8 false := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, by omega, by push_cast; omega, nofun, .inr ⟨by omega, by rw [hal]⟩⟩
  rw [s_loadAgg hacc, blockOf_eq hb, show (i.toInt * 16).toNat = 16 * i.toInt.toNat by omega]

/-- Element `i` of the array, written. -/
theorem St.parts_put (hS : St (Parts m n c q d) m.blocks.size fr M) (hn : fr.length = n) {a : Nat}
    (hq : q = .obj a 0) {i : I32} (h0 : 0 ≤ i.toInt) (h1 : 16 * (i.toInt + 1) ≤ d.size) {v : Agg}
    (hv : v.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj a (i.toInt * 16)) v 8).run M = .ok ((), M') ∧
      St (Parts m n c q (write d (16 * i.toInt.toNat) v.bytes)) m.blocks.size fr M' := by
  have hW := hS.world
  rcases hW.arr with ⟨rfl, -⟩ | ⟨a, blk, rfl, ha, hac, hb, hl, hro, hal, hk, hpar, hdt, rfl⟩
  · cases hq
  cases hq
  have hacc : AccessOk M a (i.toInt * 16) v.bytes.size 8 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hv]; push_cast; omega, fun _ => hro, .inr ⟨by omega, by rw [hal]⟩⟩
  refine ⟨_, s_storeBytes hacc, ?_⟩
  rw [show (i.toInt * 16).toNat = 16 * i.toInt.toNat by omega]
  have hne : ∀ i, i ≠ a → ∀ f, (M.blocks.modify a f)[i]? = M.blocks[i]? := fun i hi f => by
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hi)]
  refine hS.parts_to hn ?_ fun j hj => hne _ (by omega) _
  refine ⟨by simpa only [Array.size_modify] using hW.size,
    fun i hi => (hne i (by omega) _).trans (hW.old i hi),
    fun j blk hj hb => hW.bare j blk hj ((hne _ (by omega) _).symm.trans hb), hW.later, ?_,
    .inr ⟨a, { blk with data := write blk.data (16 * i.toInt.toNat) v.bytes }, rfl, ha, hac, by
        rw [Array.getElem?_modify, ite_eq_left rfl, hb, Option.map_some],
      hl, hro, hal, hk, hpar, hdt, rfl⟩, fun i b1 hi hb1 h3 h4 => ?_⟩
  · obtain ⟨cb, hcb, hp⟩ := hW.ctx
    exact ⟨cb, (hne c (Ne.symm hac) _).trans hcb, hp⟩
  · exact hW.past i b1 hi ((hne i (fun h => h4 (by rw [h]; rfl)) _).symm.trans hb1) h3 h4

end

/-- A local lies in another block than a string of the caller's memory. -/
theorem IsCStr.other_local {m : Mem} {j : Nat} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m p s) : OtherBlock (.obj (m.blocks.size + j) 0) p := by
  obtain ⟨b, o, blk, rfl, hb, -⟩ := h
  rintro b1 o1 b2 o2 h1 h2
  cases h1
  cases h2
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-! ## The elements -/

/-- The first elements of the bytes `d` are the views of `m` that the
pairs `l`, each a start and a length, cut out of `s`. -/
def PartsAt (m : Mem) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (l : List (Aeneas.Std.Usize × Aeneas.Std.Usize)) (d : Array MByte) : Prop :=
  d.size < 2 ^ 26 ∧ 16 * l.length ≤ d.size ∧ ∀ i (h : i < l.length), l[i].1.val + l[i].2.val ≤ s.val.length ∧
    ∃ t : Aeneas.Std.Slice Aeneas.Std.U8, t.val = (s.val.drop l[i].1.val).take l[i].2.val ∧
      IsBstr m ⟨d.extract (16 * i) (16 * i + 16)⟩ t

section
variable {m : Mem} {s : Aeneas.Std.Slice Aeneas.Std.U8}
  {l : List (Aeneas.Std.Usize × Aeneas.Std.Usize)} {d d' : Array MByte}

theorem partsAt_nil : PartsAt m s [] #[] :=
  ⟨by decide, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem extract_same_of {a a' : Array MByte} {lo hi : Nat} (h : ∀ j, lo ≤ j → j < hi → a'[j]? = a[j]?) :
    a'.extract lo hi = a.extract lo hi := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract]
  by_cases hi' : lo + i < hi
  · have := h (lo + i) (by omega) hi'
    split <;> split <;> first | exact this | skip
    · have h2 : a[lo + i]? = none := Array.getElem?_eq_none (by omega)
      exact this.trans h2
    · have h2 : a'[lo + i]? = none := Array.getElem?_eq_none (by omega)
      exact this.symm.trans h2 |>.symm
    · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The elements in a block that starts with the same bytes. -/
theorem PartsAt.grown (h : PartsAt m s l d) (hs : d.size ≤ d'.size) (hb : d'.size < 2 ^ 26)
    (hd : ∀ j, j < d.size → d'[j]? = d[j]?) : PartsAt m s l d' := by
  refine ⟨hb, Nat.le_trans h.2.1 hs, fun i hi => ?_⟩
  obtain ⟨h1, t, h2, h3⟩ := h.2.2 i hi
  have := h.2.1
  exact ⟨h1, t, h2, by rw [extract_same_of fun j _ hj => hd j (by omega)]; exact h3⟩

/-- One more element, stored after the last. -/
theorem PartsAt.push (h : PartsAt m s l d) (hs : 16 * (l.length + 1) ≤ d.size)
    {a b : Aeneas.Std.Usize} (hab : a.val + b.val ≤ s.val.length)
    {t : Aeneas.Std.Slice Aeneas.Std.U8} (ht : t.val = (s.val.drop a.val).take b.val) {v : Agg}
    (hv : IsBstr m v t) : PartsAt m s (l ++ [(a, b)]) (write d (16 * l.length) v.bytes) := by
  have hsz := hv.1
  refine ⟨by simpa only [Loop.size_write] using h.1,
    by simp only [List.length_append, List.length_singleton, Loop.size_write]; omega,
    fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases he : i < l.length
  · obtain ⟨h1, t, h2, h3⟩ := h.2.2 i he
    rw [List.getElem_append_left he]
    refine ⟨h1, t, h2, ?_⟩
    rw [extract_same_of (a := d) fun j _ hj => by rw [Loop.write_get, ite_eq_right (by omega)]]
    exact h3
  · obtain rfl : i = l.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    refine ⟨hab, t, ht, ?_⟩
    rw [Equiv.extract_write_same _ _ _ 16 hsz (by omega)]
    exact hv

/-- The C side's test for no room for element `n` in the array. -/
theorem parts_full {n k : Nat} (hn : n < 2 ^ 20) (hk : k < 2 ^ 26) :
    decide (SInt.toU 64 (SInt.ofInt 32 (n : Int)) ≥ UInt.ofNat 64 ((UInt.ofNat 64 k).toNat / 16)) =
      decide (k < 16 * (n + 1)) := by
  rw [Tree.toU64_ofInt32 n (by omega)]
  have h1 : (UInt.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have h2 : (UInt.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have h3 : (UInt.ofNat 64 (k / 16)).toNat = k / 16 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  refine decide_eq_decide.mpr ?_
  show (UInt.ofNat 64 (k / 16)).toNat ≤ (UInt.ofNat 64 n).toNat ↔ _
  rw [h2, h3]
  omega

/-- The port's part `i` of the string, and the C side's element `i`. -/
theorem PartsAt.part (h : PartsAt m s l d) {ps : Aeneas.Std.Slice (Aeneas.Std.Usize × Aeneas.Std.Usize)}
    (hps : ps.val = l) {i : Aeneas.Std.Usize} (hi : i.val < l.length) :
    ∃ t, rmpv_misc.language.lang_part s ps i = .ok t ∧
      IsBstr m ⟨d.extract (16 * i.val) (16 * i.val + 16)⟩ t := by
  subst hps
  obtain ⟨h1, t, h2, h3⟩ := h.2.2 i.val hi
  refine ⟨t, ?_, h3⟩
  have hget : Aeneas.Std.Slice.index_usize ps i = .ok ps.val[i.val] := by
    unfold Aeneas.Std.Slice.index_usize
    rw [Aeneas.Std.Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  obtain ⟨a, b, hp⟩ : ∃ a b, ps.val[i.val] = (a, b) := ⟨_, _, rfl⟩
  rw [hp] at h1 h2 hget
  dsimp only at h1 h2
  obtain ⟨e, he, hev⟩ := usize_sum_ok (Nat.le_trans h1 s.property)
  obtain ⟨r, hr, hrv⟩ := slice_range_ok s a e (by omega) (by omega)
  unfold rmpv_misc.language.lang_part
  rw [hget, Aeneas.Std.bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, he, Aeneas.Std.bind_ok, hr]
  refine congrArg _ ((Aeneas.Std.Slice.eq_iff _ _).mpr ?_)
  rw [hrv, h2, hev, Nat.add_sub_cancel_left]

end

end Equiv
