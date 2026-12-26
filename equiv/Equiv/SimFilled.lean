import Equiv.SimGrown

/-!
# A buffer of the function's own, filled byte by byte

A function that asks talloc for a block as large as its result may get and
writes the result from the front, a byte at a time through a pointer that
it moves on (`mp_url_escape`). The port pushes the same bytes onto a
vector. `Filled` is the world of such a function: its locals, what its
callees made (`Kin`), and the block `b`, whose first bytes are `w`.
-/

namespace Equiv
open Achates

/-- The world of a function called at `m`, with `n` locals, that fills its
block `b` of `cap` bytes from the front: it has written `w`. -/
structure Filled (par : Option Nat) (m : Mem) (n b cap : Nat) (w : List Aeneas.Std.U8)
    (M : Mem) : Prop where
  world : World (Kin par) m n M
  past : m.blocks.size + n ≤ b
  buf : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
    blk.data.size = cap ∧ ∀ i (h : i < w.length), blk.data[i]? = some (byte w[i])

section
variable {par : Option Nat} {m M M' : Mem} {n j b cap : Nat} {w : List Aeneas.Std.U8}
  {fr : List Slot}

theorem Filled.modify (h : Filled par m n b cap w M) (hj : j < n) (f : Block → Block) :
    Filled par m n b cap w { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have := h.past
  refine ⟨h.world.modify hj f, h.past, ?_⟩
  obtain ⟨blk, hb, h1⟩ := h.buf
  exact ⟨blk, by rw [Array.getElem?_modify, ite_eq_right (by omega)]; exact hb, h1⟩

instance : Quiet (Filled par m n b cap w) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.world.size, fun h => h.world.old, fun h hU =>
    ⟨h.world.trans hU, h.past, h.buf.imp fun _ hb => ⟨Loop.unchanged_get hU hb.1, hb.2⟩⟩⟩

/-- `talloc_size (ctx, cap)`: a block with nothing in it yet. -/
theorem St.new_block {ctx : Ptr} (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hn : fr.length = n) (hp : TallocParent m ctx) (hc : parentOf ctx = par) {size : U64}
    (hs : size.toNat < Mem.allocLimit) :
    ∃ b M', (Talloc.ta_alloc_size ctx size).run M = .ok (.obj b 0, M') ∧
      TallocParent M' (.obj b 0) ∧ m.blocks.size + n ≤ b ∧
      St (Filled par m n b size.toNat []) m.blocks.size fr M' := by
  refine ⟨_, _, run_ta_alloc_size (hS.tallocParent hp) size hs, ?_, ?_, ⟨⟨⟨?_, ?_, ?_, ?_⟩,
    hS.world.size, ?_⟩, ?_, fun M' j f hj _ hW => hW.modify (hn ▸ hj) f⟩⟩
  · exact tallocParent_obj (by simp) (by simp) (by simp)
  · have := hS.world.size
    omega
  · have := hS.world.size
    simp only [Array.size_push]
    omega
  · intro i hi
    have := hS.world.size
    simp only [Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)]
    exact hS.world.old i hi
  · intro i blk hi hb
    simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact fun _ => ⟨rfl, hc⟩
    · exact hS.world.past i blk hi hb
  · exact hS.world.dead
  · exact ⟨_, Array.getElem?_push_size, rfl, rfl, by simp, fun i h => by simp at h⟩
  · intro j s hj
    obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨blk, by simp only [Array.getElem?_push, ite_eq_right (show
      ¬ m.blocks.size + j = M.blocks.size by omega)]; exact hb, hs⟩

/-- `*out = x`, `out` being after what is written. -/
theorem St.put (hS : St (Filled par m n b cap w) m.blocks.size fr M) (hn : fr.length = n)
    (hw : w.length < cap) (x : Aeneas.Std.U8) :
    ∃ M', (Mem.store (.obj b (w.length : Int)) (Loop.cI8 x)).run M = .ok ((), M') ∧
      St (Filled par m n b cap (w ++ [x])) m.blocks.size fr M' := by
  obtain ⟨blk, hb, hl, hro, hsz, hd⟩ := hS.world.buf
  have hp := hS.world.past
  have he : CVal.encode (Loop.cI8 x) = #[byte x] := encode_i8 _
  have hrun : (Mem.store (.obj b (w.length : Int)) (Loop.cI8 x)).run M = _ :=
    run_storeBytes (bs := CVal.encode (Loop.cI8 x)) (al := 1) hb hl (by omega) (by
      rw [he, hsz]
      show (w.length : Int) + 1 ≤ _
      omega) hro (.inl (Nat.le_refl _))
  refine ⟨_, hrun, ⟨⟨⟨?_, ?_, ?_, hS.world.world.dead⟩, hp, ?_⟩, ?_,
    fun M' j f hj _ hW => hW.modify (hn ▸ hj) f⟩⟩
  · simpa only [Array.size_modify] using hS.world.world.size
  · intro i hi
    simp only [Array.getElem?_modify, ite_eq_right (show ¬ b = i by omega)]
    exact hS.world.world.old i hi
  · intro i blk' hi hb'
    simp only [Array.getElem?_modify] at hb'
    split at hb'
    · rename_i h
      subst h
      rw [hb] at hb'
      cases hb'
      exact hS.world.world.past b blk hi hb
    · exact hS.world.world.past _ _ hi hb'
  · refine ⟨{ blk with data := write blk.data ((w.length : Int)).toNat (CVal.encode (Loop.cI8 x)) },
      by simp only [Array.getElem?_modify, hb]; rfl, hl, hro, (size_write _ _ _).trans hsz,
      fun i h => ?_⟩
    rw [Loop.write_get, he, Int.toNat_natCast]
    simp only [List.length_append, List.length_singleton] at h
    show (if w.length ≤ i ∧ i < w.length + 1 ∧ i < blk.data.size then _ else _) = _
    by_cases hi : i < w.length
    · rw [ite_eq_right (by omega), hd i hi, List.getElem_append_left hi]
    · obtain rfl : i = w.length := by omega
      rw [ite_eq_left (by omega), Nat.sub_self]
      simp
  · intro j s hj
    obtain ⟨blk', hb', hs⟩ := hS.slots j s hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨blk', by simp only [Array.getElem?_modify, ite_eq_right (show
      ¬ b = m.blocks.size + j by omega)]; exact hb', hs⟩

/-- `out + 1`. -/
theorem St.next (hS : St (Filled par m n b cap w) m.blocks.size fr M) (hw : w.length < cap)
    (x : Aeneas.Std.U8) : (Ptr.add (.obj b (w.length : Int)) 1 1).run M =
      .ok (.obj b ((w ++ [x]).length : Int), M) := by
  obtain ⟨blk, hb, hl, -, hsz, -⟩ := hS.world.buf
  have h := run_add (m := M) (b := b) (off := (w.length : Int)) (es := 1) (i := 1) hb hl
    (by omega) (by omega)
  simpa using h

/-- The bytes written, and the NUL after them, as the string the function
returns. -/
theorem St.filled_str {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hS : St (Filled par m n b cap (v.val ++ [⟨0⟩])) m.blocks.size fr M) (hn : fr.length = n) :
    St (World (Kin par) m n) m.blocks.size fr M ∧ IsCStr M (.obj b 0) v.slice := by
  refine ⟨⟨hS.world.world, hS.slots, fun M' j f hj _ hW => hW.modify (hn ▸ hj) f⟩, ?_⟩
  obtain ⟨blk, hb, hl, -, -, hd⟩ := hS.world.buf
  refine ⟨b, 0, blk, rfl, hb, hl, Int.le_refl _, ?_, fun i hi => ?_⟩
  · have h1 := hd v.val.length (by simp)
    have h2 := (Array.getElem?_eq_some_iff.mp h1).1
    simp only [List.length_append, List.length_singleton]
    show (0 : Int) + ((v.val.length + 1 : Nat) : Int) ≤ _
    omega
  · rw [Int.toNat_zero, Nat.zero_add]
    exact hd i hi

end
end Equiv
