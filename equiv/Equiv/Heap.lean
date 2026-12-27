import Equiv.Bits
import Equiv.Cells
import Equiv.Env
import Equiv.Kin
import Equiv.Open2
import Equiv.RingSteps
import Equiv.SimFrame
import Equiv.Parents

/-!
# A function that fills a struct and allocates under it

An `open` of a stream's backend is handed a `struct stream` that is an
allocation of its own, writes its members, and allocates what the backend
keeps under it. `Heap m n b E` is the world (`St`) of such a function,
called at `m`, with `n` locals and the struct in the block `b`:

* every other block of `m` is as it was;
* `E` lists the allocations the proof knows, each with what it knows of its
  block (`objS`, `txtS`), the struct among them;
* every live block made since is under the struct (`InTree`), a talloc
  allocation with no destructor, or memory of the world (`WorldBlock`).

There is a rule for each thing such a function does: a load or a store
through an allocation of `E`, a new allocation, a callee, an allocation
moved under another, one freed, and the end of the locals.
-/

namespace Equiv
open Achates

/-- The world of a function called at `m` that fills the allocation `b` and
allocates under it (see the top of the module). -/
structure Heap (m : Mem) (n b : Nat) (E : List (Nat × Slot)) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  root : (b < m.blocks.size ∨ m.blocks.size + n ≤ b) ∧ b < M.blocks.size
  old : ∀ i, i < m.blocks.size → i ≠ b → M.blocks[i]? = m.blocks[i]?
  ents : ∀ e ∈ E, (e.1 = b ∨ m.blocks.size + n ≤ e.1) ∧
    ∃ blk, M.blocks[e.1]? = some blk ∧ e.2 blk
  apart : (E.map Prod.fst).Nodup
  new : ∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → blk.live = true →
    (WorldBlock blk ∧ blk.parent = none) ∨
      (blk.kind = .talloc ∧ blk.dtor = none ∧ InTree M b i)
  parents : ParentsIn M
  stack : ∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + n → M.blocks[i]? = some blk →
    blk.parent = none

section
variable {m M M' : Mem} {n b : Nat} {E E' : List (Nat × Slot)}

theorem InTree.lt {r i : Nat} (h : InTree M r i) (hr : r < M.blocks.size) : i < M.blocks.size := by
  cases h with
  | root => exact hr
  | child hb => exact (Array.getElem?_eq_some_iff.mp hb).1

/-- A step that changes no block but in its bytes, and makes blocks under
those of the tree. -/
theorem Heap.step (h : Heap m n b E M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hmeta : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk →
      ∃ d, M'.blocks[i]? = some { blk with data := d })
    (hold : ∀ i, i < m.blocks.size → i ≠ b → M'.blocks[i]? = M.blocks[i]?)
    (hents : ∀ e ∈ E', (e.1 = b ∨ m.blocks.size + n ≤ e.1) ∧
      ∃ blk, M'.blocks[e.1]? = some blk ∧ e.2 blk)
    (hnd : (E'.map Prod.fst).Nodup)
    (hnew : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk →
      blk.live = true → (WorldBlock blk ∧ blk.parent = none) ∨
        (blk.kind = .talloc ∧ blk.dtor = none ∧ ∃ p, blk.parent = some p ∧ InTree M b p)) :
    Heap m n b E' M' := by
  have htree : ∀ {i}, InTree M b i → InTree M' b i := inTree_congr fun i blk _ hb hl hk => by
    obtain ⟨d, hd⟩ := hmeta i blk hb
    exact ⟨_, hd, hl, hk, rfl⟩
  refine ⟨Nat.le_trans h.size hsz, ⟨h.root.1, Nat.lt_of_lt_of_le h.root.2 hsz⟩,
    fun i hi hb => (hold i hi hb).trans (h.old i hi hb), hents, hnd, fun i blk hi hb hl => ?_,
    fun i hi hl q hq => ?_, fun i blk h1 h2 hb => ?_⟩
  · by_cases hM : i < M.blocks.size
    · obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM)
      obtain rfl := Option.some.inj (hb.symm.trans hd)
      rcases h.new i _ hi (Array.getElem?_eq_getElem hM) hl with ⟨hw, hp⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨hw, hp⟩
      · exact .inr ⟨h1, h2, htree h3⟩
    · rcases hnew i blk (by omega) hb hl with hw | ⟨h1, h2, p, h3, h4⟩
      · exact .inl hw
      · exact .inr ⟨h1, h2, .child hb hl h1 h3 (htree h4)⟩
  · have hb := Array.getElem?_eq_getElem hi
    by_cases hM : i < M.blocks.size
    · obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM)
      have he := Option.some.inj (hb.symm.trans hd)
      rw [he] at hl hq
      exact Nat.lt_of_lt_of_le (h.parents i hM hl q hq) hsz
    · rcases hnew i _ (by omega) hb hl with ⟨-, hp⟩ | ⟨-, -, p, h3, h4⟩
      · rw [hp] at hq; cases hq
      · rw [h3] at hq
        cases hq
        exact Nat.lt_of_lt_of_le (h4.lt h.root.2) hsz
  · have hM : i < M.blocks.size := Nat.lt_of_lt_of_le h2 h.size
    obtain ⟨d, hd⟩ := hmeta i _ (Array.getElem?_eq_getElem hM)
    obtain rfl := Option.some.inj (hb.symm.trans hd)
    exact (h.stack i M.blocks[i] h1 h2 (Array.getElem?_eq_getElem hM) : _)

theorem Heap.modify_local (h : Heap m n b E M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Heap m n b E { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hget : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  have hr := h.root
  refine h.step (by simp) (fun i blk hb => ?_) (fun i hi _ => hget i (by omega)) (fun e he => ?_)
    h.apart (fun i blk hi hb _ => ?_)
  · by_cases hi : i = m.blocks.size + j
    · subst hi
      refine ⟨(f blk).data, ?_⟩
      simp only [Array.getElem?_modify, if_pos, hb, Option.map_some, Option.some.injEq]
      exact congrArg (fun x : Block => { x with data := (f blk).data }) (hd blk hb)
    · exact ⟨blk.data, (hget i hi).trans hb⟩
  · obtain ⟨h1, blk, h2, h3⟩ := h.ents e he
    exact ⟨h1, blk, (hget _ (by omega)).trans h2, h3⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_modify] at this
    omega

end

/-! ## Inside the function -/

section
variable {m M M' : Mem} {n b : Nat} {E : List (Nat × Slot)} {fr : List Slot}

/-- The state after a step that keeps the locals. -/
theorem St.heap {E' : List (Nat × Slot)} (hS : St (Heap m n b E) m.blocks.size fr M)
    (hn : fr.length = n) (hW : Heap m n b E' M')
    (hloc : ∀ i, m.blocks.size ≤ i → i < m.blocks.size + n → M'.blocks[i]? = M.blocks[i]?) :
    St (Heap m n b E') m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rw [hloc _ (by omega) (by omega)]
    exact hS.slots j s hj, fun _ _ _ hj hd h => h.modify_local (hn ▸ hj) hd⟩

theorem Heap.ent (h : Heap m n b E M) {j : Nat} {i : Nat} {s : Slot} (hj : E[j]? = some (i, s)) :
    ∃ blk, M.blocks[i]? = some blk ∧ s blk := (h.ents _ (List.mem_of_getElem? hj)).2

theorem Heap.ent_at (h : Heap m n b E M) {j : Nat} {i : Nat} {s : Slot} (hj : E[j]? = some (i, s)) :
    i = b ∨ m.blocks.size + n ≤ i := (h.ents _ (List.mem_of_getElem? hj)).1

theorem Heap.ent_ne (h : Heap m n b E M) {j j' i : Nat} {s : Slot} {e : Nat × Slot}
    (hj : E[j]? = some (i, s)) (hj' : E[j']? = some e) (hne : j' ≠ j) : e.1 ≠ i := by
  have := (List.nodup_iff_getElem?_ne_getElem?.mp h.apart)
  intro he
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hl : j < (E.map Prod.fst).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hj).1
    exact this j' j hlt hl (by simp [hj, hj', he])
  · have hl : j' < (E.map Prod.fst).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hj').1
    exact this j j' hlt hl (by simp [hj, hj', he])

/-- An allocation the proof knows is under the struct. -/
theorem Heap.under (h : Heap m n b E M) {j i : Nat} {s : Slot} (hj : E[j]? = some (i, s))
    (hk : ∀ blk, s blk → blk.live = true ∧ blk.kind = .talloc) : InTree M b i := by
  obtain ⟨h1, blk, hb, hs⟩ := h.ents _ (List.mem_of_getElem? hj)
  rcases h1 with rfl | h1
  · exact .root
  · rcases h.new i blk h1 hb (hk _ hs).1 with ⟨⟨h2, -⟩, -⟩ | h2
    · rw [(hk _ hs).2] at h2; cases h2
    · exact h2.2.2

/-- A store through the allocation `i`. -/
theorem Heap.put (h : Heap m n b E M) {j i : Nat} {s s' : Slot} (hj : E[j]? = some (i, s))
    {d : Block → Array MByte} (hs : ∀ blk, s blk → s' { blk with data := d blk }) :
    Heap m n b (E.set j (i, s'))
      { M with blocks := M.blocks.modify i fun blk => { blk with data := d blk } } := by
  have hget : ∀ k, k ≠ i →
      (M.blocks.modify i fun blk => { blk with data := d blk })[k]? = M.blocks[k]? := fun k hk => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hk)]
  have hi := h.ent_at hj
  have hroot := h.root.1
  refine h.step (by simp) (fun k blk hb => ?_) (fun k hk hkb => hget k (by omega))
    (fun e he => ?_) ?_ (fun k blk hk hb _ => ?_)
  · by_cases hk : k = i
    · subst hk
      exact ⟨d blk, by simp [Array.getElem?_modify, hb]⟩
    · exact ⟨blk.data, (hget k hk).trans hb⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
    have hl' : l < E.length := by simpa using hl
    rw [List.getElem_set]
    split
    · obtain ⟨blk, hb, h1⟩ := h.ent hj
      exact ⟨hi, { blk with data := d blk }, by simp [Array.getElem?_modify, hb], hs _ h1⟩
    · rename_i hne
      have hne' := h.ent_ne hj (List.getElem?_eq_getElem hl') (Ne.symm hne)
      obtain ⟨h1, blk, hb, h2⟩ := h.ents _ (List.getElem_mem hl')
      exact ⟨h1, blk, (hget _ hne').trans hb, h2⟩
  · rw [List.map_set]
    have : (E.map Prod.fst)[j]? = some i := by simp [hj]
    rw [show (E.map Prod.fst).set j i = E.map Prod.fst from by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp this
      rw [← he]; exact List.set_getElem_self hlt]
    exact h.apart
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_modify] at this
    omega

theorem St.heap_put (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n) {j i : Nat}
    {s s' : Slot} (hj : E[j]? = some (i, s)) {d : Block → Array MByte}
    (hs : ∀ blk, s blk → s' { blk with data := d blk }) :
    St (Heap m n b (E.set j (i, s'))) m.blocks.size fr
      { M with blocks := M.blocks.modify i fun blk => { blk with data := d blk } } := by
  refine hS.heap hn (hS.world.put hj hs) fun k h1 h2 => ?_
  have := hS.world.ent_at hj
  have := hS.world.root.1
  simp only [Array.getElem?_modify]
  rw [if_neg (by omega)]

section
variable {j i j' : Nat} {par : Option Nat} {k : Nat} {cs : List Cell}

/-- The address of a member. -/
theorem St.obj_add (hS : St (Heap m n b E) m.blocks.size fr M)
    (hj : E[j]? = some (i, objS par k cs)) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ k) :
    (Ptr.add (.obj i 0) 1 o).run M = .ok (.obj i o, M) := by
  obtain ⟨blk, hb, h⟩ := hS.world.ent hj
  exact h.add hb h0 h1

/-- A member read. -/
theorem St.obj_load {α : Type} [CVal α] (hS : St (Heap m n b E) m.blocks.size fr M)
    (hj : E[j]? = some (i, objS par k cs)) {o : Nat} {x : α} (hc : cs[j']? = some (valC o x))
    (h1 : o + CVal.size α ≤ k)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    (Mem.load α (.obj i o)).run M = .ok (x, M) := by
  obtain ⟨blk, hb, h⟩ := hS.world.ent hj
  exact h.load hb hc h1 ha

/-- A member written. -/
theorem St.obj_store {α : Type} [CVal α] (hS : St (Heap m n b E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : E[j]? = some (i, objS par k cs)) {c : Cell} (hc : cs[j']? = some c)
    {o : Nat} {x : α} (ho : c.off = o) (hb : CVal.noBytes x = none)
    (hsz : (CVal.encode x).size = CVal.size α)
    (hx : CVal.decode (CVal.encode x) = .ok x)
    (ha : apartBut (places cs) j' o (CVal.size α) = true) (h1 : o + CVal.size α ≤ k)
    (hal : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    ∃ M', (Mem.store (.obj i o) x).run M = .ok ((), M') ∧
      St (Heap m n b (E.set j (i, objS par k (cs.set j' (valC o x))))) m.blocks.size fr M' := by
  obtain ⟨blk, hbk, h⟩ := hS.world.ent hj
  have hacc : AccessOk M i o (CVal.encode x).size (CVal.align α) true :=
    h.access hbk (by omega) (by rw [hsz]; exact_mod_cast h1) (by simpa using hal)
  refine ⟨_, by rw [run_store_if _ _ _ _ hb, if_pos hacc, wr, if_pos (by omega)], ?_⟩
  refine hS.heap_put hn hj fun blk h => ?_
  subst ho
  exact objS.put h (c' := valC _ x) hc ⟨rfl, hsz.symm⟩ (by rw [hsz]; exact ha)
    (by rw [hsz]; exact h1) hx

/-- A bit-field written. -/
theorem St.obj_bits (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : E[j]? = some (i, objS par k cs)) {o : Nat} {y : UInt8}
    (hc : cs[j']? = some (bitsC o y)) {s v : Nat} (hs : s < 8)
    (ha : apartBut (places cs) j' o 1 = true) (h1 : o + 1 ≤ k) :
    ∃ M', (Mem.storeBits (.obj i o) s 1 v).run M = .ok (v % 2 ^ 1, M') ∧
      St (Heap m n b (E.set j (i, objS par k
        (cs.set j' (bitsC o (UInt8.ofNat (setBitsNat y.toNat s 1 v))))))) m.blocks.size fr M' := by
  obtain ⟨blk, hbk, h⟩ := hS.world.ent hj
  have hy : bytesAt M i o 1 = #[.byte y] := by
    have := h.2.2.2.2.2.2.2.get hc
    unfold bytesAt blockOf
    rw [hbk]
    simpa [bitsC] using this
  have hacc : AccessOk M i o 1 1 true := h.access hbk (by omega) (by exact_mod_cast h1) (.inl (by decide))
  have hk : Mem.bitBytes s 1 = 1 := by unfold Mem.bitBytes; omega
  have hmask : ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255 :=
    (by decide : ∀ s < 8, ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255) s hs
  refine ⟨_, by rw [run_storeBits_byte M i o s 1 v hk hmask ⟨y, hy⟩, if_pos hacc, wr,
    if_pos (by omega)], ?_⟩
  refine hS.heap_put hn hj fun blk h => ?_
  have hn : newByte M i o s 1 v = .byte (UInt8.ofNat (setBitsNat y.toNat s 1 v)) := by
    simp [newByte, hy, setByteBits]
  rw [hn]
  exact objS.put h (c := bitsC o y) (c' := bitsC o _) hc ⟨rfl, rfl⟩ ha h1 rfl

end

/-! ### New allocations -/

/-- What a callee, or one operation, did to the memory: the blocks it wrote
are those of `W`, in their bytes alone, and each block it made that is
still live is memory of the world, or an allocation with no destructor
under one of the tree of `b`. -/
structure Grew (b : Nat) (W : Nat → Prop) (M M' : Mem) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  same : ∀ i, i < M.blocks.size → ¬ W i → M'.blocks[i]? = M.blocks[i]?
  kept : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk →
    ∃ d, M'.blocks[i]? = some { blk with data := d }
  new : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk →
    blk.live = true → (WorldBlock blk ∧ blk.parent = none) ∨
      (blk.kind = .talloc ∧ blk.dtor = none ∧ ∃ p, blk.parent = some p ∧ InTree M b p)

theorem Heap.grew (h : Heap m n b E M) {W : Nat → Prop} (hg : Grew b W M M')
    (hW : ∀ i, W i → m.blocks.size ≤ i ∧ i < m.blocks.size + n) : Heap m n b E M' := by
  have hr := h.root
  have hs := h.size
  refine h.step hg.size hg.kept (fun i hi hb => hg.same i (by omega) fun hw => ?_) (fun e he => ?_)
    h.apart hg.new
  · have := hW i hw
    omega
  · obtain ⟨h1, blk, h2, h3⟩ := h.ents e he
    refine ⟨h1, blk, (hg.same _ (Array.getElem?_eq_some_iff.mp h2).1 fun hw => ?_).trans h2, h3⟩
    have := hW _ hw
    omega

/-- The state after a callee that wrote none of the locals. -/
theorem St.grew (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n)
    (hg : Grew b (fun _ => False) M M') : St (Heap m n b E) m.blocks.size fr M' :=
  hS.heap hn (hS.world.grew hg fun _ h => h.elim) fun i _ h2 =>
    hg.same i (by have := hS.world.size; omega) id

/-- The state after a callee that wrote the local `j`. -/
theorem St.grew_in {j : Nat} {s s' : Slot} (hS : St (Heap m n b E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : fr[j]? = some s) (hg : Grew b (fun i => i = m.blocks.size + j) M M')
    (hs : ∀ blk, M'.blocks[m.blocks.size + j]? = some blk → s' blk) :
    St (Heap m n b E) m.blocks.size (fr.set j s') M' := by
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  have hsz := hS.world.size
  refine ⟨hS.world.grew hg fun i hi => by omega, fun i t hi => ?_, fun _ _ _ hk hd h =>
    h.modify_local (by rw [List.length_set, hn] at hk; exact hk) hd⟩
  rw [List.getElem?_set] at hi
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (by omega)] at hi
    cases hi
    obtain ⟨blk, hb, -⟩ := hS.slots j s hj
    obtain ⟨d, hd⟩ := hg.kept _ blk hb
    exact ⟨_, hd, hs _ hd⟩
  · rw [ite_eq_right h] at hi
    obtain ⟨blk, hb, ht⟩ := hS.slots i t hi
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨blk, (hg.same _ (by omega) (by omega)).trans hb, ht⟩

theorem Grew.of_same (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?)
    (hnew : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk →
      blk.live = true → (WorldBlock blk ∧ blk.parent = none) ∨
        (blk.kind = .talloc ∧ blk.dtor = none ∧ ∃ p, blk.parent = some p ∧ InTree M b p)) :
    Grew b (fun _ => False) M M' :=
  ⟨hsz, fun i hi _ => hs i hi, fun i blk hb => ⟨blk.data, by
    rw [hs i (Array.getElem?_eq_some_iff.mp hb).1]; exact hb⟩, hnew⟩

theorem Grew.unchanged (hU : Unchanged M M') : Grew b (fun _ => False) M M' :=
  Grew.of_same hU.1 (fun i hi => by rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi])
    fun i blk hi hb hl => by
      obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU.2.2 i h1 hi] at hl
      cases hl

/-- A callee that allocated under `p`, and gave nothing a destructor. -/
theorem Grew.grown {p : Nat} (hg : Grown M M' (.obj p 0)) (hB : AllBare M.blocks.size M')
    (hp : InTree M b p) : Grew b (fun _ => False) M M' :=
  Grew.of_same hg.1 (fun i hi => by rw [hg.2.1 i hi, Array.getElem?_eq_getElem hi])
    fun i blk hi hb hl => by
      obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨h2, h3⟩ := hg.2.2 i h1 hi hl
      exact .inr ⟨h2, hB i _ hi hb hl h2, p, h3, hp⟩

/-- A callee of the world's that made memory of the world's alone. -/
theorem Grew.world (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i])
    (hnew : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none) : Grew b (fun _ => False) M M' :=
  Grew.of_same hsz (fun i hi => by rw [hs i hi, Array.getElem?_eq_getElem hi])
    fun i blk hi hb hl => .inl (hnew i blk hi hb hl)

/-- What a callee wrote in the range `(.obj k 0, z)` it wrote in the block
`k`. -/
theorem in_block {k z : Nat} {o : Int} (hsize : M.blocks.size ≤ M'.blocks.size)
    (h : ∀ i (h : i < M.blocks.size), ∃ blk', M'.blocks[i]? = some blk' ∧
      { blk' with data := M.blocks[i].data } = M.blocks[i] ∧
      blk'.data.size = M.blocks[i].data.size ∧
      ∀ j : Nat, (∀ r ∈ [(Ptr.obj k o, z)], ApartAt (.obj i j) 1 r.1 r.2) →
        blk'.data[j]? = M.blocks[i].data[j]?)
    (hnew : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk →
      blk.live = true → (WorldBlock blk ∧ blk.parent = none) ∨
        (blk.kind = .talloc ∧ blk.dtor = none ∧ ∃ p, blk.parent = some p ∧ InTree M b p)) :
    Grew b (fun i => i = k) M M' := by
  refine ⟨hsize, fun i hi hk => ?_, fun i blk hb => ?_, hnew⟩
  · obtain ⟨blk, hb, he, hs, hd⟩ := h i hi
    have hdata : blk.data = M.blocks[i].data := by
      refine Array.ext_getElem? fun a => hd a fun r hr => ?_
      rw [List.mem_singleton.mp hr]
      exact .inl hk
    rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]
  · obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk, hb, he, -⟩ := h i hi
    exact ⟨blk.data, by rw [hb, ← he]⟩

theorem Grew.unchangedIn {k z : Nat} {o : Int} (hU : UnchangedIn M M' [(.obj k o, z)]) :
    Grew b (fun i => i = k) M M' :=
  in_block hU.1 hU.2.1 fun i blk hi hb hl => by
    obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [hU.2.2 i h1 hi] at hl
    cases hl

theorem Heap.push (h : Heap m n b E M) {p : Nat} (hp : InTree M b p) {x : Block} {s : Slot}
    (hs : s x) (hk : x.kind = .talloc) (hd : x.dtor = none) (hx : x.parent = some p) :
    Heap m n b (E ++ [(M.blocks.size, s)]) { M with blocks := M.blocks.push x } := by
  have hsz := h.size
  have hr := h.root
  have hget : ∀ i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_push, if_neg (by omega)]
  refine h.step (by simp) (fun i blk hb => ⟨blk.data, (hget i
    (Array.getElem?_eq_some_iff.mp hb).1).trans hb⟩) (fun i hi _ => hget i (by omega))
    (fun e he => ?_) ?_ (fun i blk hi hb _ => ?_)
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨h1, blk, h2, h3⟩ := h.ents e he
      exact ⟨h1, blk, (hget _ (Array.getElem?_eq_some_iff.mp h2).1).trans h2, h3⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨.inr hsz, x, by simp, hs⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.apart, by simp, fun a ha c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨-, blk, h2, -⟩ := h.ents e he
    have := (Array.getElem?_eq_some_iff.mp h2).1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    omega
  · simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact .inr ⟨hk, hd, p, hx, hp⟩
    · have := (Array.getElem?_eq_some_iff.mp hb).1
      omega

theorem St.heap_push (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n) {p : Nat}
    (hp : InTree M b p) {x : Block} {s : Slot} (hs : s x) (hk : x.kind = .talloc)
    (hd : x.dtor = none) (hx : x.parent = some p) :
    St (Heap m n b (E ++ [(M.blocks.size, s)])) m.blocks.size fr
      { M with blocks := M.blocks.push x } := by
  refine hS.heap hn (hS.world.push hp hs hk hd hx) fun i _ h2 => ?_
  have := hS.world.size
  simp only [Array.getElem?_push]
  rw [if_neg (by omega)]

/-- A region that a callee left in a block, as one more allocation the proof
knows. -/
theorem Heap.know (h : Heap m n b E M) {i : Nat} {s : Slot} (hi : m.blocks.size + n ≤ i)
    (hE : ∀ e ∈ E, e.1 ≠ i) (hs : ∃ blk, M.blocks[i]? = some blk ∧ s blk) :
    Heap m n b (E ++ [(i, s)]) M := by
  refine ⟨h.size, h.root, h.old, fun e he => ?_, ?_, h.new, h.parents, h.stack⟩
  · rcases List.mem_append.mp he with he | he
    · exact h.ents e he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨.inr hi, hs⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.apart, by simp, fun a ha c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    exact hE e he

/-! ### An allocation moved, or freed -/

/-- `ta_set_parent (i, p)`: `i` under `p`, which is under the struct itself. -/
theorem St.heap_adopt (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n)
    {j j' i p : Nat} {s s' t : Slot} (hj : E[j]? = some (i, s)) (hp : E[j']? = some (p, t))
    (hne : j' ≠ j) (hib : i ≠ b)
    (hsk : ∀ blk, s blk → blk.live = true ∧ blk.kind = .talloc)
    (htk : ∀ blk, t blk → blk.live = true ∧ blk.kind = .talloc ∧ (p ≠ b → blk.parent = some b))
    (hs : ∀ blk, s blk → s' { blk with parent := some p }) :
    ∃ M', (Talloc.ta_set_parent (.obj i 0) (.obj p 0)).run M = .ok ((), M') ∧
      M'.blocks.size = M.blocks.size ∧
      St (Heap m n b (E.set j (i, s'))) m.blocks.size fr M' := by
  have h := hS.world
  obtain ⟨blk, hb, hs0⟩ := h.ent hj
  obtain ⟨blk', hb', ht0⟩ := h.ent hp
  have hpi : p ≠ i := h.ent_ne hj hp hne
  have hti : TallocParent M (.obj i 0) := .inr ⟨i, blk, rfl, hb, hsk _ hs0⟩
  have htp : TallocParent M (.obj p 0) := .inr ⟨p, blk', rfl, hb', (htk _ ht0).1, (htk _ ht0).2.1⟩
  refine ⟨_, run_ta_set_parent_obj hti htp, by simp [reparentMem], ?_⟩
  have hget : ∀ k, k ≠ i → (reparentMem M i (parentOf (.obj p 0))).blocks[k]? = M.blocks[k]? :=
    fun k hk => by simp only [reparentMem, Array.getElem?_modify]; rw [if_neg (Ne.symm hk)]
  have hget' : (reparentMem M i (parentOf (.obj p 0))).blocks[i]? =
      some { blk with parent := some p } := by
    simp only [reparentMem, Array.getElem?_modify, if_pos, hb]; rfl
  have hi := (h.ent_at hj).resolve_left hib
  have hsz := h.size
  have hroot := h.root
  have hpt : InTree (reparentMem M i (parentOf (.obj p 0))) b p := by
    by_cases hpb : p = b
    · rw [hpb]; exact .root
    · exact .child ((hget p hpi).trans hb') (htk _ ht0).1 (htk _ ht0).2.1 ((htk _ ht0).2.2 hpb) .root
  have htree : ∀ k, InTree M b k → InTree (reparentMem M i (parentOf (.obj p 0))) b k := by
    intro k hk
    induction hk with
    | root => exact .root
    | @child a c x hx hl hk hpar _ ih =>
      by_cases ha : a = i
      · subst ha
        exact .child hget' (hsk _ hs0).1 (hsk _ hs0).2 rfl hpt
      · exact .child ((hget a ha).trans hx) hl hk hpar ih
  have hW : Heap m n b (E.set j (i, s')) (reparentMem M i (parentOf (.obj p 0))) := by
    refine ⟨by simpa [reparentMem] using hsz, ⟨hroot.1, by simpa [reparentMem] using hroot.2⟩,
      fun k hk hkb => (hget k (by omega)).trans (h.old k hk hkb), fun e he => ?_, ?_,
      fun k x hk hx hl => ?_, fun k hk hl q hq => ?_, fun k x h1 h2 hx => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
      have hl' : l < E.length := by simpa using hl
      rw [List.getElem_set]
      split
      · exact ⟨.inr hi, _, hget', hs _ hs0⟩
      · rename_i hne
        have hne' := h.ent_ne hj (List.getElem?_eq_getElem hl') (Ne.symm hne)
        obtain ⟨h1, x, hx, h2⟩ := h.ents _ (List.getElem_mem hl')
        exact ⟨h1, x, (hget _ hne').trans hx, h2⟩
    · rw [List.map_set]
      have : (E.map Prod.fst)[j]? = some i := by simp [hj]
      rw [show (E.map Prod.fst).set j i = E.map Prod.fst from by
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp this
        rw [← he]; exact List.set_getElem_self hlt]
      exact h.apart
    · by_cases hki : k = i
      · subst hki
        obtain rfl := Option.some.inj (hget'.symm.trans hx)
        rcases h.new k blk hk hb hl with ⟨⟨h2, -⟩, -⟩ | h2
        · rw [(hsk _ hs0).2] at h2; cases h2
        · exact .inr ⟨h2.1, h2.2.1, htree _ h2.2.2⟩
      · rcases h.new k x hk ((hget k hki).symm.trans hx) hl with h2 | h2
        · exact .inl h2
        · exact .inr ⟨h2.1, h2.2.1, htree _ h2.2.2⟩
    · have hx := Array.getElem?_eq_getElem hk
      have hsize : (reparentMem M i (parentOf (.obj p 0))).blocks.size = M.blocks.size := by
        simp [reparentMem]
      rw [hsize]
      by_cases hki : k = i
      · subst hki
        rw [Option.some.inj (hx.symm.trans hget')] at hq
        cases hq
        exact (Array.getElem?_eq_some_iff.mp hb').1
      · have hx' := (hget k hki).symm.trans hx
        obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hx'
        exact h.parents k hlt (by rw [he]; exact hl) q (by rw [he]; exact hq)
    · exact h.stack k x h1 h2 ((hget k (by omega)).symm.trans hx)
  exact hS.heap hn hW fun k h1 h2 => hget k (by omega)

/-- `ta_free (i)` of an allocation with none under it. -/
theorem St.heap_free (hS : St (Heap m n b E) m.blocks.size fr M) (hn : fr.length = n)
    {j i : Nat} {s : Slot} (hj : E[j]? = some (i, s)) (hib : i ≠ b) (hlast : j + 1 = E.length)
    (hsk : ∀ blk, s blk → blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none)
    (hkids : ∀ (k : Nat) (blk : Block), M.blocks[k]? = some blk → blk.live = true →
      blk.parent ≠ some i) :
    ∃ M', (Talloc.ta_free (.obj i 0)).run M = .ok ((), M') ∧
      M'.blocks.size = M.blocks.size ∧
      St (Heap m n b (E.take j)) m.blocks.size fr M' := by
  have h := hS.world
  obtain ⟨blk, hb, hs0⟩ := h.ent hj
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hbo : blockOf M i = blk := blockOf_eq hb
  have hleaf : TaLeaf M i := by
    refine ⟨by rw [hbo]; exact (hsk _ hs0).2.1, by rw [hbo]; exact (hsk _ hs0).2.2,
      fun k hk hl _ q hq => ⟨h.parents k hk hl q hq, fun he => ?_⟩⟩
    exact hkids k _ (Array.getElem?_eq_getElem hk) hl (by rw [hq, he])
  refine ⟨_, run_ta_free_leaf hleaf hlt (by
    rw [(Array.getElem?_eq_some_iff.mp hb).2]; exact (hsk _ hs0).1), by simp, ?_⟩
  have hget : ∀ k, k ≠ i → (M.blocks.modify i kill)[k]? = M.blocks[k]? := fun k hk => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hk)]
  have hget' : (M.blocks.modify i kill)[i]? = some (kill blk) := by
    simp [Array.getElem?_modify, hb]
  have hi := (h.ent_at hj).resolve_left hib
  have hsz := h.size
  have hroot := h.root
  have htree : ∀ k, InTree M b k → k ≠ i →
      InTree { M with blocks := M.blocks.modify i kill } b k := by
    intro k hk
    induction hk with
    | root => exact fun _ => .root
    | @child a c x hx hl hk hpar _ ih =>
      intro ha
      exact .child ((hget a ha).trans hx) hl hk hpar (ih fun hc => hkids a x hx hl (by rw [hpar, hc]))
  have hW : Heap m n b (E.take j) { M with blocks := M.blocks.modify i kill } := by
    refine ⟨by simpa using hsz, ⟨hroot.1, by simpa using hroot.2⟩,
      fun k hk hkb => (hget k (by omega)).trans (h.old k hk hkb), fun e he => ?_, ?_,
      fun k x hk hx hl => ?_, fun k hk hl q hq => ?_, fun k x h1 h2 hx => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem he
      have hl' : l < E.length ∧ l < j := by
        rw [List.length_take] at hl; omega
      rw [List.getElem_take]
      have hne' := h.ent_ne hj (List.getElem?_eq_getElem hl'.1) (by omega)
      obtain ⟨h1, x, hx, h2⟩ := h.ents _ (List.getElem_mem hl'.1)
      exact ⟨h1, x, (hget _ hne').trans hx, h2⟩
    · rw [List.map_take]
      exact h.apart.sublist (List.take_sublist _ _)
    · by_cases hki : k = i
      · subst hki
        rw [Option.some.inj (hx.symm.trans hget')] at hl
        cases hl
      · rcases h.new k x hk ((hget k hki).symm.trans hx) hl with h2 | h2
        · exact .inl h2
        · exact .inr ⟨h2.1, h2.2.1, htree _ h2.2.2 hki⟩
    · have hx := Array.getElem?_eq_getElem hk
      by_cases hki : k = i
      · subst hki
        rw [Option.some.inj (hx.symm.trans hget')] at hl
        cases hl
      · have hx' := (hget k hki).symm.trans hx
        obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hx'
        simp only [Array.size_modify]
        exact h.parents k hlt (by rw [he]; exact hl) q (by rw [he]; exact hq)
    · exact h.stack k x h1 h2 ((hget k (by omega)).symm.trans hx)
  exact hS.heap hn hW fun k h1 h2 => hget k (by omega)

/-! ### The start and the end -/

/-- The world of the function once its locals are made. -/
theorem Begin.heap (h : Begin m fr M) (hn : fr.length = n) {s : Slot}
    (hs : ∃ blk, m.blocks[b]? = some blk ∧ s blk) (hp : ParentsIn m) :
    St (Heap m n b [(b, s)]) m.blocks.size fr M := by
  subst hn
  obtain ⟨blk, hb, hs⟩ := hs
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hsz := h.size
  refine ⟨⟨by omega, ⟨.inl hlt, by omega⟩, fun i hi _ => h.old i hi, fun e he => ?_, by simp,
    fun i x hi hx _ => ?_, fun i hi hl q hq => ?_, fun i x h1 _ hx => h.bare i x h1 hx⟩, h.slots,
    fun _ _ _ hj hd hW => hW.modify_local hj hd⟩
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨.inl rfl, blk, (h.old _ hlt).trans hb, hs⟩
  · have := (Array.getElem?_eq_some_iff.mp hx).1
    omega
  · have hx := Array.getElem?_eq_getElem hi
    by_cases him : i < m.blocks.size
    · obtain ⟨_, he⟩ := Array.getElem?_eq_some_iff.mp ((h.old i him).symm.trans hx)
      have := hp i him (by rw [he]; exact hl) q (by rw [he]; exact hq)
      omega
    · rw [h.bare i _ (by omega) hx] at hq
      cases hq

/-- The memory once the locals have ended. -/
theorem St.heap_pop (hS : St (Heap m n b E) m.blocks.size fr M) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Heap m 0 b E M' := by
  have h := hS.world
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hs := h.size
  have hroot := h.root
  have hsame : ∀ i, ¬ (m.blocks.size ≤ i ∧ i < m.blocks.size + n) → M'.blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [hget, ite_eq_right hi]
  have htree : ∀ k, InTree M b k → InTree M' b k ∧ ¬ (m.blocks.size ≤ k ∧ k < m.blocks.size + n) := by
    intro k hk
    induction hk with
    | root => exact ⟨.root, by omega⟩
    | @child a c x hx hl hk hpar _ ih =>
      have ha : ¬ (m.blocks.size ≤ a ∧ a < m.blocks.size + n) := fun ha => by
        rw [h.stack a x ha.1 ha.2 hx] at hpar; cases hpar
      exact ⟨.child ((hsame a ha).trans hx) hl hk hpar ih.1, ha⟩
  have hdead : ∀ (i : Nat) (x : Block), m.blocks.size ≤ i ∧ i < m.blocks.size + n →
      M'.blocks[i]? = some x → x.live = false := fun i x hi hx => by
    rw [hget, ite_eq_left hi] at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    rfl
  refine ⟨M', hrun, by omega, ⟨by omega, by omega⟩,
    fun i hi hb => (hsame i (by omega)).trans (h.old i hi hb), fun e he => ?_, h.apart,
    fun i x hi hx hl => ?_, fun i hi hl q hq => ?_, fun i x h1 h2 => by omega⟩
  · obtain ⟨h1, x, hx, h2⟩ := h.ents e he
    exact ⟨h1.imp id (by omega), x, (hsame _ (by omega)).trans hx, h2⟩
  · by_cases hl' : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [hdead i x hl' hx] at hl; cases hl
    · rcases h.new i x (by omega) ((hsame i hl').symm.trans hx) hl with h2 | h2
      · exact .inl h2
      · exact .inr ⟨h2.1, h2.2.1, (htree _ h2.2.2).1⟩
  · have hx := Array.getElem?_eq_getElem hi
    by_cases hl' : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [hdead i _ hl' hx] at hl; cases hl
    · obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp ((hsame i hl').symm.trans hx)
      rw [hsz]
      exact h.parents i hlt (by rw [he]; exact hl) q (by rw [he]; exact hq)

/-- The end of a function that filled the allocation `b`. -/
theorem St.heap_left {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Heap m n b E) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Heap m 0 b E M' → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hW⟩ := hS.heap_pop
  exact ⟨y, hr, M', hrun, h M' hW⟩

end

end Equiv
