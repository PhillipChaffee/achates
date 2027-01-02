import CommonEquiv.PlaylistArr
import Equiv.Bits
import Equiv.Open2

/-!
# An entry taken out of its list and freed

* `remove_at_ok`, `remove_at_no`: the port's own `MP_TARRAY_REMOVE_AT`.
* `Moved`: what the port's `playlist_update_indexes` leaves alone.
* `Table.adopt`: an entry given another talloc parent, or none.
* `EntAt.put_removed`: the bit-field `removed` set.
* `Table.free_ent`: `ta_free` of an entry, which ends its array of
  parameters and its strings too.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-! ## The port's array steps -/

section
open Aeneas.Std rmpv_common.playlist

theorem usize_sub_one {a : Usize} (h : 0 < a.val) : ∃ c : Usize, (a - 1#usize : Aeneas.Std.Result Usize) = .ok c ∧ c.val = a.val - 1 := by
  obtain ⟨z, h1, h2⟩ := spec_exists (Usize.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, h1, by scalar_tac⟩

theorem set_val {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) : (alloc.vec.Vec.set v i x).val = v.val.set i.val x := by simp

theorem remove_loop {en : Usize} : ∀ (k : Nat) {v : alloc.vec.Vec EntryPtr} {n : Usize}, en.val - n.val = k → en.val < v.val.length →
    ∃ u, remove_at_loop v en n = .ok u ∧ u.val.length = v.val.length ∧
      ∀ i, u.val[i]? = if n.val ≤ i ∧ i < en.val then v.val[i + 1]? else v.val[i]? := by
  intro k
  induction k with
  | zero =>
    intro v n hk hv
    rw [remove_at_loop]
    refine ⟨v, ?_, rfl, fun i => by rw [ite_eq_right (by omega)]⟩
    exact ite_eq_right (show ¬ n < en from fun h => by have : n.val < en.val := h; omega)
  | succ k ih =>
    intro v n hk hv
    rw [remove_at_loop]
    have hlt : n < en := show n.val < en.val by omega
    rw [ite_eq_left hlt]
    obtain ⟨z, h1, h2⟩ := Equiv.IcyPort.usize_add (x := n) (y := 1#usize) (by have := en.hBounds; scalar_tac)
    have h2' : z.val = n.val + 1 := h2
    have hn : n.val < v.val.length := by omega
    have hz : z.val < v.val.length := by omega
    rw [h1, Aeneas.Std.bind_ok, vec_at v z (List.getElem?_eq_getElem hz), Aeneas.Std.bind_ok,
      vec_mut_at v n (List.getElem?_eq_getElem hn), Aeneas.Std.bind_ok]
    obtain ⟨u, g1, g2, g3⟩ := ih (v := alloc.vec.Vec.set v n (v.val[z.val]'hz)) (n := z) (by omega) (by rw [set_val, List.length_set]; exact hv)
    refine ⟨u, g1, by rw [g2, set_val, List.length_set], fun i => ?_⟩
    rw [g3, set_val, List.getElem?_set, List.getElem?_set]
    by_cases e1 : n.val = i
    · subst e1
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hn, ite_eq_left (by omega), ← h2', List.getElem?_eq_getElem hz]
    · by_cases e2 : z.val ≤ i ∧ i < en.val
      · rw [ite_eq_left e2, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right e2, ite_eq_right e1, ite_eq_right (by omega)]

theorem remove_at_ok {v : alloc.vec.Vec EntryPtr} {i : Usize} (h : i.val < v.val.length) :
    ∃ u, remove_at v i = .ok u ∧ u.val = v.val.eraseIdx i.val := by
  unfold remove_at
  have hl : (alloc.vec.Vec.len v).val = v.val.length := by simp
  obtain ⟨en, h1, h2⟩ := usize_sub_one (a := alloc.vec.Vec.len v) (by omega)
  obtain ⟨u, g1, g2, g3⟩ := remove_loop (en := en) _ (v := v) (n := i) rfl (by omega)
  rw [vec_at v i (List.getElem?_eq_getElem h), Aeneas.Std.bind_ok]
  dsimp only
  rw [h1, Aeneas.Std.bind_ok, g1, Aeneas.Std.bind_ok]
  unfold alloc.vec.Vec.resize
  have hlt : en.val < u.length := by show en.val < u.val.length; omega
  rw [ite_eq_left hlt]
  refine ⟨_, rfl, ?_⟩
  rw [alloc.vec.Vec.from_val]
  apply List.ext_getElem?
  intro n
  have hr : u.val.resize en.val (v.val[i.val]'h) = u.val.take en.val := by
    unfold List.resize
    rw [ite_eq_left (Nat.zero_le _), show en.val - u.val.length = 0 by omega]
    simp
  rw [hr, List.getElem?_take, List.getElem?_eraseIdx, g3]
  by_cases e1 : n < en.val
  · rw [ite_eq_left e1]
    by_cases e2 : n < i.val
    · rw [ite_eq_right (by omega), ite_eq_left e2]
    · rw [ite_eq_left (by omega), ite_eq_right e2]
  · rw [ite_eq_right e1, ite_eq_right (by omega)]
    exact (List.getElem?_eq_none (by omega)).symm

theorem vec_index_no {α : Type} {v : alloc.vec.Vec α} {i : Usize} (h : ¬ i.val < v.val.length) :
    ∃ e, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .fail e := by
  refine ⟨.arrayOutOfBounds, ?_⟩
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have hg : v[i.val]? = none := List.getElem?_eq_none (by omega)
  rw [hg]

theorem remove_at_no {v : alloc.vec.Vec EntryPtr} {i : Usize} (h : ¬ i.val < v.val.length) : ∃ e, remove_at v i = .fail e := by
  obtain ⟨e, h⟩ := vec_index_no h
  refine ⟨e, ?_⟩
  unfold remove_at
  rw [h, Aeneas.Std.bind_fail]

/-- The tables `w` and `y` are the same but for the places that entries say
they have. -/
structure Moved (w y : Playlists) : Prop where
  lists : y.lists = w.lists
  len : y.entries.val.length = w.entries.val.length
  ent : ∀ k : Nat, y.entries.val[k]? = w.entries.val[k]? ∨ ∃ e i, w.entries.val[k]? = some (some e) ∧ y.entries.val[k]? = some (some { e with pl_index := i })

theorem Moved.refl (w : Playlists) : Moved w w := ⟨rfl, rfl, fun _ => .inl rfl⟩
theorem Moved.trans {w y z : Playlists} (h : Moved w y) (g : Moved y z) : Moved w z := by
  refine ⟨g.lists.trans h.lists, g.len.trans h.len, fun k => ?_⟩
  rcases h.ent k with h1 | ⟨e, i, h1, h2⟩ <;> rcases g.ent k with g1 | ⟨e', i', g1, g2⟩
  · exact .inl (g1.trans h1)
  · exact .inr ⟨e', i', h1 ▸ g1, g2⟩
  · exact .inr ⟨e, i, h1, g1.trans h2⟩
  · rw [h2] at g1; cases g1
    exact .inr ⟨e, i', h1, g2⟩

theorem Moved.set {w : Playlists} {k : Usize} {e : Entry} (h : w.entries.val[k.val]? = some (some e)) (i : Aeneas.Std.I32) :
    Moved w (setE w k (some { e with pl_index := i })) := by
  refine ⟨rfl, by simp, fun k' => ?_⟩
  rw [setE_entries, List.getElem?_set]
  split
  · rename_i h0
    subst h0
    rw [ite_eq_left (List.getElem?_eq_some_iff.mp h).1]
    exact .inr ⟨e, i, h, rfl⟩
  · exact .inl rfl

theorem Moved.owner {w y : Playlists} (h : Moved w y) : Playlist.owner y = Playlist.owner w := by
  funext k
  unfold Playlist.owner
  rcases h.ent k with h1 | ⟨e, i, h1, h2⟩
  · rw [h1]
  · rw [h1, h2]; rfl

theorem indexes_loop_port {pl : PlaylistPtr} {en : Aeneas.Std.I32} : ∀ (k : Nat) {w y : Playlists} {n : Aeneas.Std.I32}, (en.val - n.val).toNat = k →
    playlist_update_indexes_loop w pl en n = .ok y → Moved w y := by
  intro k
  induction k with
  | zero =>
    intro w y n hk h
    rw [playlist_update_indexes_loop, ite_eq_right (show ¬ n < en from fun h => by have : n.val < en.val := h; omega)] at h
    cases Aeneas.Std.Result.ok_injective h
    exact .refl _
  | succ k ih =>
    intro w y n hk h
    rw [playlist_update_indexes_loop, ite_eq_left (show n < en from show n.val < en.val by omega)] at h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨⟨_, _⟩, h1, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨z, h2, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨x, h3, h4⟩ := entry_mut_inv h1
    cases h4
    have hz : z.val = n.val + 1 := by
      have := Aeneas.Std.IScalar.add_equiv n 1#i32
      rw [h2] at this
      exact this.2.1
    exact (Moved.set h3 _).trans (ih (by omega) h)

theorem update_indexes_port {w y : Playlists} {pl : PlaylistPtr} {s e : Aeneas.Std.I32} (h : playlist_update_indexes w pl s e = .ok y) : Moved w y := by
  unfold playlist_update_indexes at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  exact indexes_loop_port _ rfl h
end

/-! ## Another talloc parent -/

section
variable {N : Names} {M : Mem} {w : Playlists} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {k : Usize} {e : Entry} {b : Nat} {p : Option Nat}

theorem reparent_get (M : Mem) (b : Nat) (p : Option Nat) (i : Nat) :
    (reparentMem M b p).blocks[i]? = if b = i then (M.blocks[i]?).map fun blk => { blk with parent := p } else M.blocks[i]? := by
  unfold reparentMem
  exact Array.getElem?_modify

theorem reparent_same (M : Mem) (b : Nat) (p : Option Nat) (i : Nat) : SameB M (reparentMem M b p) i := by
  intro blk hb
  rw [reparent_get, hb]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem reparent_size (M : Mem) (b : Nat) (p : Option Nat) : (reparentMem M b p).blocks.size = M.blocks.size := by
  unfold reparentMem
  exact Array.size_modify

/-- `P` with the parent of entry `k` changed. -/
def putP (P : Nat → Option Nat) (k : Nat) (j : Option Nat) (i : Nat) : Option Nat := if i = k then j else P i

theorem Table.adopt (T : Table N P H M w) (hk : w.entries.val[k.val]? = some (some e)) {j : Option Nat} (hj : ∀ i, j = some i → i < w.lists.val.length) :
    Mid [] (fun r => r = .ent k.val) N M N (reparentMem M (N.ent k.val) (j.map N.lst)) ∧
      Table N (putP P k.val j) H (reparentMem M (N.ent k.val) (j.map N.lst)) w := by
  have hr := (T.ent _ _ hk).1
  have hoth : ∀ i, i ≠ N.ent k.val → (reparentMem M (N.ent k.val) (j.map N.lst)).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [reparent_get, ite_eq_right (Ne.symm hi)]
  have hinv : ∀ (i : Nat) (blk : Block), (reparentMem M (N.ent k.val) (j.map N.lst)).blocks[i]? = some blk →
      ∃ b0, M.blocks[i]? = some b0 ∧ blk.live = b0.live ∧ (Good b0 → Good blk) ∧ blk.parent = if N.ent k.val = i then j.map N.lst else b0.parent := by
    intro i blk hb
    rw [reparent_get] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some b0 => rw [hm] at hb; cases hb; exact ⟨b0, rfl, rfl, fun h => h, by simp_all⟩
    · rename_i hne; exact ⟨blk, hb, rfl, fun h => h, by simp [hne]⟩
  have hlst : ∀ i, j = some i → N.role (N.lst i) = some (.lst i) := fun i hi =>
    (T.lst i _ (List.getElem?_eq_getElem (hj i hi))).1
  refine ⟨⟨by rw [reparent_size], fun i hi hx => hoth i (by rintro rfl; exact hx _ hr rfl), fun _ _ => rfl,
    fun i hi ha => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · have := ha.lt
    rw [reparent_size] at this
    omega
  · have hheap : Heap N (reparentMem M (N.ent k.val) (j.map N.lst)) := by
      refine ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => ?_, fun i blk r h1 h2 h3 => ?_, parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩
      · obtain ⟨blk, hb, hg⟩ := T.heap.good i r hi
        obtain ⟨p, hp⟩ := reparent_same M (N.ent k.val) (j.map N.lst) i blk hb
        exact ⟨_, hp, hg⟩
      · obtain ⟨b0, g1, g2, -, g4⟩ := hinv i blk h1
        rw [g4] at h3
        split at h3
        · cases j with
          | none => cases h3
          | some j' =>
            cases h3
            rw [hlst j' rfl] at h4
            cases h4
            trivial
        · exact T.heap.kids i b0 p r g1 (g2 ▸ h2) h3 h4
      · obtain ⟨b0, g1, g2, -, g4⟩ := hinv i blk h2
        rw [g4]
        split
        · rename_i e0
          subst e0
          rw [hr] at h1
          cases h1
          trivial
        · exact T.heap.up i b0 r h1 g1 (g2 ▸ h3)
      · obtain ⟨b0, g1, g2, -, g4⟩ := hinv i blk h1
        rw [reparent_size]
        rw [g4] at h3
        split at h3
        · cases j with
          | none => cases h3
          | some j' => cases h3; exact T.heap.lt (hlst j' rfl)
        · exact parentsIn_iff.mp T.heap.parents i b0 p g1 (g2 ▸ h2) h3
    refine T.upd (fun r => r = .ent k.val) hheap T.within (fun _ _ h => h) (fun _ _ => rfl) rfl
      (fun i r hi hx _ => hoth i (ne_of_role hi hr hx)) (fun i _ => reparent_same _ _ _ i) (Nat.le_refl _) rfl (fun k' oe h => ?_)
      fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
    by_cases e0 : k' = k.val
    · subst e0
      rw [hk] at h
      cases h
      obtain ⟨-, h1, h2, h3⟩ := T.ent _ _ hk
      refine .inr ⟨hr, h1.keep ⟨fun _ _ h _ => h, fun i _ _ _ => reparent_same _ _ _ i⟩ T.heap hr rfl rfl, fun blk hb => ?_, h3⟩
      obtain ⟨b0, -, -, -, g4⟩ := hinv _ blk hb
      rw [g4, ite_eq_left rfl]
      unfold putP
      rw [ite_eq_left rfl]
    · refine .inl ⟨h, fun r hr => ?_, ite_eq_right e0⟩
      rcases hr with rfl | rfl | rfl <;> simp [e0]

/-! ## The bit-field `removed` -/

theorem removed_bits {n : Nat} {e : Entry} (hn : n < 256) (h : n % 16 = flags e) :
    (2 ^ 2 * (2 ^ 1 * (n / 2 ^ (2 + 1)) + 1 % 2 ^ 1) + n % 2 ^ 2) % 256 % 16 = flags { e with removed := true } := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b, c, d, _, _⟩ := e
  unfold flags at h ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢ <;> omega

theorem EntAt.put_removed (h : EntAt N M b e) (ho : Own M (N.ent b)) (hr : N.role (N.ent b) = some (.ent b)) :
    ∃ v M', (Mem.storeBits (.obj (N.ent b) 68) 2 1 1).run M = .ok (v, M') ∧ ∃ x : Achates.U8, M' = wr M (N.ent b) (68 : Nat) (CVal.encode x) ∧
      EntAt N M' b { e with removed := true } := by
  obtain ⟨B, hB, hf⟩ := h.bits
  have hroom := h.room
  have ha1 : AccessOk M (N.ent b) ((68 : Nat) : Int) 1 1 true := ho.access (by omega) (.inl (by decide)) true
  have ha2 : AccessOk M (N.ent b) ((68 : Nat) : Int) 1 1 false := ho.access (by omega) (.inl (by decide)) false
  have hby : ∃ x : UInt8, bytesAt M (N.ent b) ((68 : Nat) : Int) 1 = #[.byte x] ∧ x.toNat = B.toNat := by
    obtain ⟨blk, hb, -, -, -, -, hd⟩ := Tree.fieldIs_blk.mp hB
    have h1 := bytesAt_one ha2
    have h2 : CVal.decode (α := Achates.U8) (bytesAt M (N.ent b) ((68 : Nat) : Int) 1) = .ok B := by
      unfold bytesAt
      rw [blockOf_eq hb]
      simpa [CVal.size] using hd
    rw [h1] at h2 ⊢
    cases hy : (bytesAt M (N.ent b) ((68 : Nat) : Int) 1)[0]?.getD .undef with
    | byte x =>
      refine ⟨x, rfl, ?_⟩
      rw [hy] at h2
      have h3 : (UInt.ofNat 8 (0 * 256 + x.toNat) : Achates.U8) = B := Except.ok.inj h2
      rw [← h3]
      show x.toNat = (BitVec.ofNat 8 (0 * 256 + x.toNat)).toNat
      rw [BitVec.toNat_ofNat]
      have := x.toNat_lt
      omega
    | undef => rw [hy] at h2; cases h2
    | frag _ _ => rw [hy] at h2; cases h2
    | va _ _ => rw [hy] at h2; cases h2
  obtain ⟨x, hx, hxB⟩ := hby
  have hd : ByteDef M (N.ent b) ((68 : Nat) : Int) := ⟨x, hx⟩
  have hrun := run_storeBits_val M (N.ent b) ((68 : Nat) : Int) 2 1 1 (by decide) (by decide) hd
  rw [ite_eq_left ha1] at hrun
  refine ⟨_, _, hrun, _, rfl, ?_⟩
  have hs := (plain_u8 (bitsByte M (N.ent b) ((68 : Nat) : Int) 2 1 1)).size
  ent_rest h hr hs
  refine ⟨_, field_wr ho (Nat.le_trans (by decide) hroom) (.inl (by decide)) (plain_u8 _), ?_⟩
  have ho1 : oldByte M (N.ent b) ((68 : Nat) : Int) = x := by unfold oldByte; rw [hx]; rfl
  have hv : (bitsByte M (N.ent b) ((68 : Nat) : Int) 2 1 1).toNat = setBitsNat x.toNat 2 1 1 % 256 := by
    unfold bitsByte
    rw [ho1]
    exact BitVec.toNat_ofNat _ _
  rw [hv, setBitsNat_eq _ _ _ _ (by decide), hxB]
  exact removed_bits (by rw [← hxB]; exact x.toNat_lt) hf

/-! ## Freed -/

theorem Table.free_ent (T : Table N P H M w) (hk : w.entries.val[k.val]? = some (some e)) :
    ∃ M', (Talloc.ta_free (.obj (N.ent k.val) 0)).run M = .ok ((), M') ∧ Mid [] (ofEnt k.val) N M N M' ∧ Table N P H M' (setE w k none) := by
  obtain ⟨hr, hE, hp, hpl⟩ := T.ent _ _ hk
  have hlt := hE.alive.lt
  have hown := T.own_ent hk
  have htree : ∀ i, InTree M (N.ent k.val) i → ∃ r, N.role i = some r ∧ ofEnt k.val r ∧ (i = N.ent k.val ∨ r ≠ .ent k.val) := by
    intro i hi
    induction hi with
    | root => exact ⟨_, hr, .inl rfl, .inl rfl⟩
    | child hb hl _ hpar _ ih =>
      obtain ⟨r, h1, h2, -⟩ := ih
      have hkid := T.heap.kids _ _ _ r hb hl hpar h1
      rcases h2 with rfl | rfl | rfl
      · rcases hkid with h | h
        · exact ⟨_, h, .inr (.inl rfl), .inr (by simp)⟩
        · exact ⟨_, h, .inr (.inr rfl), .inr (by simp)⟩
      · exact hkid.elim
      · exact ⟨_, hkid, .inr (.inr rfl), .inr (by simp)⟩
  have hmem := fun i => mem_descendants (i := i) (r := N.ent k.val) hlt
  have hget := killAll_get M (Talloc.descendants M (N.ent k.val))
  have hoth : ∀ i, (∀ r, N.role i = some r → ¬ ofEnt k.val r) → (killAll M (Talloc.descendants M (N.ent k.val))).blocks[i]? = M.blocks[i]? := by
    intro i hi
    rw [hget, ite_eq_right]
    intro h
    obtain ⟨r, h1, h2, -⟩ := htree i ((hmem i).mp h)
    exact hi r h1 h2
  have hinv : ∀ (i : Nat) (blk : Block), (killAll M (Talloc.descendants M (N.ent k.val))).blocks[i]? = some blk → blk.live = true →
      M.blocks[i]? = some blk := by
    intro i blk hb hl
    rw [hget] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some b0 => rw [hm] at hb; cases hb; cases hl
    · exact hb
  have hrun : (Talloc.ta_free (.obj (N.ent k.val) 0)).run M = .ok ((), killAll M (Talloc.descendants M (N.ent k.val))) := by
    obtain ⟨blk, hb, hl, hk', -⟩ := hown
    unfold Talloc.ta_free
    rw [StateT.run_bind, run_block (.inr ⟨_, blk, rfl, hb, hl, hk'⟩), except_bind_ok]
    show (Talloc.freeBlocks "ta_free" (Talloc.descendants M (N.ent k.val))).run M = _
    refine run_freeBlocks _ fun i hi x hx => ?_
    have hi' := (hmem i).mp hi
    obtain ⟨r, h1, -, -⟩ := htree i hi'
    obtain ⟨b0, g1, g2⟩ := T.heap.good i r h1
    rw [hx] at g1
    cases g1
    refine (g2 ?_).2.2.2
    cases hi' with
    | root => rw [hb] at hx; cases hx; exact hl
    | child hb' hl' _ _ _ => rw [hx] at hb'; cases hb'; exact hl'
  have hsz := killAll_size M (Talloc.descendants M (N.ent k.val))
  have hdead : ¬ Alive (killAll M (Talloc.descendants M (N.ent k.val))) (N.ent k.val) := by
    rintro ⟨blk, hb, hl⟩
    rw [hget, ite_eq_left ((hmem _).mpr .root)] at hb
    cases hm : M.blocks[N.ent k.val]? with
    | none => rw [hm] at hb; cases hb
    | some b0 => rw [hm] at hb; cases hb; cases hl
  refine ⟨_, hrun, ⟨by rw [hsz], fun i _ hx => hoth i hx, fun _ _ => rfl, fun i hi ha => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · have := ha.lt
    rw [hsz] at this
    omega
  have hheap : Heap N (killAll M (Talloc.descendants M (N.ent k.val))) := by
    refine ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => T.heap.kids i blk p r (hinv i blk h1 h2) h2 h3 h4,
      fun i blk r h1 h2 h3 => T.heap.up i blk r h1 (hinv i blk h2 h3) h3, parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩
    · obtain ⟨blk, hb, hg⟩ := T.heap.good i r hi
      rw [hget, hb]
      split
      · exact ⟨_, rfl, fun h => by cases h⟩
      · exact ⟨_, rfl, hg⟩
    · rw [hsz]
      exact parentsIn_iff.mp T.heap.parents i blk p (hinv i blk h1 h2) h2 h3
  refine T.upd (ofEnt k.val) hheap (fun i r hi => by simpa using T.within i r hi) (fun _ _ h => h) (fun _ _ => rfl) rfl
    (fun i r hi hx _ => hoth i fun r' hr' => by rw [hi] at hr'; cases hr'; exact hx)
    (fun i hi => .of_eq (hoth i fun r' hr' => by rw [hi] at hr'; cases hr'; simp [ofEnt])) (by simp) rfl (fun k' oe h => ?_)
    fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp [ofEnt], rfl⟩
  rw [setE_entries, List.getElem?_set] at h
  split at h
  · rename_i e0
    subst e0
    split at h
    · cases h; exact .inr ⟨hr, hdead⟩
    · cases h
  · rename_i e0
    refine .inl ⟨h, fun r hr => ?_, rfl⟩
    rcases hr with rfl | rfl | rfl <;> simp [ofEnt, Ne.symm e0]
end

end Equiv.Playlist
