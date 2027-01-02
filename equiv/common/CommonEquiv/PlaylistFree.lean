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

theorem Moved.at {w y : Playlists} (h : Moved w y) {k : Nat} {e : Entry} (he : w.entries.val[k]? = some (some e)) :
    ∃ e', y.entries.val[k]? = some (some e') := by
  rcases h.ent k with h1 | ⟨e, i, h1, h2⟩
  · exact ⟨e, h1.trans he⟩
  · exact ⟨_, h2⟩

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

/-- One less, where an `int` holds it. -/
theorem int_pred {a : Achates.I32} (h : 0 < a.toInt) : ∃ c, SInt.sub a 1 = .ok c ∧ c.toInt = a.toInt - 1 := by
  rcases int_sub a 1 with h1 | ⟨s, h1⟩
  · exact h1
  · have h2 : (1 : Achates.I32).toInt = 1 := rfl
    have h3 : a.toInt < 2 ^ 31 := BitVec.toInt_lt (x := a.bv)
    unfold SInt.sub SInt.checked at h1
    rw [h2, ite_eq_left (by constructor <;> (simp; omega))] at h1
    cases h1

/-! ## One rest for the two ways of a test -/

/-- A test of the C side whose branch without more steps is the rest `K`,
which the other branch ends with too. The port's first part gives a value
`y`, and `Q` says what the rest may take from it and the memory. -/
theorem Sim_rest {α γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {p : Prop} [Decidable p] {A K : Nat → Achates.M α} {m : Mem}
    {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (Q : Mem → δ → Prop)
    (hK : ∀ M y, Q M y → Sim P K M (rk y)) (ht : p → (∀ M y, Q M y → Sim P K M (rk y)) → Sim P A m (Aeneas.Std.bind rc rk))
    (he : ¬ p → ∃ y, rc = .ok y ∧ Q m y) : Sim P (fun f => if p then A f else K f) m (Aeneas.Std.bind rc rk) := by
  refine Sim.ite (fun h => ht h hK) fun h => ?_
  obtain ⟨y, rfl, hy⟩ := he h
  rw [Aeneas.Std.bind_ok]
  exact hK _ _ hy

/-! ## A place that `pl_index` names -/

theorem toU_neg {n : I32} (h : n.toInt < 0) : 2 ^ 31 ≤ (SInt.toU 64 n).toNat := by
  have h1 : -2 ^ 31 ≤ n.bv.toInt := BitVec.le_toInt n.bv
  have h2 : n.toInt = n.bv.toInt := rfl
  have h3 : (SInt.toU 64 n).toNat = (BitVec.ofInt 64 n.toInt).toNat := rfl
  rw [h3, BitVec.toNat_ofInt]
  omega

/-- C compares `(size_t)entry->pl_index` with the count, the port its cast to
`usize`. Both say no to a negative one. -/
theorem place_lt {x : Aeneas.Std.I32} {c : I32} {n : Nat} (hc : c.toInt = n) :
    decide (SInt.toU 64 (ci32 x) < SInt.toU 64 c) = true ↔ (Aeneas.Std.IScalar.hcast .Usize x).val < n := by
  have h0 : c.toInt < 2 ^ 31 := BitVec.toInt_lt (x := c.bv)
  have h1 := toU_len hc (by omega)
  rw [decide_eq_true_iff]
  show (SInt.toU 64 (ci32 x)).toNat < (SInt.toU 64 c).toNat ↔ _
  rw [h1]
  by_cases hx : 0 ≤ x.val
  · have h2 : (Aeneas.Std.IScalar.hcast .Usize x).val = x.val.toNat := (Equiv.hcast_usize_val x (by decide)).1 hx
    have h3 : x.val < 2 ^ 31 := BitVec.toInt_lt (x := x.bv)
    rw [toU_len (n := ci32 x) (k := x.val.toNat) (by rw [ci32_int]; omega) (by omega), h2]
  · have h2 := (Equiv.hcast_usize_val x (by decide)).2 (by omega)
    have h3 := toU_neg (n := ci32 x) (by rw [ci32_int]; omega)
    constructor <;> intro h <;> omega

theorem place_nat {x : Aeneas.Std.I32} {c : I32} {n : Nat} (hc : c.toInt = n) (h : (Aeneas.Std.IScalar.hcast .Usize x).val < n) :
    (SInt.toU 64 (ci32 x)).toNat = (Aeneas.Std.IScalar.hcast .Usize x).val := by
  have h0 : c.toInt < 2 ^ 31 := BitVec.toInt_lt (x := c.bv)
  by_cases hx : 0 ≤ x.val
  · have h2 : (Aeneas.Std.IScalar.hcast .Usize x).val = x.val.toNat := (Equiv.hcast_usize_val x (by decide)).1 hx
    have h3 : x.val < 2 ^ 31 := BitVec.toInt_lt (x := x.bv)
    rw [toU_len (n := ci32 x) (k := x.val.toNat) (by rw [ci32_int]; omega) (by omega), h2]
  · have h2 := (Equiv.hcast_usize_val x (by decide)).2 (by omega)
    omega

theorem place_toInt {x : Aeneas.Std.I32} {c : I32} {n : Nat} (hc : c.toInt = n) (h : (Aeneas.Std.IScalar.hcast .Usize x).val < n) :
    UInt.toInt (SInt.toU 64 (ci32 x)) = ((Aeneas.Std.IScalar.hcast .Usize x).val : Int) := congrArg Nat.cast (place_nat hc h)

theorem rest_bytes {x : Aeneas.Std.I32} {c : I32} {n : Nat} (hc : c.toInt = n) (h : (Aeneas.Std.IScalar.hcast .Usize x).val < n) :
    (((SInt.toU 64 c - SInt.toU 64 (ci32 x)) - SInt.toU 64 (1 : I32)) * (8 : U64)).toNat = 8 * (n - (Aeneas.Std.IScalar.hcast .Usize x).val - 1) := by
  have h0 : c.toInt < 2 ^ 31 := BitVec.toInt_lt (x := c.bv)
  have h1 := toU_len hc (by omega)
  have h2 := place_nat hc h
  have h3 : (SInt.toU 64 (1 : I32)).toNat = 1 := by decide
  show (((SInt.toU 64 c).bv - (SInt.toU 64 (ci32 x)).bv - (SInt.toU 64 (1 : I32)).bv) * 8#64).toNat = _
  have h1' : (SInt.toU 64 c).bv.toNat = n := h1
  have h2' : (SInt.toU 64 (ci32 x)).bv.toNat = _ := h2
  have h3' : (SInt.toU 64 (1 : I32)).bv.toNat = 1 := h3
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_sub, h1', h2', h3']
  show _ * 8 % 2 ^ 64 = _
  omega

section
variable {N : Names} {M : Mem} {w : Playlists} {P : Nat → Option Nat}
/-- One entry taken out of the array of a list, and the count written. -/
theorem Table.take_out (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {i : Nat}
    (hi : i < l.entries.val.length) {v : Aeneas.Std.alloc.vec.Vec EntryPtr} (hv : v.val = l.entries.val.eraseIdx i) :
    ∃ a, FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0) ∧
      (∀ x : Int, x = i → (Ptr.add (.obj a 0) 8 x).run M = .ok (.obj a ((8 * i : Nat) : Int), M)) ∧
      (Ptr.add (.obj a ((8 * i : Nat) : Int)) 8 1).run M = .ok (.obj a ((8 * (i + 1) : Nat) : Int), M) ∧
      ∀ (n : U64) (n' : I32), n.toNat = 8 * (l.entries.val.length - i - 1) → n'.toInt = l.entries.val.length - 1 →
        ∃ M1, (Libc.memmove (.obj a ((8 * i : Nat) : Int)) (.obj a ((8 * (i + 1) : Nat) : Int)) n).run M = .ok (.obj a ((8 * i : Nat) : Int), M1) ∧
          LstAt N (fun _ => True) M1 j.val l ∧
          (Mem.store (.obj (N.lst j.val) ((8 : Nat) : Int)) n').run M1 = .ok ((), wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
          Mid [] (fun r => r = .lst j.val ∨ r = .arr j.val) N M N (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
          Table N P noHole (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) (setL w j (some { l with entries := v })) := by
  have hL := T.list hj
  rcases hL.entries with ⟨-, h0⟩ | ⟨a, hf, ga, gal, gsz, gc⟩
  · rw [h0] at hi; cases hi
  have hadd : ∀ (o : Nat) (x : Int) (o' : Nat), (o' : Int) = o + x * 8 → o' ≤ (blockOf M a).data.size →
      (Ptr.add (.obj a (o : Int)) 8 x).run M = .ok (.obj a (o' : Int), M) := by
    intro o x o' h1 h2
    obtain ⟨blk, hb, hl⟩ := gal
    rw [blockOf_eq hb] at h2
    rw [run_add hb hl (by omega) (by omega)]
    congr 3
    omega
  have hlen : v.val.length = l.entries.val.length - 1 := by rw [hv, List.length_eraseIdx_of_lt hi]
  refine ⟨a, hf, fun x hx => hadd 0 x _ (by omega) (by omega), hadd _ _ _ (by push_cast; omega) (by omega), fun n n' h1 h2 => ?_⟩
  obtain ⟨M1, g1, g2, g3, g4, g5, -, -⟩ := T.move_arr hj hf (s := i + 1) (d := i) (c := l.entries.val.length - i - 1) (by omega) (by omega) h1
    (es := v) (n' := n') (by omega) (by omega) (fun e he => T.held hj (List.mem_of_mem_eraseIdx (hv ▸ he))) (K := fun _ => False) (fun k e hk _ => by
      rw [hv, List.getElem?_eraseIdx] at hk
      split at hk
      · exact .inr ⟨.inl ‹_›, hk, fun h => h⟩
      · have hlt := (List.getElem?_eq_some_iff.mp hk).1
        exact .inl ⟨k - i, by omega, by omega, by rw [← hk]; congr 1; omega, fun h => h⟩)
  exact ⟨M1, g1, g2, g3, g4, g5.holes fun i k h => by unfold Holes at h; split at h <;> exact h⟩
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

/-- The block `b` given the parent `p`, which is a list or none. -/
theorem Heap.reparent (h : Heap N M) {b : Nat} {s : Role} (hb : N.role b = some s) {p : Option Nat} (hp : ∀ q, p = some q → ∃ i, N.role q = some (.lst i))
    (hs : ∀ q, Up N s q) : Mid [] (fun r => r = s) N M N (reparentMem M b p) ∧ Heap N (reparentMem M b p) := by
  have hoth : ∀ i, i ≠ b → (reparentMem M b p).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [reparent_get, ite_eq_right (Ne.symm hi)]
  have hinv : ∀ (i : Nat) (blk : Block), (reparentMem M b p).blocks[i]? = some blk →
      ∃ b0, M.blocks[i]? = some b0 ∧ blk.live = b0.live ∧ blk.parent = if b = i then p else b0.parent := by
    intro i blk hb
    rw [reparent_get] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some b0 => rw [hm] at hb; cases hb; exact ⟨b0, rfl, rfl, by simp_all⟩
    · rename_i hne; exact ⟨blk, hb, rfl, by simp [hne]⟩
  refine ⟨⟨by rw [reparent_size], fun i hi hx => hoth i (by rintro rfl; exact hx _ hb rfl), fun _ _ => rfl,
    fun i hi ha => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · have := ha.lt
    rw [reparent_size] at this
    omega
  refine ⟨fun i r hi => ?_, fun i blk q r h1 h2 h3 h4 => ?_, fun i blk r h1 h2 h3 => ?_, parentsIn_iff.mpr fun i blk q h1 h2 h3 => ?_⟩
  · obtain ⟨blk, hb, hg⟩ := h.good i r hi
    obtain ⟨p, hp⟩ := reparent_same M b p i blk hb
    exact ⟨_, hp, hg⟩
  · obtain ⟨b0, g1, g2, g4⟩ := hinv i blk h1
    rw [g4] at h3
    split at h3
    · obtain ⟨j, hj⟩ := hp q h3
      rw [hj] at h4
      cases h4
      trivial
    · exact h.kids i b0 q r g1 (g2 ▸ h2) h3 h4
  · obtain ⟨b0, g1, g2, g4⟩ := hinv i blk h2
    rw [g4]
    split
    · rename_i e0
      subst e0
      rw [hb] at h1
      cases h1
      exact hs _
    · exact h.up i b0 r h1 g1 (g2 ▸ h3)
  · obtain ⟨b0, g1, g2, g4⟩ := hinv i blk h1
    rw [reparent_size]
    rw [g4] at h3
    split at h3
    · obtain ⟨j, hj⟩ := hp q h3
      exact h.lt hj
    · exact parentsIn_iff.mp h.parents i b0 q g1 (g2 ▸ h2) h3

theorem Table.adopt (T : Table N P H M w) (hk : w.entries.val[k.val]? = some (some e)) {j : Option Nat} (hj : ∀ i, j = some i → i < w.lists.val.length) :
    Mid [] (fun r => r = .ent k.val) N M N (reparentMem M (N.ent k.val) (j.map N.lst)) ∧
      Table N (putP P k.val j) H (reparentMem M (N.ent k.val) (j.map N.lst)) w := by
  have hr := (T.ent _ _ hk).1
  obtain ⟨hmid, hheap⟩ := T.heap.reparent hr (p := j.map N.lst) (fun q hq => by
    cases j with
    | none => cases hq
    | some i => cases hq; exact ⟨i, (T.lst i _ (List.getElem?_eq_getElem (hj i rfl))).1⟩) fun _ => trivial
  refine ⟨hmid, ?_⟩
  refine T.upd (fun r => r = .ent k.val) hheap T.within (fun _ _ h => h) (fun _ _ => rfl) rfl
    (fun i r hi hx _ => hmid.same i (T.lt _ _ hi) fun r' hr' => by rw [hi] at hr'; cases hr'; exact hx) (fun i _ => reparent_same _ _ _ i) (Nat.le_refl _) rfl (fun k' oe h => ?_)
    fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
  by_cases e0 : k' = k.val
  · subst e0
    rw [hk] at h
    cases h
    obtain ⟨-, h1, h2, h3⟩ := T.ent _ _ hk
    refine .inr ⟨hr, h1.keep ⟨fun _ _ h _ => h, fun i _ _ _ => reparent_same _ _ _ i⟩ T.heap hr rfl rfl, fun blk hb => ?_, h3⟩
    rw [reparent_get, ite_eq_left rfl] at hb
    cases hm : M.blocks[N.ent k.val]? with
    | none => rw [hm] at hb; cases hb
    | some b0 =>
      rw [hm] at hb
      cases hb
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

/-- A block of the table freed: with it go blocks of the roles `X` alone,
which hold each role that a child of them has. -/
theorem Heap.free (h : Heap N M) {b : Nat} {s : Role} {X : Role → Prop} (hs : N.role b = some s) (hX : X s)
    (hkid : ∀ r r', X r → Kid r r' → ∃ r1, r' = some r1 ∧ X r1) (ha : Alive M b) :
    ∃ M', (Talloc.ta_free (.obj b 0)).run M = .ok ((), M') ∧ Mid [] X N M N M' ∧ Heap N M' ∧ ¬ Alive M' b := by
  have hlt := ha.lt
  have hown := h.own hs ha
  have htree : ∀ i, InTree M b i → ∃ r, N.role i = some r ∧ X r := by
    intro i hi
    induction hi with
    | root => exact ⟨_, hs, hX⟩
    | child hb hl _ hpar _ ih =>
      obtain ⟨r, h1, h2⟩ := ih
      exact hkid r _ h2 (h.kids _ _ _ r hb hl hpar h1)
  have hmem := fun i => mem_descendants (i := i) (r := b) hlt
  have hget := killAll_get M (Talloc.descendants M b)
  have hoth : ∀ i, (∀ r, N.role i = some r → ¬ X r) → (killAll M (Talloc.descendants M b)).blocks[i]? = M.blocks[i]? := by
    intro i hi
    rw [hget, ite_eq_right]
    intro h
    obtain ⟨r, h1, h2⟩ := htree i ((hmem i).mp h)
    exact hi r h1 h2
  have hinv : ∀ (i : Nat) (blk : Block), (killAll M (Talloc.descendants M b)).blocks[i]? = some blk → blk.live = true →
      M.blocks[i]? = some blk := by
    intro i blk hb hl
    rw [hget] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some b0 => rw [hm] at hb; cases hb; cases hl
    · exact hb
  have hrun : (Talloc.ta_free (.obj b 0)).run M = .ok ((), killAll M (Talloc.descendants M b)) := by
    obtain ⟨blk, hb, hl, hk', -⟩ := hown
    unfold Talloc.ta_free
    rw [StateT.run_bind, run_block (.inr ⟨_, blk, rfl, hb, hl, hk'⟩), except_bind_ok]
    show (Talloc.freeBlocks "ta_free" (Talloc.descendants M b)).run M = _
    refine run_freeBlocks _ fun i hi x hx => ?_
    have hi' := (hmem i).mp hi
    obtain ⟨r, h1, -⟩ := htree i hi'
    obtain ⟨b0, g1, g2⟩ := h.good i r h1
    rw [hx] at g1
    cases g1
    refine (g2 ?_).2.2.2
    cases hi' with
    | root => rw [hb] at hx; cases hx; exact hl
    | child hb' hl' _ _ _ => rw [hx] at hb'; cases hb'; exact hl'
  have hsz := killAll_size M (Talloc.descendants M b)
  have hdead : ¬ Alive (killAll M (Talloc.descendants M b)) b := by
    rintro ⟨blk, hb, hl⟩
    rw [hget, ite_eq_left ((hmem _).mpr .root)] at hb
    cases hm : M.blocks[b]? with
    | none => rw [hm] at hb; cases hb
    | some b0 => rw [hm] at hb; cases hb; cases hl
  refine ⟨_, hrun, ⟨by rw [hsz], fun i _ hx => hoth i hx, fun _ _ => rfl, fun i hi ha => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, hdead⟩
  · have := ha.lt
    rw [hsz] at this
    omega
  refine ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => h.kids i blk p r (hinv i blk h1 h2) h2 h3 h4,
    fun i blk r h1 h2 h3 => h.up i blk r h1 (hinv i blk h2 h3) h3, parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩
  · obtain ⟨blk, hb, hg⟩ := h.good i r hi
    rw [hget, hb]
    split
    · exact ⟨_, rfl, fun h => by cases h⟩
    · exact ⟨_, rfl, hg⟩
  · rw [hsz]
    exact parentsIn_iff.mp h.parents i blk p (hinv i blk h1 h2) h2 h3

/-- A block that a free of other roles leaves. -/
theorem Mid.old {E : List Nat} {X : Role → Prop} {N N' : Names} {m M : Mem} (h : Mid E X N m N' M) (hh : Heap N m) {i : Nat} {r : Role}
    (hi : N.role i = some r) (hx : ¬ X r) : M.blocks[i]? = m.blocks[i]? :=
  h.same i (hh.lt hi) fun r' hr' => by rw [hi] at hr'; cases hr'; exact hx

theorem Table.free_ent (T : Table N P H M w) (hk : w.entries.val[k.val]? = some (some e)) :
    ∃ M', (Talloc.ta_free (.obj (N.ent k.val) 0)).run M = .ok ((), M') ∧ Mid [] (ofEnt k.val) N M N M' ∧ Table N P H M' (setE w k none) := by
  obtain ⟨hr, hE, hp, hpl⟩ := T.ent _ _ hk
  obtain ⟨M', hrun, hmid, hheap, hdead⟩ := T.heap.free (X := ofEnt k.val) hr (.inl rfl) (fun r r' hx hkid => by
    rcases hx with rfl | rfl | rfl
    · rcases hkid with h | h
      · exact ⟨_, h, .inr (.inl rfl)⟩
      · exact ⟨_, h, .inr (.inr rfl)⟩
    · exact hkid.elim
    · exact ⟨_, hkid, .inr (.inr rfl)⟩) hE.alive
  refine ⟨M', hrun, hmid, ?_⟩
  refine T.upd (ofEnt k.val) hheap (fun i r hi => by simpa using T.within i r hi) (fun _ _ h => h) (fun _ _ => rfl) rfl
    (fun i r hi hx _ => hmid.old T.heap hi hx)
    (fun i hi => .of_eq (hmid.old T.heap hi (by simp [ofEnt]))) (by simp) rfl (fun k' oe h => ?_)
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

/-- `TA_FREEP(&pl->playlist_dir)`. -/
theorem Table.drop_dir (T : Table N P H M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) :
    ∃ p M1, FieldIs M (.obj (N.lst j.val) 0) (32 : Nat) Ptr p ∧ (Talloc.ta_free p).run M = .ok ((), M1) ∧
      (Ptr.add (.obj (N.lst j.val) 0) 1 32).run M1 = .ok (.obj (N.lst j.val) ((32 : Nat) : Int), M1) ∧
      (Mem.store (.obj (N.lst j.val) ((32 : Nat) : Int)) Ptr.null).run M1 = .ok ((), wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)) ∧
      Mid [] (ofLst j.val) N M N (wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)) ∧
      Table N P H (wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)) (setL w j (some { l with playlist_dir := none })) := by
  obtain ⟨hr, hL, hc, hes⟩ := T.lst _ _ hj
  have hfree : ∃ p M1, FieldIs M (.obj (N.lst j.val) 0) (32 : Nat) Ptr p ∧ (Talloc.ta_free p).run M = .ok ((), M1) ∧
      Mid [] (fun r => r = .dir j.val) N M N M1 ∧ Heap N M1 := by
    have hdir := hL.dir
    cases hd : l.playlist_dir with
    | none =>
      rw [hd] at hdir
      exact ⟨_, M, hdir, rfl, .refl _ _ _, T.heap⟩
    | some d =>
      rw [hd] at hdir
      obtain ⟨c, h1, h2, h3, -⟩ := hdir
      obtain ⟨M1, g1, g2, g3, -⟩ := T.heap.free (X := fun r => r = .dir j.val) h2 rfl (fun r r' hx hkid => by subst hx; exact hkid.elim) (h3 (by simp))
      exact ⟨_, M1, h1, g1, g2, g3⟩
  obtain ⟨p, M1, h1, h2, h3, h4⟩ := hfree
  have hb := h3.old T.heap hr (by simp)
  have hs := SameB.of_eq hb
  have hal := hs.alive hL.alive
  have hroom : 48 ≤ (blockOf M1 (N.lst j.val)).data.size := by rw [hs.size hL.alive]; exact hL.room
  have hown := h4.own hr hal
  have hmid : Mid [] (ofLst j.val) N M N (wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)) :=
    (h3.mono fun r h => .inr (.inr h)).wr T.lt hr _ _ (.inl rfl)
  have hsz : (CVal.encode Ptr.null).size = 8 := plain_null.size
  have hf : ∀ {α : Type} [CVal α] {c : Nat} {x : α}, FieldIs M (.obj (N.lst j.val) 0) (c : Int) α x → c + CVal.size α ≤ 32 ∨ 32 + 8 ≤ c →
      FieldIs (wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)) (.obj (N.lst j.val) 0) (c : Int) α x :=
    fun h g => field_apart hsz (hs.field h) g
  refine ⟨p, M1, h1, h2, hal.add hroom (by decide), store_field hown (Nat.le_trans (by decide) hroom) (by decide) plain_null, hmid, ?_⟩
  refine T.set_lst hj (h4.wr _ _ _) T.within (fun _ _ h => h) rfl rfl (fun i r hi h5 h6 h7 => ?_) (fun _ _ => rfl) ?_ hc hes
  · exact hmid.old T.heap hi (by simp [ofLst, h5, h6, h7])
  refine ⟨(wr_alive ..).mpr hal, by rw [wr_size_block _ _ _ _ _ hal.lt]; exact hroom, ?_, ?_, hf hL.current (by decide),
    hf hL.replaced (by decide), hf hL.completed (by decide), hf hL.started (by decide),
    field_wr hown (Nat.le_trans (by decide) hroom) (.inr (by decide)) plain_null, hf hL.ids (by decide)⟩
  · rcases hL.entries with ⟨g1, g2⟩ | ⟨a, g1, k1, k2, k3, k4⟩
    · exact .inl ⟨hf g1 (by decide), g2⟩
    · have ha : (wr M1 (N.lst j.val) (32 : Nat) (CVal.encode Ptr.null)).blocks[a]? = M.blocks[a]? :=
        (Tree.wr_other M1 _ _ (ne_of_role k1 hr (by simp))).trans (h3.old T.heap k1 (by simp))
      have ha' := SameB.of_eq ha
      exact .inr ⟨a, hf g1 (by decide), k1, ha'.alive k2, by rw [ha'.size k2]; exact k3, fun i x hx hn => ha'.field (k4 i x hx hn)⟩
  · obtain ⟨n, g1, g2⟩ := hL.num
    exact ⟨n, hf g1 (by decide), g2⟩

/-- The port's place of a freed entry, which was in no list. -/
theorem owner_free (hk : w.entries.val[k.val]? = some (some e)) (hp : e.pl = none) : owner (setE w k none) = owner w := by
  funext i
  unfold owner
  rw [setE_entries, List.getElem?_set]
  split
  · rename_i h
    subst h
    rw [ite_eq_left (List.getElem?_eq_some_iff.mp hk).1, hk]
    simp [hp]
  · rfl

theorem Play.free (T : Play N M w) (hk : w.entries.val[k.val]? = some (some e)) (hp : e.pl = none) :
    ∃ M', (Talloc.ta_free (.obj (N.ent k.val) 0)).run M = .ok ((), M') ∧ Mid [] (ofEnt k.val) N M N M' ∧ Play N M' (setE w k none) := by
  obtain ⟨M', h1, h2, h3⟩ := T.free_ent hk
  refine ⟨M', h1, h2, ?_⟩
  unfold Play
  rw [owner_free hk hp]
  exact h3
end

/-- The roles of the blocks that change when entry `k` leaves list `j`. -/
def Out (w : Playlists) (j k : Nat) (r : Role) : Prop := r = .lst j ∨ r = .arr j ∨ ofEnt k r ∨ Entries w j r

section
variable {N : Names} {M : Mem} {w : Playlists} {k : Aeneas.Std.Usize} {e : Entry}

/-- The entry after `playlist_remove` has cut it off its list. -/
def cutOff (e : Entry) : Entry := { e with pl := none, pl_index := (-1)#i32, removed := true }

theorem setE_setE (w : Playlists) (k : Usize) (a b : Option Entry) : setE (setE w k a) k b = setE w k b := by
  have h : (setE (setE w k a) k b).entries = (setE w k b).entries := Aeneas.Std.alloc.vec.Vec.ext _ _ (by simp)
  show Playlists.mk _ _ = Playlists.mk _ _
  exact congrArg (Playlists.mk · w.lists) h

theorem setE_get (h : k.val < w.entries.val.length) (oe : Option Entry) : (setE w k oe).entries.val[k.val]? = some oe := by
  rw [setE_entries, List.getElem?_set_self h]

theorem setL_get {j : Usize} (h : j.val < w.lists.val.length) (ol : Option Lst) : (setL w j ol).lists.val[j.val]? = some ol := by
  rw [setL_lists, List.getElem?_set_self h]

theorem setL_setL (w : Playlists) (j : Usize) (a b : Option Lst) : setL (setL w j a) j b = setL w j b := by
  have h : (setL (setL w j a) j b).lists = (setL w j b).lists := Aeneas.Std.alloc.vec.Vec.ext _ _ (by simp)
  show Playlists.mk _ _ = Playlists.mk _ _
  exact congrArg (Playlists.mk w.entries ·) h

/-- The four steps that cut an entry off its list: no list, no place, no
talloc parent, and the mark that it was removed. -/
theorem Play.cut (T : Play N M w) (hk : w.entries.val[k.val]? = some (some e)) :
    ∃ v M1 M2 M3 M4, (Mem.store (.obj (N.ent k.val) 0) Ptr.null).run M = .ok ((), M1) ∧
      (Ptr.add (.obj (N.ent k.val) 0) 1 8).run M1 = .ok (.obj (N.ent k.val) ((8 : Nat) : Int), M1) ∧
      (Mem.store (.obj (N.ent k.val) ((8 : Nat) : Int)) (SInt.ofInt 32 (-1))).run M1 = .ok ((), M2) ∧
      (Talloc.ta_set_parent (.obj (N.ent k.val) 0) .null).run M2 = .ok ((), M3) ∧
      (Ptr.add (.obj (N.ent k.val) 0) 1 68).run M3 = .ok (.obj (N.ent k.val) ((68 : Nat) : Int), M3) ∧
      (Mem.storeBits (.obj (N.ent k.val) ((68 : Nat) : Int)) 2 1 1).run M3 = .ok (v, M4) ∧
      Mid [] (fun r => r = .ent k.val) N M N M4 ∧ Play N M4 (setE w k (some (cutOff e))) := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have hr := (T.ent _ _ hk).1
  have E0 := T.entry hk
  have E1 := E0.put_pl (T.own_ent hk) hr none
  have T1 := T.wr_ent hk E1 (by simp)
  have k1 := setE_get hlt (some { e with pl := none })
  have E2 := E1.put_index (T1.own_ent k1) hr (SInt.ofInt 32 (-1))
  have T2 := T1.wr_ent k1 E2 (by simp)
  have k2 := setE_get (w := setE w k (some { e with pl := none })) (by simpa using hlt) (some { e with pl := none, pl_index := i32 (SInt.ofInt 32 (-1)) })
  obtain ⟨m3, T3⟩ := T2.adopt k2 (j := none) (by simp)
  have E3 := T3.entry k2
  obtain ⟨v, M4, h4, x, hx, E4⟩ := E3.put_removed (T3.own_ent k2) hr
  subst hx
  have T4 := T3.wr_ent k2 E4 (by simp)
  refine ⟨v, _, _, _, _, store_field (T.own_ent hk) (Nat.le_trans (by decide) E0.room) (by decide) plain_null, E1.alive.add E1.room (by decide),
    store_field (T1.own_ent k1) (Nat.le_trans (by decide) E1.room) (by decide) (plain_i32 _),
    run_ta_set_parent_obj (T2.own_ent k2).parent (.inl rfl), E3.alive.add E3.room (by decide), h4, ?_, ?_⟩
  · have hl : ∀ {i r}, N.role i = some r → i < M.blocks.size := fun h => T.lt _ _ h
    have q := (mid_wr (X := fun r => r = .ent k.val) (M := M) hr (0 : Nat) (CVal.encode (N.lstP none)) rfl).wr T.lt hr (8 : Nat) (CVal.encode (SInt.ofInt 32 (-1))) rfl
    exact (q.trans m3 T.lt fun _ _ _ _ h => h).wr T.lt hr _ _ rfl
  · rw [setE_setE, setE_setE] at T4
    unfold Play
    have ho : owner (setE w k (some (cutOff e))) = putP (owner w) k.val none := by
      funext i
      unfold owner putP
      rw [setE_entries, List.getElem?_set]
      split
      · rename_i h
        rw [ite_eq_left h.symm]; rfl
      · rename_i h
        rw [ite_eq_right (Ne.symm h)]
    rw [ho]
    exact T4
end

section
open rmpv_common.playlist
theorem list_ref_inv {w : Playlists} {p : PlaylistPtr} {l : Lst} (h : list_ref w p = .ok l) : w.lists.val[p.id.val]? = some (some l) := by
  cases hx : w.lists.val[p.id.val]? with
  | none =>
    obtain ⟨e, he⟩ := vec_index_no (v := w.lists) (i := p.id) (fun h => by rw [List.getElem?_eq_getElem h] at hx; cases hx)
    unfold list_ref at h
    rw [he] at h
    simp at h
  | some o =>
    cases o with
    | none =>
      unfold list_ref at h
      rw [vec_at _ _ hx, Aeneas.Std.bind_ok] at h
      simp at h
    | some x =>
      rw [list_ref_ok hx] at h
      cases Aeneas.Std.Result.ok_injective h
      rfl

theorem from_index_port {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} (T : Table N P H M w) {pl : PlaylistPtr}
    {i : Aeneas.Std.I32} {y : Option EntryPtr} (h : playlist_entry_from_index w pl i = .ok y) :
    ∀ c, y = some c → c.id.val < w.entries.val.length := by
  rintro c rfl
  unfold playlist_entry_from_index at h
  split at h
  swap
  · cases Aeneas.Std.Result.ok_injective h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  swap
  · cases Aeneas.Std.Result.ok_injective h
  obtain ⟨l, h1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨j, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨c', h2, h⟩ := Equiv.bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  have hl := list_ref_inv h1
  by_cases hj : j.val < l.entries.val.length
  · rw [vec_at _ _ (List.getElem?_eq_getElem hj)] at h2
    cases Aeneas.Std.Result.ok_injective h2
    exact T.held hl (List.getElem_mem hj)
  · obtain ⟨e, he⟩ := vec_index_no hj
    rw [he] at h2
    simp at h2

/-- The entry that `playlist_entry_get_rel` gives is one of the table. -/
theorem get_rel_port {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} (T : Table N P H M w) {e : EntryPtr}
    {d : Aeneas.Std.I32} {y : Option EntryPtr} (h : playlist_entry_get_rel w e d = .ok y) :
    ∀ c, y = some c → c.id.val < w.entries.val.length := by
  rintro c rfl
  unfold playlist_entry_get_rel at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨x, -, h⟩ := Equiv.bind_eq_ok h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
  · obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    exact from_index_port T h _ rfl

end

theorem entries_cut {w y : Playlists} {j : Usize} {l l' : Lst} {v : Aeneas.Std.alloc.vec.Vec EntryPtr} {i : Nat} {r : Role}
    (hl : w.lists.val[j.val]? = some (some l)) (hl' : y.lists.val[j.val]? = some (some l')) (he : l'.entries = l.entries)
    (hv : v.val = l'.entries.val.eraseIdx i) (h : Entries (setL y j (some { l' with entries := v })) j.val r) : Entries w j.val r := by
  have hlt := (List.getElem?_eq_some_iff.mp hl').1
  obtain ⟨l2, h1, p, h2, h3⟩ := h
  rw [setL_get hlt] at h1
  cases h1
  exact ⟨l, hl, p, by rw [← he]; exact List.mem_of_mem_eraseIdx (hv ▸ h2), h3⟩

end Equiv.Playlist
