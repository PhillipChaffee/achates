import CommonEquiv.PlaylistClear

/-!
# Entries handed to another list

The steps of `playlist_transfer_entries_to`.

* `insert_n_ok`: the port's own `MP_TARRAY_INSERT_N_AT`.
* `Table.set_hole`: what the port writes in a place that C has not written.
* `Play.hand`: the steps that put one entry in its place of the new list.
* `Stolen`: the directory strings that the steps give another talloc parent.
  The table does not say which list they are under, so the theorems say it.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-! ## The port's gap in an array -/

section
open Aeneas.Std rmpv_common.playlist

theorem insert_n_loop {at_ c : Usize} : ∀ (k : Nat) {v : alloc.vec.Vec EntryPtr} {n : Usize}, n.val - at_.val = k → n.val + c.val ≤ v.val.length →
    ∃ u, insert_n_at_loop v at_ c n = .ok u ∧ u.val.length = v.val.length ∧
      ∀ i, u.val[i]? = if at_.val + c.val ≤ i ∧ i < n.val + c.val then v.val[i - c.val]? else v.val[i]? := by
  intro k
  induction k with
  | zero =>
    intro v n hk hv
    rw [insert_n_at_loop]
    refine ⟨v, ite_eq_right (show ¬ n > at_ from fun h => by have : at_.val < n.val := h; omega), rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  | succ k ih =>
    intro v n hk hv
    rw [insert_n_at_loop]
    have hlt : n > at_ := show at_.val < n.val by omega
    rw [ite_eq_left hlt]
    obtain ⟨n1, h1, h2⟩ := usize_sub_one (a := n) (by omega)
    have hn1 : n1.val < v.val.length := by omega
    obtain ⟨z, h3, h4⟩ := Equiv.IcyPort.usize_add (x := n1) (y := c) (by have := v.property; scalar_tac)
    have hz : z.val < v.val.length := by omega
    rw [h1, Aeneas.Std.bind_ok, vec_at v n1 (List.getElem?_eq_getElem hn1), Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok,
      vec_mut_at v z (List.getElem?_eq_getElem hz), Aeneas.Std.bind_ok]
    obtain ⟨u, g1, g2, g3⟩ := ih (v := alloc.vec.Vec.set v z (v.val[n1.val]'hn1)) (n := n1) (by omega) (by rw [set_val, List.length_set]; omega)
    refine ⟨u, g1, by rw [g2, set_val, List.length_set], fun i => ?_⟩
    rw [g3, set_val, List.getElem?_set, List.getElem?_set]
    by_cases e1 : z.val = i
    · subst e1
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hz, ite_eq_left (by omega), ← List.getElem?_eq_getElem hn1]
      congr 1
      omega
    · by_cases e2 : at_.val + c.val ≤ i ∧ i < n1.val + c.val
      · rw [ite_eq_left e2, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right e2, ite_eq_right e1, ite_eq_right (by omega)]

/-- The gap: the entries before `at`, `c` places that hold anything, and the
entries from `at` on. -/
theorem insert_n_ok {v : alloc.vec.Vec EntryPtr} {at_ c : Usize} {x : EntryPtr} (h : at_.val ≤ v.val.length) (hm : v.val.length + c.val < 2 ^ 31) :
    ∃ u, insert_n_at v at_ c x = .ok u ∧ u.val.length = v.val.length + c.val ∧ (∀ p ∈ u.val, p ∈ v.val ∨ (p = x ∧ 0 < c.val)) ∧
      (∀ i, i < at_.val → u.val[i]? = v.val[i]?) ∧ ∀ i, at_.val + c.val ≤ i → u.val[i]? = v.val[i - c.val]? := by
  have hlen : (alloc.vec.Vec.len v).val = v.val.length := alloc.vec.Vec.len_val _
  obtain ⟨z, h3, h4⟩ := Equiv.IcyPort.usize_add (x := alloc.vec.Vec.len v) (y := c) (by
    have := two_pow_32_le
    have : Usize.max = 2 ^ System.Platform.numBits - 1 := by scalar_tac
    omega)
  obtain ⟨r, h5, h6⟩ := spec_exists (alloc.vec.Vec.resize_spec EntryPtr.Insts.CoreCloneClone v z x rfl)
  have h7 : r.val = v.val ++ List.replicate c.val x := by
    rw [h6, List.resize]
    split <;> simp_all
  obtain ⟨u, g1, g2, g3⟩ := insert_n_loop (at_ := at_) (c := c) (v := r) (n := alloc.vec.Vec.len v) _ rfl (by rw [h7]; simp [hlen])
  refine ⟨u, ?_, by rw [g2, h7]; simp, fun p hp => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold insert_n_at
    rw [massert_yes (show at_ ≤ alloc.vec.Vec.len v from show at_.val ≤ _ by omega), h3, Aeneas.Std.bind_ok, h5, Aeneas.Std.bind_ok]
    exact g1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hr : ∀ j q, r.val[j]? = some q → q ∈ v.val ∨ (q = x ∧ 0 < c.val) := fun j q hq => by
      have := List.mem_of_getElem? hq
      rw [h7, List.mem_append, List.mem_replicate] at this
      rcases this with h | h
      · exact .inl h
      · exact .inr ⟨h.2, by omega⟩
    have h8 := g3 i
    rw [List.getElem?_eq_getElem hi] at h8
    split at h8
    · exact hr _ _ h8.symm
    · exact hr _ _ h8.symm
  · rw [g3, ite_eq_right (by omega), h7, List.getElem?_append_left (by omega)]
  · rw [g3]
    split
    · rw [h7, List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by rw [h7]; simp; omega), List.getElem?_eq_none (by omega)]
end

/-! ## One entry put in its place -/

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists}

/-- Another entry named for a place that C has not written. -/
theorem Table.set_hole (T : Table N P H M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {v : Aeneas.Std.alloc.vec.Vec EntryPtr}
    (hlen : v.val.length = l.entries.val.length) (hv : ∀ i, ¬ H j.val i → v.val[i]? = l.entries.val[i]?)
    (hes : ∀ p ∈ v.val, p.id.val < w.entries.val.length) : Table N P H M (setL w j (some { l with entries := v })) := by
  obtain ⟨hr, hL, hcl, -⟩ := T.lst _ _ hj
  refine T.set_lst hj T.heap T.within (fun _ _ h => h) rfl rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) ?_ hcl hes
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hL
  refine ⟨g1, g2, ?_, ?_, g5, g6, g7, g8, g9, g10⟩
  · rcases g3 with ⟨g, g0⟩ | ⟨a, g, k1, k2, k3, k4⟩
    · refine .inl ⟨g, List.eq_nil_of_length_eq_zero ?_⟩
      show v.val.length = 0
      rw [hlen, g0]; rfl
    · exact .inr ⟨a, g, k1, k2, by show 8 * v.val.length ≤ _; rw [hlen]; exact k3, fun i x hx hn => k4 i x ((hv i hn).symm.trans hx) hn⟩
  · obtain ⟨n, h1, h2⟩ := g4
    exact ⟨n, h1, by rw [h2]; show _ = ((v.val.length : Nat) : Int); rw [hlen]⟩

theorem owner_put {k : Usize} {e : Entry} (hk : k.val < w.entries.val.length) (e : Entry) :
    owner (setE w k (some e)) = putP (owner w) k.val (e.pl.map (·.id.val)) := by
  funext i
  unfold owner putP
  rw [setE_entries, List.getElem?_set]
  split
  · rename_i h
    rw [ite_eq_left h.symm]; rfl
  · rename_i h
    rw [ite_eq_right (Ne.symm h)]

/-- The entry `e` handed to the list `pl` at the place `idx`, as number `id`. -/
def handed (e : Entry) (pl : rmpv_common.playlist.PlaylistPtr) (idx : Aeneas.Std.I32) (id : Aeneas.Std.U64) : Entry :=
  { e with pl := some pl, pl_index := idx, id := id }

theorem Play.hand {pl : rmpv_common.playlist.PlaylistPtr} {k : EntryPtr} {K : Nat → Prop} {l : Lst} {e : Entry}
    (T : Table N (owner w) (Holes noHole pl.id.val K) M w) (hj : w.lists.val[pl.id.val]? = some (some l))
    (hk : w.entries.val[k.id.val]? = some (some e)) {i : Nat} (hi : i < l.entries.val.length) (hK : K i) {idx : I32} (hidx : idx.toInt = i)
    {v : Aeneas.Std.alloc.vec.Vec EntryPtr} (hv : v.val = l.entries.val.set i k) :
    ∃ a M1 M2 M3 M4 M5 M6,
      (Mem.store (.obj (N.ent k.id.val) 0) (Ptr.obj (N.lst pl.id.val) 0)).run M = .ok ((), M1) ∧
      (Ptr.add (.obj (N.ent k.id.val) 0) 1 8).run M1 = .ok (.obj (N.ent k.id.val) ((8 : Nat) : Int), M1) ∧
      (Mem.store (.obj (N.ent k.id.val) ((8 : Nat) : Int)) idx).run M1 = .ok ((), M2) ∧
      (Ptr.add (.obj (N.ent k.id.val) 0) 1 16).run M2 = .ok (.obj (N.ent k.id.val) ((16 : Nat) : Int), M2) ∧
      (Ptr.add (.obj (N.lst pl.id.val) 0) 1 40).run M2 = .ok (.obj (N.lst pl.id.val) ((40 : Nat) : Int), M2) ∧
      (Mem.load U64 (.obj (N.lst pl.id.val) ((40 : Nat) : Int))).run M2 = .ok (cu64 l.id_alloc, M2) ∧
      (Mem.store (.obj (N.lst pl.id.val) ((40 : Nat) : Int)) (cu64 l.id_alloc + 1)).run M2 = .ok ((), M3) ∧
      (Mem.store (.obj (N.ent k.id.val) ((16 : Nat) : Int)) (cu64 l.id_alloc + 1)).run M3 = .ok ((), M4) ∧
      (Mem.load Ptr (.obj (N.lst pl.id.val) 0)).run M4 = .ok (.obj a 0, M4) ∧
      (Ptr.add (.obj (N.ent k.id.val) 0) 1 8).run M4 = .ok (.obj (N.ent k.id.val) ((8 : Nat) : Int), M4) ∧
      (Mem.load I32 (.obj (N.ent k.id.val) ((8 : Nat) : Int))).run M4 = .ok (idx, M4) ∧
      (Ptr.add (.obj a 0) 8 (SInt.toInt idx)).run M4 = .ok (.obj a ((8 * i : Nat) : Int), M4) ∧
      (Mem.store (.obj a ((8 * i : Nat) : Int)) (Ptr.obj (N.ent k.id.val) 0)).run M4 = .ok ((), M5) ∧
      (Talloc.ta_steal_ (.obj (N.lst pl.id.val) 0) (.obj (N.ent k.id.val) 0)).run M5 = .ok (.obj (N.ent k.id.val) 0, M6) ∧
      Mid [] (fun r => r = .lst pl.id.val ∨ r = .arr pl.id.val ∨ r = .ent k.id.val) N M N M6 ∧
      (∀ (x : Nat) (q : Ptr), N.role (N.ent x) = some (.ent x) → FieldIs M (.obj (N.ent x) 0) (32 : Nat) Ptr q → FieldIs M6 (.obj (N.ent x) 0) (32 : Nat) Ptr q) ∧
      (let w' := setE (setL w pl.id (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id
        (some (handed e pl (i32 idx) (u64 (cu64 l.id_alloc + 1))))
      Table N (owner w') (Holes noHole pl.id.val fun x => K x ∧ x ≠ i) M6 w') := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hr := (T.ent _ _ hk).1
  have hrl := (T.lst _ _ hj).1
  have hpl : ∀ p, some pl = some p → p.id.val < w.lists.val.length := fun p hp => by cases hp; exact hjl
  have E0 := T.entry hk
  have E1 := E0.put_pl (T.own_ent hk) hr (some pl)
  have T1 := T.wr_ent hk E1 hpl
  have k1 := setE_get hlt (some { e with pl := some pl })
  have E2 := E1.put_index (T1.own_ent k1) hr idx
  have T2 := T1.wr_ent k1 E2 hpl
  rw [setE_setE] at T2
  have k2 := setE_get hlt (some { e with pl := some pl, pl_index := i32 idx })
  have hj2 : (setE w k.id (some { e with pl := some pl, pl_index := i32 idx })).lists.val[pl.id.val]? = some (some l) := hj
  have L2 := T2.list hj2
  have L3 := L2.put_ids (T2.own_lst hj2) hrl (cu64 l.id_alloc + 1)
  have T3 := T2.wr_lst hj2 L3 (fun c h => T2.current_lt hj2 c h) fun c => T2.held hj2
  have k3 : (setL (setE w k.id (some { e with pl := some pl, pl_index := i32 idx })) pl.id (some { l with id_alloc := u64 (cu64 l.id_alloc + 1) })).entries.val[k.id.val]? = _ := k2
  have E3 := T3.entry k3
  have E4 := E3.put_id (T3.own_ent k3) hr (cu64 l.id_alloc + 1)
  have T4 := T3.wr_ent k3 E4 (fun p hp => by cases hp; simpa using hjl)
  have hj4 : (setE (setL (setE w k.id (some { e with pl := some pl, pl_index := i32 idx })) pl.id (some { l with id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id
    (some { e with pl := some pl, pl_index := i32 idx, id := u64 (cu64 l.id_alloc + 1) })).lists.val[pl.id.val]? = some (some { l with id_alloc := u64 (cu64 l.id_alloc + 1) }) := setL_get (w := w) hjl _
  have L4 := T4.list hj4
  have T5 := T4.set_hole hj4 (v := v) (by rw [hv, List.length_set]) (fun x hx => by
    rw [hv, List.getElem?_set_ne]
    rintro rfl
    exact hx (by rw [holes_self]; exact hK)) (fun p hp => by
    rw [hv] at hp
    rcases List.mem_or_eq_of_mem_set hp with h | rfl
    · simpa using T.held hj h
    · simpa using hlt)
  have hw : setL (setE (setL (setE w k.id (some { e with pl := some pl, pl_index := i32 idx })) pl.id (some { l with id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id
      (some { e with pl := some pl, pl_index := i32 idx, id := u64 (cu64 l.id_alloc + 1) })) pl.id (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) }) =
      setE (setL w pl.id (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id (some (handed e pl (i32 idx) (u64 (cu64 l.id_alloc + 1)))) := by
    show setE (setE (setL (setL w pl.id _) pl.id _) k.id _) k.id _ = _
    rw [setL_setL, setE_setE]
    rfl
  have hj5 : (setE (setL w pl.id (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id (some (handed e pl (i32 idx) (u64 (cu64 l.id_alloc + 1))))).lists.val[pl.id.val]? =
    some (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) }) := setL_get (w := w) hjl _
  have k5 : (setE (setL w pl.id (some { l with entries := v, id_alloc := u64 (cu64 l.id_alloc + 1) })) k.id (some (handed e pl (i32 idx) (u64 (cu64 l.id_alloc + 1))))).entries.val[k.id.val]? =
    some (some (handed e pl (i32 idx) (u64 (cu64 l.id_alloc + 1)))) := setE_get (by simpa using hlt) _
  replace T5 := hw ▸ T5
  have hvi : i < v.val.length := by rw [hv, List.length_set]; exact hi
  have hvk : v.val[i] = k := by simp [hv]
  rcases L4.entries with ⟨-, h0⟩ | ⟨a, hf, ga, gal, gsz, -⟩
  · have h0' : l.entries.val = [] := h0
    rw [h0'] at hi; cases hi
  obtain ⟨f1, M5, f2, f3, f4, -⟩ := T5.fill hj5 hf hvi
  simp only [hvk] at f2
  obtain ⟨f5, f6⟩ := f4.adopt k5 (j := some pl.id.val) (fun i hi => by cases hi; simpa using hjl)
  have hkeep : ∀ (x : Nat) (q : Ptr), N.role (N.ent x) = some (.ent x) → FieldIs M (.obj (N.ent x) 0) (32 : Nat) Ptr q →
      ∀ (b o n : Nat) (bs : Array MByte) (M' : Mem), bs.size = n → (∀ y, N.role b = some (.ent y) → o + n ≤ 32) → ∀ (s : Role), N.role b = some s → 
      FieldIs M' (.obj (N.ent x) 0) (32 : Nat) Ptr q → FieldIs (wr M' b o bs) (.obj (N.ent x) 0) (32 : Nat) Ptr q := by
    intro x q hx h b o n bs M' hs hb s hs' h'
    by_cases e0 : N.ent x = b
    · subst e0
      exact field_apart hs h' (.inr (hb x hx))
    · exact Tree.fieldIs_local (Tree.wr_other M' (i := N.ent x) (b := b) (o : Int) bs e0) h'
  have hent5 : N.role (N.ent k.id.val) = some (.ent k.id.val) := hr
  have hM5 : M5 = wr (wr (wr (wr (wr M (N.ent k.id.val) (0 : Nat) (CVal.encode (N.lstP (some pl)))) (N.ent k.id.val) (8 : Nat) (CVal.encode idx)) (N.lst pl.id.val) (40 : Nat) (CVal.encode (cu64 l.id_alloc + 1)))
      (N.ent k.id.val) (16 : Nat) (CVal.encode (cu64 l.id_alloc + 1))) a (8 * i : Nat) (CVal.encode (Ptr.obj (N.ent k.id.val) 0)) := by
    have := store_field (v := Ptr.obj (N.ent k.id.val) 0) (T4.heap.own ga gal) (k := 8 * i) (by simp only [CVal.size]; have : i < l.entries.val.length := hi; have : 8 * l.entries.val.length ≤ _ := gsz; omega)
      (.inr ⟨by simp only [CVal.align]; omega, by decide⟩) (plain_obj _)
    rw [this] at f2
    cases f2
    rfl
  refine ⟨a, _, _, _, _, M5, reparentMem M5 (N.ent k.id.val) (some (N.lst pl.id.val)), store_field (v := N.lstP (some pl)) (T.own_ent hk) (Nat.le_trans (by decide) E0.room) (by decide) (plain_lstP N _),
    E1.alive.add E1.room (by decide), store_field (T1.own_ent k1) (Nat.le_trans (by decide) E1.room) (by decide) (plain_i32 _),
    E2.alive.add E2.room (by decide), L2.alive.add L2.room (by decide), (FieldIs.rd L2.ids).2,
    store_field (T2.own_lst hj2) (Nat.le_trans (by decide) L2.room) (by decide) (plain_u64 _),
    store_field (T3.own_ent k3) (Nat.le_trans (by decide) E3.room) (by decide) (plain_u64 _),
    FieldIs.first hf, E4.alive.add E4.room (by decide), (FieldIs.rd E4.pl_index).2, by rw [hidx]; exact f1, f2, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · intro x q hx h
    refine (reparent_same _ _ _ _).field ?_
    rw [hM5]
    refine hkeep x q hx h a _ 8 _ _ (plain_obj _).size (fun y hy => by rw [ga] at hy; cases hy) _ ga ?_
    refine hkeep x q hx h _ _ 8 _ _ (plain_u64 _).size (fun y hy => by decide) _ hr ?_
    refine hkeep x q hx h _ _ 8 _ _ (plain_u64 _).size (fun y hy => by rw [hrl] at hy; cases hy) _ hrl ?_
    refine hkeep x q hx h _ _ 4 _ _ (plain_i32 _).size (fun y hy => by decide) _ hr ?_
    exact hkeep x q hx h _ _ 8 _ _ (plain_lstP N _).size (fun y hy => by decide) _ hr h
  · dsimp only
    rw [owner_put (w := setL w pl.id _) (e := e) (by simpa using hlt), owner_setL]
    exact f6.holes fun x y h => by
      unfold Holes at h ⊢
      split at h <;> simp_all
  · unfold Talloc.ta_steal_
    rw [StateT.run_bind, run_ta_set_parent_obj (f4.own_ent k5).parent (.inr (by
      obtain ⟨blk, h1, h2, h3, -⟩ := f4.own_lst hj5
      exact ⟨_, blk, rfl, h1, h2, h3⟩))]
    rfl
  · have hX : ∀ {r : Role}, r = .ent k.id.val → (r = .lst pl.id.val ∨ r = .arr pl.id.val ∨ r = .ent k.id.val) := fun h => .inr (.inr h)
    rw [hM5]
    have q := ((((mid_wr (X := fun r => r = .lst pl.id.val ∨ r = .arr pl.id.val ∨ r = .ent k.id.val) (M := M) hr (0 : Nat) (CVal.encode (N.lstP (some pl))) (hX rfl)).wr T.lt hr (8 : Nat) (CVal.encode idx) (hX rfl)).wr T.lt hrl (40 : Nat)
      (CVal.encode (cu64 l.id_alloc + 1)) (.inl rfl)).wr T.lt hr (16 : Nat) (CVal.encode (cu64 l.id_alloc + 1)) (hX rfl)).wr T.lt ga (8 * i : Nat) (CVal.encode (Ptr.obj (N.ent k.id.val) 0)) (.inr (.inl rfl))
    rw [hM5] at f5
    exact q.trans f5 T.lt fun _ _ _ _ h => hX h
end

/-! ## The directory strings that go with the entries -/

/-- Of the directory strings of the table, those in `S` are under the block
`q` now and the same otherwise, and the others are as they were. -/
def Stolen (N : Names) (m M : Mem) (S : Nat → Prop) (q : Nat) : Prop :=
  ∀ c, N.role c = some .path → ∀ blk, m.blocks[c]? = some blk →
    (S c → M.blocks[c]? = some { blk with parent := some q }) ∧ (¬ S c → M.blocks[c]? = some blk)

/-- `c` is the directory string of one of the entries `es`. -/
def PathOf (N : Names) (m : Mem) (es : List EntryPtr) (c : Nat) : Prop :=
  ∃ p ∈ es, FieldIs m (.obj (N.ent p.id.val) 0) (32 : Nat) Ptr (.obj c 0)

section
variable {N N' : Names} {m M M' : Mem} {S S' : Nat → Prop} {q : Nat}

theorem Stolen.refl (h : ∀ c, ¬ S c) : Stolen N m m S q := fun c _ blk hb => ⟨fun hs => absurd hs (h c), fun _ => hb⟩

theorem Stolen.keep (h : Stolen N m M S q) (hs : ∀ c, N.role c = some .path → M'.blocks[c]? = M.blocks[c]?) : Stolen N m M' S q :=
  fun c hc blk hb => ⟨fun g => (hs c hc).trans ((h c hc blk hb).1 g), fun g => (hs c hc).trans ((h c hc blk hb).2 g)⟩

theorem Stolen.iff (h : Stolen N m M S q) (hs : ∀ c, S' c ↔ S c) : Stolen N m M S' q :=
  fun c hc blk hb => ⟨fun g => (h c hc blk hb).1 ((hs c).mp g), fun g => (h c hc blk hb).2 fun g' => g ((hs c).mpr g')⟩

theorem Stolen.step (h : Stolen N m M S q) (b : Nat) : Stolen N m (reparentMem M b (some q)) (fun c => S c ∨ c = b) q := by
  intro c hc blk hb
  rw [reparent_get]
  obtain ⟨h1, h2⟩ := h c hc blk hb
  by_cases e : b = c
  · subst e
    rw [ite_eq_left rfl]
    refine ⟨fun _ => ?_, fun g => absurd (.inr rfl) g⟩
    by_cases hs : S b
    · rw [h1 hs]; rfl
    · rw [h2 hs]; rfl
  · rw [ite_eq_right e]
    exact ⟨fun g => h1 (g.resolve_right (Ne.symm e)), fun g => h2 fun g' => g (.inl g')⟩
end

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists}

/-- `talloc_steal(pl, e->playlist_path)`: undefined where the string was
freed, and nothing where there is none. -/
theorem Table.steal_path (T : Table N P H M w) {k : EntryPtr} {e : Entry} (hk : w.entries.val[k.id.val]? = some (some e)) {j : Nat} (hj : j < w.lists.val.length) (hal : Alive M (N.lst j)) :
    ∃ p, FieldIs M (.obj (N.ent k.id.val) 0) (32 : Nat) Ptr p ∧ ((∃ s, (Talloc.ta_steal_ (.obj (N.lst j) 0) p).run M = .error (.ub s)) ∨
      ((p = .null ∧ (Talloc.ta_steal_ (.obj (N.lst j) 0) p).run M = .ok (p, M)) ∨
        ∃ c, p = .obj c 0 ∧ N.role c = some .path ∧ (Talloc.ta_steal_ (.obj (N.lst j) 0) p).run M = .ok (p, reparentMem M c (some (N.lst j))) ∧
          Mid [] (fun r => r = .path) N M N (reparentMem M c (some (N.lst j))) ∧ Table N P H (reparentMem M c (some (N.lst j))) w)) := by
  have hp := (T.entry hk).path
  have hrl := (T.lst _ _ (List.getElem?_eq_getElem hj)).1
  cases hd : e.playlist_path with
  | none =>
    rw [hd] at hp
    exact ⟨_, hp, .inr (.inl ⟨rfl, rfl⟩)⟩
  | some d =>
    rw [hd] at hp
    obtain ⟨c, h1, h2, -, -⟩ := hp
    refine ⟨_, h1, ?_⟩
    by_cases hc : Alive M c
    · obtain ⟨g1, g2⟩ := T.heap.reparent h2 (p := some (N.lst j)) (fun q hq => by cases hq; exact ⟨_, hrl⟩) fun _ => trivial
      refine .inr (.inr ⟨c, rfl, h2, ?_, g1, ?_⟩)
      · unfold Talloc.ta_steal_
        rw [StateT.run_bind, run_ta_set_parent_obj (T.heap.own h2 hc).parent (T.heap.own hrl hal).parent]
        rfl
      · refine T.upd (fun r => r = .path) g2 T.within (fun _ _ h => h) (fun _ _ => rfl) rfl
          (fun i r hi hx _ => g1.same i (T.lt _ _ hi) fun r' hr' => by rw [hi] at hr'; cases hr'; exact hx) (fun i _ => reparent_same _ _ _ i) (Nat.le_refl _) rfl
          (fun k' oe h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩)
          fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
    · have hno : ¬ TallocParent M (.obj c 0) := by
        rintro (h | ⟨b, blk, he, hb, hl, -⟩)
        · cases h
        · cases he; exact hc ⟨blk, hb, hl⟩
      obtain ⟨s, hs⟩ := Equiv.run_block_ub hno "ta_set_parent"
      refine .inl ⟨s, ?_⟩
      unfold Talloc.ta_steal_ Talloc.ta_set_parent
      simp only [StateT.run_bind, hs]
      rfl
end

end Equiv.Playlist
