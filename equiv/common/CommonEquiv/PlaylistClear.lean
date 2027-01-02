import CommonEquiv.PlaylistStatics

/-!
What `playlist_remove` leaves of the lists, for the two functions that call it
in a loop.

* `remove_port`: the list has one entry less, each of them one it had.
* `Fewer`: what such a loop keeps.
-/

namespace Equiv.Playlist
open Achates Aeneas.Std
open rmpv_common.playlist

/-- The roles of the blocks of list `j` and of the entries in it. -/
def Whole (w : Playlists) (j : Nat) (r : Role) : Prop :=
  ofLst j r ∨ ∃ l, w.lists.val[j]? = some (some l) ∧ ∃ p ∈ l.entries.val, ofEnt p.id.val r

/-- The tables `w` and `y` are as long, and list `j` of `y` has `k` entries
fewer than that of `w`, all of them out of it. -/
structure Fewer (w y : Playlists) (j k : Nat) : Prop where
  lists : y.lists.val.length = w.lists.val.length
  len : y.entries.val.length = w.entries.val.length
  lst : ∀ l, w.lists.val[j]? = some (some l) → ∃ l', y.lists.val[j]? = some (some l') ∧ l'.entries.val.length + k = l.entries.val.length ∧
    ∀ p ∈ l'.entries.val, p ∈ l.entries.val

theorem Fewer.refl (w : Playlists) (j : Nat) : Fewer w w j 0 := ⟨rfl, rfl, fun l h => ⟨l, h, rfl, fun _ h => h⟩⟩

theorem Fewer.trans {w y z : Playlists} {j a b : Nat} (h : Fewer w y j a) (g : Fewer y z j b) : Fewer w z j (a + b) := by
  refine ⟨g.lists.trans h.lists, g.len.trans h.len, fun l hl => ?_⟩
  obtain ⟨l1, h1, h2, h3⟩ := h.lst l hl
  obtain ⟨l2, g1, g2, g3⟩ := g.lst l1 h1
  exact ⟨l2, g1, by omega, fun p hp => h3 p (g3 p hp)⟩

/-- What one removal changes is a part of the whole list. -/
theorem Fewer.out {w y : Playlists} {j k : Nat} {l : Lst} (h : Fewer w y j k) (hl : w.lists.val[j]? = some (some l)) {l' : Lst}
    (hl' : y.lists.val[j]? = some (some l')) {p : EntryPtr} (hp : p ∈ l'.entries.val) {r : Role} (ho : Out y j p.id.val r) : Whole w j r := by
  obtain ⟨l1, h1, -, h3⟩ := h.lst l hl
  rw [hl'] at h1
  cases h1
  rcases ho with h | h | h | ⟨l2, h1, q, h2, h4⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr ⟨l, hl, p, h3 p hp, h⟩
  · rw [hl'] at h1
    cases h1
    exact .inr ⟨l, hl, q, h3 q h2, .inl h4⟩

theorem list_mut_inv {w : Playlists} {p : PlaylistPtr} {r} (h : list_mut w p = .ok r) :
    ∃ x, w.lists.val[p.id.val]? = some (some x) ∧ r = (x, fun l => setL w p.id (some l)) := by
  cases hx : w.lists.val[p.id.val]? with
  | none =>
    exfalso
    unfold list_mut at h
    obtain ⟨a, h1, -⟩ := Equiv.bind_eq_ok h
    rw [alloc.vec.Vec.index_mut_slice_index] at h1
    unfold alloc.vec.Vec.index_mut_usize at h1
    obtain ⟨b, h2, -⟩ := Equiv.bind_eq_ok h1
    unfold alloc.vec.Vec.index_usize at h2
    have hg : w.lists[p.id.val]? = none := hx
    simp [hg] at h2
  | some o =>
    cases o with
    | none =>
      unfold list_mut at h
      rw [vec_mut_at _ _ hx] at h
      simp at h
    | some x =>
      rw [list_mut_ok hx] at h
      exact ⟨x, rfl, (Result.ok_injective h).symm⟩

theorem unref_port {w y : Playlists} {e : EntryPtr} (h : playlist_entry_unref w e = .ok y) : Tame w y := by
  unfold playlist_entry_unref at h
  obtain ⟨_, h1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨x, h2, rfl⟩ := entry_mut_inv h1
  obtain ⟨i, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  dsimp only at h
  have hlt := (List.getElem?_eq_some_iff.mp h2).1
  split at h
  · rw [vec_mut_at _ _ (setE_get hlt _)] at h
    simp only [Aeneas.Std.bind_ok] at h
    cases Aeneas.Std.Result.ok_injective h
    exact ⟨rfl, by simp⟩
  · cases Aeneas.Std.Result.ok_injective h
    exact ⟨rfl, by simp⟩

/-- A removal takes one entry out of its list. -/
theorem remove_port {w y : Playlists} {pl : PlaylistPtr} {e : EntryPtr} (h : playlist_remove w pl e = .ok y) : Fewer w y pl.id.val 1 := by
  unfold playlist_remove at h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨l, h1, h⟩ := Equiv.bind_eq_ok h
  have hl := list_ref_inv h1
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨w1, h2, h⟩ := Equiv.bind_eq_ok h
  have hw1 : w1.entries = w.entries ∧ w1.lists.val.length = w.lists.val.length ∧ ∃ l1 : Lst, w1.lists.val[pl.id.val]? = some (some l1) ∧ l1.entries = l.entries := by
    split at h2
    · obtain ⟨_, -, h2⟩ := Equiv.bind_eq_ok h2
      rw [list_mut_ok hl] at h2
      simp only [Aeneas.Std.bind_ok] at h2
      cases Aeneas.Std.Result.ok_injective h2
      exact ⟨rfl, by simp, _, setL_get hlt _, rfl⟩
    · cases Aeneas.Std.Result.ok_injective h2
      exact ⟨rfl, rfl, l, hl, rfl⟩
  obtain ⟨k1, k2, l1, k3, k4⟩ := hw1
  obtain ⟨x, -, h⟩ := Equiv.bind_eq_ok h
  rw [list_mut_ok k3] at h
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift] at h
  obtain ⟨v, h3, h⟩ := Equiv.bind_eq_ok h
  have hi : (IScalar.hcast .Usize x.pl_index).val < l1.entries.val.length := by
    by_contra hn
    obtain ⟨er, her⟩ := remove_at_no hn
    rw [her] at h3
    simp at h3
  obtain ⟨v', h4, h5⟩ := remove_at_ok hi
  rw [h4] at h3
  cases Aeneas.Std.Result.ok_injective h3
  obtain ⟨w3, h6, h⟩ := Equiv.bind_eq_ok h
  have hm := update_indexes_port h6
  obtain ⟨_, h7, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨x3, -, rfl⟩ := entry_mut_inv h7
  have ht := unref_port h
  have hout : y.lists = w3.lists ∧ y.entries.val.length = w3.entries.val.length := ⟨ht.lists, by rw [ht.len, setE_entries, List.length_set]⟩
  have hy : y.lists.val[pl.id.val]? = some (some { l1 with entries := v }) := by
    rw [hout.1, hm.lists]
    exact setL_get (k2 ▸ hlt) _
  refine ⟨?_, ?_, fun l0 h0 => ⟨_, hy, ?_, ?_⟩⟩
  · rw [hout.1, hm.lists]
    simpa using k2
  · rw [hout.2, hm.len, setL_entries, k1]
  · rw [hl] at h0
    cases h0
    show v.val.length + 1 = _
    rw [k4] at hi h5
    rw [h5, List.length_eraseIdx_of_lt hi]
    omega
  · rw [hl] at h0
    cases h0
    intro p hp
    rw [← k4]
    exact List.mem_of_mem_eraseIdx (h5 ▸ hp)

/-- `a == b` for two pointers to entries, the first not NULL. -/
theorem Table.eq_ent_l [Adjacency] {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} (T : Table N P H M w)
    {p : Option EntryPtr} {e : EntryPtr} (hp : ∀ q, p = some q → q.id.val < w.entries.val.length) (he : e.id.val < w.entries.val.length) :
    (Ptr.eq (.obj (N.ent e.id.val) 0) (N.entP p)).run M = .ok (decide (some e.id.val = eid p), M) ∨
      ∃ s, (Ptr.eq (.obj (N.ent e.id.val) 0) (N.entP p)).run M = .error (.ub s) := by
  rcases T.entry_or he with ⟨l, hl⟩ | hd
  swap
  · exact .inr (eq_dead hd _)
  have hL := T.entry hl
  cases p with
  | none => exact .inl (eq_null hL.alive)
  | some q =>
    rcases T.entry_or (hp q rfl) with ⟨l', hl'⟩ | hd
    · have hL' := T.entry hl'
      refine .inl ((eq_alive hL.alive hL'.alive (Nat.lt_of_lt_of_le (by decide) hL.room)
        (Nat.lt_of_lt_of_le (by decide) hL'.room)).trans ?_)
      simp only [T.ent_inj he (hp q rfl), eid, Option.map_some, Option.some.injEq]
    · exact .inr (eq_dead_right hL.alive hd)

theorem remove_unless_ok {w : Playlists} {pl : PlaylistPtr} {n : Usize} {l : Lst} (hl : w.lists.val[pl.id.val]? = some (some l)) (hi : n.val < l.entries.val.length) :
    remove_unless_current w pl n = if decide (some (l.entries.val[n.val]'hi).id.val = eid l.current) = true then .ok w
      else playlist_remove w pl (l.entries.val[n.val]'hi) := by
  unfold remove_unless_current
  rw [list_ref_ok hl, Aeneas.Std.bind_ok, vec_at _ _ (List.getElem?_eq_getElem hi), Aeneas.Std.bind_ok, same_entry_ok, Aeneas.Std.bind_ok]
  rfl

end Equiv.Playlist
