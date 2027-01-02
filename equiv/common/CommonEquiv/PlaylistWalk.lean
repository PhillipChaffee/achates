import CommonEquiv.PlaylistGrow
import CommonEquiv.PlaylistSame

/-!
# Copies of strings, and the calls a walk of a list makes

* `strdup_made`, `strdup_dead`: `talloc_strdup` under a live or a freed
  block, with the port's `bstrdup0`.
* `Table.new_path`: a path that entries will share is made.
* `ArgAt`: an array of parameters that the caller holds, in blocks that the
  call does not write.
* `add_param_port`: what the port's `playlist_entry_add_param` leaves.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-! ## `talloc_strdup` -/

theorem IsCStr.cut {M : Mem} {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M q s) :
    Region M q (Loop.cnt s.val ++ [⟨0⟩]) := by
  obtain ⟨b, o, rfl⟩ := region_obj h
  have h1 := Loop.region_take h ((Loop.cnt s.val).length + 1)
  rwa [Loop.take_cnt] at h1

theorem strdup_made {M : Mem} {p : Nat} {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (hp : TallocParent M (.obj p 0))
    (hq : IsCStr M q s) (hs : s.length < allocBound) : ∃ M' y, (Talloc.ta_xstrdup (.obj p 0) q).run M = .ok (.obj M.blocks.size 0, M') ∧
      rmpv_common.rmpv_misc.bstr.bstrdup0 s = .ok y ∧
      OneMade (fun _ => False) M M' M.blocks.size (· = newB p (y.val ++ [⟨0⟩])) := by
  obtain ⟨y, hy, hyv⟩ := Regrow.bstrdup0_ok s
  obtain ⟨b, o, rfl⟩ := region_obj hq
  have hlen := Loop.cnt_length_le s.val
  refine ⟨_, y, Regrow.run_ta_xstrdup hp (IsCStr.cut hq) (Regrow.cnt_no_nul _) (Nat.lt_of_le_of_lt hlen (by simpa using hs)),
    (show @rmpv_common.rmpv_misc.bstr.bstrdup0 = @rmpv_misc.bstr.bstrdup0 by with_unfolding_all rfl) ▸ hy, ?_⟩
  have hold : ∀ (B : Block) i, i < M.blocks.size → (M.blocks.push B)[i]? = M.blocks[i]? := fun B i hi => by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  refine ⟨by simp, fun i hi _ => hold _ i hi, fun i blk hb => ⟨blk.data, (hold _ i (Array.getElem?_eq_some_iff.mp hb).1).trans hb⟩,
    Nat.le_refl _, ⟨_, Array.getElem?_push_size, ?_⟩, fun i blk h1 h2 hb => ?_⟩
  · rw [hyv]; rfl
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega

theorem strdup_dead {M : Mem} {p : Nat} {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (hp : ¬ Alive M p) (hlt : p < M.blocks.size)
    (hq : IsCStr M q s) (hs : s.length < allocBound) : ∃ e, (Talloc.ta_xstrdup (.obj p 0) q).run M = .error (.ub e) := by
  obtain ⟨b, o, rfl⟩ := region_obj hq
  have hr := IsCStr.cut hq
  have hlen := Loop.cnt_length_le s.val
  have hs' : s.val.length < allocBound := by simpa using hs
  have hz := Regrow.cnt_no_nul s.val
  generalize Loop.cnt s.val = c at hr hlen hz
  unfold allocBound at hs'
  have hn : (UInt.ofNat 64 c.length).toNat = c.length := uofNat_toNat_lt (by omega)
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, hd⟩ := id hr
  cases he
  have hread : (Talloc.strnBytes (.obj b o) c.length 0 []).run M = .ok (c.map toU8, M) := by
    rw [strnBytes_go hb hl h0 hsz hd _ 0 [] (by simp), List.drop_zero, List.take_left]
    have : List.takeWhile (fun x => x != 0#u8) c = c := by
      have h1 := List.takeWhile_append_of_pos (p := fun x => x != 0#u8) (l₁ := c) (l₂ := []) fun x hx => by simpa using hz x hx
      simpa using h1
    rw [this]; rfl
  have hsz' : (UInt.ofNat 64 ((c.map toU8).length + 1)).toNat = c.length + 1 := by
    rw [List.length_map]; exact uofNat_toNat_lt (by omega)
  have hsp : ∀ B : Block, B.live = true → B.kind = .talloc →
      ∃ e, (Talloc.ta_set_parent (.obj M.blocks.size 0) (.obj p 0)).run { M with blocks := M.blocks.push B } = .error (.ub e) := fun B h1 h2 =>
    run_ta_set_parent_ub_parent (.inr ⟨_, B, rfl, Array.getElem?_push_size, h1, h2⟩) (by
      rintro (h | ⟨b, blk, h, hb, hl, -⟩)
      · cases h
      · cases h
        refine hp ⟨blk, ?_, hl⟩
        rw [← hb]
        show _ = (M.blocks.push B)[p]?
        rw [Array.getElem?_push, ite_eq_right (by omega)])
  unfold Talloc.ta_xstrdup Talloc.ta_xstrndup
  rw [ite_eq_right (by simp)]
  simp only [StateT.run_bind, Loop.run_cstr hr fun _ _ => rfl, Regrow.cnt_self hz, except_bind_ok, List.length_map, hn]
  rw [ite_eq_right (by simp)]
  simp only [StateT.run_bind, hread, except_bind_ok]
  rw [run_ta_alloc_size (tallocParent_null M) _ (by rw [hsz']; unfold Mem.allocLimit; omega)]
  simp only [except_bind_ok]
  rw [hsz', run_storeBytes (b := M.blocks.size) (off := 0) Array.getElem?_push_size rfl (Int.le_refl _) (by simp) rfl (.inl (Nat.le_refl _))]
  simp only [except_bind_ok, push_modify_size]
  generalize write (Array.replicate (c.length + 1) MByte.undef) _ _ = d
  obtain ⟨e, he⟩ := hsp { data := d, align := 16, kind := .talloc, parent := none } rfl rfl
  exact ⟨e, (congrArg (fun x => Except.bind x _) he).trans rfl⟩

section
variable {N N' : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {m M M' : Mem} {w : Playlists} {X : Role → Prop}

/-- The string in the block just made. -/
theorem made_cstr {p c : Nat} {y : Str} (h : OneMade (fun _ => False) M M' c (· = newB p (y.val ++ [⟨0⟩]))) :
    IsCStr M' (.obj c 0) y.slice := by
  obtain ⟨blk, hb, rfl⟩ := h.holds
  unfold IsCStr
  rw [slice_val]
  refine ⟨c, 0, _, rfl, hb, rfl, Int.le_refl _, ?_, fun i hi => ?_⟩
  · simp [newB]
  · simp only [Int.toNat_zero, Nat.zero_add, newB, List.getElem?_toArray, List.getElem?_map]
    rw [List.getElem?_eq_getElem hi]
    rfl

/-- A path that entries will share, under a list. -/
theorem Table.new_path (T : Table N P H M w) {j c : Nat} {y : Str} (hj : N.role (N.lst j) = some (.lst j))
    (h : OneMade (fun _ => False) M M' c (· = newB (N.lst j) (y.val ++ [⟨0⟩]))) :
    Mid [] (fun _ => False) N M (N.add c .path) M' ∧ Table (N.add c .path) P H M' w ∧ (N.add c .path).role c = some .path :=
  T.made (r := .path) h (fun blk hb => by rw [hb]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩) (T.heap.lt hj) trivial
    (fun q hq => by rw [hj] at hq; cases hq; trivial) trivial

/-! ## The caller's parameters -/

/-- The parameters `ps` in an array at `p`, which the caller holds: the
array and the strings are in blocks that are no block of a role in `X`. -/
def ArgAt (N : Names) (X : Role → Prop) (M : Mem) (p : Ptr) (ps : List Param) : Prop :=
  ps = [] ∨ ∃ (a o : Nat), p = .obj a (o : Int) ∧ Alive M a ∧ o + 32 * ps.length ≤ (blockOf M a).data.size ∧
    (∀ r, N.role a = some r → ¬ X r) ∧ ∀ (i : Nat) (x : Param), ps[i]? = some x → ∃ g1 g2 : Agg,
      (Mem.loadAgg (.obj a ((o + 32 * i : Nat) : Int)) 16 8).run M = .ok (g1, M) ∧
      (Mem.loadAgg (.obj a ((o + 32 * i + 16 : Nat) : Int)) 16 8).run M = .ok (g2, M) ∧
      IsBstr M g1 x.name.slice ∧ IsBstr M g2 x.value.slice ∧
      (∀ c o, Agg.get Ptr g1 0 = .ok (.obj c o) ∨ Agg.get Ptr g2 0 = .ok (.obj c o) → ∀ r, N.role c = some r → ¬ X r)

theorem IsBstr.kept {g : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M g s)
    (hk : ∀ c o, Agg.get Ptr g 0 = .ok (.obj c o) → M'.blocks[c]? = M.blocks[c]?) : IsBstr M' g s := by
  obtain ⟨h1, q, h2, h3, h4⟩ := h
  obtain ⟨b, o, rfl⟩ := region_obj h4
  exact ⟨h1, _, h2, h3, region_at_block (hk b o h2) h4⟩

theorem IsBstr.obj {g : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M g s) {c : Nat} {o : Int}
    (hg : Agg.get Ptr g 0 = .ok (.obj c o)) : c < M.blocks.size := by
  obtain ⟨-, q, h2, -, b, off, blk, rfl, hb, -⟩ := h
  rw [hg] at h2
  cases h2
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem ArgAt.kept {p : Ptr} {ps : List Param} (h : ArgAt N X M p ps) (hM : Mid [] X N M N' M') : ArgAt N' X M' p ps := by
  rcases h with rfl | ⟨a, o, rfl, h1, h2, h3, h4⟩
  · exact .inl rfl
  have ha := hM.same a h1.lt h3
  refine .inr ⟨a, o, rfl, (SameB.of_eq ha).alive h1, by rw [(SameB.of_eq ha).size h1]; exact h2,
    by rw [hM.role a h1.lt]; exact h3, fun i x hx => ?_⟩
  obtain ⟨g1, g2, k1, k2, k3, k4, k5⟩ := h4 i x hx
  refine ⟨g1, g2, load_same k1 ha, load_same k2 ha, IsBstr.kept k3 fun c o hc => hM.same c (IsBstr.obj k3 hc) (k5 c o (.inl hc)),
    IsBstr.kept k4 fun c o hc => hM.same c (IsBstr.obj k4 hc) (k5 c o (.inr hc)), fun c o hc => ?_⟩
  rw [hM.role c (hc.elim (IsBstr.obj k3) (IsBstr.obj k4))]
  exact k5 c o hc

theorem ArgAt.mono {Y : Role → Prop} {p : Ptr} {ps : List Param} (h : ArgAt N X M p ps) (hY : ∀ r, Y r → X r) : ArgAt N Y M p ps := by
  rcases h with rfl | ⟨a, o, rfl, h1, h2, h3, h4⟩
  · exact .inl rfl
  refine .inr ⟨a, o, rfl, h1, h2, fun r hr hy => h3 r hr (hY r hy), fun i x hx => ?_⟩
  obtain ⟨g1, g2, k1, k2, k3, k4, k5⟩ := h4 i x hx
  exact ⟨g1, g2, k1, k2, k3, k4, fun c o hc r hr hy => k5 c o hc r hr (hY r hy)⟩

/-- The place `i` of the array: its address, that of its second member, and
the two strings. -/
theorem ArgAt.cell {p : Ptr} {ps : List Param} (h : ArgAt N X M p ps) {i : Nat} (hi : i < ps.length) :
    ∃ (q0 q1 : Ptr) (g1 g2 : Agg), (∀ x : Int, x = i → (Ptr.add p 32 x).run M = .ok (q0, M)) ∧
      (Mem.loadAgg q0 16 8).run M = .ok (g1, M) ∧ (Ptr.add q0 1 16).run M = .ok (q1, M) ∧
      (Mem.loadAgg q1 16 8).run M = .ok (g2, M) ∧ IsBstr M g1 ps[i].name.slice ∧ IsBstr M g2 ps[i].value.slice := by
  rcases h with rfl | ⟨a, o, rfl, ⟨blk, hb, hl⟩, h2, -, h4⟩
  · cases hi
  obtain ⟨g1, g2, k1, k2, k3, k4, -⟩ := h4 i _ (List.getElem?_eq_getElem hi)
  rw [blockOf_eq hb] at h2
  refine ⟨_, _, g1, g2, fun x hx => ?_, k1, ?_, k2, k3, k4⟩
  · subst hx
    rw [run_add hb hl (by push_cast; omega) (by push_cast; omega)]
    congr 3
    push_cast
    omega
  · rw [run_add hb hl (by push_cast; omega) (by push_cast; omega)]
    congr 3

/-! ## The port's parameters -/

theorem push_inv {α : Type} {v y : Aeneas.Std.alloc.vec.Vec α} {x : α} (h : Aeneas.Std.alloc.vec.Vec.push v x = .ok y) :
    y.val = v.val ++ [x] := by
  unfold Aeneas.Std.alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h; simp
  · simp at h

open rmpv_common.playlist Aeneas.Std in
/-- The port's accessors are given a live entry or list. -/
theorem entry_mut_inv {w : Playlists} {p : EntryPtr} {r} (h : entry_mut w p = .ok r) :
    ∃ x, w.entries.val[p.id.val]? = some (some x) ∧ r = (x, fun e => setE w p.id (some e)) := by
  cases hx : w.entries.val[p.id.val]? with
  | none =>
    exfalso
    unfold entry_mut at h
    obtain ⟨a, h1, -⟩ := Equiv.bind_eq_ok h
    rw [alloc.vec.Vec.index_mut_slice_index] at h1
    unfold alloc.vec.Vec.index_mut_usize at h1
    obtain ⟨b, h2, -⟩ := Equiv.bind_eq_ok h1
    unfold alloc.vec.Vec.index_usize at h2
    have hg : w.entries[p.id.val]? = none := hx
    simp [hg] at h2
  | some o =>
    cases o with
    | none =>
      unfold entry_mut at h
      rw [vec_mut_at _ _ hx] at h
      simp at h
    | some x =>
      rw [entry_mut_ok hx] at h
      exact ⟨x, rfl, (Result.ok_injective h).symm⟩

/-- What the port leaves of a table when only parameters are written: the
lists, and of each entry all but its parameters, as far as another step asks. -/
structure Tame (w y : Playlists) : Prop where
  lists : y.lists = w.lists
  len : y.entries.val.length = w.entries.val.length

theorem Tame.refl (w : Playlists) : Tame w w := ⟨rfl, rfl⟩
theorem Tame.trans {w y z : Playlists} (h : Tame w y) (g : Tame y z) : Tame w z := ⟨g.lists.trans h.lists, g.len.trans h.len⟩
/-- The place just set. -/
theorem setE_at {w : Playlists} {k : Usize} {x e e' : Entry} (hx : w.entries.val[k.val]? = some (some x))
    (h : (setE w k (some e)).entries.val[k.val]? = some (some e')) : e' = e := by
  rw [setE_entries, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hx).1] at h
  cases h; rfl

theorem Tame.set (w : Playlists) (k : Usize) (e : Entry) : Tame w (setE w k (some e)) := ⟨rfl, by simp⟩

theorem usize_add_inv {a b : Usize} {y : Usize} (h : (a + b : Aeneas.Std.Result Usize) = .ok y) : y.val = a.val + b.val := by
  have := Aeneas.Std.UScalar.add_equiv a b
  rw [h] at this
  exact this.2.1

open rmpv_common.playlist Aeneas.Std in
/-- The port's `playlist_entry_add_param` is given a live entry, and leaves
it with one parameter more. -/
theorem add_param_port {w y : Playlists} {e : EntryPtr} {s t : Slice Aeneas.Std.U8} (h : playlist_entry_add_param w e s t = .ok y) :
    ∃ x ps, w.entries.val[e.id.val]? = some (some x) ∧ ps.val.length = x.params.val.length + 1 ∧
      y = setE w e.id (some { x with params := ps }) := by
  unfold playlist_entry_add_param at h
  obtain ⟨n, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨v, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨r, h1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨x, hx, rfl⟩ := entry_mut_inv h1
  obtain ⟨ps, h2, h⟩ := Equiv.bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact ⟨x, ps, hx, by rw [push_inv h2]; simp, rfl⟩
end

open rmpv_common.playlist Aeneas.Std in
/-- The port's `playlist_entry_add_params` changes one entry. -/
theorem add_params_port {e : EntryPtr} {ps : Slice Param} : ∀ (k : Nat) {w y : Playlists} {n : Usize}, ps.length - n.val = k →
    playlist_entry_add_params_loop w e ps n = .ok y → Tame w y := by
  intro k
  induction k with
  | zero =>
    intro w y n hk h
    rw [playlist_entry_add_params_loop, ite_eq_right (show ¬ n < Slice.len ps from fun h => by
      have h : n.val < (Slice.len ps).val := h
      simp at hk h; omega)] at h
    cases Result.ok_injective h
    exact .refl w
  | succ k ih =>
    intro w y n hk h
    rw [playlist_entry_add_params_loop, ite_eq_left (show n < Slice.len ps by
      show n.val < (Slice.len ps).val
      simp at hk ⊢; omega)] at h
    obtain ⟨pp, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨w1, h1, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨n1, h2, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨x, qs, -, -, rfl⟩ := add_param_port h1
    have := usize_add_inv h2
    exact (Tame.set _ _ _).trans (ih (by simp at this; omega) h)

end Equiv.Playlist
