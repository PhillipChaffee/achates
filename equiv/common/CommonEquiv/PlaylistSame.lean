import CommonEquiv.PlaylistRead
import Equiv.Assert

/-!
# Comparisons and assertions on a table of playlists

* `Table.eq_lst`, `Table.eq_ent`: C's `==` on two pointers to objects of the
  table is the port's `==` on their numbers, or one of them is freed and the
  use of the pointer is undefined.
* `is_in_ok` and the like: what the port's comparisons give.
* `Mid.static`: a string literal is where it was, since it is read-only and a
  block of the table is not.
* `sim_assert`: C stops at a failed `mp_assert`, and the port fails.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
set_option linter.concreteInstances false
namespace Equiv.Playlist
open rmpv_common.playlist (Playlists)

/-- The number a pointer of the port holds. -/
abbrev lid (p : Option ListPtr) : Option Nat := p.map (·.id.val)
abbrev eid (p : Option EntryPtr) : Option Nat := p.map (·.id.val)

section
variable {N N' : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {m M : Mem} {w : Playlists}

theorem eq_dead [Adjacency] {a : Nat} (h : ¬ Alive M a) (q : Ptr) : ∃ s, (Ptr.eq (.obj a 0) q).run M = .error (.ub s) := by
  obtain ⟨s, hs⟩ := live_dead h 0
  refine ⟨s, ?_⟩
  unfold Ptr.eq
  rw [StateT.run_bind, hs]
  rfl

theorem eq_dead_right [Adjacency] {a b : Nat} (ha : Alive M a) (h : ¬ Alive M b) :
    ∃ s, (Ptr.eq (.obj a 0) (.obj b 0)).run M = .error (.ub s) := by
  obtain ⟨s, hs⟩ := live_dead h 0
  obtain ⟨blk, hb, hl⟩ := ha
  refine ⟨s, ?_⟩
  unfold Ptr.eq
  simp only [StateT.run_bind, run_live (off := 0) hb hl, Equiv.except_bind_ok, hs]
  rfl

theorem eq_alive [Adjacency] {a b : Nat} (ha : Alive M a) (hb : Alive M b) (h1 : 0 < (blockOf M a).data.size)
    (h2 : 0 < (blockOf M b).data.size) : (Ptr.eq (.obj a 0) (.obj b 0)).run M = .ok (decide (a = b), M) := by
  obtain ⟨x, hx, hxl⟩ := ha
  obtain ⟨y, hy, hyl⟩ := hb
  rw [blockOf_eq hx] at h1
  rw [blockOf_eq hy] at h2
  rw [run_eq hx hxl hy hyl]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (by omega), decide_eq_false h]

theorem live_null : Ptr.null.live.run M = .ok (none, M) := rfl

theorem null_eq [Adjacency] {b : Nat} (hb : Alive M b) : (Ptr.eq .null (.obj b 0)).run M = .ok (false, M) := by
  obtain ⟨y, hy, hyl⟩ := hb
  unfold Ptr.eq
  simp only [StateT.run_bind, live_null, Equiv.except_bind_ok, run_live (off := 0) hy hyl]
  rfl

theorem eq_null [Adjacency] {b : Nat} (hb : Alive M b) : (Ptr.eq (.obj b 0) .null).run M = .ok (false, M) := by
  obtain ⟨y, hy, hyl⟩ := hb
  unfold Ptr.eq
  simp only [StateT.run_bind, run_live (off := 0) hy hyl]
  rfl

theorem Table.lst_inj (T : Table N P H M w) {i j : Nat} (hi : i < w.lists.val.length) (hj : j < w.lists.val.length) :
    N.lst i = N.lst j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := (T.lst i _ (List.getElem?_eq_getElem hi)).1
  have h2 := (T.lst j _ (List.getElem?_eq_getElem hj)).1
  rw [h, h2] at h1
  cases h1; rfl

theorem Table.ent_inj (T : Table N P H M w) {i j : Nat} (hi : i < w.entries.val.length) (hj : j < w.entries.val.length) :
    N.ent i = N.ent j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := (T.ent i _ (List.getElem?_eq_getElem hi)).1
  have h2 := (T.ent j _ (List.getElem?_eq_getElem hj)).1
  rw [h, h2] at h1
  cases h1; rfl

/-- `p == pl` for a pointer to a list that may be NULL. -/
theorem Table.eq_lst [Adjacency] (T : Table N P H M w) {p : Option ListPtr} {pl : ListPtr}
    (hp : ∀ q, p = some q → q.id.val < w.lists.val.length) (hpl : pl.id.val < w.lists.val.length) :
    (Ptr.eq (N.lstP p) (.obj (N.lst pl.id.val) 0)).run M = .ok (decide (lid p = some pl.id.val), M) ∨
      ∃ s, (Ptr.eq (N.lstP p) (.obj (N.lst pl.id.val) 0)).run M = .error (.ub s) := by
  rcases T.list_or hpl with ⟨l, hl⟩ | hd
  · have hL := T.list hl
    cases p with
    | none => exact .inl (null_eq hL.alive)
    | some q =>
      rcases T.list_or (hp q rfl) with ⟨l', hl'⟩ | hd
      · have hL' := T.list hl'
        refine .inl ((eq_alive hL'.alive hL.alive (Nat.lt_of_lt_of_le (by decide) hL'.room)
          (Nat.lt_of_lt_of_le (by decide) hL.room)).trans ?_)
        simp only [T.lst_inj (hp q rfl) hpl, lid, Option.map_some, Option.some.injEq]
      · exact .inr (eq_dead hd _)
  · cases p with
    | none =>
      obtain ⟨s, hs⟩ := live_dead hd 0
      refine .inr ⟨s, ?_⟩
      unfold Ptr.eq
      simp only [Names.lstP, StateT.run_bind, live_null, Equiv.except_bind_ok, hs]
      rfl
    | some q =>
      rcases T.list_or (hp q rfl) with ⟨l', hl'⟩ | hd'
      · exact .inr (eq_dead_right (T.list hl').alive hd)
      · exact .inr (eq_dead hd' _)

/-- `a == b` for two pointers to entries, the second not NULL. -/
theorem Table.eq_ent [Adjacency] (T : Table N P H M w) {p : Option EntryPtr} {e : EntryPtr}
    (hp : ∀ q, p = some q → q.id.val < w.entries.val.length) (he : e.id.val < w.entries.val.length) :
    (Ptr.eq (N.entP p) (.obj (N.ent e.id.val) 0)).run M = .ok (decide (eid p = some e.id.val), M) ∨
      ∃ s, (Ptr.eq (N.entP p) (.obj (N.ent e.id.val) 0)).run M = .error (.ub s) := by
  rcases T.entry_or he with ⟨l, hl⟩ | hd
  · have hL := T.entry hl
    cases p with
    | none => exact .inl (null_eq hL.alive)
    | some q =>
      rcases T.entry_or (hp q rfl) with ⟨l', hl'⟩ | hd
      · have hL' := T.entry hl'
        refine .inl ((eq_alive hL'.alive hL.alive (Nat.lt_of_lt_of_le (by decide) hL'.room)
          (Nat.lt_of_lt_of_le (by decide) hL.room)).trans ?_)
        simp only [T.ent_inj (hp q rfl) he, eid, Option.map_some, Option.some.injEq]
      · exact .inr (eq_dead hd _)
  · cases p with
    | none =>
      obtain ⟨s, hs⟩ := live_dead hd 0
      refine .inr ⟨s, ?_⟩
      unfold Ptr.eq
      simp only [Names.entP, StateT.run_bind, live_null, Equiv.except_bind_ok, hs]
      rfl
    | some q =>
      rcases T.entry_or (hp q rfl) with ⟨l', hl'⟩ | hd'
      · exact .inr (eq_dead_right (T.entry hl').alive hd)
      · exact .inr (eq_dead hd' _)

/-- `a != b`, from `a == b`. -/
theorem ne_of_eq [Adjacency] {p q : Ptr} {b : Bool}
    (h : (Ptr.eq p q).run M = .ok (b, M) ∨ ∃ s, (Ptr.eq p q).run M = .error (.ub s)) :
    (Ptr.ne p q).run M = .ok (!b, M) ∨ ∃ s, (Ptr.ne p q).run M = .error (.ub s) := by
  unfold Ptr.ne
  rcases h with h | ⟨s, h⟩
  · refine .inl ?_
    rw [StateT.run_bind, h]
    rfl
  · refine .inr ⟨s, ?_⟩
    rw [StateT.run_bind, h]
    rfl

theorem entP_null (N : Names) (p : Option EntryPtr) : (N.entP p != Ptr.null) = p.isSome := by cases p <;> rfl
theorem lstP_null (N : Names) (p : Option ListPtr) : (N.lstP p != Ptr.null) = p.isSome := by cases p <;> rfl

/-- The entries a member of the table points to are numbers of it. -/
theorem Table.current_lt (T : Table N P H M w) {j : Nat} {l : Lst} (hl : w.lists.val[j]? = some (some l)) :
    ∀ c, l.current = some c → c.id.val < w.entries.val.length := (T.lst _ _ hl).2.2.1
theorem Table.pl_lt (T : Table N P H M w) {k : Nat} {e : Entry} (he : w.entries.val[k]? = some (some e)) :
    ∀ p, e.pl = some p → p.id.val < w.lists.val.length := (T.ent _ _ he).2.2.2

/-! ## The string literals -/

/-- A literal is no block of the table. -/
theorem Heap.static (h : Heap N m) {b : Nat} (hb : StaticAt m b) : N.role b = none := by
  cases hr : N.role b with
  | none => rfl
  | some r =>
    obtain ⟨blk, h1, h2⟩ := h.good b r hr
    obtain ⟨blk', h3, h4, h5, -⟩ := hb
    rw [h1] at h3
    cases h3
    rw [(h2 h4).2.1] at h5
    cases h5

theorem Mid.static {E : List Nat} {X : Role → Prop} (h : Mid E X N m N' M) (hh : Heap N m) {b : Nat} (hb : StaticAt m b) :
    StaticAt M b := by
  have h0 := h.same b hb.lt fun r hr => by rw [hh.static hb] at hr; cases hr
  obtain ⟨blk, h1, h2⟩ := hb
  exact ⟨blk, h0.trans h1, h2⟩
end

section
variable {α β γ δ : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop} {M : Mem} {r : Aeneas.Std.Result γ}

/-- C stops at a failed assertion, where the port fails. -/
theorem asserted {b1 b2 b3 : Nat} {line : U32} {k : Nat → Unit → Achates.M α} {f : Aeneas.Std.Error} (h1 : StaticAt M b1)
    (h2 : StaticAt M b2) (h3 : StaticAt M b3) (hr : r = .fail f) :
    Sim Q (fun n => Libc.«__assert_fail» (.obj b1 0) (.obj b2 0) line (.obj b3 0) >>= k n) M r := by
  obtain ⟨x, y, z, h⟩ := run_assert_fail (m := M) line rfl rfl rfl h1 h2 h3
  exact .inr (.inr ⟨0, fun n _ => ⟨_, run_bind_of_err h, trivial⟩, f, hr⟩)
end

theorem massert_no {γ : Type} {p : Prop} [Decidable p] {k : Unit → Aeneas.Std.Result γ} (h : ¬ p) :
    Aeneas.Std.bind (Aeneas.Std.massert p) k = .fail .assertionFailure := by
  unfold Aeneas.Std.massert
  rw [ite_eq_right h]
  exact Aeneas.Std.bind_fail _ _

theorem massert_yes {γ : Type} {p : Prop} [Decidable p] {k : Unit → Aeneas.Std.Result γ} (h : p) :
    Aeneas.Std.bind (Aeneas.Std.massert p) k = k () := by
  unfold Aeneas.Std.massert
  rw [ite_eq_left h]
  exact Aeneas.Std.bind_ok _ _

/-! ## The port's comparisons -/

section
variable {w : Playlists} {pl : ListPtr} {l : Lst} {p : EntryPtr} {e : Entry}
open rmpv_common.playlist Aeneas.Std

theorem usize_dec (a b : Usize) : decide (a = b) = decide (a.val = b.val) := by
  by_cases h : a = b
  · simp [h]
  · rw [decide_eq_false h, decide_eq_false fun hv => h (UScalar.eq_of_val_eq hv)]

theorem same_entry_ok (a b : Option EntryPtr) : same_entry a b = .ok (decide (eid a = eid b)) := by
  unfold same_entry
  rcases a with - | a <;> rcases b with - | b <;> simp [eid, usize_dec]

theorem is_in_ok (h : w.entries.val[p.id.val]? = some (some e)) :
    is_in w p pl = .ok (decide (lid e.pl = some pl.id.val)) := by
  unfold is_in
  rw [entry_ref_ok h]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  rcases e.pl with - | q <;> simp [lid, usize_dec]

theorem is_null_ok : is_null_or_in w none pl = .ok true := rfl
theorem is_null_or_in_ok (h : w.entries.val[p.id.val]? = some (some e)) :
    is_null_or_in w (some p) pl = .ok (decide (lid e.pl = some pl.id.val)) := is_in_ok h
end

/-! ## Numbers that both sides hold -/

section
open Aeneas.Std

theorem ci32_int (x : Aeneas.Std.I32) : (ci32 x).toInt = x.val := rfl
theorem i32_ci32 (x : Aeneas.Std.I32) : Equiv.i32 (ci32 x) = x := rfl
theorem ci32_i32 (x : Achates.I32) : ci32 (Equiv.i32 x) = x := rfl
theorem i32_int (x : Achates.I32) : (Equiv.i32 x).val = x.toInt := rfl

theorem int_ext {x y : Achates.I32} (h : x.toInt = y.toInt) : x = y := by
  cases x; cases y
  exact congrArg _ (BitVec.eq_of_toInt_eq h)

theorem int_eq (x y : Achates.I32) : (x == y) = true ↔ x.toInt = y.toInt := by
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [h], int_ext⟩
theorem int_ne (x y : Achates.I32) : (x != y) = true ↔ x.toInt ≠ y.toInt := by
  rw [bne_iff_ne]
  exact ⟨fun h g => h (int_ext g), fun h g => h (by rw [g])⟩

/-- `direction == -1 || direction == +1`. -/
theorem dir_iff (d : Achates.I32) :
    ((d == (SInt.ofInt 32 (-1))) || (d == (1 : Achates.I32))) = true ↔
      (decide (Equiv.i32 d = (-1)#i32) || decide (Equiv.i32 d = 1#i32)) = true := by
  rw [Bool.or_eq_true, int_eq, int_eq, Bool.or_eq_true]
  refine or_congr (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ decide_eq_true_iff.symm)
    (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ decide_eq_true_iff.symm)
  · exact IScalar.eq_of_val_eq h
  · exact congrArg IScalar.val h
  · exact IScalar.eq_of_val_eq h
  · exact congrArg IScalar.val h

theorem dir_val (d : Achates.I32) :
    (decide (Equiv.i32 d = (-1)#i32) || decide (Equiv.i32 d = 1#i32)) = true ↔ d.toInt = -1 ∨ d.toInt = 1 := by
  rw [← dir_iff, Bool.or_eq_true, int_eq, int_eq]
  exact Iff.rfl

theorem ofBool_eq (b : Bool) : ((SInt.ofBool 32 b) != 0) = b := by cases b <;> rfl

/-- C's comparison of two numbers the port holds. -/
theorem ci32_ne (a b : Aeneas.Std.I32) : (ci32 a != ci32 b) = (a != b) := by
  rw [Bool.eq_iff_iff, int_ne, bne_iff_ne]
  exact ⟨fun h g => h (by rw [g]), fun h g => h (IScalar.eq_of_val_eq g)⟩
theorem ci32_beq (a b : Aeneas.Std.I32) : (ci32 a == ci32 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, int_eq, decide_eq_true_iff]
  exact ⟨fun g => IScalar.eq_of_val_eq g, fun h => by rw [h]⟩
theorem ci32_gt (a b : Aeneas.Std.I32) : decide (ci32 a > ci32 b) = decide (a > b) := rfl

/-- What the port does without a current entry, once the walk back from the
end of a completed list is ruled out. -/
theorem next_none {α : Type} {d : Achates.I32} (hd : d.toInt = -1 ∨ d.toInt = 1) {a b : Bool} {x y z : α}
    (h : ¬ (a && decide (d < 0)) = true) :
    (if a = true then if Equiv.i32 d < 0#i32 then x else if b = true then z else if Equiv.i32 d > 0#i32 then y else z
      else if b = true then z else if Equiv.i32 d > 0#i32 then y else z) = if (!b && decide (d > 0)) = true then y else z := by
  rw [Bool.and_eq_true, lt_zero] at h
  have h1 : (Equiv.i32 d < 0#i32) ↔ d.toInt < 0 := Iff.rfl
  have h2 : (Equiv.i32 d > 0#i32) ↔ 0 < d.toInt := Iff.rfl
  have h3 : decide (d > 0) = decide (0 < d.toInt) := rfl
  simp only [h1, h2, h3]
  rcases hd with hd | hd <;> rw [hd] at h ⊢ <;> cases a <;> cases b <;> simp at h ⊢

/-- The port adds two `i32` as C adds two `int`, where C does. -/
theorem port_add {a b : Aeneas.Std.I32} {c : Achates.I32} (h : c.toInt = a.val + b.val) : (a + b : Aeneas.Std.Result Aeneas.Std.I32) = .ok (Equiv.i32 c) := by
  have h1 : c.bv.toInt = c.toInt := rfl
  have h2 := BitVec.toInt_lt (x := c.bv)
  have h3 := BitVec.le_toInt (x := c.bv)
  obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.I32.add_spec (x := a) (y := b) (by scalar_tac) (by scalar_tac))
  rw [hz]
  exact congrArg _ (IScalar.eq_of_val_eq (hv.trans h.symm))

theorem port_sub {a b : Aeneas.Std.I32} {c : Achates.I32} (h : c.toInt = a.val - b.val) : (a - b : Aeneas.Std.Result Aeneas.Std.I32) = .ok (Equiv.i32 c) := by
  have h1 : c.bv.toInt = c.toInt := rfl
  have h2 := BitVec.toInt_lt (x := c.bv)
  have h3 := BitVec.le_toInt (x := c.bv)
  obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.I32.sub_spec (x := a) (y := b) (by scalar_tac) (by scalar_tac))
  rw [hz]
  exact congrArg _ (IScalar.eq_of_val_eq (hv.trans h.symm))

/-- The port's `start` and `end` of `playlist_update_indexes`. -/
theorem begin_eq (s : Achates.I32) : (if Equiv.i32 s > 0#i32 then Aeneas.Std.Result.ok (Equiv.i32 s) else .ok 0#i32) =
    .ok (Equiv.i32 (if decide (s > 0) = true then s else 0)) := by
  by_cases h : 0 < s.toInt
  · rw [ite_eq_left ((gt_zero s).mpr h), ite_eq_left (show Equiv.i32 s > 0#i32 from h)]
  · rw [ite_eq_right (mt (gt_zero s).mp h), ite_eq_right (show ¬ Equiv.i32 s > 0#i32 from h)]; rfl

theorem begin_ge (s : Achates.I32) : 0 ≤ (if decide (s > 0) = true then s else 0 : Achates.I32).toInt := by
  by_cases h : 0 < s.toInt
  · rw [ite_eq_left ((gt_zero s).mpr h)]; omega
  · rw [ite_eq_right (mt (gt_zero s).mp h)]; exact Int.le_refl _

/-- The port's `end`: the count for a negative one or one past it. -/
theorem end_eq (e n : Achates.I32) :
    (if Equiv.i32 e < 0#i32 then Aeneas.Std.Result.ok (Equiv.i32 n) else if Equiv.i32 e > Equiv.i32 n then .ok (Equiv.i32 n) else
      .ok (Equiv.i32 e)) =
    .ok (Equiv.i32 (if decide (e < 0) = true then n else if decide (e > n) = true then n else e)) := by
  by_cases h : e.toInt < 0
  · rw [ite_eq_left ((lt_zero e).mpr h), ite_eq_left (show Equiv.i32 e < 0#i32 from h)]
  · rw [ite_eq_right (mt (lt_zero e).mp h), ite_eq_right (show ¬ Equiv.i32 e < 0#i32 from h)]
    by_cases h1 : n.toInt < e.toInt
    · rw [ite_eq_left ((gt_int e n).mpr h1), ite_eq_left (show Equiv.i32 e > Equiv.i32 n from h1)]
    · rw [ite_eq_right (mt (gt_int e n).mp h1), ite_eq_right (show ¬ Equiv.i32 e > Equiv.i32 n from h1)]

theorem end_le (e n : Achates.I32) :
    (if decide (e < 0) = true then n else if decide (e > n) = true then n else e : Achates.I32).toInt ≤ n.toInt := by
  split
  · exact Int.le_refl _
  split
  · exact Int.le_refl _
  rename_i h
  have := mt (gt_int e n).mpr h
  omega

/-- One less, in the port's `usize`. -/
theorem usize_pred {α : Type} {v : List α} {i : Usize} (h : 0 < v.length) (hi : i.val = v.length) :
    ∃ z : Usize, (i - 1#usize : Aeneas.Std.Result Usize) = .ok z ∧ z.val = v.length - 1 := by
  obtain ⟨z, h1, h2⟩ := spec_exists (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, h1, by rw [h2.1, hi]; rfl⟩

theorem is_empty_eq {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.is_empty v = .ok (decide (v.val.length = 0)) := rfl

/-- C's `a == b ? 0 : a > b ? 1 : -1` is the port's. -/
theorem cmp_eq (a b : Aeneas.Std.I32) : rmpv_common.playlist.cmp_int a b =
    .ok (if a.val = b.val then 0#i32 else if b.val < a.val then 1#i32 else (-1)#i32) := by
  unfold rmpv_common.playlist.cmp_int
  by_cases h : a = b
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun g => h (IScalar.eq_of_val_eq g)]
    by_cases h' : b.val < a.val
    · rw [ite_eq_left h', ite_eq_left (show a > b from h')]
    · rw [ite_eq_right h', ite_eq_right (show ¬ a > b from h')]
end

theorem slice_val (y : Equiv.CommonStrs.Str) : y.slice.val = y.val := by
  unfold Aeneas.Std.alloc.vec.Vec.slice; rfl
theorem deref_slice (y : Equiv.CommonStrs.Str) : Aeneas.Std.alloc.vec.Vec.deref y = y.slice := Aeneas.Std.Slice.ext _ _ (by rw [slice_val]; exact Aeneas.Std.Slice.from_val ..)

/-- The port's test that an entry is the file of its own playlist: what
`strcmp` says of its file name and its playlist's path. -/
theorem is_its_own_ok {e : Entry} {a b : Equiv.CommonStrs.Str} {y : Aeneas.Std.I32} (ha : e.filename = some a) (hb : e.playlist_path = some b)
    (h : rmpv_misc.clib.strcmp a.slice b.slice = .ok y) :
    rmpv_common.playlist.is_its_own_playlist e = .ok (decide (y = 0#i32)) := by
  have h : rmpv_common.rmpv_misc.clib.strcmp a.slice b.slice = .ok y :=
    (show @rmpv_common.rmpv_misc.clib.strcmp = @rmpv_misc.clib.strcmp by with_unfolding_all rfl) ▸ h
  rw [← deref_slice, ← deref_slice] at h
  unfold rmpv_common.playlist.is_its_own_playlist
  rw [ha, hb]
  show rmpv_common.playlist.same_path (some a) (some b) = _
  unfold rmpv_common.playlist.same_path
  exact (congrArg (Aeneas.Std.bind · fun i => Aeneas.Std.Result.ok (decide (i = 0#i32))) h).trans (Aeneas.Std.bind_ok _ _)

theorem is_its_own_no {e : Entry} (hb : e.playlist_path = none) : rmpv_common.playlist.is_its_own_playlist e = .ok false := by
  unfold rmpv_common.playlist.is_its_own_playlist
  rw [hb]
  rfl

/-- `strcmp` with a freed string is undefined. -/
theorem cstr_dead {M : Mem} {b c : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : ¬ Alive M b) (ha : IsCStr M (.obj c 0) s) :
    ∃ s, (Libc.strcmp (.obj c 0) (.obj b 0)).run M = .error (.ub s) := by
  obtain ⟨s', hs⟩ := live_dead h 0
  refine ⟨s', ?_⟩
  unfold Libc.strcmp
  simp only [StateT.run_bind, Loop.run_cstr ha fun _ _ => rfl, Equiv.except_bind_ok]
  unfold Libc.cstr
  simp only [StateT.run_bind, hs]
  rfl

/-- `strcmp` of a string and NULL is undefined. -/
theorem strcmp_null {M : Mem} (q : Ptr) : ∃ s, (Libc.strcmp .null q).run M = .error (.ub s) := ⟨_, rfl⟩

end Equiv.Playlist

set_option hygiene false in
/-- C's comparison that `h` is about: one of the pointers is freed and the
use is undefined, or the comparison gives what the port's gives. -/
macro "sim_same " h:term : tactic => `(tactic| (
  rcases ($h) with hrun | ⟨_, hub⟩
  swap
  · exact Equiv.Sim.undef hub trivial
  sim_by hrun))
