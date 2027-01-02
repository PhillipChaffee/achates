import CommonEquiv.PlaylistSteps
import CommonEquiv.SamePort

/-!
# Reads of a table of playlists, on both sides

* `FieldIs.rd`: a member's address and its load. `LstAt.cell`: a place of a
  list's array.
* `add_dead`, `load_dead`: a step on a freed block is undefined, so nothing
  is asked of the port.
* `Table.list_or`, `Table.entry_or`: the object a number names is live, or
  it is a freed block.
* `list_ref_ok` and the like: what the port's accessors give.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.Playlist
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} {b : Nat}

theorem FieldIs.rd {α : Type} [CVal α] {k : Nat} {v : α} (h : FieldIs M (.obj b 0) (k : Int) α v) :
    (Ptr.add (.obj b 0) 1 (k : Int)).run M = .ok (.obj b (k : Int), M) ∧
      (Mem.load α (.obj b (k : Int))).run M = .ok (v, M) := by
  have := Tree.FieldIs.runs h
  rwa [Int.zero_add] at this

/-- The load of a struct's first member. -/
theorem FieldIs.first {α : Type} [CVal α] {v : α} (h : FieldIs M (.obj b 0) ((0 : Nat) : Int) α v) :
    (Mem.load α (.obj b 0)).run M = .ok (v, M) := (FieldIs.rd h).2

/-- The address of a member of a live block. -/
theorem Alive.add (h : Alive M b) {n k : Nat} (hr : n ≤ (blockOf M b).data.size) (hk : k ≤ n) :
    (Ptr.add (.obj b 0) 1 (k : Int)).run M = .ok (.obj b (k : Int), M) := by
  obtain ⟨blk, hb, hl⟩ := h
  rw [blockOf_eq hb] at hr
  rw [run_add hb hl (by omega) (by push_cast; omega)]
  congr 3
  push_cast
  omega

theorem live_dead (h : ¬ Alive M b) (o : Int) : ∃ s, (Ptr.live (.obj b o)).run M = .error (.ub s) := by
  unfold Ptr.live
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
  cases hb : M.blocks[b]? with
  | none => exact ⟨_, rfl⟩
  | some blk =>
    cases hl : blk.live with
    | true => exact absurd ⟨blk, hb, hl⟩ h
    | false => simp only [hl, Bool.not_false, ite_true]; exact ⟨_, rfl⟩

theorem add_dead (h : ¬ Alive M b) (o : Int) (es : Nat) (i : Int) :
    ∃ s, (Ptr.add (.obj b o) es i).run M = .error (.ub s) := by
  obtain ⟨s, hs⟩ := live_dead h o
  refine ⟨s, ?_⟩
  unfold Ptr.add
  rw [StateT.run_bind, hs]
  rfl

theorem load_dead {α : Type} [CVal α] (h : ¬ Alive M b) (o : Int) :
    ∃ s, (Mem.load α (.obj b o)).run M = .error (.ub s) := by
  unfold Mem.load Mem.loadBytes Mem.access
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
  cases hb : M.blocks[b]? with
  | none => exact ⟨_, rfl⟩
  | some blk =>
    cases hl : blk.live with
    | true => exact absurd ⟨blk, hb, hl⟩ h
    | false => simp only [hl, Bool.not_false, ite_true]; exact ⟨_, rfl⟩

/-- A list of the table is there, or its block is freed. -/
theorem Table.list_or (T : Table N P H M w) {j : Nat} (hj : j < w.lists.val.length) :
    (∃ l, w.lists.val[j]? = some (some l)) ∨ ¬ Alive M (N.lst j) := by
  have h := T.lst j _ (List.getElem?_eq_getElem hj)
  cases hl : w.lists.val[j] with
  | none => rw [hl] at h; exact .inr h.2
  | some l => exact .inl ⟨l, by rw [List.getElem?_eq_getElem hj, hl]⟩

/-- An entry of the table is there, or its block is freed. -/
theorem Table.entry_or (T : Table N P H M w) {k : Nat} (hk : k < w.entries.val.length) :
    (∃ e, w.entries.val[k]? = some (some e)) ∨ ¬ Alive M (N.ent k) := by
  have h := T.ent k _ (List.getElem?_eq_getElem hk)
  cases hl : w.entries.val[k] with
  | none => rw [hl] at h; exact .inr h.2
  | some l => exact .inl ⟨l, by rw [List.getElem?_eq_getElem hk, hl]⟩

theorem Table.list (T : Table N P H M w) {j : Nat} {l : Lst} (h : w.lists.val[j]? = some (some l)) :
    LstAt N (H j) M j l := (T.lst j _ h).2.1

theorem Table.entry (T : Table N P H M w) {k : Nat} {e : Entry} (h : w.entries.val[k]? = some (some e)) :
    EntAt N M k e := (T.ent k _ h).2.1

/-- The place `i` of a list's array: where the array is, the address, and
the entry it names. -/
theorem LstAt.cell {H : Nat → Prop} {j : Nat} {l : Lst} (h : LstAt N H M j l) {i : Nat} (hi : i < l.entries.val.length) :
    ∃ a, FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr (.obj a 0) ∧ N.role a = some (.arr j) ∧
      (∀ x : Int, x = i → (Ptr.add (.obj a 0) 8 x).run M = .ok (.obj a ((8 * i : Nat) : Int), M)) ∧
      (¬ H i → (Mem.load Ptr (.obj a ((8 * i : Nat) : Int))).run M = .ok (.obj (N.ent l.entries.val[i].id.val) 0, M)) := by
  rcases h.entries with ⟨-, h0⟩ | ⟨a, h1, h2, h3, h4, h5⟩
  · rw [h0] at hi; cases hi
  refine ⟨a, h1, h2, fun x hx => ?_, fun hn => (FieldIs.rd (h5 i _ (List.getElem?_eq_getElem hi) hn)).2⟩
  obtain ⟨blk, hb, hl⟩ := h3
  rw [blockOf_eq hb] at h4
  subst hx
  rw [run_add hb hl (by omega) (by push_cast; omega)]
  congr 3
  push_cast
  omega
end

/-! ## The port's accessors -/

section
variable {w : Playlists} {pl : ListPtr} {l : Lst} {p : EntryPtr} {e : Entry}
open rmpv_common.playlist Aeneas.Std

theorem vec_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact Equiv.Tree.vec_index_ok v i hi

theorem vec_mut_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (x, alloc.vec.Vec.set v i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize
  have hg : v[i.val]? = some (v.val[i.val]'hi) := List.getElem?_eq_getElem hi
  rw [hg]
  simp only [bind_tc_ok]

theorem list_ref_ok (h : w.lists.val[pl.id.val]? = some (some l)) : list_ref w pl = .ok l := by
  unfold list_ref
  rw [vec_at _ _ h]
  exact Aeneas.Std.bind_ok _ _

theorem list_mut_ok (h : w.lists.val[pl.id.val]? = some (some l)) :
    list_mut w pl = .ok (l, fun x => setL w pl.id (some x)) := by
  unfold list_mut
  rw [vec_mut_at _ _ h]
  exact Aeneas.Std.bind_ok _ _

theorem entry_ref_ok (h : w.entries.val[p.id.val]? = some (some e)) : entry_ref w p = .ok e := by
  unfold entry_ref
  rw [vec_at _ _ h]
  exact Aeneas.Std.bind_ok _ _

theorem entry_mut_ok (h : w.entries.val[p.id.val]? = some (some e)) :
    entry_mut w p = .ok (e, fun x => setE w p.id (some x)) := by
  unfold entry_mut
  rw [vec_mut_at _ _ h]
  exact Aeneas.Std.bind_ok _ _

/-- How many entries a list has, as an `i32`. -/
def count (l : Lst) : Aeneas.Std.I32 := UScalar.hcast .I32 (alloc.vec.Vec.len l.entries)

theorem num_entries_ok (h : w.lists.val[pl.id.val]? = some (some l)) : num_entries w pl = .ok (count l) := by
  unfold num_entries
  rw [list_ref_ok h]
  exact Aeneas.Std.bind_ok _ _

/-- The count is the number C keeps. -/
theorem count_eq {n : Achates.I32} (h : n.toInt = l.entries.val.length) : count l = i32 n := by
  have h1 : n.bv = BitVec.ofInt 32 n.bv.toInt := (BitVec.ofInt_toInt).symm
  have h2 : n.bv.toInt = l.entries.val.length := h
  unfold count UScalar.hcast i32
  congr 1
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.ofInt_natCast]
  congr 1

/-! ## Numbers -/

theorem ge_zero (x : Achates.I32) : decide (x ≥ (0 : Achates.I32)) = true ↔ 0 ≤ x.toInt := decide_eq_true_iff
theorem gt_zero (x : Achates.I32) : decide (x > (0 : Achates.I32)) = true ↔ 0 < x.toInt := decide_eq_true_iff
theorem lt_zero (x : Achates.I32) : decide (x < (0 : Achates.I32)) = true ↔ x.toInt < 0 := decide_eq_true_iff
theorem lt_int (x y : Achates.I32) : decide (x < y) = true ↔ x.toInt < y.toInt := decide_eq_true_iff
theorem gt_int (x y : Achates.I32) : decide (x > y) = true ↔ y.toInt < x.toInt := decide_eq_true_iff
theorem le_int (x y : Achates.I32) : decide (x ≤ y) = true ↔ x.toInt ≤ y.toInt := decide_eq_true_iff
theorem ge_int (x y : Achates.I32) : decide (x ≥ y) = true ↔ y.toInt ≤ x.toInt := decide_eq_true_iff

theorem int_checked (i : Int) (s : String) :
    (∃ c : Achates.I32, SInt.checked 32 i s = .ok c ∧ c.toInt = i) ∨ ∃ s', SInt.checked 32 i s = .error (.ub s') := by
  cases h : SInt.checked 32 i s with
  | ok c => exact .inl ⟨c, rfl, (Equiv.checked32_ok h).1⟩
  | error e =>
    refine .inr ?_
    unfold SInt.checked at h
    split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩

/-- `int` arithmetic gives the number, or is undefined. -/
theorem int_add (a b : Achates.I32) : (∃ c, SInt.add a b = .ok c ∧ c.toInt = a.toInt + b.toInt) ∨
    ∃ s, SInt.add a b = .error (.ub s) := int_checked ..
theorem int_sub (a b : Achates.I32) : (∃ c, SInt.sub a b = .ok c ∧ c.toInt = a.toInt - b.toInt) ∨
    ∃ s, SInt.sub a b = .error (.ub s) := int_checked ..

/-- One more, where an `int` holds it. -/
theorem int_succ {a : Achates.I32} (h0 : 0 ≤ a.toInt) (h : a.toInt + 1 < 2 ^ 31) :
    ∃ c, SInt.add a 1 = .ok c ∧ c.toInt = a.toInt + 1 := by
  rcases int_add a 1 with h1 | ⟨s, h1⟩
  · exact h1
  · have h2 : (1 : Achates.I32).toInt = 1 := rfl
    unfold SInt.add SInt.checked at h1
    rw [h2, ite_eq_left (by constructor <;> (simp; omega))] at h1
    cases h1

theorem lifted_ub {α : Type} {x : Except Err α} {s : String} (h : x = .error (.ub s)) (M : Mem) :
    (liftM x : Achates.M α).run M = .error (.ub s) := by subst h; rfl

theorem int_one : (1 : Achates.I32).toInt = 1 := rfl
theorem int_zero : (0 : Achates.I32).toInt = 0 := rfl

/-- One more, in the port's `usize`, below the length of a list. -/
theorem usize_succ {α : Type} {v : List α} {i : Usize} (h : i.val < v.length) (hv : v.length < 2 ^ 31) :
    ∃ z : Usize, (i + 1#usize : Aeneas.Std.Result Usize) = .ok z ∧ z.val = i.val + 1 := by
  obtain ⟨z, h1, h2⟩ := Equiv.IcyPort.usize_add (x := i) (y := 1#usize) (by scalar_tac)
  exact ⟨z, h1, h2⟩
end

section
variable {α γ : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop} {c : Nat → M α} {m : Mem} {q : Prop} [Decidable q]
  {r1 r2 : Aeneas.Std.Result γ}

theorem port_then (h : q) (hs : Sim Q c m r1) : Sim Q c m (if q then r1 else r2) := by rwa [ite_eq_left h]
theorem port_else (h : ¬ q) (hs : Sim Q c m r2) : Sim Q c m (if q then r1 else r2) := by rwa [ite_eq_right h]
end

end Equiv.Playlist

/-- The port's next `if`, whose condition `h` says. -/
macro "port_then " h:term : tactic => `(tactic| refine Equiv.Playlist.port_then (by exact $h) ?_)
/-- The port's next `if`, whose condition `h` says is false. -/
macro "port_else " h:term : tactic => `(tactic| refine Equiv.Playlist.port_else (by exact $h) ?_)

/-- A member of a struct at a live block: its address and its load. -/
macro "sim_field " h:term : tactic => `(tactic| (sim_by (Equiv.Playlist.FieldIs.rd $h).1; sim_by (Equiv.Playlist.FieldIs.rd $h).2))

/-- The same where the load is the last step. -/
macro "sim_last " h:term : tactic => `(tactic| (
  sim_by (Equiv.Playlist.FieldIs.rd $h).1; refine Equiv.Sim.tail ?_; sim_by (Equiv.Playlist.FieldIs.rd $h).2))

/-- The load of a struct's first member. -/
macro "sim_first " h:term : tactic => `(tactic| sim_by Equiv.Playlist.FieldIs.first $h)

/-- The next step reads a freed block, as `h` says. -/
macro "sim_dead " h:term : tactic => `(tactic| (obtain ⟨_, hub⟩ := $h; exact Equiv.Sim.undef hub trivial))

set_option hygiene false in
/-- The next `if` of the C side alone: its condition, or the negation, is
`hc`. -/
macro "sim_either" : tactic => `(tactic| (
  sim_norm
  first
    | refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
    | refine Equiv.Sim.ite_bind (fun hc => ?_) (fun hc => ?_)
  all_goals sim_head
  all_goals try sim_norm))

/-- The port's next step gives a value. -/
macro "port_ok" : tactic => `(tactic| refine Equiv.Sim.port (Aeneas.Std.bind_ok _ _) ?_)

set_option hygiene false in
/-- The list whose number `h` bounds: it is there, as `l`, or the C side
reads a freed block. -/
macro "sim_list " T:term " with " h:term : tactic => `(tactic| (
  rcases ($T).list_or $h with ⟨l, hl⟩ | hd
  swap
  · sim_dead Equiv.Playlist.add_dead hd _ _ _
  have hL := ($T).list hl))

/-- The `int` operation that `h` is about: undefined, or the value `c`. -/
macro "sim_int " h:term " with " c:ident hc:ident hv:ident : tactic => `(tactic| (
  rcases ($h) with ⟨$c, $hc, $hv⟩ | ⟨_, hub⟩
  swap
  · exact Equiv.Sim.undef (Equiv.Playlist.lifted_ub hub _) trivial
  sim_by Equiv.run_lifted $hc _))

/-- The one round of a `do .. while (0)`. -/
macro "sim_once" : tactic => `(tactic| (refine Equiv.Sim.once ?_; sim_head))

/-- The port's next step gives the value `h` says. -/
macro "port_by " h:term : tactic => `(tactic|
  refine Equiv.Sim.port ((congrArg (Aeneas.Std.bind · _) $h).trans (Aeneas.Std.bind_ok _ _)) ?_)
