import Equiv.Bits
import Equiv.Alloc
import Equiv.Copy
import Equiv.RingSteps
import Equiv.AllocStruct
import Equiv.Env
import Equiv.Alias
/-!
# A struct a call opens: what it allocates and keeps under it

A backend's `open2` (`stream_memory.c`, `stream_env.c`, and
`stream_bstr_open2`, which both end in) writes the stream's members, and
keeps what it allocates under the stream: its `priv` with `talloc_zero`,
copies of the data with `bstrdup`, and the data's allocation itself,
which `ta_set_parent` moves under `priv`. `UnchangedIn`, the frame of a
struct given back, says the call keeps no block, which is false of that.

* `Opened m m' s rs`: every block of `m` is in `m'`, the same but for its
  bytes in the regions `rs` and its talloc parent, which may be a block
  the call made; every block after them that is live is a talloc
  allocation with no destructor, under `s`'s block or under another block
  the call made, or the world's memory a callee of the world returned a
  pointer into (`WorldBlock`, `Equiv/Env.lean`: `stream_env.c`'s `getenv`);
  and the pointers the call stored in the blocks of `m` point to blocks it
  made or to static memory (`NoNewAlias`, `Equiv/Alias.lean`): a caller that
  ends a local after the call knows that no member of the struct points to
  it.
* `ViewApart`: the bytes a `struct bstr` argument views are apart from a
  struct and what its members point to (Rust's borrow rules give an owned
  `Vec` next to a `&mut` struct that).

Only the theorems whose statement names `Opened` import this module.
-/
open Achates
namespace Equiv

/-- The bytes the `struct bstr` value `v` views, `n` of them, satisfy `P`,
an apartness a struct's predicate states of a region. -/
def ViewApart (P : Ptr → Nat → Prop) (v : Agg) (n : Nat) : Prop :=
  ∃ p, Agg.get Ptr v 0 = .ok p ∧ P p n

/-- `m'` is `m` after a call that wrote the bytes `rs` and kept what it
allocated under the talloc block `s`: every block of `m` is in `m'`, the
same but for its bytes in `rs` and its talloc parent, which is the same
or a block the call made; every block after them that is live is a
talloc allocation with no destructor, whose parent is `s`'s block or
another block the call made, or the world's memory (`WorldBlock`); and no
pointer the call stored in a block of `m` points to a block of `m` other
than static memory (`NoNewAlias`). -/
def Opened (m m' : Mem) (s : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data, parent := m.blocks[i].parent } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j) ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
    (blk.kind = .talloc ∧ blk.dtor = none ∧
      (blk.parent = parentOf s ∨ ∃ j, blk.parent = some j ∧ m.blocks.size ≤ j)) ∨
    WorldBlock blk) ∧
  NoNewAlias m m'

/-! ## `ta_set_parent`: a block's parent changed -/

/-- `m` with the talloc parent of block `d` set to `p`: what `ta_set_parent`
does to the memory. -/
@[irreducible] def reparentMem (m : Mem) (d : Nat) (p : Option Nat) : Mem :=
  { m with blocks := m.blocks.modify d fun blk => { blk with parent := p } }

theorem reparent_getElem? (m : Mem) (d : Nat) (p : Option Nat) (i : Nat) :
    (reparentMem m d p).blocks[i]? =
      if d = i then (m.blocks[i]?).map (fun blk => { blk with parent := p }) else m.blocks[i]? := by
  unfold reparentMem
  simp only [Array.getElem?_modify]

@[simp] theorem reparent_size (m : Mem) (d : Nat) (p : Option Nat) :
    (reparentMem m d p).blocks.size = m.blocks.size := by
  simp [reparentMem]

theorem reparent_get_ne (m : Mem) {d b : Nat} (p : Option Nat) (h : d ≠ b) :
    (reparentMem m d p).blocks[b]? = m.blocks[b]? := by
  simp only [reparent_getElem?, h, ite_false]

theorem sameShape_reparent (m : Mem) (d : Nat) (p : Option Nat) : SameShape m (reparentMem m d p) := by
  intro i
  rw [reparent_getElem?]
  refine ⟨?_, ?_⟩
  · split <;> simp
  · intro blk blk' h h'
    split at h'
    · rw [h] at h'
      simp only [Option.map_some, Option.some.injEq] at h'
      subst h'
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h] at h'
      cases h'
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem sameBytes_reparent (m : Mem) (d : Nat) (p : Option Nat) (b lo hi : Nat) :
    SameBytes m (reparentMem m d p) b lo hi := by
  intro blk blk' hb hb'
  rw [reparent_getElem?] at hb'
  split at hb'
  · rw [hb] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    subst hb'
    rfl
  · rw [hb] at hb'
    cases hb'
    rfl

theorem run_add_reparent (M : Mem) (d : Nat) (p : Option Nat) (q : Ptr) (es : Nat) (i : Int) :
    (Ptr.add q es i).run (reparentMem M d p) = withMem ((Ptr.add q es i).run M) (reparentMem M d p) :=
  run_add_same (sameShape_reparent M d p) q es i

theorem run_load_reparent {α : Type} [CVal α] (M : Mem) (d : Nat) (p : Option Nat) (b : Nat)
    (off : Int) :
    (Mem.load α (.obj b off)).run (reparentMem M d p) =
      withMem ((Mem.load α (.obj b off)).run M) (reparentMem M d p) :=
  run_load_same (sameShape_reparent M d p) fun _ => sameBytes_reparent M d p b _ _

theorem run_loadBits_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (s w : Nat) :
    (Mem.loadBits (.obj b off) s w).run (reparentMem M d p) =
      withMem ((Mem.loadBits (.obj b off) s w).run M) (reparentMem M d p) := by
  unfold Mem.loadBits
  simp only [StateT.run_bind]
  rw [run_loadBytes_same (sameShape_reparent M d p) fun _ => sameBytes_reparent M d p b _ _]
  cases (Mem.loadBytes (.obj b off) (Mem.bitBytes s w)).run M with
  | error e => rfl
  | ok r =>
    obtain ⟨bs', m1⟩ := r
    simp only [withMem_ok, except_bind_ok]
    rw [← Array.foldrM_toList, foldrM_run_free _ ?hf _ _ m1 (reparentMem M d p)]
    · exact bind_withMem_pure _ _ (fun n => n >>> s % 2 ^ w)
    · intro x acc m m'
      simp only [StateT.run_bind]
      cases x <;> rfl

theorem accessOk_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (n al : Nat) (w : Bool) : AccessOk (reparentMem M d p) b off n al w ↔ AccessOk M b off n al w := by
  unfold AccessOk
  rw [reparent_getElem?]
  by_cases h : d = b
  · subst h
    rw [if_pos rfl]
    cases M.blocks[d]? <;> rfl
  · simp only [h, ite_false]

theorem addOk_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (es : Nat) (i : Int) : AddOk (reparentMem M d p) b off es i ↔ AddOk M b off es i := by
  unfold AddOk
  rw [reparent_getElem?]
  by_cases h : d = b
  · subst h
    rw [if_pos rfl]
    cases M.blocks[d]? <;> rfl
  · simp only [h, ite_false]

theorem blockOf_reparent_data (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) :
    (blockOf (reparentMem M d p) b).data = (blockOf M b).data := by
  unfold blockOf
  rw [reparent_getElem?]
  split
  · cases M.blocks[b]? <;> rfl
  · rfl

theorem bytesAt_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (o : Int) (n : Nat) :
    bytesAt (reparentMem M d p) b o n = bytesAt M b o n := by
  unfold bytesAt
  rw [blockOf_reparent_data]

theorem region_reparent {M : Mem} {d : Nat} {p : Option Nat} {q : Ptr} {cs : List Aeneas.Std.U8}
    (h : Region M q cs) : Region (reparentMem M d p) q cs := by
  obtain ⟨b, off, blk, hq, hb, hl, h0, hn, hd⟩ := h
  by_cases hdb : d = b
  · subst hdb
    refine ⟨d, off, { blk with parent := p }, hq, ?_, hl, h0, hn, hd⟩
    rw [reparent_getElem?, if_pos rfl, hb]
    rfl
  · exact ⟨b, off, blk, hq, by rw [reparent_get_ne M p hdb, hb], hl, h0, hn, hd⟩

theorem optRegion_reparent {M : Mem} {d : Nat} {p : Option Nat} {q : Ptr}
    {s : Option (List Aeneas.Std.U8)} (h : OptRegion M q s) : OptRegion (reparentMem M d p) q s := by
  cases s with
  | none => exact h
  | some s => exact region_reparent h

/-- A write after a parent changed: the parent changed after the write. -/
theorem wr_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (o : Int) (bs : Array MByte) :
    wr (reparentMem M d p) b o bs = reparentMem (wr M b o bs) d p := by
  unfold wr reparentMem
  split
  · congr 1
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_modify]
    split <;> split <;> (try subst_vars) <;> (cases M.blocks[i]? <;> rfl)
  · rfl

/-- A block ended after a parent changed: the parent changed after it ended. -/
theorem kill_reparent (M : Mem) (d : Nat) (p : Option Nat) (k : Nat) :
    ({ reparentMem M d p with blocks := (reparentMem M d p).blocks.modify k kill } : Mem) =
      reparentMem { M with blocks := M.blocks.modify k kill } d p := by
  cases M
  simp only [reparentMem, Mem.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify]
  split <;> split <;> (try subst_vars) <;> (cases ‹Array Block›[i]? <;> rfl)

/-! ## `ta_set_parent` of an allocation -/

/-- `ta_set_parent` of the start of a talloc allocation under a parent
talloc accepts: the allocation's parent is that one now. -/
theorem run_ta_set_parent_obj {M : Mem} {d : Nat} {q : Ptr} (hd : TallocParent M (.obj d 0))
    (hq : TallocParent M q) :
    (Talloc.ta_set_parent (.obj d 0) q).run M = .ok ((), reparentMem M d (parentOf q)) := by
  unfold Talloc.ta_set_parent
  simp only [StateT.run_bind, run_block hd, except_bind_ok, run_block hq, parentOf]
  unfold reparentMem
  rfl

/-! ## Talloc calls, defined or undefined -/

/-- A pointer talloc accepts as a parent that is an object starts its block. -/
theorem tallocParent_off {M : Mem} {b : Nat} {o : Int} (h : TallocParent M (.obj b o)) : o = 0 := by
  rcases h with h | ⟨_, _, he, -⟩
  · cases h
  · cases he; rfl

/-- The block pushed last, at the index its memory's size names: a parent
talloc accepts, when it is a live talloc allocation. -/
theorem tallocParent_pushed (M : Mem) (x : Block) {n : Nat} (hn : n = M.blocks.size)
    (hl : x.live = true) (hk : x.kind = .talloc) :
    TallocParent { M with blocks := M.blocks.push x } (.obj n 0) := by
  subst hn
  exact .inr ⟨M.blocks.size, x, rfl, by simp, hl, hk⟩

/-- A function pointer read back: an open stores its backend's callbacks
in the struct's members. -/
theorem decode_encode_fn (n : String) :
    CVal.decode (α := Ptr) (CVal.encode (Ptr.fn n)) = .ok (Ptr.fn n) := by
  simp [CVal.decode, CVal.encode, Ptr.decode, List.range, List.range.loop]
  rfl

/-- `ta_zalloc_size` under a parent talloc does not accept is undefined. -/
theorem run_ta_zalloc_size_ub {m : Mem} {ctx : Ptr} (h : ¬ TallocParent m ctx) (size : U64) :
    ∃ s, (Talloc.ta_zalloc_size ctx size).run m = .error (.ub s) := by
  obtain ⟨s, hs⟩ := run_block_ub h "ta_zalloc_size"
  refine ⟨s, ?_⟩
  unfold Talloc.ta_zalloc_size
  simp only [StateT.run_bind, run_discard_error hs, except_bind_error]

/-- The memory after `ta_set_parent p q`: as it was for NULL; else the
block `p` starts is under `q`'s block. -/
def reparentOf (M : Mem) (p q : Ptr) : Mem :=
  match parentOf p with
  | none => M
  | some d => reparentMem M d (parentOf q)

theorem run_ta_set_parent {M : Mem} {p q : Ptr} (hp : TallocParent M p) (hq : TallocParent M q) :
    (Talloc.ta_set_parent p q).run M = .ok ((), reparentOf M p q) := by
  rcases hp with rfl | ⟨d, blk, rfl, hb, hl, hk⟩
  · rfl
  · exact run_ta_set_parent_obj (.inr ⟨d, blk, rfl, hb, hl, hk⟩) hq

/-- `ta_set_parent` of a pointer talloc does not accept: undefined. -/
theorem run_ta_set_parent_ub {M : Mem} {p : Ptr} (hp : ¬ TallocParent M p) (q : Ptr) :
    ∃ s, (Talloc.ta_set_parent p q).run M = .error (.ub s) := by
  obtain ⟨s, hs⟩ := run_block_ub hp "ta_set_parent"
  refine ⟨s, ?_⟩
  unfold Talloc.ta_set_parent
  simp only [StateT.run_bind, hs, except_bind_error]

/-- `ta_set_parent` of an allocation under a parent talloc does not
accept: undefined. -/
theorem run_ta_set_parent_ub_parent {M : Mem} {d : Nat} {o : Int} {q : Ptr}
    (hp : TallocParent M (.obj d o)) (hq : ¬ TallocParent M q) :
    ∃ s, (Talloc.ta_set_parent (.obj d o) q).run M = .error (.ub s) := by
  obtain ⟨s, hs⟩ := run_block_ub hq "ta_set_parent"
  have h0 := tallocParent_off hp
  subst h0
  refine ⟨s, ?_⟩
  unfold Talloc.ta_set_parent
  simp only [StateT.run_bind, run_block hp, except_bind_ok, parentOf]
  simp only [StateT.run_bind, hs, except_bind_error]

/-! ## A `struct` argument copied into a local -/

/-- A read of a member of a `struct` passed by value, from where the C
side copied it whole (`Mem.storeAgg`): what the value's bytes at the
member decode to (`decode_bstr_start` and `decode_bstr_len` name them for
a `bstr`). -/
theorem run_load_wr_agg {α : Type} [CVal α] (M : Mem) (b : Nat) (o off : Int) (v : Agg)
    (h0 : 0 ≤ o) (h1 : o ≤ off) (h2 : off + CVal.size α ≤ o + v.bytes.size) :
    (Mem.load α (.obj b off)).run (wr M b o v.bytes) =
      if AccessOk M b off (CVal.size α) (CVal.align α) false then
        match CVal.decode (α := α)
            (v.bytes.extract (off - o).toNat ((off - o).toNat + CVal.size α)) with
        | .ok x => .ok (x, wr M b o v.bytes)
        | .error e => .error e
      else .error (.ub (accessMsg (wr M b o v.bytes) b off (CVal.size α) (CVal.align α) false)) := by
  rw [run_load_if]
  by_cases hok : AccessOk M b off (CVal.size α) (CVal.align α) false
  · rw [if_pos ((accessOk_wr ..).mpr hok), if_pos hok]
    have hf := accessOk_facts hok
    have hok' := hok
    unfold AccessOk at hok'
    split at hok'
    · rename_i blk hb
      rw [blockOf_eq hb] at hf
      rw [bytesAt_wr_in M b o off _ _ hb h0 h1 (by omega) (by omega)]
      rfl
    · exact hok'.elim
  · rw [if_neg (fun h => hok ((accessOk_wr ..).mp h)), if_neg hok]

/-- The bytes a `struct` argument was copied into a local with, read back
whole: the local is the block pushed last, written from its start. -/
theorem bytesAt_wr_push_new (m : Mem) (blk : Block) (bs : Array MByte) (k : Nat)
    (hk : bs.size = k) (hd : k ≤ blk.data.size) :
    bytesAt (wr { m with blocks := m.blocks.push blk } m.blocks.size 0 bs) m.blocks.size 0 k = bs := by
  have hb : ({ m with blocks := m.blocks.push blk } : Mem).blocks[m.blocks.size]? = some blk := by
    simp
  rw [bytesAt_wr_in _ _ 0 0 bs k hb (Int.le_refl 0) (Int.le_refl 0) (by omega) (by omega)]
  subst hk
  simp

/-! ## The frame of an open, block by block -/

/-- `Opened` while blocks the call pushed to end later (`ks`, its locals)
are still live: they may be anything. -/
def OpenedExcept (m M : Mem) (s : Ptr) (rs : List (Ptr × Nat)) (ks : List Nat) : Prop :=
  m.blocks.size ≤ M.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', M.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data, parent := m.blocks[i].parent } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j) ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → i ∉ ks → M.blocks[i]? = some blk → blk.live = true →
    (blk.kind = .talloc ∧ blk.dtor = none ∧
      (blk.parent = parentOf s ∨ ∃ j, blk.parent = some j ∧ m.blocks.size ≤ j)) ∨
    WorldBlock blk) ∧
  (∀ k ∈ ks, m.blocks.size ≤ k) ∧
  NoNewAlias m M

theorem opened_of_except {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)}
    (h : OpenedExcept m M s rs []) : Opened m M s rs :=
  ⟨h.1, h.2.1, fun i blk hi hb hl => h.2.2.1 i blk hi List.not_mem_nil hb hl, h.2.2.2.2⟩

theorem opened_refl (m : Mem) (s : Ptr) (rs : List (Ptr × Nat)) : OpenedExcept m m s rs [] := by
  refine ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, rfl, .inl rfl, fun _ _ => rfl⟩,
    fun i blk hi _ hb _ => ?_, fun _ hk => absurd hk List.not_mem_nil, noNewAlias_refl m⟩
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- A block pushed that the call ends later: a local. -/
theorem opened_push {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} (blk : Block)
    (h : OpenedExcept m M s rs ks) :
    OpenedExcept m { M with blocks := M.blocks.push blk } s rs (M.blocks.size :: ks) := by
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun i b hi hn hb hl => ?_, ?_,
    noNewAlias_same ha fun i hi => push_get_lt M blk (by omega)⟩
  · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk i hi
    exact ⟨blk', by rw [push_get_lt M blk (by omega), hb'], he, hsz, hp, hj⟩
  · have hne : i ≠ M.blocks.size := fun he => hn (by simp [he])
    rw [Array.getElem?_push, if_neg hne] at hb
    exact hd i b hi (fun hm => hn (List.mem_cons_of_mem _ hm)) hb hl
  · intro k hk'
    rcases List.mem_cons.mp hk' with rfl | hm
    · exact hs
    · exact hks k hm

/-- A block pushed that the call keeps: a talloc allocation without a
destructor, under the struct's block or a block the call made. -/
theorem opened_push_kept {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} (x : Block)
    (h : OpenedExcept m M s rs ks)
    (hx : x.live = true → x.kind = .talloc ∧ x.dtor = none ∧
      (x.parent = parentOf s ∨ ∃ j, x.parent = some j ∧ m.blocks.size ≤ j)) :
    OpenedExcept m { M with blocks := M.blocks.push x } s rs ks := by
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun i b hi hn hb hl => ?_, hks,
    noNewAlias_same ha fun i hi => push_get_lt M x (by omega)⟩
  · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk i hi
    exact ⟨blk', by rw [push_get_lt M x (by omega), hb'], he, hsz, hp, hj⟩
  · rw [Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact .inl (hx hl)
    · exact hd i b hi hn hb hl

/-- A write inside the regions `rs`, of bytes that hold no pointer to a local
or an allocation of the caller's (`NoPtrTo`). -/
theorem opened_wr_in {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {b : Nat}
    {o : Int} {bs : Array MByte} (h : OpenedExcept m M s rs ks) (hc : Covers rs b o bs.size)
    (hp : NoPtrTo m bs) : OpenedExcept m (wr M b o bs) s rs ks := by
  obtain ⟨o0, k, hr, h0, h1⟩ := covers_mem hc
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  by_cases ho : 0 ≤ o
  · refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hn hb hl => ?_, hks,
      noNewAlias_wr ha hp⟩
    · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk i hi
      by_cases hbi : b = i
      · subst hbi
        refine ⟨{ blk' with data := write blk'.data o.toNat bs }, ?_, ?_, ?_, hp, ?_⟩
        · rw [wr_getElem?]; simp [ho, hb']
        · exact he
        · simp only [Loop.size_write]; exact hsz
        · intro j hj'
          rw [Loop.write_get, if_neg ?_]
          · exact hj j hj'
          · have := hj' _ hr
            simp only [ApartAt] at this
            omega
      · refine ⟨blk', ?_, he, hsz, hp, hj⟩
        rw [wr_getElem?]; simp [hbi, hb']
    · rw [wr_getElem?] at hb
      split at hb
      · cases hm : M.blocks[i]? with
        | none => rw [hm] at hb; cases hb
        | some blk0 =>
          rw [hm] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          exact hd i blk0 hi hn hm hl
      · exact hd i blk hi hn hb hl
  · have : wr M b o bs = M := by simp [wr, ho]
    rw [this]; exact ⟨hs, hk, hd, hks, ha⟩

/-- A write to a block the call pushed. -/
theorem opened_wr_new {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {b : Nat}
    {o : Int} {bs : Array MByte} (h : OpenedExcept m M s rs ks) (hb0 : m.blocks.size ≤ b) :
    OpenedExcept m (wr M b o bs) s rs ks := by
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hn hb hl => ?_, hks,
    noNewAlias_same ha fun i hi => by rw [wr_getElem?, if_neg (by omega)]⟩
  · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk i hi
    refine ⟨blk', ?_, he, hsz, hp, hj⟩
    rw [wr_getElem?, if_neg (by omega), hb']
  · rw [wr_getElem?] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some blk0 =>
        rw [hm] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        exact hd i blk0 hi hn hm hl
    · exact hd i blk hi hn hb hl

/-- The end of a block the call pushed. -/
theorem opened_kill {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {k : Nat}
    (h : OpenedExcept m M s rs (k :: ks)) :
    OpenedExcept m { M with blocks := M.blocks.modify k kill } s rs ks := by
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  have hk0 : m.blocks.size ≤ k := hks k List.mem_cons_self
  refine ⟨by simp only [Array.size_modify]; omega, fun i hi => ?_, fun i blk hi hn hb hl => ?_,
    fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'),
    noNewAlias_same ha fun i hi => kill_get_ne M (by omega)⟩
  · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk i hi
    exact ⟨blk', by rw [kill_get_ne M (by omega), hb'], he, hsz, hp, hj⟩
  · simp only [Array.getElem?_modify] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some blk0 =>
        rw [hm] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        simp [kill] at hl
    · rename_i hne
      exact hd i blk hi (fun hm => by
        rcases List.mem_cons.mp hm with he | hm
        · exact hne he.symm
        · exact hn hm) hb hl

/-- A block put under a block the call made (`ta_set_parent`). -/
theorem opened_reparent {m M : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {d : Nat}
    {p : Option Nat} (h : OpenedExcept m M s rs ks) (hp : ∃ j, p = some j ∧ m.blocks.size ≤ j) :
    OpenedExcept m (reparentMem M d p) s rs ks := by
  obtain ⟨hs, hk, hd, hks, ha⟩ := h
  refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hn hb hl => ?_, hks,
    noNewAlias_data ha fun i _ blk' hb => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hpar, hj⟩ := hk i hi
    by_cases hdi : d = i
    · subst hdi
      refine ⟨{ blk' with parent := p }, ?_, ?_, hsz, .inr hp, hj⟩
      · rw [reparent_getElem?, if_pos rfl, hb']; rfl
      · rw [← he]
    · exact ⟨blk', by rw [reparent_get_ne M p hdi, hb'], he, hsz, hpar, hj⟩
  · rw [reparent_getElem?] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some blk0 =>
        rw [hm] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        rcases hd i blk0 hi hn hm hl with ⟨hk1, hk2, -⟩ | ⟨hw1, hw2, hw3⟩
        · exact .inl ⟨hk1, hk2, .inr hp⟩
        · exact .inr ⟨hw1, hw2, hw3⟩
    · exact hd i blk hi hn hb hl
  · rw [reparent_getElem?] at hb
    split at hb
    · cases hm : M.blocks[i]? with
      | none => rw [hm] at hb; cases hb
      | some blk0 =>
        rw [hm] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        exact ⟨blk0, rfl, rfl⟩
    · exact ⟨blk', hb, rfl⟩

/-- A call of the world that keeps every block and may add blocks of the
world's memory (`getenv`, `Equiv.Host.getenvWorld`). -/
theorem opened_world {m M M' : Mem} {s : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat}
    (h : OpenedExcept m M s rs ks) (hs : M.blocks.size ≤ M'.blocks.size)
    (hk : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i])
    (hw : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none) :
    OpenedExcept m M' s rs ks := by
  obtain ⟨hs0, hk0, hd, hks, ha⟩ := h
  refine ⟨by omega, fun i hi => ?_, fun i blk hi hn hb hl => ?_, hks,
    noNewAlias_same ha fun i hi => by
      have hiM : i < M.blocks.size := by omega
      rw [hk i hiM, Array.getElem?_eq_getElem hiM]⟩
  · obtain ⟨blk', hb', he, hsz, hp, hj⟩ := hk0 i hi
    have hiM : i < M.blocks.size := by omega
    refine ⟨blk', ?_, he, hsz, hp, hj⟩
    rw [hk i hiM, ← hb', Array.getElem?_eq_getElem hiM]
  · by_cases hiM : i < M.blocks.size
    · rw [hk i hiM] at hb
      cases hb
      exact hd i _ hi hn (Array.getElem?_eq_getElem hiM) hl
    · exact .inr (hw i blk (by omega) hb hl).1

/-! ## A ring through a parent changed -/

theorem taLeaf_reparent {M : Mem} {b d : Nat} {p : Option Nat} (h : TaLeaf M b)
    (hp : ∀ q, p = some q → q < M.blocks.size ∧ q ≠ b) : TaLeaf (reparentMem M d p) b := by
  obtain ⟨hkd, hdt, hc⟩ := h
  have hmeta : (blockOf (reparentMem M d p) b).kind = (blockOf M b).kind ∧
      (blockOf (reparentMem M d p) b).dtor = (blockOf M b).dtor := by
    unfold blockOf
    rw [reparent_getElem?]
    split
    · cases M.blocks[b]? <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨by rw [hmeta.1]; exact hkd, by rw [hmeta.2]; exact hdt, fun i hi hl hk q hq => ?_⟩
  simp only [reparent_size] at hi ⊢
  have hg := reparent_getElem? M d p i
  rw [Array.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi] at hg
  split at hg
  · simp only [Option.map_some, Option.some.injEq] at hg
    rw [hg] at hq
    exact hp q hq
  · simp only [Option.some.injEq] at hg
    rw [hg] at hl hk hq
    exact hc i hi hl hk q hq

theorem ringAt_reparent {M : Mem} {b d : Nat} {p : Option Nat} {s : List Aeneas.Std.U8}
    {n k : Nat} (h : RingAt M b s n k) (hp : ∀ q, p = some q → q < M.blocks.size ∧ q ≠ b) :
    RingAt (reparentMem M d p) b s n k := by
  obtain ⟨hr, hs, hl, hpw, ht⟩ := h
  refine ⟨region_reparent hr, ?_, hl, hpw, taLeaf_reparent ht hp⟩
  rw [← hs]
  unfold blockOf
  rw [reparent_getElem?]
  split
  · cases M.blocks[b]? <;> rfl
  · rfl

/-- The block of a struct whose bytes are apart from a ring's is not the
ring's block: the ring fills its block, and a defined access to the
struct's bytes lies in the struct's. An allocation the call keeps under
the struct is then no child of the ring (`TaLeaf`). -/
theorem ne_ring_of_apart {m : Mem} {w b : Nat} {s : List Aeneas.Std.U8} {n k n' len al : Nat}
    {o o' : Int} {wr : Bool} (hr : RingAt m w s n k) (ha : ApartAt (.obj w 0) s.length (.obj b o) n')
    (hacc : AccessOk m b o' len al wr) (h1 : o ≤ o') (h2 : 0 < len) (h3 : o' + len ≤ o + n') :
    b ≠ w := by
  intro hbw
  subst hbw
  obtain ⟨-, hs, -, -, -⟩ := hr
  unfold AccessOk at hacc
  unfold blockOf at hs
  split at hacc
  · rename_i blk hb
    obtain ⟨-, h0, hn, -, -⟩ := hacc
    rw [hb, Option.getD_some] at hs
    simp only [ApartAt] at ha
    omega
  · exact hacc.elim

end Equiv

/-! ## The steps and the closers -/

namespace Equiv.Open2Steps
open Lean Elab Tactic Meta

/-- Runs `tac` on the goal `g` alone: the goals it leaves. -/
def runOn (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getGoals

/-- The size of the memory `mem` that a step pushes a block on, as a
number past the caller's (`m.blocks.size + 1 = mem.blocks.size`, from
`wr_size`, ...), a fact of the goal `g`: what the arithmetic on the pushed
block's index needs. Stated this way round, the struct tier's `simp`
leaves the index as the lemmas on a pushed block name it. -/
def addSizeFact (g : MVarId) (mem : Expr) : MetaM MVarId := g.withContext do
  let e ← mkAppM ``Array.size #[← mkAppM ``Achates.Mem.blocks #[mem]]
  let mut thms : SimpTheorems := {}
  for n in [``Equiv.wr_size, ``Array.size_push, ``Array.size_modify, ``Equiv.reparent_size] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  if r.expr == e then return g
  let pf ← mkEqSymm (← r.getProof)
  let (_, g') ← (← g.assert `hsz (← inferType pf) pf).intro1P
  return g'

/-- `ta_zalloc_size` at the goal's C side: under a parent talloc accepts,
the block of zeros it pushes (`run_ta_zalloc_size`), with the size of
the memory it pushed on as a fact (`addSizeFact`); under any other,
undefined. -/
elab "ta_zalloc_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := Equiv.RingSteps.callAt? t ``Achates.Talloc.ta_zalloc_size 2
    | throwError "ta_zalloc_step: no call of ta_zalloc_size"
  let ctx ← Term.exprToSyntax args[0]!
  let size ← Term.exprToSyntax args[1]!
  let m ← Term.exprToSyntax mem
  evalTactic (← `(tactic| by_cases hpar : Equiv.TallocParent $m $ctx))
  let [gPar, gNot] ← getGoals | throwError "ta_zalloc_step: the parent's cases"
  let restNot ← runOn gNot (← `(tactic| (
    obtain ⟨_, hrun⟩ := Equiv.run_ta_zalloc_size_ub ‹¬ Equiv.TallocParent $m $ctx› $size
    rw [hrun]
    clear hrun
    try simp only [Equiv.except_bind_error, Equiv.agree_ub_iff])))
  let restPar ← runOn gPar (← `(tactic| (
    rw [Equiv.run_ta_zalloc_size ‹Equiv.TallocParent $m $ctx› $size (by decide)])))
  let restPar ← restPar.mapM fun g => addSizeFact g mem
  setGoals (restPar ++ restNot)

/-- `ta_dbg_set_loc` at the goal's C side, of the block pushed last: it
returns it. -/
elab "ta_loc_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := Equiv.RingSteps.callAt? t ``Achates.Talloc.ta_dbg_set_loc 2
    | throwError "ta_loc_step: no call of ta_dbg_set_loc"
  let m ← Term.exprToSyntax mem
  let p ← Term.exprToSyntax args[0]!
  let loc ← Term.exprToSyntax args[1]!
  evalTactic (← `(tactic|
    rw [Equiv.run_ta_dbg_set_loc (m := $m) (p := $p)
      (Equiv.tallocParent_pushed _ _ (by simp only [Equiv.wr_size, Array.size_push,
        Array.size_modify, Equiv.reparent_size]) rfl rfl) $loc]))

/-- `ta_set_parent p q` at the goal's C side: where talloc accepts both,
`p`'s block is under `q`'s (`run_ta_set_parent`); where it does not
accept `p`, or `q` while `p` is an allocation, undefined. -/
elab "ta_set_parent_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := Equiv.RingSteps.callAt? t ``Achates.Talloc.ta_set_parent 2
    | throwError "ta_set_parent_step: no call of ta_set_parent"
  let p ← Term.exprToSyntax args[0]!
  let q ← Term.exprToSyntax args[1]!
  let m ← Term.exprToSyntax mem
  evalTactic (← `(tactic| by_cases hp : Equiv.TallocParent $m $p))
  let [gP, gNotP] ← getGoals | throwError "ta_set_parent_step: the cases of the allocation"
  let restNotP ← runOn gNotP (← `(tactic| (
    obtain ⟨_, hrun⟩ := Equiv.run_ta_set_parent_ub ‹¬ Equiv.TallocParent $m $p› $q
    rw [hrun]
    clear hrun
    try simp only [Equiv.except_bind_error, Equiv.agree_ub_iff])))
  setGoals [gP]
  evalTactic (← `(tactic| by_cases hq : Equiv.TallocParent $m $q))
  let [gQ, gNotQ] ← getGoals | throwError "ta_set_parent_step: the cases of the parent"
  let restQ ← runOn gQ (← `(tactic| (
    rw [Equiv.run_ta_set_parent ‹Equiv.TallocParent $m $p› ‹Equiv.TallocParent $m $q›]
    try simp only [Equiv.reparentOf, Equiv.parentOf])))
  let restNotQ ← runOn gNotQ (← `(tactic| (
    obtain ⟨_, hrun⟩ :=
      Equiv.run_ta_set_parent_ub_parent ‹Equiv.TallocParent $m $p› ‹¬ Equiv.TallocParent $m $q›
    rw [hrun]
    clear hrun
    try simp only [Equiv.except_bind_error, Equiv.agree_ub_iff])))
  setGoals (restQ ++ restNotQ ++ restNotP)

/-- Two reads of the same member of a `struct` passed by value, one of them
at a variable (the pointer `ViewApart` names): the variable is the other's
value, and the apartness facts about it are arithmetic on that
(`apartAt_obj`). Fails when there are none. -/
elab "agg_unify" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  for d in decls do
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    unless l.isAppOfArity ``Achates.Agg.get 4 && r.isAppOfArity ``Except.ok 3 do continue
    let y := r.getArg! 2
    unless y.isFVar do continue
    for d' in decls do
      if d'.fvarId == d.fvarId then continue
      let ty' ← instantiateMVars d'.type
      let some (_, l', r') := ty'.eq? | continue
      unless l' == l && r'.isAppOfArity ``Except.ok 3 do continue
      let x := r'.getArg! 2
      if x == y then continue
      let h ← Term.exprToSyntax d.toExpr
      let h' ← Term.exprToSyntax d'.toExpr
      let ys ← Term.exprToSyntax y
      let xs ← Term.exprToSyntax x
      evalTactic (← `(tactic| (
        have hview : $ys = $xs := Except.ok.inj (Eq.trans (Eq.symm $h) $h')
        subst hview
        try simp only [Equiv.apartAt_obj] at *)))
      return
  throwError "agg_unify: no two reads of one member"

/-- `t`, failing where it fails: no error in it is reported and its goal
admitted instead (`withoutRecover`), as a tactic block inside a term or
the last choice of `first` would do. A closer that tries another way
after it then can. -/
elab "strict " t:tacticSeq : tactic => withoutRecover (evalTactic t)

/-- `b ≠ w` for the block `b` of a struct and the block `w` of a ring
(`ne_ring_of_apart`), from the `RingAt` of the ring, the `ApartAt` its
member's `Own_<tag>` fact gives (`own_facts`) and a defined access to the
struct's bytes the C side made. -/
elab "ring_struct_ne" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some (_, lhs, rhs) := t.ne? | throwError "ring_struct_ne: not `≠`"
  let hyps := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  for hr in hyps do
    let tr ← instantiateMVars hr.type
    unless tr.isAppOfArity ``Equiv.RingAt 5 && tr.getArg! 1 == rhs do continue
    for ha in hyps do
      let ta ← instantiateMVars ha.type
      unless ta.isAppOfArity ``Equiv.ApartAt 4 do continue
      let q := ta.getArg! 2
      unless q.isAppOfArity ``Achates.Ptr.obj 2 && q.getArg! 0 == lhs do continue
      for hc in hyps do
        let tc ← instantiateMVars hc.type
        unless tc.isAppOfArity ``Equiv.AccessOk 6 && tc.getArg! 0 == tr.getArg! 0 &&
          tc.getArg! 1 == lhs do continue
        let s ← saveState
        try
          let r ← Term.exprToSyntax hr.toExpr
          let a ← Term.exprToSyntax ha.toExpr
          let c ← Term.exprToSyntax hc.toExpr
          withoutRecover <| evalTactic (← `(tactic|
            exact Equiv.ne_ring_of_apart $r $a $c (by omega) (by omega) (by omega)))
          return
        catch _ => s.restore
  throwError "ring_struct_ne: no ring, apartness and access that give it"

/-- Fails unless the memory the goal is about is, at its top, a block put
under another (`reparentMem`). -/
elab "mem_reparent" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m ← Equiv.goalMem? t | throwError "mem_reparent: no memory in the goal"
  unless m.consumeMData.isAppOfArity ``Equiv.reparentMem 3 do throwError "mem_reparent: not reparentMem"

end Equiv.Open2Steps

/-- An index past the caller's blocks, as arithmetic once the block sizes
are numbers. -/
macro "size_arith" : tactic => `(tactic| first
  | omega_near
  | (simp only [Equiv.wr_size, Array.size_push, Array.size_modify, Equiv.reparent_size]; omega))

/-- `NoPtrTo m bs`, for what a function stores in the caller's struct: a
number, a flag, NULL, a function's address, or a pointer to a block it
pushed. -/
macro "no_ptr_to" : tactic => `(tactic| first
  | exact Equiv.noPtrTo_fn _ _
  | exact Equiv.noPtrTo_uint _ _
  | exact Equiv.noPtrTo_sint _ _
  | exact Equiv.noPtrTo_bool _ _
  | exact Equiv.noPtrTo_null _
  | exact Equiv.noPtrTo_obj _ _ _ (by size_arith)
  | exact Equiv.noPtrTo_zeros _ _ _
  | exact Equiv.noPtrTo_undef _ _)

/-- `Opened m m' s rs`, where `m'` is `m` and then blocks pushed and
ended (locals), talloc allocations kept under the struct's block, writes
to those blocks or inside the regions `rs` (there of no pointer to a local or
an allocation of the caller's, `no_ptr_to`), and blocks put under a block
the call made (`OpenedExcept`, from the last step back). -/
macro "opened_frame" : tactic => `(tactic| (
  goal_is [Equiv.Opened]
  refine Equiv.opened_of_except ?_
  repeat (first
    | (mem_form kill; refine Equiv.opened_kill ?_)
    | (mem_reparent; refine Equiv.opened_reparent ?_ ⟨_, rfl, by size_arith⟩)
    | (mem_form wr; refine Equiv.opened_wr_new ?_ (by size_arith))
    | (mem_form wr; refine Equiv.opened_wr_in ?_ (by covers_arith) (by no_ptr_to))
    | (mem_form push; refine Equiv.opened_push _ ?_)
    | (mem_form push; refine Equiv.opened_push_kept _ ?_ (fun _ => ⟨rfl, rfl, .inl rfl⟩)))
  exact Equiv.opened_refl _ _ _))

/-- A region or an optional C string of the caller's memory after an
open: through the blocks put under others, pushed and ended, the writes
to new blocks (apart by their index) and those to the struct's own bytes
(apart as its `Own_<tag>` fact says, `own_facts`, `apart_within`). -/
macro "opened_region" : tactic => `(tactic| (
  goal_is [Equiv.Region, Equiv.OptRegion]
  try own_facts
  repeat (first
    | (mem_reparent; first
        | refine Equiv.region_reparent ?_
        | refine Equiv.optRegion_reparent ?_)
    | (mem_form kill; first
        | refine Equiv.region_kill ?_ (by wr_arith)
        | refine Equiv.optRegion_kill ?_ ‹_› (by wr_arith))
    | (mem_form wr; refine Equiv.region_wr_apart ?_ ?_; rotate_left; first
        | apart_arith
        | apart_within)
    | (mem_form wr; refine Equiv.optRegion_wr ?_ ?_; rotate_left; first
        | exact Equiv.optRegion_apart_new ‹_› (by omega_near) _ _
        | exact Equiv.apartAt_mono ‹_› (by apart_arith)
        | apart_within)
    | (mem_form push; first
        | refine Equiv.region_push _ ?_
        | refine Equiv.optRegion_push _ ?_))
  assumption))

/-- A ring of the caller's memory after an open, as `opened_region` takes
a region: the writes to new blocks apart by their index, those to the
struct's own bytes as its `Own_<tag>` fact says, and a block pushed under
the struct no child of the ring (`ring_push_ok`). -/
macro "opened_ring" : tactic => `(tactic| (
  goal_is [Equiv.RingAt]
  ring_lts
  try own_facts
  repeat (first
    | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
    | (mem_form wr; refine Equiv.ringAt_wr ?_ ?_; rotate_left; first
        | apart_arith
        | apart_within)
    | (mem_form push; refine Equiv.ringAt_push _ ?_ ?_; rotate_left; focus strict ring_push_ok)
    | ring_through)
  assumption))

/-- A region, an optional C string, a `bstr`'s `start` or a ring of the
caller's memory, at a memory whose last step put a block under a block
the call made (`opened_region`, `ringAt_reparent`). -/
macro "reparent_frame" : tactic => `(tactic| strict first
  | (goal_is [Equiv.Region, Equiv.OptRegion]; mem_reparent; opened_region)
  | (goal_is [Equiv.BstrAt, Or]; refine Or.inr ?_; mem_reparent; opened_region)
  | (goal_is [Equiv.RingAt]; mem_reparent; refine Equiv.ringAt_reparent ?_ ?_
     · opened_ring
     · intro q hq
       simp only [Option.some.injEq] at hq
       subst hq
       ring_lts
       constructor <;> size_arith))

/-- A defined access the C side made before, seen through the writes, the
blocks pushed (`accessOk_push`, whose bound on the block is arithmetic)
and the parents changed since: an open pushes its local first, and writes
the struct over it. -/
macro_rules | `(tactic| wr_disch) => `(tactic| exact Equiv.decode_encode_fn _)
macro_rules | `(tactic| wr_disch) => `(tactic| (
  goal_is [Equiv.AccessOk, Equiv.AddOk]
  simp (disch := wr_arith) only [Equiv.accessOk_wr, Equiv.addOk_wr, Equiv.accessOk_push,
    Equiv.addOk_push, Equiv.accessOk_reparent, Equiv.addOk_reparent]
  (try wr_sizes)
  assumption))

/-- A bound on the bytes of a block an open pushed, whose size is that of
the `Array.replicate` it was made with. -/
macro_rules | `(tactic| wr_disch) => `(tactic| (
  goal_is [LE.le]
  simp only [Array.size_replicate]
  omega))

macro_rules | `(tactic| struct_case) => `(tactic| agg_unify)
macro_rules | `(tactic| struct_case) => `(tactic| ta_zalloc_step)
macro_rules | `(tactic| struct_case) => `(tactic| ta_loc_step)
macro_rules | `(tactic| struct_case) => `(tactic| ta_set_parent_step)
/-- A block pushed under the struct's block, in a ring's frame: the
struct's block is one of the caller's and not the ring's. -/
macro_rules | `(tactic| ring_push_ok) => `(tactic| strict
  intro hl hk q hq
  simp only [Option.some.injEq] at hq
  subst hq
  refine ⟨?_, ?_⟩
  · first | size_arith | wr_arith
  · ring_struct_ne)

macro_rules | `(tactic| struct_close) => `(tactic| opened_frame)
macro_rules | `(tactic| struct_close) => `(tactic| reparent_frame)
