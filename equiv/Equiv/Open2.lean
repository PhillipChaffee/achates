import Equiv.Bits
import Equiv.Alloc
import Equiv.Copy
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
  the call made.
* `ViewApart`: the bytes a `struct bstr` argument views are apart from a
  struct and what its members point to (Rust's borrow rules give an owned
  `Vec` next to a `&mut` struct that).
* `TaView`: the `start` of a `struct bstr` argument is the start of a live
  talloc allocation, as `bstrdup` makes it: `ta_set_parent` takes no other
  pointer.

Only the theorems whose statement names `Opened` import this module.
-/
open Achates
namespace Equiv

/-- The bytes the `struct bstr` value `v` views, `n` of them, satisfy `P`,
an apartness a struct's predicate states of a region. -/
def ViewApart (P : Ptr → Nat → Prop) (v : Agg) (n : Nat) : Prop :=
  ∃ p, Agg.get Ptr v 0 = .ok p ∧ P p n

/-- The `start` of the `struct bstr` value `v` is NULL or the start of a
live talloc allocation, as `bstrdup` makes it. -/
def TaView (m : Mem) (v : Agg) : Prop :=
  ∃ p, Agg.get Ptr v 0 = .ok p ∧ TallocParent m p

/-- `m'` is `m` after a call that wrote the bytes `rs` and kept what it
allocated under the talloc block `s`: every block of `m` is in `m'`, the
same but for its bytes in `rs` and its talloc parent, which is the same
or a block the call made; every block after them that is live is a
talloc allocation with no destructor, whose parent is `s`'s block or
another block the call made. -/
def Opened (m m' : Mem) (s : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data, parent := m.blocks[i].parent } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    (blk'.parent = m.blocks[i].parent ∨ ∃ j, blk'.parent = some j ∧ m.blocks.size ≤ j) ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].dtor = none ∧
    (m'.blocks[i].parent = parentOf s ∨ ∃ j, m'.blocks[i].parent = some j ∧ m.blocks.size ≤ j))

/-! ## `ta_set_parent`: a block's parent changed -/

/-- `m` with the talloc parent of block `d` set to `p`: what `ta_set_parent`
does to the memory. -/
def reparent (m : Mem) (d : Nat) (p : Option Nat) : Mem :=
  { m with blocks := m.blocks.modify d fun blk => { blk with parent := p } }

theorem reparent_getElem? (m : Mem) (d : Nat) (p : Option Nat) (i : Nat) :
    (reparent m d p).blocks[i]? =
      if d = i then (m.blocks[i]?).map (fun blk => { blk with parent := p }) else m.blocks[i]? := by
  unfold reparent
  simp only [Array.getElem?_modify]

@[simp] theorem reparent_size (m : Mem) (d : Nat) (p : Option Nat) :
    (reparent m d p).blocks.size = m.blocks.size := by
  simp [reparent]

theorem reparent_get_ne (m : Mem) {d b : Nat} (p : Option Nat) (h : d ≠ b) :
    (reparent m d p).blocks[b]? = m.blocks[b]? := by
  simp only [reparent_getElem?, h, ite_false]

theorem sameShape_reparent (m : Mem) (d : Nat) (p : Option Nat) : SameShape m (reparent m d p) := by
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
    SameBytes m (reparent m d p) b lo hi := by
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
    (Ptr.add q es i).run (reparent M d p) = withMem ((Ptr.add q es i).run M) (reparent M d p) :=
  run_add_same (sameShape_reparent M d p) q es i

theorem run_load_reparent {α : Type} [CVal α] (M : Mem) (d : Nat) (p : Option Nat) (b : Nat)
    (off : Int) :
    (Mem.load α (.obj b off)).run (reparent M d p) =
      withMem ((Mem.load α (.obj b off)).run M) (reparent M d p) :=
  run_load_same (sameShape_reparent M d p) fun _ => sameBytes_reparent M d p b _ _

theorem run_loadBits_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (s w : Nat) :
    (Mem.loadBits (.obj b off) s w).run (reparent M d p) =
      withMem ((Mem.loadBits (.obj b off) s w).run M) (reparent M d p) := by
  unfold Mem.loadBits
  simp only [StateT.run_bind]
  rw [run_loadBytes_same (sameShape_reparent M d p) fun _ => sameBytes_reparent M d p b _ _]
  cases (Mem.loadBytes (.obj b off) (Mem.bitBytes s w)).run M with
  | error e => rfl
  | ok r =>
    obtain ⟨bs', m1⟩ := r
    simp only [withMem_ok, except_bind_ok]
    rw [← Array.foldrM_toList, foldrM_run_free _ ?hf _ _ m1 (reparent M d p)]
    · exact bind_withMem_pure _ _ (fun n => n >>> s % 2 ^ w)
    · intro x acc m m'
      simp only [StateT.run_bind]
      cases x <;> rfl

theorem accessOk_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (n al : Nat) (w : Bool) : AccessOk (reparent M d p) b off n al w ↔ AccessOk M b off n al w := by
  unfold AccessOk
  rw [reparent_getElem?]
  by_cases h : d = b
  · subst h
    rw [if_pos rfl]
    cases M.blocks[d]? <;> rfl
  · simp only [h, ite_false]

theorem addOk_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (off : Int)
    (es : Nat) (i : Int) : AddOk (reparent M d p) b off es i ↔ AddOk M b off es i := by
  unfold AddOk
  rw [reparent_getElem?]
  by_cases h : d = b
  · subst h
    rw [if_pos rfl]
    cases M.blocks[d]? <;> rfl
  · simp only [h, ite_false]

theorem blockOf_reparent_data (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) :
    (blockOf (reparent M d p) b).data = (blockOf M b).data := by
  unfold blockOf
  rw [reparent_getElem?]
  split
  · cases M.blocks[b]? <;> rfl
  · rfl

theorem bytesAt_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (o : Int) (n : Nat) :
    bytesAt (reparent M d p) b o n = bytesAt M b o n := by
  unfold bytesAt
  rw [blockOf_reparent_data]

theorem region_reparent {M : Mem} {d : Nat} {p : Option Nat} {q : Ptr} {cs : List Aeneas.Std.U8}
    (h : Region M q cs) : Region (reparent M d p) q cs := by
  obtain ⟨b, off, blk, hq, hb, hl, h0, hn, hd⟩ := h
  by_cases hdb : d = b
  · subst hdb
    refine ⟨d, off, { blk with parent := p }, hq, ?_, hl, h0, hn, hd⟩
    rw [reparent_getElem?, if_pos rfl, hb]
    rfl
  · exact ⟨b, off, blk, hq, by rw [reparent_get_ne M p hdb, hb], hl, h0, hn, hd⟩

theorem optRegion_reparent {M : Mem} {d : Nat} {p : Option Nat} {q : Ptr}
    {s : Option (List Aeneas.Std.U8)} (h : OptRegion M q s) : OptRegion (reparent M d p) q s := by
  cases s with
  | none => exact h
  | some s => exact region_reparent h

/-- A write after a parent changed: the parent changed after the write. -/
theorem wr_reparent (M : Mem) (d : Nat) (p : Option Nat) (b : Nat) (o : Int) (bs : Array MByte) :
    wr (reparent M d p) b o bs = reparent (wr M b o bs) d p := by
  unfold wr reparent
  split
  · congr 1
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_modify]
    split <;> split <;> (try subst_vars) <;> (cases M.blocks[i]? <;> rfl)
  · rfl

/-- A block ended after a parent changed: the parent changed after it ended. -/
theorem kill_reparent (M : Mem) (d : Nat) (p : Option Nat) (k : Nat) :
    ({ reparent M d p with blocks := (reparent M d p).blocks.modify k kill } : Mem) =
      reparent { M with blocks := M.blocks.modify k kill } d p := by
  cases M
  simp only [reparent, Mem.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_modify]
  split <;> split <;> (try subst_vars) <;> (cases ‹Array Block›[i]? <;> rfl)

/-! ## Talloc parents through what a function does -/

theorem tallocParent_wr {M : Mem} {q : Ptr} (h : TallocParent M q) (b : Nat) (o : Int)
    (bs : Array MByte) : TallocParent (wr M b o bs) q := by
  rcases h with h | ⟨c, blk, rfl, hb, hl, hk⟩
  · exact .inl h
  · have hb' := wr_getElem? M b o bs c
    rw [hb] at hb'
    split at hb'
    · simp only [Option.map_some] at hb'
      exact .inr ⟨c, _, rfl, hb', hl, hk⟩
    · exact .inr ⟨c, blk, rfl, hb', hl, hk⟩

theorem tallocParent_push {M : Mem} {q : Ptr} (h : TallocParent M q) (x : Block) :
    TallocParent { M with blocks := M.blocks.push x } q :=
  tallocParent_frame h fun i hi => by simp [Array.getElem?_push_lt hi]

theorem tallocParent_kill {M : Mem} {c k : Nat} (h : TallocParent M (.obj c 0)) (hk : k ≠ c) :
    TallocParent { M with blocks := M.blocks.modify k kill } (.obj c 0) := by
  rcases h with h | ⟨c', blk, he, hb, hl, hkd⟩
  · cases h
  · cases he
    exact .inr ⟨c, blk, rfl, by rw [kill_get_ne M hk, hb], hl, hkd⟩

theorem tallocParent_reparent {M : Mem} {q : Ptr} (h : TallocParent M q) (d : Nat)
    (p : Option Nat) : TallocParent (reparent M d p) q := by
  rcases h with h | ⟨c, blk, rfl, hb, hl, hk⟩
  · exact .inl h
  · by_cases hdc : d = c
    · subst hdc
      exact .inr ⟨d, { blk with parent := p }, rfl, by rw [reparent_getElem?, if_pos rfl, hb]; rfl,
        hl, hk⟩
    · exact .inr ⟨c, blk, rfl, by rw [reparent_get_ne M p hdc, hb], hl, hk⟩

/-- The block just pushed, a live talloc allocation, is a parent talloc
accepts. -/
theorem tallocParent_new (M : Mem) (x : Block) (hl : x.live = true) (hk : x.kind = .talloc) :
    TallocParent { M with blocks := M.blocks.push x } (.obj M.blocks.size 0) :=
  .inr ⟨M.blocks.size, x, rfl, by simp, hl, hk⟩

/-- `ta_set_parent` of the start of a talloc allocation under a parent
talloc accepts: the allocation's parent is that one now. -/
theorem run_ta_set_parent_obj {M : Mem} {d : Nat} {q : Ptr} (hd : TallocParent M (.obj d 0))
    (hq : TallocParent M q) :
    (Talloc.ta_set_parent (.obj d 0) q).run M = .ok ((), reparent M d (parentOf q)) := by
  unfold Talloc.ta_set_parent
  simp only [StateT.run_bind, run_block hd, except_bind_ok, run_block hq, parentOf]
  rfl

theorem run_ta_set_parent_null (M : Mem) (q : Ptr) :
    (Talloc.ta_set_parent .null q).run M = .ok ((), M) := rfl

end Equiv
