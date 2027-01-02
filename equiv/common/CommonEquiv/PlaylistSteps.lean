import CommonEquiv.Playlist

/-!
# What one step does to a table of playlists

* `Table.upd`: the table through steps that change the blocks of some roles
  only. What a step does then is left to show for the entry or list it
  changes.
* `store_field`: the store of a member, and the member read back.
* `Table.wr_ent`, `Table.wr_lst`: a write in the block of an entry or a
  list. `EntAt.wr`, `LstAt.wr`: the members a write leaves alone.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.Playlist
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-- The table with the place `k` of its entries set. -/
def setE (w : Playlists) (k : Usize) (oe : Option Entry) : Playlists :=
  { w with entries := Aeneas.Std.alloc.vec.Vec.set w.entries k oe }

/-- The table with the place `j` of its lists set. -/
def setL (w : Playlists) (j : Usize) (ol : Option Lst) : Playlists :=
  { w with lists := Aeneas.Std.alloc.vec.Vec.set w.lists j ol }

@[simp] theorem setE_entries (w : Playlists) (k : Usize) (oe : Option Entry) :
    (setE w k oe).entries.val = w.entries.val.set k.val oe := by simp [setE, Aeneas.Std.alloc.vec.Vec.set]
@[simp] theorem setE_lists (w : Playlists) (k : Usize) (oe : Option Entry) : (setE w k oe).lists = w.lists := rfl
@[simp] theorem setL_lists (w : Playlists) (j : Usize) (ol : Option Lst) :
    (setL w j ol).lists.val = w.lists.val.set j.val ol := by simp [setL, Aeneas.Std.alloc.vec.Vec.set]
@[simp] theorem setL_entries (w : Playlists) (j : Usize) (ol : Option Lst) : (setL w j ol).entries = w.entries := rfl

section
variable {N N' : Names} {P P' : Nat → Option Nat} {H H' : Nat → Nat → Prop} {M M' : Mem} {w w' : Playlists}

theorem Table.role_ent (T : Table N P H M w) {k : Nat} (hk : k < w.entries.val.length) :
    N.role (N.ent k) = some (.ent k) := (T.ent k _ (List.getElem?_eq_getElem hk)).1

theorem Table.role_lst (T : Table N P H M w) {j : Nat} (hj : j < w.lists.val.length) :
    N.role (N.lst j) = some (.lst j) := (T.lst j _ (List.getElem?_eq_getElem hj)).1

/-- The table through steps that leave each block alone whose role is not
in `X`, but for the talloc parent of a shared path. -/
theorem Table.upd (T : Table N P H M w) (X : Role → Prop) (hh : Heap N' M')
    (hin : ∀ i r, N'.role i = some r → r.In w'.entries.val.length w'.lists.val.length)
    (hrole : ∀ i r, N.role i = some r → N'.role i = some r)
    (hent : ∀ k, k < w.entries.val.length → N'.ent k = N.ent k) (hlst : N'.lst = N.lst)
    (hsame : ∀ i r, N.role i = some r → ¬ X r → r ≠ .path → M'.blocks[i]? = M.blocks[i]?)
    (hpath : ∀ i, N.role i = some .path → SameB M M' i)
    (hne : w.entries.val.length ≤ w'.entries.val.length) (hnl : w'.lists.val.length = w.lists.val.length)
    (he : ∀ k oe, w'.entries.val[k]? = some oe → (w.entries.val[k]? = some oe ∧ (∀ r, ofEnt k r → ¬ X r) ∧ P' k = P k) ∨
      EntO N' P' M' w'.lists.val.length k oe)
    (hl : ∀ j ol, w'.lists.val[j]? = some ol → (w.lists.val[j]? = some ol ∧ (∀ r, ofLst j r → ¬ X r) ∧ H' j = H j) ∨
      LstO N' H' M' w'.entries.val.length j ol) : Table N' P' H' M' w' := by
  refine ⟨hh, hin, fun k oe hk => ?_, fun j ol hj => ?_⟩
  · rcases he k oe hk with ⟨h1, h2, h3⟩ | h
    · obtain ⟨g1, g2⟩ := T.ent k oe h1
      have hlt : k < w.entries.val.length := (List.getElem?_eq_some_iff.mp h1).1
      have hb := hsame _ _ g1 (h2 _ (.inl rfl)) (by simp)
      refine ⟨by rw [hent k hlt]; exact hrole _ _ g1, ?_⟩
      cases oe with
      | none =>
        show ¬ Alive M' (N'.ent k)
        rw [hent k hlt, (SameB.of_eq hb).alive_iff (T.heap.lt g1)]
        exact g2
      | some e =>
        obtain ⟨k1, k2, k3⟩ := g2
        refine ⟨k1.keep ⟨fun i r hi _ => hrole i r hi, fun i r hi hr => ?_⟩ T.heap g1 (hent k hlt)
          (by unfold Names.lstP; rw [hlst]), ?_, by rw [hnl]; exact k3⟩
        · rcases hr with hr | rfl
          · by_cases hp : r = .path
            · subst hp; exact hpath i hi
            · exact .of_eq (hsame i r hi (h2 r hr) hp)
          · exact hpath i hi
        · rw [hent k hlt, hb, h3, hlst]
          exact k2
    · exact h
  · rcases hl j ol hj with ⟨h1, h2, h3⟩ | h
    · obtain ⟨g1, g2⟩ := T.lst j ol h1
      have hlt : j < w.lists.val.length := (List.getElem?_eq_some_iff.mp h1).1
      have hb := hsame _ _ g1 (h2 _ (.inl rfl)) (by simp)
      refine ⟨by rw [hlst]; exact hrole _ _ g1, ?_⟩
      cases ol with
      | none =>
        show ¬ Alive M' (N'.lst j)
        rw [hlst, (SameB.of_eq hb).alive_iff (T.heap.lt g1)]
        exact g2
      | some l =>
        obtain ⟨k1, k2, k3⟩ := g2
        refine ⟨?_, fun c hc => Nat.lt_of_lt_of_le (k2 c hc) hne, fun c hc => Nat.lt_of_lt_of_le (k3 c hc) hne⟩
        rw [h3]
        refine k1.keep ⟨fun i r hi _ => hrole i r hi, fun i r hi hr => ?_⟩ T.heap g1 (by rw [hlst]) ?_
          fun c hc => hent _ (k3 c hc)
        · refine .of_eq (hsame i r hi (h2 r hr) ?_)
          rcases hr with rfl | rfl | rfl <;> simp
        · unfold Names.entP
          cases hc : l.current with
          | none => rfl
          | some c => simp only [hent _ (k2 c hc)]
    · exact h
end

/-! ## The store of a member -/

/-- A value whose bytes the model knows and that reads back. -/
structure Plain {α : Type} [CVal α] (v : α) : Prop where
  size : (CVal.encode v).size = CVal.size α
  dec : CVal.decode (α := α) (CVal.encode v) = .ok v
  bytes : CVal.noBytes v = none

theorem plain_i32 (v : I32) : Plain v := ⟨CStr.size_encode_sint v, Loop.decode_encode_sint (by decide) v, rfl⟩
theorem plain_u64 (v : U64) : Plain v := ⟨CStr.size_encode_uint v, Loop.decode_encode_uint (by decide) v, rfl⟩
theorem plain_u8 (v : Achates.U8) : Plain v := ⟨CStr.size_encode_uint v, Loop.decode_encode_uint (by decide) v, rfl⟩
theorem plain_bool (v : Bool) : Plain v := by cases v <;> exact ⟨rfl, rfl, rfl⟩
theorem plain_null : Plain Ptr.null := ⟨rfl, by decide, rfl⟩
theorem plain_obj (c : Nat) : Plain (Ptr.obj c 0) := ⟨CStr.size_encode_ptr _, Loop.decode_encode_obj _ _, rfl⟩
theorem plain_entP (N : Names) (e : Option EntryPtr) : Plain (N.entP e) := by
  cases e
  · exact plain_null
  · exact plain_obj _
theorem plain_lstP (N : Names) (e : Option ListPtr) : Plain (N.lstP e) := by
  cases e
  · exact plain_null
  · exact plain_obj _

section
variable {α : Type} [CVal α] {M : Mem} {b k : Nat} {v : α}

/-- The store of a value `k` bytes on in an allocation. -/
theorem store_field (h : Own M b) (hk : k + CVal.size α ≤ (blockOf M b).data.size)
    (ha : CVal.align α ≤ 1 ∨ (k % CVal.align α = 0 ∧ 16 % CVal.align α = 0)) (hv : Plain v) :
    (Mem.store (.obj b (k : Int)) v).run M = .ok ((), wr M b k (CVal.encode v)) := by
  have hacc : AccessOk M b (k : Int) (CVal.encode v).size (CVal.align α) true := by
    rw [hv.size]
    exact h.access hk ha true
  unfold Mem.store
  rw [hv.bytes]
  show (Mem.storeBytes (.obj b (k : Int)) (CVal.encode v) (CVal.align α)).run M = _
  rw [s_storeBytes hacc]
  unfold wr
  rw [ite_eq_left (by omega)]

theorem field_wr (h : Own M b) (hk : k + CVal.size α ≤ (blockOf M b).data.size)
    (ha : CVal.align α ≤ 1 ∨ (k % CVal.align α = 0 ∧ 16 % CVal.align α = 0)) (hv : Plain v) :
    FieldIs (wr M b k (CVal.encode v)) (.obj b 0) (k : Int) α v := by
  refine Tree.fieldIs_wr_encode (h.access (k := 0) (n := (blockOf M b).data.size) (al := 16) (by omega)
    (.inr ⟨rfl, by decide⟩) true) rfl (Int.zero_add _).symm (by omega) (by omega) ?_ hv.size hv.dec
  rcases ha with ha | ⟨h1, h2⟩
  · exact .inl ha
  · exact .inr ⟨by decide, h2, by simpa using h1⟩
end

/-! ## A write in a block with a role -/

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} {b : Nat} {o : Nat}
  {bs : Array MByte}

theorem wr_size_block (M : Mem) (b : Nat) (o : Nat) (bs : Array MByte) (i : Nat) (hlt : i < M.blocks.size) :
    (blockOf (wr M b o bs) i).data.size = (blockOf M i).data.size := by
  have h1 := Array.getElem?_eq_getElem hlt
  have h2 := wr_getElem? M b o bs i
  rw [h1] at h2
  rw [blockOf_eq h1]
  split at h2
  · rw [blockOf_eq h2]
    exact Loop.size_write ..
  · rw [blockOf_eq h2]

theorem wr_alive (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) (i : Nat) : Alive (wr M b o bs) i ↔ Alive M i := by
  constructor
  · rintro ⟨blk, hb, hl⟩
    obtain ⟨blk0, h1, h2, -⟩ := wr_inv hb
    exact ⟨blk0, h1, h2 ▸ hl⟩
  · rintro ⟨blk, hb, hl⟩
    obtain ⟨blk1, h1, h2, -⟩ := wr_block' M b o bs hb
    exact ⟨blk1, h1, h2.1.trans hl⟩

theorem Heap.wr (h : Heap N M) (b : Nat) (o : Int) (bs : Array MByte) : Heap N (wr M b o bs) := by
  refine ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => ?_, fun i blk r h1 h2 h3 => ?_,
    parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩
  · obtain ⟨blk, hb, hg⟩ := h.good i r hi
    obtain ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, -⟩ := wr_block' M b o bs hb
    refine ⟨blk', hb', fun hl => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := hg (e1 ▸ hl)
    exact ⟨e2.trans g1, e3.trans g2, e4.trans g3, e5.trans g4⟩
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv h1
    exact h.kids i blk0 p r g1 (g2 ▸ h2) (g3 ▸ h3) h4
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv h2
    rw [g3]
    exact h.up i blk0 r h1 g1 (g2 ▸ h3)
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv h1
    rw [wr_size]
    exact parentsIn_iff.mp h.parents i blk0 p g1 (g2 ▸ h2) (g3 ▸ h3)

/-- Two blocks of different roles are two blocks. -/
theorem ne_of_role {i j : Nat} {r s : Role} (h1 : N.role i = some r) (h2 : N.role j = some s) (h : r ≠ s) : i ≠ j := by
  rintro rfl
  rw [h1] at h2
  exact h (Option.some.inj h2)

theorem wr_same {r : Role} (hb : N.role b = some r) (o : Int) (bs : Array MByte) (i : Nat) (s : Role)
    (hi : N.role i = some s) (h : s ≠ r) : (Equiv.wr M b o bs).blocks[i]? = M.blocks[i]? :=
  Tree.wr_other M o bs (ne_of_role hi hb h)

/-- A write in the block of entry `k`, after which that block holds the
entry `e`. -/
theorem Table.wr_ent (T : Table N P H M w) {k : Aeneas.Std.Usize} {e e' : Entry} (hk : w.entries.val[k.val]? = some (some e))
    (he : EntAt N (wr M (N.ent k.val) o bs) k.val e') (hp : ∀ p, e'.pl = some p → p.id.val < w.lists.val.length) :
    Table N P H (wr M (N.ent k.val) o bs) (setE w k (some e')) := by
  have hr := (T.ent _ _ hk).1
  refine T.upd (fun r => r = .ent k.val) (T.heap.wr _ _ _) (fun i r hi => ?_) (fun _ _ h => h) (fun _ _ => rfl) rfl
    (fun i r hi hx _ => wr_same hr _ _ i r hi hx) (fun i hi => .of_eq (wr_same hr _ _ i _ hi (by simp)))
    (by simp) rfl (fun k' oe h => ?_) fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
  · have := T.within i r hi
    simpa using this
  · rw [setE_entries, List.getElem?_set] at h
    split at h
    · rename_i e0
      subst e0
      split at h
      · cases h
        refine .inr ⟨hr, he, fun blk hb => ?_, hp⟩
        obtain ⟨blk0, g1, -, g3⟩ := wr_inv hb
        rw [g3]
        exact (T.ent _ _ hk).2.2.1 blk0 g1
      · cases h
    · rename_i e0
      refine .inl ⟨h, fun r hr => ?_, rfl⟩
      rcases hr with rfl | rfl | rfl <;> simp [Ne.symm e0]

/-- A write in the block of list `j`, after which that block holds the list
`l'`. -/
theorem Table.wr_lst (T : Table N P H M w) {j : Usize} {l l' : Lst} (hj : w.lists.val[j.val]? = some (some l))
    (hl : LstAt N (H j.val) (wr M (N.lst j.val) o bs) j.val l')
    (hc : ∀ c, l'.current = some c → c.id.val < w.entries.val.length)
    (hes : ∀ c ∈ l'.entries.val, c.id.val < w.entries.val.length) :
    Table N P H (wr M (N.lst j.val) o bs) (setL w j (some l')) := by
  have hr := (T.lst _ _ hj).1
  refine T.upd (fun r => r = .lst j.val) (T.heap.wr _ _ _) (fun i r hi => ?_) (fun _ _ h => h) (fun _ _ => rfl) rfl
    (fun i r hi hx _ => wr_same hr _ _ i r hi hx) (fun i hi => .of_eq (wr_same hr _ _ i _ hi (by simp)))
    (Nat.le_refl _) (by simp) (fun k oe h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩)
    fun j' ol h => ?_
  · have := T.within i r hi
    simpa using this
  · rw [setL_lists, List.getElem?_set] at h
    split at h
    · rename_i e0
      subst e0
      split at h
      · cases h
        exact .inr ⟨hr, hl, hc, hes⟩
      · cases h
    · rename_i e0
      refine .inl ⟨h, fun r hr => ?_, rfl⟩
      rcases hr with rfl | rfl | rfl <;> simp [Ne.symm e0]

/-! ## The members a write leaves alone -/

section
variable {n : Nat}

theorem field_apart {α : Type} [CVal α] {c : Nat} {x : α} (hs : bs.size = n) (h : FieldIs M (.obj b 0) (c : Int) α x)
    (ha : c + CVal.size α ≤ o ∨ o + n ≤ c) : FieldIs (wr M b o bs) (.obj b 0) (c : Int) α x :=
  Tree.fieldIs_wr_apart h (.inr (by omega))

theorem StrF.apart {c : Nat} {r : Role} {s : Option Str} (hs : bs.size = n) (h : StrF N M b c r s)
    (hb : N.role b ≠ some r) (ha : c + 8 ≤ o ∨ o + n ≤ c) : StrF N (wr M b o bs) b c r s := by
  cases s with
  | none => exact field_apart hs h ha
  | some s =>
    obtain ⟨d, h1, h2, h3, h4⟩ := h
    have hd : (wr M b o bs).blocks[d]? = M.blocks[d]? := Tree.wr_other M _ _ fun e => hb (e ▸ h2)
    exact ⟨d, field_apart hs h1 ha, h2, fun h => (wr_alive ..).mpr (h3 h),
      fun h => region_at_block hd (h4 ((wr_alive ..).mp h))⟩

theorem BstrF.apart {a c : Nat} {r : Role} {s : Str} (h : BstrF N M a c r s) (ha : a ≠ b) (hr : N.role b ≠ some r) :
    BstrF N (wr M b o bs) a c r s := by
  obtain ⟨d, h1, h2, h3, h4⟩ := h
  have hd : (wr M b o bs).blocks[d]? = M.blocks[d]? := Tree.wr_other M _ _ fun e => hr (e ▸ h3)
  have ha' := Tree.wr_other M (i := a) (b := b) (o : Int) bs ha
  exact ⟨d, Tree.fieldIs_local ha' h1, Tree.fieldIs_local ha' h2, h3, region_at_block hd h4⟩

theorem ParAt.apart {k a : Nat} {ps : List Param} (h : ParAt N M k a ps) (h1 : N.role b ≠ some (.par k))
    (h2 : N.role b ≠ some (.part k)) : ParAt N (wr M b o bs) k a ps := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have ha : a ≠ b := fun e => h1 (e ▸ g1)
  exact ⟨g1, (wr_alive ..).mpr g2, by rw [wr_size_block M b o bs a g2.lt]; exact g3, fun i x hx =>
    ⟨(g4 i x hx).1.apart ha h2, (g4 i x hx).2.apart ha h2⟩⟩

theorem ArrAt.apart {H : Nat → Prop} {j a : Nat} {es : List EntryPtr} (h : ArrAt N H M j a es)
    (h1 : N.role b ≠ some (.arr j)) : ArrAt N H (wr M b o bs) j a es := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have ha : a ≠ b := fun e => h1 (e ▸ g1)
  exact ⟨g1, (wr_alive ..).mpr g2, by rw [wr_size_block M b o bs a g2.lt]; exact g3, fun i x hx hn =>
    Tree.fieldIs_local (Tree.wr_other M (i := a) (b := b) (o : Int) bs ha) (g4 i x hx hn)⟩

/-- The members of an entry that a write of `n` bytes in its block is apart
from, each by its offset. -/
theorem EntAt.room_wr {k : Nat} {e : Entry} (h : EntAt N M k e) (b o : Nat) (bs : Array MByte) :
    80 ≤ (blockOf (wr M b o bs) (N.ent k)).data.size := by rw [wr_size_block _ _ _ _ _ h.alive.lt]; exact h.room

theorem EntAt.params_wr {k : Nat} {e : Entry} {ps : List Param} (hs : bs.size = n) (h : EntAt N M k e)
    (hr : N.role (N.ent k) = some (.ent k)) (hp : ps = e.params.val) (ha : 48 ≤ o ∨ o + n ≤ 40) :
    (FieldIs (wr M (N.ent k) o bs) (.obj (N.ent k) 0) (40 : Nat) Ptr .null ∧ ps = []) ∨
    ∃ a, FieldIs (wr M (N.ent k) o bs) (.obj (N.ent k) 0) (40 : Nat) Ptr (.obj a 0) ∧
      ParAt N (wr M (N.ent k) o bs) k a ps := by
  subst hp
  rcases h.params with ⟨g1, g2⟩ | ⟨a, g1, g2⟩
  · exact .inl ⟨field_apart hs g1 ha, g2⟩
  · exact .inr ⟨a, field_apart hs g1 ha, g2.apart (by rw [hr]; simp) (by rw [hr]; simp)⟩

theorem EntAt.num_wr {k : Nat} {e : Entry} {ps : List Param} (hs : bs.size = n) (h : EntAt N M k e)
    (hp : ps = e.params.val) (ha : 52 ≤ o ∨ o + n ≤ 48) :
    ∃ n : I32, FieldIs (wr M (N.ent k) o bs) (.obj (N.ent k) 0) (48 : Nat) I32 n ∧ n.toInt = ps.length := by
  subst hp
  obtain ⟨n, g1, g2⟩ := h.num
  exact ⟨n, field_apart hs g1 ha, g2⟩

theorem EntAt.bits_wr {k f : Nat} {e : Entry} (hs : bs.size = n) (h : EntAt N M k e) (hf : f = flags e)
    (ha : 69 ≤ o ∨ o + n ≤ 68) :
    ∃ B : Achates.U8, FieldIs (wr M (N.ent k) o bs) (.obj (N.ent k) 0) (68 : Nat) Achates.U8 B ∧
      B.toNat % 16 = f := by
  subst hf
  obtain ⟨n, g1, g2⟩ := h.bits
  exact ⟨n, field_apart hs g1 ha, g2⟩

theorem LstAt.room_wr {H : Nat → Prop} {j : Nat} {l : Lst} (h : LstAt N H M j l) (b o : Nat) (bs : Array MByte) :
    48 ≤ (blockOf (wr M b o bs) (N.lst j)).data.size := by rw [wr_size_block _ _ _ _ _ h.alive.lt]; exact h.room

theorem LstAt.entries_wr {H : Nat → Prop} {j : Nat} {l : Lst} {es : List EntryPtr} (hs : bs.size = n)
    (h : LstAt N H M j l) (hr : N.role (N.lst j) = some (.lst j)) (he : es = l.entries.val) (ha : 8 ≤ o) :
    (FieldIs (wr M (N.lst j) o bs) (.obj (N.lst j) 0) (0 : Nat) Ptr .null ∧ es = []) ∨
    ∃ a, FieldIs (wr M (N.lst j) o bs) (.obj (N.lst j) 0) (0 : Nat) Ptr (.obj a 0) ∧
      ArrAt N H (wr M (N.lst j) o bs) j a es := by
  subst he
  rcases h.entries with ⟨g1, g2⟩ | ⟨a, g1, g2⟩
  · exact .inl ⟨field_apart hs g1 (.inl ha), g2⟩
  · exact .inr ⟨a, field_apart hs g1 (.inl ha), g2.apart (by rw [hr]; simp)⟩

theorem LstAt.num_wr {H : Nat → Prop} {j : Nat} {l : Lst} {es : List EntryPtr} (hs : bs.size = n)
    (h : LstAt N H M j l) (he : es = l.entries.val) (ha : 12 ≤ o ∨ o + n ≤ 8) :
    ∃ n : I32, FieldIs (wr M (N.lst j) o bs) (.obj (N.lst j) 0) (8 : Nat) I32 n ∧
      n.toInt = es.length := by
  subst he
  obtain ⟨n, g1, g2⟩ := h.num
  exact ⟨n, field_apart hs g1 ha, g2⟩
end
end

end Equiv.Playlist

open Lean in
/-- An entry after a write in its block, for the members the write is apart
from: `h` is the entry before, `hr` the role of its block and `hs` the size
of what is written. The other members are left. -/
macro "ent_rest " h:ident hr:ident hs:ident : tactic => `(tactic| (
  constructor
  case' alive => exact (Equiv.Playlist.wr_alive ..).mpr ($h).alive
  case' room => exact ($h).room_wr ..
  case' pl => try exact Equiv.Playlist.field_apart $hs ($h).pl (by decide)
  case' pl_index => try exact Equiv.Playlist.field_apart $hs ($h).pl_index (by decide)
  case' id => try exact Equiv.Playlist.field_apart $hs ($h).id (by decide)
  case' filename => try exact ($h).filename.apart $hs (by rw [$hr:ident]; simp) (by decide)
  case' path => try exact ($h).path.apart $hs (by rw [$hr:ident]; simp) (by decide)
  case' params => try exact ($h).params_wr $hs $hr rfl (by decide)
  case' num => try exact ($h).num_wr $hs rfl (by decide)
  case' title => try exact ($h).title.apart $hs (by rw [$hr:ident]; simp) (by decide)
  case' original => try exact Equiv.Playlist.field_apart $hs ($h).original (by decide)
  case' bits => try exact ($h).bits_wr $hs rfl (by decide)
  case' reserved => try exact Equiv.Playlist.field_apart $hs ($h).reserved (by decide)
  case' stream => try exact Equiv.Playlist.field_apart $hs ($h).stream (by decide)))

open Lean in
/-- The same for a list. -/
macro "lst_rest " h:ident hr:ident hs:ident : tactic => `(tactic| (
  constructor
  case' alive => exact (Equiv.Playlist.wr_alive ..).mpr ($h).alive
  case' room => exact ($h).room_wr ..
  case' entries => try exact ($h).entries_wr $hs $hr rfl (by decide)
  case' num => try exact ($h).num_wr $hs rfl (by decide)
  case' current => try exact Equiv.Playlist.field_apart $hs ($h).current (by decide)
  case' replaced => try exact Equiv.Playlist.field_apart $hs ($h).replaced (by decide)
  case' completed => try exact Equiv.Playlist.field_apart $hs ($h).completed (by decide)
  case' started => try exact Equiv.Playlist.field_apart $hs ($h).started (by decide)
  case' dir => try exact ($h).dir.apart $hs (by rw [$hr:ident]; simp) (by decide)
  case' ids => try exact Equiv.Playlist.field_apart $hs ($h).ids (by decide)))

namespace Equiv.Playlist
open rmpv_common.playlist (Playlists)

/-! ## Each member written -/

section
variable {N : Names} {M : Mem} {k : Nat} {e : Entry}

theorem EntAt.own (h : EntAt N M k e) (hh : Heap N M) (hr : N.role (N.ent k) = some (.ent k)) : Own M (N.ent k) :=
  hh.own hr h.alive

theorem EntAt.put_stream (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) (v : I32) :
    EntAt N (wr M (N.ent k) (76 : Nat) (CVal.encode v)) k { e with stream_flags := i32 v } := by
  have hs := (plain_i32 v).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho hroom (.inr (by decide)) (plain_i32 v)

theorem EntAt.put_index (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) (v : I32) :
    EntAt N (wr M (N.ent k) (8 : Nat) (CVal.encode v)) k { e with pl_index := i32 v } := by
  have hs := (plain_i32 v).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 v)

theorem EntAt.put_original (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) (v : I32) :
    EntAt N (wr M (N.ent k) (64 : Nat) (CVal.encode v)) k { e with original_index := i32 v } := by
  have hs := (plain_i32 v).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 v)

/-- The count of the parameters written 0. C keeps the array. -/
theorem EntAt.put_none (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) :
    EntAt N (wr M (N.ent k) (48 : Nat) (CVal.encode (0 : I32))) k { e with params := Aeneas.Std.alloc.vec.Vec.new _ } := by
  have hs := (plain_i32 0).size
  have hroom := h.room
  ent_rest h hr hs
  case params =>
    rcases h.params_wr (o := 48) hs hr rfl (by decide) with ⟨g1, -⟩ | ⟨a, g1, g2, g3, -, -⟩
    · exact .inl ⟨g1, rfl⟩
    · exact .inr ⟨a, g1, g2, g3, Nat.zero_le _, fun i x hx => by cases hx⟩
  case num => exact ⟨0, field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 0), rfl⟩

theorem EntAt.put_reserved (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) (v : I32) :
    EntAt N (wr M (N.ent k) (72 : Nat) (CVal.encode v)) k { e with reserved := i32 v } := by
  have hs := (plain_i32 v).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 v)

theorem EntAt.put_id (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) (v : U64) :
    EntAt N (wr M (N.ent k) (16 : Nat) (CVal.encode v)) k { e with id := u64 v } := by
  have hs := (plain_u64 v).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_u64 v)

theorem EntAt.put_pl (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k))
    (p : Option ListPtr) :
    EntAt N (wr M (N.ent k) (0 : Nat) (CVal.encode (N.lstP p))) k { e with pl := p } := by
  have hs := (plain_lstP N p).size
  have hroom := h.room
  ent_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_lstP N p)

/-- The pointer to a shared path written. -/
theorem EntAt.put_path (h : EntAt N M k e) (ho : Own M (N.ent k)) (hr : N.role (N.ent k) = some (.ent k)) {c : Nat}
    {s : Str} (hc : N.role c = some .path) (hst : IsCStr M (.obj c 0) s.slice) :
    EntAt N (wr M (N.ent k) (32 : Nat) (CVal.encode (Ptr.obj c 0))) k { e with playlist_path := some s } := by
  have hs := (plain_obj c).size
  have hroom := h.room
  ent_rest h hr hs
  refine ⟨c, field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_obj c), hc, fun h => absurd rfl h,
    fun _ => region_at_block (Tree.wr_other M _ _ (ne_of_role hc hr (by simp))) hst⟩
end

section
variable {N : Names} {H : Nat → Prop} {M : Mem} {j : Nat} {l : Lst}

theorem LstAt.own (h : LstAt N H M j l) (hh : Heap N M) (hr : N.role (N.lst j) = some (.lst j)) : Own M (N.lst j) :=
  hh.own hr h.alive

theorem LstAt.put_current (h : LstAt N H M j l) (ho : Own M (N.lst j)) (hr : N.role (N.lst j) = some (.lst j))
    (p : Option EntryPtr) :
    LstAt N H (wr M (N.lst j) (16 : Nat) (CVal.encode (N.entP p))) j { l with current := p } := by
  have hs := (plain_entP N p).size
  have hroom := h.room
  lst_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_entP N p)

theorem LstAt.put_replaced (h : LstAt N H M j l) (ho : Own M (N.lst j)) (hr : N.role (N.lst j) = some (.lst j))
    (v : Bool) : LstAt N H (wr M (N.lst j) (24 : Nat) (CVal.encode v)) j { l with current_was_replaced := v } := by
  have hs := (plain_bool v).size
  have hroom := h.room
  lst_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inl (by decide)) (plain_bool v)

theorem LstAt.put_completed (h : LstAt N H M j l) (ho : Own M (N.lst j)) (hr : N.role (N.lst j) = some (.lst j))
    (v : Bool) : LstAt N H (wr M (N.lst j) (25 : Nat) (CVal.encode v)) j { l with playlist_completed := v } := by
  have hs := (plain_bool v).size
  have hroom := h.room
  lst_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inl (by decide)) (plain_bool v)

theorem LstAt.put_started (h : LstAt N H M j l) (ho : Own M (N.lst j)) (hr : N.role (N.lst j) = some (.lst j))
    (v : Bool) : LstAt N H (wr M (N.lst j) (26 : Nat) (CVal.encode v)) j { l with playlist_started := v } := by
  have hs := (plain_bool v).size
  have hroom := h.room
  lst_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inl (by decide)) (plain_bool v)

theorem LstAt.put_ids (h : LstAt N H M j l) (ho : Own M (N.lst j)) (hr : N.role (N.lst j) = some (.lst j))
    (v : U64) : LstAt N H (wr M (N.lst j) (40 : Nat) (CVal.encode v)) j { l with id_alloc := u64 v } := by
  have hs := (plain_u64 v).size
  have hroom := h.room
  lst_rest h hr hs
  exact field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_u64 v)
end

/-! ## What a call leaves alone -/

section
variable {N N1 N2 : Names} {m M M1 M2 : Mem} {E : List Nat} {X Y : Role → Prop}

theorem Mid.refl (X : Role → Prop) (N : Names) (m : Mem) : Mid [] X N m N m :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl, fun i hi ha => absurd ha.lt (by omega), fun _ _ => rfl, fun _ _ => rfl⟩

/-- One call after another. -/
theorem Mid.trans (h1 : Mid E X N m N1 M1) (h2 : Mid [] Y N1 M1 N2 M2)
    (hlt : ∀ i r, N.role i = some r → i < m.blocks.size) (hXY : ∀ i r, i < m.blocks.size → N.role i = some r → Y r → X r) :
    Mid E X N m N2 M2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  refine ⟨Nat.le_trans a1 b1, fun i hi hx => ?_, fun i hi => ?_, fun i hi ha => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · refine (b2 i (Nat.lt_of_lt_of_le hi a1) fun r hr hy => ?_).trans (a2 i hi hx)
    rw [a3 i hi] at hr
    exact hx r hr (hXY i r hi hr hy)
  · exact (b3 i (Nat.lt_of_lt_of_le hi a1)).trans (a3 i hi)
  · by_cases hm : i < M1.blocks.size
    · rw [b3 i hm]
      cases hr : N1.role i with
      | some r => exact .inl (by simp)
      | none =>
        have h := b2 i hm fun r hr' => by rw [hr] at hr'; cases hr'
        obtain ⟨blk, hb, hl⟩ := ha
        have := a4 i hi ⟨blk, h.symm.trans hb, hl⟩
        rw [hr] at this
        exact this
    · exact .inl ((b4 i (by omega) ha).resolve_right (by simp))
  · have e := a5 k hk
    refine (b5 k ?_).trans e
    rw [e, a3 _ (hlt _ _ hk)]
    exact hk
  · have e := a6 k hk
    refine (b6 k ?_).trans e
    rw [e, a3 _ (hlt _ _ hk)]
    exact hk

theorem Mid.mono (h : Mid E X N m N1 M1) (hXY : ∀ r, X r → Y r) : Mid E Y N m N1 M1 :=
  ⟨h.size, fun i hi hx => h.same i hi fun r hr hX => hx r hr (hXY r hX), h.role, h.new, h.ent, h.lst⟩

/-- A write in a block with a role. -/
theorem mid_wr {b : Nat} {r : Role} (hr : N.role b = some r) (o : Int) (bs : Array MByte) (hx : X r) :
    Mid [] X N M N (wr M b o bs) :=
  ⟨Nat.le_of_eq (wr_size ..).symm, fun i hi h => Tree.wr_other M o bs fun e => h r (e ▸ hr) hx, fun _ _ => rfl,
    fun i hi ha => absurd ((wr_alive ..).mp ha).lt (by omega), fun _ _ => rfl, fun _ _ => rfl⟩

theorem Mid.wr (h : Mid E X N m N1 M) (hlt : ∀ i r, N.role i = some r → i < m.blocks.size) {b : Nat} {r : Role}
    (hr : N1.role b = some r) (o : Int) (bs : Array MByte) (hx : X r) : Mid E X N m N1 (wr M b o bs) :=
  h.trans (mid_wr hr o bs hx) hlt fun _ _ _ _ h => h
end

/-! ## A member of an entry or a list written, and the parents -/

section
variable {N : Names} {M : Mem} {w : Playlists} {k : Aeneas.Std.Usize} {e e' : Entry} {o : Nat} {bs : Array MByte}

theorem owner_setE (hk : w.entries.val[k.val]? = some (some e)) (hp : e'.pl = e.pl) :
    owner (setE w k (some e')) = owner w := by
  funext i
  unfold owner
  rw [setE_entries, List.getElem?_set]
  split
  · rename_i h
    subst h
    have := (List.getElem?_eq_some_iff.mp hk).1
    rw [ite_eq_left this, hk]
    simp [hp]
  · rfl

theorem owner_setL (w : Playlists) (j : Aeneas.Std.Usize) (ol : Option Lst) : owner (setL w j ol) = owner w := rfl

theorem Play.put_lst {j : Aeneas.Std.Usize} {l l' : Lst} (T : Play N M w) (hj : w.lists.val[j.val]? = some (some l))
    (hl : LstAt N (noHole j.val) (wr M (N.lst j.val) o bs) j.val l')
    (hc : ∀ c, l'.current = some c → c.id.val < w.entries.val.length)
    (hes : ∀ c ∈ l'.entries.val, c.id.val < w.entries.val.length) :
    Play N (wr M (N.lst j.val) o bs) (setL w j (some l')) := T.wr_lst hj hl hc hes

theorem Play.put (T : Play N M w) (hk : w.entries.val[k.val]? = some (some e))
    (he : EntAt N (wr M (N.ent k.val) o bs) k.val e') (hp : e'.pl = e.pl) :
    Play N (wr M (N.ent k.val) o bs) (setE w k (some e')) := by
  unfold Play
  rw [owner_setE hk hp]
  exact T.wr_ent hk he (by rw [hp]; exact (T.ent _ _ hk).2.2.2)
end

end Equiv.Playlist
