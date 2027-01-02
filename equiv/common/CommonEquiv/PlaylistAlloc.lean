import CommonEquiv.PlaylistWrite
import Equiv.OneMade
import Equiv.SimMade
import Equiv.SimTags

/-!
# New blocks of a table of playlists

* `bstrdup_made`: `bstrdup` makes one allocation (`bstr_new`).
* `Regrown`, `realloc_run`: `talloc_realloc_size` of an array, which moves it
  to a new block.
* `Run`: a function that still runs. The memory holds the table, and the
  locals `E` belong to no number.
* `Run.other`, `Run.made`: a step on the locals, and a new string.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-! ## `bstrdup` -/

/-- The allocation of the bytes `bs` under the block `p`. -/
def newB (p : Nat) (bs : List Aeneas.Std.U8) : Block :=
  { data := (bs.map byte).toArray, align := 16, kind := .talloc, parent := some p }

/-- The agg `r` is `{.obj nb 0, n}`. -/
def ViewOf (r : Agg) (nb n : Nat) : Prop :=
  r.bytes.size = 16 ∧ Agg.get Ptr r 0 = .ok (.obj nb 0) ∧ Agg.get U64 r 8 = .ok (UInt.ofNat 64 n)

theorem bstrdup_made (m : Mem) (p : Nat) (hp : TallocParent m (.obj p 0)) (str : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s) (hs : s.length < allocBound) :
    Equal (fun r m' y => y.val = s.val ∧ ∃ nb, ViewOf r nb s.length ∧
        OneMade (fun _ => False) m m' nb (· = newB p s.val))
      (fun fuel => Common.Misc.Bstr_h.bstrdup fuel (.obj p 0) str) m
      (rmpv_common.rmpv_misc.bstr.bstrdup s) := by
  obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h_str
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  have hsl : s.length = s.val.length := by simp
  have hn : (UInt.ofNat 64 s.length).toNat = s.val.length := by
    unfold allocBound at hs
    exact (Nat.mod_eq_of_lt (show s.length < 2 ^ 64 by omega)).trans hsl
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_steps
  sim_by run_ta_xmemdup (tallocParent_frame hp (hS.still rfl).old) ((hS.still rfl).region hr) hn
    (by rw [hn]; unfold allocBound at hs; unfold Mem.allocLimit; omega)
  replace hS := hS.hold (s := (· = newB p s.val)) rfl rfl
  sim_by run_ta_dbg_set_loc (tallocParent_obj (by simp) (by simp) (by simp)) _
  refine Sim.step_ex (hS.store_ptr (j := 1) rfl (CStr.decode_encode_obj _ _)) fun M1 hS => ?_
  sim_head
  obtain ⟨v, M2, hrun, hS, h1, h2, h3⟩ := hS.loadAgg_bstr (j := 1) rfl
  refine Sim.tail (Sim.step hrun (Sim.leaf ?_))
  exact hS.hold_left rfl (to_vec_u8 s) fun M' hM => ⟨rfl, _, ⟨h1, h2, h3⟩, hM⟩

/-- `bstrdup` under a freed block is undefined. -/
theorem bstrdup_dead {γ : Type} {R : Agg → Mem → γ → Prop} (m : Mem) (p : Nat) (hp : ¬ Alive m p) (hlt : p < m.blocks.size) (str : Agg)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s) (r : Aeneas.Std.Result γ) :
    Equal R (fun fuel => Common.Misc.Bstr_h.bstrdup fuel (.obj p 0) str) m r := by
  obtain ⟨hv_size, q, hv_ptr, hv_len, hr⟩ := id h_str
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  refine Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.pristine
  sim_steps
  have hp' : ¬ TallocParent M (.obj p 0) := by
    rintro (h | ⟨b, blk, h, hb, hl, -⟩)
    · cases h
    · cases h; exact hp ⟨blk, ((hS.still rfl).old p hlt).symm.trans hb, hl⟩
  obtain ⟨s', hs'⟩ := run_ta_alloc_size_ub hp' (UInt.ofNat 64 s.length)
  refine Sim.undef (x := Talloc.ta_xmemdup (.obj p 0) (.obj qb qo) (UInt.ofNat 64 s.length)) (e := .ub s') ?_ trivial
  unfold Talloc.ta_xmemdup
  rw [ite_eq_right (by simp)]
  simp only [StateT.run_bind, hs', except_bind_error]

/-! ## An array that moves -/

/-- The array `q` under the block `t`, moved to a new block of `S` bytes. -/
structure Regrown (M : Mem) (t : Nat) (q : Ptr) (S : Nat) (M1 : Mem) : Prop where
  size : M1.blocks.size = M.blocks.size + 1
  new : ∃ B, M1.blocks[M.blocks.size]? = some B ∧ B.live = true ∧ Good B ∧ B.parent = some t ∧ B.data.size = S
  old : ∀ i, i < M.blocks.size → q ≠ .obj i 0 → M1.blocks[i]? = M.blocks[i]?
  dead : ∀ a, q = .obj a 0 → a < M.blocks.size ∧ ¬ Alive M1 a
  held : ∀ (a : Nat) (α : Type) [CVal α] (o : Nat) (x : α), q = .obj a 0 → o + CVal.size α ≤ S →
    FieldIs M (.obj a 0) (o : Int) α x → FieldIs M1 (.obj M.blocks.size 0) (o : Int) α x

section
variable {M M1 : Mem} {t : Nat} {q : Ptr} {S : Nat}

/-- A field of a block that a move keeps. -/
theorem moved_field {a N : Nat} {blk : Block} {α : Type} [CVal α] {o : Nat} {x : α}
    (hb : M.blocks[a]? = some blk) (hal : blk.align = 16) (hnb : M1.blocks[N]? = some (moved blk S))
    (hs : o + CVal.size α ≤ S) (hf : FieldIs M (.obj a 0) (o : Int) α x) : FieldIs M1 (.obj N 0) (o : Int) α x := by
  obtain ⟨blk', h1, h2, h3, h4, h5, h6⟩ := Tree.fieldIs_blk.mp hf
  rw [hb] at h1
  cases h1
  refine Tree.fieldIs_blk.mpr ⟨_, hnb, rfl, h3, by rw [moved_size]; omega, ?_, ?_⟩
  · rw [moved_align, ← hal]; exact h5
  rw [← h6]
  congr 1
  show (write _ 0 _).extract _ _ = _
  have hsz : (blk.data.extract 0 (min blk.data.size S)).size = min blk.data.size S := by
    rw [Array.size_extract]; omega
  rw [extract_write_in _ _ _ _ _ (by omega) (by rw [hsz]; omega) (by rw [Array.size_replicate]; omega), Nat.sub_zero,
    Nat.sub_zero, Array.extract_extract]
  congr 1 <;> omega

/-- `talloc_realloc_size` of an array with nothing under it, to another size. -/
theorem realloc_run (ht : Own M t) (hq : q = .null ∨ ∃ a, q = .obj a 0 ∧ Own M a ∧ (blockOf M a).parent = some t ∧
      ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true → blk.parent ≠ some a)
    {size : U64} (hS : size.toNat = S) (h0 : S ≠ 0) (hlim : S < Mem.allocLimit)
    (hne : ∀ a, q = .obj a 0 → (blockOf M a).data.size ≠ S) :
    ∃ M1, (Talloc.ta_xrealloc_size (.obj t 0) q size).run M = .ok (.obj M.blocks.size 0, M1) ∧ Regrown M t q S M1 := by
  subst hS
  rcases hq with rfl | ⟨a, rfl, ha, hpar, hkids⟩
  · refine ⟨_, run_ta_realloc_null ht.parent size h0 hlim, Array.size_push _, ⟨_, Array.getElem?_push_size, rfl,
      ⟨rfl, rfl, rfl, rfl⟩, rfl, Array.size_replicate⟩, fun i hi _ => ?_, fun a h => by (cases h), fun a _ _ _ _ h => by cases h⟩
    show (M.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · obtain ⟨blk, hb, hl, hk, hro, hal, hdt⟩ := id ha
    have hlt := ha.lt
    have hne' := hne a rfl
    rw [blockOf_eq hb] at hpar hne'
    have hkeep : ∀ i b', M.blocks[i]? = some b' → reparent a M.blocks.size b' = b' := fun i b' hb' =>
      reparent_ne fun hl' => hkids i b' hb' hl'
    have hnew : ({ M with blocks := regrown M.blocks a blk size.toNat } : Mem).blocks[M.blocks.size]? =
        some (moved blk size.toNat) := by
      rw [regrown_getElem?, ite_eq_left rfl, reparent_ne]
      exact fun _ e => hkids a blk hb hl e
    refine ⟨_, run_ta_realloc_obj hb hl hk size h0 hlim hne', regrown_size .., ⟨_, hnew, rfl, ⟨rfl, rfl, rfl, hdt⟩, hpar,
      moved_size ..⟩, fun i hi e => ?_, fun a' e => ?_, fun a' α _ o x e h1 h2 => ?_⟩
    · show (regrown _ _ _ _)[i]? = _
      rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_right (fun e' => e (by rw [e'])), Array.getElem?_eq_getElem hi]
      exact congrArg some (hkeep i _ (Array.getElem?_eq_getElem hi))
    · cases e
      refine ⟨hlt, fun ⟨b', h1, h2⟩ => ?_⟩
      have h1' : (regrown M.blocks a blk size.toNat)[a]? = some b' := h1
      rw [regrown_getElem?, ite_eq_right (by omega), ite_eq_left rfl, hb] at h1'
      cases h1'
      cases h2
    · cases e
      exact moved_field hb hal hnew h1 h2
end

/-! ## A function that still runs -/

/-- The names with the block `c` given the role `r`. -/
def Names.add (N : Names) (c : Nat) (r : Role) : Names := { N with role := fun i => if i = c then some r else N.role i }

section
variable {N N' : Names} {m M M' : Mem} {w w' : Playlists} {p : Nat} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {c : Nat} {r : Role}
  {E E' : List Nat} {X : Role → Prop}

theorem Names.add_new : (N.add c r).role c = some r := by simp [Names.add]

theorem Names.add_old {i : Nat} (h : i ≠ c) : (N.add c r).role i = N.role i := by simp [Names.add, h]

/-- The function has started in `m` with the names `N`, and is now in `M`,
which holds the table `w` by the names `N'`. `E` lists its locals. -/
structure Run (E : List Nat) (X : Role → Prop) (N : Names) (m : Mem) (P : Nat → Option Nat) (H : Nat → Nat → Prop)
    (N' : Names) (M : Mem) (w : Playlists) : Prop where
  mid : Mid E X N m N' M
  tab : Table N' P H M w
  loc : ∀ b ∈ E, (m.blocks.size ≤ b ∧ b < M.blocks.size) ∧ N'.role b = none ∧ ∀ blk, M.blocks[b]? = some blk → blk.live = true → blk.parent = none
  was : ∀ i r, N.role i = some r → i < m.blocks.size

theorem Run.start (T : Table N P H m w) : Run [] X N m P H N m w :=
  ⟨.refl _ _ _, T, fun _ h => (by cases h), fun _ _ h => T.heap.lt h⟩

theorem Run.done (R : Run [] X N m P H N' M w) : ∃ N', After X N m N' M ∧ Table N' P H M w := ⟨N', R.mid, R.tab⟩

/-- A step that leaves alone each block but the locals, whose new blocks are
locals or dead. -/
theorem Run.other (R : Run E X N m P H N' M w) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hsame : ∀ i, i < M.blocks.size → i ∉ E → M'.blocks[i]? = M.blocks[i]?)
    (hnew : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → blk.live = true → i ∈ E ∨ M.blocks.size ≤ i → i ∈ E' ∧ blk.parent = none)
    (hE : ∀ i ∈ E', i ∈ E ∨ (M.blocks.size ≤ i ∧ i < M'.blocks.size)) : Run E' X N m P H N' M' w := by
  have hrole : ∀ i r, N'.role i = some r → i ∉ E := fun i r hi he => by rw [(R.loc i he).2.1] at hi; cases hi
  have hold : ∀ i r, N'.role i = some r → M'.blocks[i]? = M.blocks[i]? := fun i r hi =>
    hsame i (R.tab.heap.lt hi) (hrole i r hi)
  have hlive : ∀ (i : Nat) (blk : Block) (p : Nat), M'.blocks[i]? = some blk → blk.live = true → blk.parent = some p → M.blocks[i]? = some blk :=
    fun i blk p h1 h2 h3 => by
      by_cases h : i < M.blocks.size ∧ i ∉ E
      · exact (hsame i h.1 h.2).symm.trans h1
      · have := (hnew i blk h1 h2 (by by_cases e : i ∈ E; exact .inl e; exact .inr (by by_contra h'; exact h ⟨by omega, e⟩))).2
        rw [h3] at this
        cases this
  have hh : Heap N' M' := ⟨fun i r hi => by rw [hold i r hi]; exact R.tab.heap.good i r hi,
    fun i blk p r h1 h2 h3 h4 => R.tab.heap.kids i blk p r (hlive i blk p h1 h2 h3) h2 h3 h4,
    fun i blk r h1 h2 h3 => R.tab.heap.up i blk r h1 (by rw [← hold i r h1]; exact h2) h3,
    parentsIn_iff.mpr fun i blk p h1 h2 h3 => Nat.lt_of_lt_of_le
      (parentsIn_iff.mp R.tab.heap.parents i blk p (hlive i blk p h1 h2 h3) h2 h3) hsz⟩
  have hms := R.mid.size
  refine ⟨⟨Nat.le_trans hms hsz, fun i hi hx => ?_, R.mid.role, fun i hi ha => ?_, R.mid.ent, R.mid.lst⟩, ?_, fun b hb => ?_, R.was⟩
  · rw [hsame i (by omega) fun h => absurd (R.loc i h).1.1 (by omega)]
    exact R.mid.same i hi hx
  · by_cases h : i < M.blocks.size ∧ i ∉ E
    · refine .inl ?_
      obtain ⟨blk, h1, h2⟩ := ha
      exact (R.mid.new i hi ⟨blk, (hsame i h.1 h.2).symm.trans h1, h2⟩).resolve_right h.2
    · obtain ⟨blk, h1, h2⟩ := ha
      exact .inr (hnew i blk h1 h2 (by by_cases e : i ∈ E; exact .inl e; exact .inr (by by_contra h'; exact h ⟨by omega, e⟩))).1
  · exact R.tab.upd (fun _ => False) hh R.tab.within (fun _ _ h => h) (fun _ _ => rfl) rfl (fun i r hi _ _ => hold i r hi)
      (fun i hi => .of_eq (hold i _ hi)) (Nat.le_refl _) rfl (fun k oe h => .inl ⟨h, fun _ _ => id, rfl⟩)
      fun j ol h => .inl ⟨h, fun _ _ => id, rfl⟩
  · refine and_assoc.mp ⟨?_, fun blk h1 h2 => (hnew b blk h1 h2 ((hE b hb).imp_right And.left)).2⟩
    rcases hE b hb with h | h
    · exact ⟨⟨(R.loc b h).1.1, Nat.lt_of_lt_of_le (R.loc b h).1.2 hsz⟩, (R.loc b h).2.1⟩
    · refine ⟨⟨Nat.le_trans hms h.1, h.2⟩, ?_⟩
      cases hr : N'.role b with
      | none => rfl
      | some r => exact absurd (R.tab.heap.lt hr) (by omega)

/-- A new local, of `n` bytes. -/
theorem Run.local (R : Run E X N m P H N' M w) (n al : Nat) :
    Run (M.blocks.size :: E) X N m P H N'
      { M with blocks := M.blocks.push { data := Array.replicate n .undef, align := al, kind := .stack } } w := by
  refine R.other (by simp) (fun i hi _ => ?_) (fun i blk h1 h2 h3 => ?_) fun i hi => ?_
  · show (M.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · by_cases e : i = M.blocks.size
    · subst e
      rw [show _ = _ from Array.getElem?_push_size] at h1
      cases h1
      exact ⟨List.mem_cons_self, rfl⟩
    · have h1' : (M.blocks.push _)[i]? = some blk := h1
      rw [Array.getElem?_push, ite_eq_right e] at h1'
      have hi := (Array.getElem?_eq_some_iff.mp h1').1
      have hiE := h3.resolve_right (by omega)
      exact ⟨List.mem_cons_of_mem _ hiE, (R.loc i hiE).2.2 blk h1' h2⟩
  · rcases List.mem_cons.mp hi with rfl | h
    · exact .inr ⟨Nat.le_refl _, by simp⟩
    · exact .inl h

/-- The local in block `b`, of `n` bytes. -/
def Loc (M : Mem) (b n : Nat) : Prop := ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
  blk.align = 8 ∧ blk.data.size = n

theorem Loc.new (n : Nat) (M : Mem) :
    Loc { M with blocks := M.blocks.push { data := Array.replicate n .undef, align := 8, kind := .stack } } M.blocks.size n :=
  ⟨_, Array.getElem?_push_size, rfl, rfl, rfl, by simp⟩

theorem Loc.same {b n : Nat} (h : Loc M b n) (he : M'.blocks[b]? = M.blocks[b]?) : Loc M' b n := by
  obtain ⟨blk, hb, rest⟩ := h
  exact ⟨blk, he.trans hb, rest⟩

theorem Loc.lt {b n : Nat} (h : Loc M b n) : b < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem Loc.access {b n : Nat} (h : Loc M b n) {o k al : Nat} (hk : o + k ≤ n) (ha : al ≤ 1 ∨ (o % al = 0 ∧ 8 % al = 0))
    (wt : Bool) : AccessOk M b (o : Int) k al wt := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  unfold AccessOk
  rw [hb]
  exact ⟨h1, by omega, by omega, fun _ => h2, by rw [h3]; simpa using ha⟩

theorem Loc.wr {b n c : Nat} (h : Loc M b n) (o : Nat) (bs : Array MByte) : Loc (wr M c o bs) b n := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', hb', ⟨e1, e2, e3, e4, e5⟩, -⟩ := wr_block' M c o bs hb
  refine ⟨blk', hb', e1.trans h1, e3.trans h2, e4.trans h3, ?_⟩
  have := wr_size_block M c o bs b (Array.getElem?_eq_some_iff.mp hb).1
  rw [blockOf_eq hb', blockOf_eq hb] at this
  exact this.trans h4

theorem Loc.add {b n k : Nat} (h : Loc M b n) (hk : k ≤ n) :
    (Ptr.add (.obj b 0) 1 (k : Int)).run M = .ok (.obj b (k : Int), M) := by
  obtain ⟨blk, hb, hl, -, -, hs⟩ := h
  rw [run_add hb hl (by omega) (by push_cast; omega)]
  simp

/-- A struct stored in a local: the store, the same struct loaded, and its
members. -/
theorem Loc.put {b n o k : Nat} (h : Loc M b n) {ag : Agg} (hs : ag.bytes.size = k) (hk : o + k ≤ n) (h8 : o % 8 = 0) :
    (Mem.storeAgg (.obj b (o : Int)) ag 8).run M = .ok ((), Equiv.wr M b (o : Int) ag.bytes) ∧
    (Mem.loadAgg (.obj b (o : Int)) k 8).run (Equiv.wr M b (o : Int) ag.bytes) = .ok (ag, Equiv.wr M b (o : Int) ag.bytes) ∧
    ∀ (α : Type) [CVal α] (c : Nat) (x : α), Agg.get α ag c = .ok x → c + CVal.size α ≤ k →
      CVal.align α ≤ 1 ∨ (c % CVal.align α = 0 ∧ 8 % CVal.align α = 0) →
      FieldIs (Equiv.wr M b (o : Int) ag.bytes) (.obj b 0) ((o + c : Nat) : Int) α x := by
  have ha := h.access (o := o) (k := k) (al := 8) hk (.inr ⟨h8, by decide⟩) true
  have hb := (h.wr (c := b) o ag.bytes).access (o := o) (k := k) (al := 8) hk (.inr ⟨h8, by decide⟩) false
  obtain ⟨blk, hblk, h1, h2, h3, h4⟩ := id h
  have hin : ∀ c j : Nat, c + j ≤ k → bytesAt (Equiv.wr M b (o : Int) ag.bytes) b ((o + c : Nat) : Int) j =
      ag.bytes.extract c (c + j) := fun c j hj => by
    rw [bytesAt_wr_in M b (o : Int) _ ag.bytes j hblk (by omega) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
    congr 1 <;> (push_cast; omega)
  refine ⟨?_, ?_, fun α _ c x hx hc hal => ?_⟩
  · unfold Mem.storeAgg
    rw [s_storeBytes (by rw [hs]; exact ha)]
    show _ = Except.ok ((), Equiv.wr M b _ _)
    unfold Equiv.wr
    rw [ite_eq_left (by omega)]
  · rw [run_loadAgg_if, ite_eq_left hb]
    have := hin 0 k (by omega)
    rw [Nat.add_zero] at this
    rw [this, Nat.zero_add, extract_all _ _ hs]
  · have ho := h.wr (c := b) o ag.bytes
    have hacc := ho.access (o := o + c) (k := CVal.size α) (al := CVal.align α) (by omega) (by
      rcases hal with h | ⟨g1, g2⟩
      · exact .inl h
      · refine .inr ⟨?_, g2⟩
        have := Nat.dvd_of_mod_eq_zero g1
        have h5 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero g2) (Nat.dvd_of_mod_eq_zero h8)
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h5 this)) false
    obtain ⟨b2, k1, k2, -, -, k5⟩ := ho
    refine ⟨.obj b ((o + c : Nat) : Int), ?_, ?_⟩
    · rw [run_add k1 k2 (by omega) (by push_cast; omega)]
      simp
    · rw [run_load_if, ite_eq_left hacc, hin c _ hc]
      unfold Agg.get at hx
      rw [hx]

/-- A write in a local. -/
theorem Run.wr_loc (R : Run E X N m P H N' M w) {b : Nat} (hb : b ∈ E) (o : Int) (bs : Array MByte) :
    Run E X N m P H N' (wr M b o bs) w := by
  refine R.other (Nat.le_of_eq (wr_size ..).symm) (fun i hi h => Tree.wr_other M _ _ fun e => h (e ▸ hb))
    (fun i blk h1 h2 h3 => ?_) fun i h => .inl h
  obtain ⟨blk0, g1, g2, g3⟩ := wr_inv h1
  have hi : i ∈ E := h3.resolve_right (by have := (Array.getElem?_eq_some_iff.mp g1).1; omega)
  exact ⟨hi, g3.trans ((R.loc i hi).2.2 blk0 g1 (g2 ▸ h2))⟩

/-- The memory `M'` has the blocks of `M`, but for the local `b`. -/
def Same (M M' : Mem) (b : Nat) : Prop := ∀ i, i < M.blocks.size → i ≠ b → M'.blocks[i]? = M.blocks[i]?

/-- `Mem.alloca`, with a name for what it leaves. -/
theorem Run.alloca (R : Run E X N m P H N' M w) (n : Nat) (hn : n < 67108864) : ∃ b M',
    (Mem.alloca n 8).run M = .ok (.obj b 0, M') ∧ Run (b :: E) X N m P H N' M' w ∧ Loc M' b n ∧ Same M M' b ∧ M.blocks.size ≤ b :=
  ⟨_, _, s_alloca_lt n 8 M hn, R.local n 8, .new n M, fun i hi _ => by
    show (M.blocks.push _)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by omega)], Nat.le_refl _⟩

/-- `Loc.put` in a function that still runs. -/
theorem Run.put (R : Run E X N m P H N' M w) {b n o k : Nat} (hb : b ∈ E) (h : Loc M b n) {ag : Agg} (hs : ag.bytes.size = k)
    (hk : o + k ≤ n) (h8 : o % 8 = 0) : ∃ M', (Mem.storeAgg (.obj b (o : Int)) ag 8).run M = .ok ((), M') ∧
      Run E X N m P H N' M' w ∧ Loc M' b n ∧ Same M M' b ∧
      (Mem.loadAgg (.obj b (o : Int)) k 8).run M' = .ok (ag, M') ∧
      (∀ (α : Type) [CVal α] (c : Nat) (x : α), Agg.get α ag c = .ok x → c + CVal.size α ≤ k →
        CVal.align α ≤ 1 ∨ (c % CVal.align α = 0 ∧ 8 % CVal.align α = 0) →
        FieldIs M' (.obj b 0) ((o + c : Nat) : Int) α x) ∧
      ∀ (α : Type) [CVal α] (c : Nat) (x : α), c + CVal.size α ≤ o ∨ o + k ≤ c →
        FieldIs M (.obj b 0) (c : Int) α x → FieldIs M' (.obj b 0) (c : Int) α x := by
  obtain ⟨h1, h2, h3⟩ := h.put (o := o) hs hk h8
  exact ⟨_, h1, R.wr_loc hb _ _, h.wr _ _, fun i _ hi => Tree.wr_other M _ _ hi, h2, h3, fun α _ c x hc hx => field_apart hs hx hc⟩

theorem Loc.load {b n : Nat} (h : Loc M b n) : (Mem.loadAgg (.obj b 0) n 8).run M = .ok (⟨bytesAt M b 0 n⟩, M) := by
  rw [run_loadAgg_if]
  exact ite_eq_left (h.access (o := 0) (by omega) (.inr (by decide)) false)

/-- A struct loaded from a block that is the same. -/
theorem load_same {b k al : Nat} {o : Int} {ag : Agg} (h : (Mem.loadAgg (.obj b o) k al).run M = .ok (ag, M))
    (hb : M'.blocks[b]? = M.blocks[b]?) : (Mem.loadAgg (.obj b o) k al).run M' = .ok (ag, M') := by
  rw [run_loadAgg_if] at h ⊢
  have hi : AccessOk M' b o k al false ↔ AccessOk M b o k al false := by unfold AccessOk; rw [hb]
  rw [bytesAt_local hb]
  by_cases hc : AccessOk M b o k al false
  · rw [ite_eq_left hc] at h
    rw [ite_eq_left (hi.mpr hc)]
    cases h
    rfl
  · rw [ite_eq_right hc] at h; cases h

theorem Loc.step {b c n : Nat} (h : Loc M b n) (hs : Same M M' c) (hne : b ≠ c) : Loc M' b n := h.same (hs b h.lt hne)

/-- The blocks after the locals `ps` have ended. -/
def popB (ps : List Ptr) (bs : Array Block) : Array Block :=
  ps.foldl (init := bs) fun bs p => match p with | .obj b _ => bs.modify b kill | _ => bs

theorem popped (ps : List Ptr) : ∀ bs : Array Block, (popB ps bs).size = bs.size ∧
    (∀ i : Nat, (∀ o, Ptr.obj i o ∉ ps) → (popB ps bs)[i]? = bs[i]?) ∧
    (∀ (i : Nat) (blk : Block), (popB ps bs)[i]? = some blk → (∃ blk0, bs[i]? = some blk0 ∧ (blk0.live = false → blk.live = false)) ∧
      ((∃ o, Ptr.obj i o ∈ ps) → blk.live = false)) := by
  induction ps with
  | nil => exact fun bs => ⟨rfl, fun _ _ => rfl, fun i blk h => ⟨⟨blk, h, id⟩, fun ⟨_, h⟩ => by cases h⟩⟩
  | cons p ps ih =>
    intro bs
    cases p with
    | obj b o0 =>
      obtain ⟨h1, h2, h3⟩ := ih (bs.modify b kill)
      refine ⟨h1.trans (by simp), fun i hi => ?_, fun i blk h => ?_⟩
      · refine (h2 i fun o h => hi o (List.mem_cons_of_mem _ h)).trans ?_
        rw [Array.getElem?_modify, ite_eq_right]
        rintro rfl
        exact hi o0 List.mem_cons_self
      · obtain ⟨⟨blk0, g1, g2⟩, g3⟩ := h3 i blk h
        rw [Array.getElem?_modify] at g1
        by_cases e : b = i
        · rw [ite_eq_left e] at g1
          obtain ⟨blk1, k1, k2⟩ := Option.map_eq_some_iff.mp g1
          have hd : blk.live = false := g2 (by rw [← k2]; rfl)
          exact ⟨⟨blk1, k1, fun _ => hd⟩, fun _ => hd⟩
        · rw [ite_eq_right e] at g1
          refine ⟨⟨blk0, g1, g2⟩, fun ⟨o, ho⟩ => g3 ⟨o, ?_⟩⟩
          rcases List.mem_cons.mp ho with h | h
          · cases h; exact absurd rfl e
          · exact h
    | _ =>
      obtain ⟨h1, h2, h3⟩ := ih bs
      refine ⟨h1, fun i hi => h2 i fun o h => hi o (List.mem_cons_of_mem _ h), fun i blk h => ?_⟩
      obtain ⟨g1, g3⟩ := h3 i blk h
      refine ⟨g1, fun ⟨o, ho⟩ => g3 ⟨o, ?_⟩⟩
      rcases List.mem_cons.mp ho with h | h
      · cases h
      · exact h

/-- The function ends: its locals do. -/
theorem Run.pop (R : Run E X N m P H N' M w) {ps : List Ptr} (h1 : ∀ i o, Ptr.obj i o ∈ ps → i ∈ E)
    (h2 : ∀ b ∈ E, Ptr.obj b 0 ∈ ps) : ∃ M', (Mem.popFrame ps).run M = .ok ((), M') ∧ Run [] X N m P H N' M' w := by
  obtain ⟨g1, g2, g3⟩ := popped ps M.blocks
  refine ⟨{ M with blocks := popB ps M.blocks }, s_popFrame ps M, R.other (Nat.le_of_eq g1.symm)
    (fun i _ h => g2 i fun o ho => h (h1 i o ho)) (fun i blk k1 k2 k3 => ?_) fun _ h => (by cases h)⟩
  have hi : i ∈ E := k3.resolve_right (by
    have h : i < (popB ps M.blocks).size := (Array.getElem?_eq_some_iff.mp k1).1
    omega)
  rw [(g3 i blk k1).2 ⟨0, h2 i hi⟩] at k2
  cases k2

/-- A step on the table. -/
theorem Run.step (R : Run E X N m P H N' M w) {Y : Role → Prop} {N2 : Names} {P' : Nat → Option Nat}
    {H' : Nat → Nat → Prop} (h : Mid [] Y N' M N2 M') (hXY : ∀ i r, i < m.blocks.size → N.role i = some r → Y r → X r)
    (T : Table N2 P' H' M' w') : Run E X N m P' H' N2 M' w' := by
  refine ⟨R.mid.trans h R.was hXY, T, fun b hb => ?_, R.was⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := R.loc b hb
  refine ⟨⟨h1, Nat.lt_of_lt_of_le h2 h.size⟩, (h.role b h2).trans h3, fun blk g1 g2 => h4 blk ?_ g2⟩
  exact (h.same b h2 fun r hr => by rw [h3] at hr; cases hr).symm.trans g1

theorem Run.loc_same (R : Run E X N m P H N' M w) {Y : Role → Prop} {N2 : Names} (h : Mid [] Y N' M N2 M') {b : Nat}
    (hb : b ∈ E) : M'.blocks[b]? = M.blocks[b]? :=
  h.same b (R.loc b hb).1.2 fun r hr => by rw [(R.loc b hb).2.1] at hr; cases hr

/-- A new block for an entry or a list, or for one of its strings. -/
theorem Table.made {s : Block → Prop} (T : Table N P H M w) (h : OneMade (fun _ => False) M M' c s)
    (hs : ∀ blk, s blk → Good blk ∧ blk.parent = some p) (hp : p < M.blocks.size) (hup : Up N r (some p))
    (hkid : ∀ q, N.role p = some q → Kid q (some r)) (hin : r.In w.entries.val.length w.lists.val.length) :
    Mid [] (fun _ => False) N M (N.add c r) M' ∧ Table (N.add c r) P H M' w ∧ (N.add c r).role c = some r := by
  have hc := h.at_new
  have hN : ∀ i, i < M.blocks.size → (N.add c r).role i = N.role i := fun i hi => Names.add_old (by omega)
  have hold : ∀ i r, N.role i = some r → M'.blocks[i]? = M.blocks[i]? := fun i r hi => h.same i (T.heap.lt hi) id
  have hrole : ∀ i r', N.role i = some r' → (N.add c r).role i = some r' := fun i r hi => (hN i (T.heap.lt hi)).trans hi
  obtain ⟨B, hB, hsB⟩ := h.holds
  obtain ⟨hg, hpar⟩ := hs B hsB
  have hnew : ∀ (i : Nat) (blk : Block), M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → i = c ∧ blk = B :=
    fun i blk h1 h2 h3 => by
      by_cases e : i = c
      · subst e; rw [hB] at h2; cases h2; exact ⟨rfl, rfl⟩
      · rw [h.dead i blk h1 e h2] at h3; cases h3
  have hclt : c < M'.blocks.size := (Array.getElem?_eq_some_iff.mp hB).1
  have hupk : ∀ r' q, Up N r' q → Up (N.add c r) r' q := fun r' q hu => by
    cases r' with
    | part k =>
      obtain ⟨a, rfl, ha⟩ := hu
      exact ⟨a, rfl, ha.imp_right (hrole a _)⟩
    | _ => exact hu
  have hh : Heap (N.add c r) M' := by
    refine ⟨fun i r' hi => ?_, fun i blk q r' h1 h2 h3 h4 => ?_, fun i blk r' h1 h2 h3 => ?_,
      parentsIn_iff.mpr fun i blk q h1 h2 h3 => ?_⟩
    · by_cases e : i = c
      · subst e; exact ⟨B, hB, fun _ => hg⟩
      · rw [Names.add_old e] at hi
        rw [hold i r' hi]
        exact T.heap.good i r' hi
    · by_cases e : i < M.blocks.size
      · have h1' := (h.same i e id).symm.trans h1
        have hq := parentsIn_iff.mp T.heap.parents i blk q h1' h2 h3
        rw [hN q hq] at h4
        rw [hN i e]
        exact T.heap.kids i blk q r' h1' h2 h3 h4
      · obtain ⟨rfl, rfl⟩ := hnew i blk (by omega) h1 h2
        rw [hpar] at h3
        cases h3
        rw [hN p hp] at h4
        rw [Names.add_new]
        exact hkid r' h4
    · by_cases e : i = c
      · subst e
        rw [hB] at h2; cases h2
        rw [Names.add_new] at h1; cases h1
        rw [hpar]
        exact hupk _ _ hup
      · rw [Names.add_old e] at h1
        exact hupk _ _ (T.heap.up i blk r' h1 ((hold i r' h1).symm.trans h2) h3)
    · by_cases e : i < M.blocks.size
      · exact Nat.lt_of_lt_of_le (parentsIn_iff.mp T.heap.parents i blk q ((h.same i e id).symm.trans h1) h2 h3) h.size
      · obtain ⟨rfl, rfl⟩ := hnew i blk (by omega) h1 h2
        rw [hpar] at h3
        cases h3
        omega
  refine ⟨⟨h.size, fun i hi _ => h.same i hi id, fun i hi => hN i hi, fun i hi ⟨blk, h1, h2⟩ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩,
    ?_, Names.add_new⟩
  · obtain ⟨rfl, -⟩ := hnew i blk hi h1 h2
    exact .inl (by rw [Names.add_new]; simp)
  · refine T.upd (fun _ => False) hh (fun i r' hi => ?_) hrole (fun _ _ => rfl) rfl (fun i r hi _ _ => hold i r hi)
      (fun i hi => .of_eq (hold i _ hi)) (Nat.le_refl _) rfl (fun k oe h => .inl ⟨h, fun _ _ => id, rfl⟩)
      fun j ol h => .inl ⟨h, fun _ _ => id, rfl⟩
    by_cases e : i = c
    · subst e; rw [Names.add_new] at hi; cases hi; exact hin
    · rw [Names.add_old e] at hi; exact T.within i r' hi

theorem Run.mono (R : Run E X N m P H N' M w) {Y : Role → Prop} (h : ∀ r, X r → Y r) : Run E Y N m P H N' M w :=
  ⟨R.mid.mono h, R.tab, R.loc, R.was⟩

/-- Before a function writes a block of the table, what the caller's memory
holds is as it was. -/
theorem Run.bstr (R : Run E (fun _ => False) N m P H N' M w) {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v s) :
    IsBstr M v s := by
  obtain ⟨h1, p, h2, h3, h4⟩ := h
  exact ⟨h1, p, h2, h3, region_frame h4 fun i hi => R.mid.same i hi fun _ _ => id⟩

/-- A `struct bstr` in a local through a step on the table. -/
theorem BstrF.step {L o : Nat} {r : Role} {s : Str} {Y : Role → Prop} {N2 : Names} (h : BstrF N M L o r s)
    (hm : Mid [] Y N M N2 M') (hh : Heap N M) (hL : N.role L = none) (hr : ¬ Y r) : BstrF N2 M' L o r s := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hLt : L < M.blocks.size := by
    obtain ⟨blk, hb, -⟩ := Tree.fieldIs_blk.mp h1
    exact (Array.getElem?_eq_some_iff.mp hb).1
  have hb := hm.same L hLt fun r hr => by rw [hL] at hr; cases hr
  have hc := hm.same c (hh.lt h3) fun r' hr' => by rw [h3] at hr'; cases hr'; exact hr
  exact ⟨c, Tree.fieldIs_local hb h1, Tree.fieldIs_local hb h2, (hm.role c (hh.lt h3)).trans h3, region_at_block hc h4⟩

/-- The same through a write in the local that is apart from it. -/
theorem BstrF.put {L o : Nat} {r : Role} {s : Str} (h : BstrF N M L o r s) (hh : Heap N M) (hL : N.role L = none)
    (hs : Same M M' L) (hf : ∀ (α : Type) [CVal α] (c : Nat) (x : α), (c = o ∨ c = o + 8) → CVal.size α = 8 →
      FieldIs M (.obj L 0) (c : Int) α x → FieldIs M' (.obj L 0) (c : Int) α x) : BstrF N M' L o r s := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, hf _ _ _ (.inl rfl) rfl h1, hf _ _ _ (.inr rfl) rfl h2, h3,
    region_at_block (hs c (hh.lt h3) fun e => by rw [e, hL] at h3; cases h3) h4⟩

/-- A string `bstrdup` made, for the entry `k` whose block it is under. -/
theorem Run.dup (R : Run E (fun _ => False) N m P H N' M w) {k nb : Nat} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {y : Str}
    (hk : N'.role (N'.ent k) = some (.ent k)) (hkl : k < w.entries.val.length) (hy : y.val = s.val) (hv : ViewOf v nb s.length)
    (h : OneMade (fun _ => False) M M' nb (· = newB (N'.ent k) s.val)) :
    ∃ N2, N2.ent = N'.ent ∧ N2.role (N'.ent k) = some (.ent k) ∧ Mid [] (fun _ => False) N' M N2 M' ∧
      Run E (fun _ => False) N m P H N2 M' w ∧
      ∀ (M2 : Mem) (L o : Nat), N2.role L = none → Same M' M2 L → FieldIs M2 (.obj L 0) (o : Int) Ptr (.obj nb 0) →
        FieldIs M2 (.obj L 0) ((o + 8 : Nat) : Int) U64 (UInt.ofNat 64 s.length) → BstrF N2 M2 L o (.part k) y := by
  have hlt := R.tab.heap.lt hk
  obtain ⟨h1, h2, h3⟩ := R.tab.made (r := .part k) h (fun blk hb => by rw [hb]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hlt
    ⟨_, rfl, .inl rfl⟩ (fun q hq => by rw [hk] at hq; cases hq; exact .inr rfl) hkl
  refine ⟨N'.add nb (.part k), rfl, (h1.role _ hlt).trans hk, h1, R.step h1 (fun _ _ _ _ h => h) h2, fun M2 L o hL hs f1 f2 => ?_⟩
  obtain ⟨blk, hb, rfl⟩ := h.holds
  refine ⟨nb, f1, by rw [hy]; simpa using f2, h3, ?_⟩
  refine region_at_block (hs nb (Array.getElem?_eq_some_iff.mp hb).1 fun e => by rw [← e, h3] at hL; cases hL)
    ⟨nb, 0, _, rfl, hb, rfl, Int.le_refl _, ?_, fun i hi => ?_⟩
  · simp [newB, hy]
  · simp [newB, hy, List.getElem?_eq_getElem (hy ▸ hi)]
end

end Equiv.Playlist
