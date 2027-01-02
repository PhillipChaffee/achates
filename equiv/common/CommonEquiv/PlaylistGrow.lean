import CommonEquiv.PlaylistAlloc

/-!
# The arrays of a table of playlists that grow

`MP_TARRAY_GROW` on the parameters of an entry (`Table.grow_par`) and on the
entries of a list (`Table.grow_arr`): the array is moved to a new block, and
the member that points to it is written. The table is the same, the array has
room.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

section
variable {N : Names} {M M1 : Mem} {w : Playlists} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {b S : Nat} {q : Ptr}
  {rb ra : Role}

theorem Regrown.other (R : Regrown M b q S M1) (hq : q = .null ∨ ∃ a, q = .obj a 0 ∧ N.role a = some ra)
    {i : Nat} {r : Role} (hi : N.role i = some r) (h : r ≠ ra) (hlt : i < M.blocks.size) : M1.blocks[i]? = M.blocks[i]? :=
  R.old i hlt fun e => by
    rcases hq with rfl | ⟨a, rfl, ha⟩
    · cases e
    · cases e; rw [ha] at hi; exact h (Option.some.inj hi).symm

theorem Heap.regrown (h : Heap N M) (hb : N.role b = some rb) (R : Regrown M b q S M1)
    (hup : ∀ N', N'.ent = N.ent → N'.lst = N.lst → (∀ i r, N.role i = some r → N'.role i = some r) → Up N' ra (some b))
    (hkid : Kid rb (some ra)) : Heap (N.add M.blocks.size ra) M1 := by
  obtain ⟨B, hB, hl, hg, hpar, hsz⟩ := R.new
  have hrole : ∀ i r, N.role i = some r → (N.add M.blocks.size ra).role i = some r := fun i r hi =>
    (Names.add_old (Nat.ne_of_lt (h.lt hi))).trans hi
  have hlive : ∀ (i : Nat) (blk : Block), M1.blocks[i]? = some blk → blk.live = true → i ≠ M.blocks.size →
      i < M.blocks.size ∧ M.blocks[i]? = some blk := fun i blk h1 h2 h3 => by
    have hi := (Array.getElem?_eq_some_iff.mp h1).1
    rw [R.size] at hi
    refine ⟨by omega, (R.old i (by omega) fun e => (R.dead i e).2 ⟨blk, h1, h2⟩).symm.trans h1⟩
  refine ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => ?_, fun i blk r h1 h2 h3 => ?_,
    parentsIn_iff.mpr fun i blk p h1 h2 h3 => ?_⟩
  · by_cases e : i = M.blocks.size
    · subst e; exact ⟨B, hB, fun _ => hg⟩
    · rw [Names.add_old e] at hi
      have hi' := h.lt hi
      by_cases eq : q = .obj i 0
      · have hlt : i < M1.blocks.size := by rw [R.size]; omega
        exact ⟨_, Array.getElem?_eq_getElem hlt, fun hl => absurd ⟨_, Array.getElem?_eq_getElem hlt, hl⟩ (R.dead i eq).2⟩
      · rw [R.old i hi' eq]
        exact h.good i r hi
  · by_cases e : i = M.blocks.size
    · subst e
      rw [hB] at h1; cases h1
      rw [hpar] at h3; cases h3
      rw [Names.add_old (Nat.ne_of_lt (h.lt hb)), hb] at h4
      cases h4
      rw [Names.add_new]
      exact hkid
    · obtain ⟨hi, h1'⟩ := hlive i blk h1 h2 e
      have hp := parentsIn_iff.mp h.parents i blk p h1' h2 h3
      rw [Names.add_old (Nat.ne_of_lt hp)] at h4
      rw [Names.add_old e]
      exact h.kids i blk p r h1' h2 h3 h4
  · by_cases e : i = M.blocks.size
    · subst e
      rw [hB] at h2; cases h2
      rw [Names.add_new] at h1; cases h1
      rw [hpar]
      exact hup _ rfl rfl hrole
    · rw [Names.add_old e] at h1
      have hu := h.up i blk r h1 (hlive i blk h2 h3 e).2 h3
      cases r with
      | part k =>
        obtain ⟨a, g1, g2⟩ := hu
        exact ⟨a, g1, g2.imp_right (hrole a _)⟩
      | _ => exact hu
  · by_cases e : i = M.blocks.size
    · subst e
      rw [hB] at h1; cases h1
      rw [hpar] at h3; cases h3
      rw [R.size]
      have := h.lt hb
      omega
    · rw [R.size]
      have := parentsIn_iff.mp h.parents i blk p (hlive i blk h1 h2 e).2 h2 h3
      omega

/-- What the two blocks of an array that grew leave of the others. -/
theorem Regrown.mid (R : Regrown M b q S M1) (h : Heap N M) (hb : N.role b = some rb)
    (hq : q = .null ∨ ∃ a, q = .obj a 0 ∧ N.role a = some ra) (o : Int) (bs : Array MByte) :
    Mid [] (fun r => r = rb ∨ r = ra) N M (N.add M.blocks.size ra) (wr M1 b o bs) := by
  refine ⟨by rw [wr_size, R.size]; omega, fun i hi hx => ?_, fun i hi => Names.add_old (Nat.ne_of_lt hi), fun i hi ha => ?_,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [Tree.wr_other M1 o bs fun e : i = b => hx rb (e ▸ hb) (.inl rfl)]
    refine R.old i hi fun e => ?_
    rcases hq with rfl | ⟨a, rfl, ha⟩
    · cases e
    · cases e; exact hx ra ha (.inr rfl)
  · have := ha.lt
    rw [wr_size, R.size] at this
    rw [show i = M.blocks.size by omega, Names.add_new]
    exact .inl (by simp)

/-- The parameters of an entry moved to a block of `S` bytes. -/
theorem Table.grow_par (T : Table N P H M w) {k : Nat} {e : Entry} (hk : w.entries.val[k]? = some (some e))
    (hf : FieldIs M (.obj (N.ent k) 0) (40 : Nat) Ptr q) (R : Regrown M (N.ent k) q S M1)
    (hS : 32 * e.params.val.length ≤ S) :
    (Mem.store (.obj (N.ent k) ((40 : Nat) : Int)) (Ptr.obj M.blocks.size 0)).run M1 =
        .ok ((), wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) ∧
      Mid [] (fun r => r = .ent k ∨ r = .par k) N M (N.add M.blocks.size (.par k))
        (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) ∧
      Table (N.add M.blocks.size (.par k)) P H (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) w ∧
      FieldIs (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (.obj (N.ent k) 0) (40 : Nat) Ptr
        (.obj M.blocks.size 0) ∧
      (blockOf (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) M.blocks.size).data.size = S := by
  obtain ⟨hr, hE, hpar, hpl⟩ := T.ent k _ hk
  have hlt := T.heap.lt hr
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  have hq : q = .null ∨ ∃ a, q = .obj a 0 ∧ N.role a = some (.par k) := by
    rcases hE.params with ⟨g, -⟩ | ⟨a, g, ga, -⟩
    · exact .inl (Tree.fieldIs_inj hf g)
    · exact .inr ⟨a, Tree.fieldIs_inj hf g, ga⟩
  have hb1 : M1.blocks[N.ent k]? = M.blocks[N.ent k]? := R.other hq hr (by simp) hlt
  have hrole : ∀ i r, N.role i = some r → (N.add M.blocks.size (.par k)).role i = some r := fun i r hi =>
    (Names.add_old (Nat.ne_of_lt (T.heap.lt hi))).trans hi
  have hh1 := T.heap.regrown hr R (ra := .par k) (fun N' h1 h2 h3 => by show _ = _; rw [h1]) (.inl rfl)
  have hown : Own M1 (N.ent k) := (hE.own T.heap hr).same hb1
  have hroom : 80 ≤ (blockOf M1 (N.ent k)).data.size := by rw [blockOf_local hb1]; exact hE.room
  have hs : (CVal.encode (Ptr.obj M.blocks.size 0)).size = CVal.size Ptr := (plain_obj _).size
  have hnew := field_wr hown (k := 40) (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_obj M.blocks.size)
  obtain ⟨B, hB, hBl, hg, hBp, hsz⟩ := R.new
  have hne : M.blocks.size ≠ N.ent k := by omega
  have hB2 : (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))).blocks[M.blocks.size]? = some B :=
    (Tree.wr_other M1 _ _ hne).trans hB
  have hstr : ∀ (o : Nat) (r : Role) (s : Option Str), StrF N M (N.ent k) o r s → r ≠ .par k → r ≠ .ent k → o + 8 ≤ 40 ∨ 48 ≤ o →
      StrF (N.add M.blocks.size (.par k)) (wr M1 (N.ent k) (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (N.ent k) o r s :=
    fun o r s h h1 h2 h3 => by
      have h' : StrF (N.add M.blocks.size (.par k)) M1 (N.ent k) o r s := h.keep (R := fun x => x = r)
        ⟨fun i x hi _ => hrole i x hi, fun i x hi e => .of_eq (R.other hq hi (e ▸ h1) (T.heap.lt hi))⟩ T.heap (.of_eq hb1) rfl
      exact h'.apart hs (by rw [hrole _ _ hr]; simpa using Ne.symm h2) h3
  refine ⟨store_field hown (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_obj _), R.mid T.heap hr hq _ _, ?_, hnew,
    by rw [blockOf_eq hB2]; exact hsz⟩
  refine T.upd (fun r => r = .ent k ∨ r = .par k) (hh1.wr _ _ _) (fun i r hi => ?_) hrole (fun _ _ => rfl) rfl (fun i r hi hx _ => ?_)
    (fun i hi => .of_eq ?_) (Nat.le_refl _) rfl (fun k' oe h => ?_) fun j ol h => .inl ⟨h, fun r hr => by
      rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
  · by_cases e : i = M.blocks.size
    · subst e; rw [Names.add_new] at hi; cases hi; exact hkl
    · rw [Names.add_old e] at hi; exact T.within i r hi
  · rw [Tree.wr_other M1 _ _ (ne_of_role hi hr fun e => hx (.inl e))]
    exact R.other hq hi (fun e => hx (.inr e)) (T.heap.lt hi)
  · rw [Tree.wr_other M1 _ _ (ne_of_role hi hr (by simp))]
    exact R.other hq hi (by simp) (T.heap.lt hi)
  · by_cases ek : k' = k
    · subst ek
      rw [hk] at h
      cases h
      refine .inr ⟨hrole _ _ hr, ?_, fun blk hb => ?_, hpl⟩
      · have hf1 : ∀ {α : Type} [CVal α] (c : Nat) (x : α), FieldIs M (.obj (N.ent k') 0) (c : Int) α x → c + CVal.size α ≤ 40 ∨ 48 ≤ c →
            FieldIs (wr M1 (N.ent k') (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (.obj (N.ent k') 0) (c : Int) α x :=
          fun c x h h3 => field_apart hs (Tree.fieldIs_local hb1 h) h3
        constructor
        case alive => exact (wr_alive ..).mpr ((SameB.of_eq hb1).alive hE.alive)
        case room => show 80 ≤ (blockOf (wr _ _ _ _) (N.ent k')).data.size; rw [wr_size_block _ _ _ _ _ hown.lt]; exact hroom
        case pl => exact hf1 0 _ hE.pl (by decide)
        case pl_index => exact hf1 8 _ hE.pl_index (by decide)
        case id => exact hf1 16 _ hE.id (by decide)
        case filename => exact hstr _ _ _ hE.filename (by simp) (by simp) (by decide)
        case path => exact hstr _ _ _ hE.path (by simp) (by simp) (by decide)
        case params =>
          refine .inr ⟨_, hnew, Names.add_new, ⟨B, hB2, hBl⟩, by rw [blockOf_eq hB2, hsz]; exact hS, fun i x hx => ?_⟩
          rcases hE.params with ⟨-, g⟩ | ⟨a, g, ga, gal, groom, gc⟩
          · rw [g] at hx; cases hx
          have ea := Tree.fieldIs_inj hf g
          have hi := (List.getElem?_eq_some_iff.mp hx).1
          have hcell : ∀ (o : Nat) (s : Str), o + 16 ≤ S → BstrF N M a o (.part k') s →
              BstrF (N.add M.blocks.size (.par k')) (wr M1 (N.ent k') (40 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0)))
                M.blocks.size o (.part k') s := fun o s ho ⟨d, k1, k2, k3, k4⟩ => by
            have h8 : CVal.size Ptr = 8 := rfl
            have h8' : CVal.size U64 = 8 := rfl
            have hd := (Tree.wr_other M1 ((40 : Nat) : Int) (CVal.encode (Ptr.obj M.blocks.size 0)) (ne_of_role k3 hr (by simp))).trans
              (R.other hq k3 (by simp) (T.heap.lt k3))
            exact ⟨d, Tree.fieldIs_wr_apart (R.held a _ o _ ea (by omega) k1) (.inl (Ne.symm hne)),
              Tree.fieldIs_wr_apart (R.held a _ (o + 8) _ ea (by omega) k2) (.inl (Ne.symm hne)), hrole _ _ k3, region_at_block hd k4⟩
          exact ⟨hcell _ _ (by omega) (gc i x hx).1, hcell _ _ (by omega) (gc i x hx).2⟩
        case num =>
          obtain ⟨n, g1, g2⟩ := hE.num
          exact ⟨n, hf1 48 _ g1 (by decide), g2⟩
        case title => exact hstr _ _ _ hE.title (by simp) (by simp) (by decide)
        case original => exact hf1 64 _ hE.original (by decide)
        case bits =>
          obtain ⟨n, g1, g2⟩ := hE.bits
          exact ⟨n, hf1 68 _ g1 (by decide), g2⟩
        case reserved => exact hf1 72 _ hE.reserved (by decide)
        case stream => exact hf1 76 _ hE.stream (by decide)
      · obtain ⟨blk0, g1, -, g3⟩ := wr_inv hb
        rw [g3]
        exact hpar blk0 (hb1.symm.trans g1)
    · exact .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp [ek], rfl⟩
end


/-! ## The calls of `MP_TARRAY_GROW` -/

section
variable {N : Names} {M M1 : Mem} {w : Playlists} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {b n : Nat} {q : Ptr}

/-- The array `q` of the block `b`, with `n` elements of `E` bytes: NULL, or
an allocation under `b` with nothing under it. -/
def ArrIn (M : Mem) (b E n : Nat) (q : Ptr) : Prop :=
  (q = .null ∧ n = 0) ∨ ∃ a, q = .obj a 0 ∧ Own M a ∧ (blockOf M a).parent = some b ∧ E * n ≤ (blockOf M a).data.size ∧
    ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true → blk.parent ≠ some a

/-- The size of the array asked, and the array moved where the place `n` is
not in it. -/
theorem grow_calls_at (ho : Own M b) {es : U64} {E n0 : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 32) (ha : ArrIn M b E n0 q)
    (hn : n < allocBound) (hsm : 2 * E * (n + 1) < Mem.allocLimit) {x : U64} (hx : x.toNat = n) : ∃ sz d : U64, (Talloc.ta_get_size q).run M = .ok (sz, M) ∧
      UInt.div sz es = .ok d ∧
      (¬ x ≥ d → ∃ a, q = .obj a 0 ∧ E * (n + 1) ≤ (blockOf M a).data.size) ∧
      (x ≥ d → ∃ (k size : U64) (M1 : Mem), (Talloc.ta_calc_prealloc_elems x).run M = .ok (k, M) ∧
        (Talloc.ta_calc_array_size es k).run M = .ok (size, M) ∧
        (Talloc.ta_xrealloc_size (.obj b 0) q size).run M = .ok (.obj M.blocks.size 0, M1) ∧
        (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
        Regrown M b q (2 * E * (n + 1)) M1) := by
  unfold allocBound at hn
  have hxn : x = UInt.ofNat 64 n := by
    have : x.bv = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat]; exact hx.trans (Nat.mod_eq_of_lt (by omega)).symm)
    cases x; exact congrArg UInt.mk this
  have hdiv : ∀ sz : U64, UInt.div sz es = .ok (UInt.ofNat 64 (sz.toNat / E)) := fun sz => by
    unfold UInt.div
    rw [hes]
    rcases hE with rfl | rfl <;> rfl
  have hge : ∀ sz : Nat, x ≥ UInt.ofNat 64 ((UInt.ofNat 64 sz : U64).toNat / E) ↔ sz % 2 ^ 64 / E ≤ n := fun sz => by
    show UInt.toNat _ ≤ UInt.toNat _ ↔ _
    rw [hx, Equiv.Tree.toNat_ofNat64, Equiv.Tree.toNat_ofNat64, Nat.mod_eq_of_lt (a := sz % 2 ^ 64 / E)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hsize : ∃ size : U64, size.toNat = 2 * E * (n + 1) ∧
      (Talloc.ta_calc_array_size es ((UInt.ofNat 64 n + 1) * 2)).run M = .ok (size, M) := by
    refine ⟨es * ((UInt.ofNat 64 n + 1) * 2), ?_, ?_⟩
    · have h2 := Equiv.Tree.prealloc_size n (by omega)
      rw [show (es * ((UInt.ofNat 64 n + 1) * 2)).toNat = (es.toNat * ((UInt.ofNat 64 n + 1) * 2 : U64).toNat) % 2 ^ 64 from
        BitVec.toNat_mul _ _, hes, h2]
      rcases hE with rfl | rfl <;> omega
    · unfold Talloc.ta_calc_array_size
      simp only [hes, Equiv.Tree.prealloc_size n (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by rcases hE with rfl | rfl <;> omega)]
      rfl
  obtain ⟨size, hs1, hs2⟩ := hsize
  have hgrow : (∀ a, q = .obj a 0 → (blockOf M a).data.size ≠ 2 * E * (n + 1)) →
      ∃ (k size : U64) (M1 : Mem), (Talloc.ta_calc_prealloc_elems x).run M = .ok (k, M) ∧
        (Talloc.ta_calc_array_size es k).run M = .ok (size, M) ∧
        (Talloc.ta_xrealloc_size (.obj b 0) q size).run M = .ok (.obj M.blocks.size 0, M1) ∧
        (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
        Regrown M b q (2 * E * (n + 1)) M1 := fun hne => by
    obtain ⟨M1, g1, g2⟩ := realloc_run (S := 2 * E * (n + 1)) ho (q := q) (by
      rcases ha with ⟨h, -⟩ | ⟨a, h1, h2, h3, -, h4⟩
      · exact .inl h
      · exact .inr ⟨a, h1, h2, h3, h4⟩) hs1 (by rcases hE with rfl | rfl <;> omega)
      hsm hne
    obtain ⟨B, hB, hl, hg, -⟩ := g2.new
    exact ⟨_, size, M1, by rw [hxn]; exact Equiv.Tree.run_prealloc n (by omega) M, hs2, g1,
      fun loc => run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hB, hl, hg.1⟩) loc, g2⟩
  rcases ha with ⟨rfl, rfl⟩ | ⟨a, rfl, hown, hpar, hsz, hkids⟩
  · refine ⟨0, _, rfl, hdiv _, fun h => absurd ?_ h, fun _ => hgrow fun a h => by cases h⟩
    exact (hge 0).mpr (by simp)
  · obtain ⟨blk, hb, hl, hk, -⟩ := id hown
    refine ⟨_, _, run_ta_get_size_obj hb hl hk, hdiv _, fun h => ⟨a, rfl, ?_⟩, fun h => hgrow fun a' e => ?_⟩
    · rw [hge] at h
      rw [blockOf_eq hb]
      rcases hE with rfl | rfl <;> omega
    · cases e
      rw [hge] at h
      rw [blockOf_eq hb]
      intro e
      rw [e] at h
      rcases hE with rfl | rfl <;> omega

/-- The same for one more element. -/
theorem grow_calls (ho : Own M b) {es : U64} {E : Nat} (hes : es.toNat = E) (hE : E = 8 ∨ E = 32) (ha : ArrIn M b E n q)
    (hn : n < allocBound) (hsm : 2 * E * (n + 1) < Mem.allocLimit) {x : U64} (hx : x.toNat = n) : ∃ sz d : U64, (Talloc.ta_get_size q).run M = .ok (sz, M) ∧
      UInt.div sz es = .ok d ∧
      (¬ x ≥ d → ∃ a, q = .obj a 0 ∧ E * (n + 1) ≤ (blockOf M a).data.size) ∧
      (x ≥ d → ∃ (k size : U64) (M1 : Mem), (Talloc.ta_calc_prealloc_elems x).run M = .ok (k, M) ∧
        (Talloc.ta_calc_array_size es k).run M = .ok (size, M) ∧
        (Talloc.ta_xrealloc_size (.obj b 0) q size).run M = .ok (.obj M.blocks.size 0, M1) ∧
        (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M1 = .ok (.obj M.blocks.size 0, M1)) ∧
        Regrown M b q (2 * E * (n + 1)) M1) :=
  grow_calls_at ho hes hE ha hn hsm hx

/-- A count as the index that C makes of it. -/
theorem toU_len {n : I32} {k : Nat} (h : n.toInt = k) (hk : k < 2 ^ 31) : (SInt.toU 64 n).toNat = k := by
  unfold SInt.toU
  rw [h]
  show (BitVec.ofInt 64 (k : Int)).toNat = k
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

/-- The place `i` of an array. -/
theorem Alive.slot {a E i : Nat} (h : Alive M a) (hr : E * i ≤ (blockOf M a).data.size) {x : Int} (hx : x = i) :
    (Ptr.add (.obj a 0) E x).run M = .ok (.obj a ((E * i : Nat) : Int), M) := by
  obtain ⟨blk, hb, hl⟩ := h
  rw [blockOf_eq hb] at hr
  subst hx
  rw [run_add hb hl (by rw [Int.zero_add]; positivity) (by rw [Int.zero_add, mul_comm]; exact_mod_cast hr)]
  congr 3
  push_cast
  rw [Int.zero_add, mul_comm]

theorem EntAt.par_alive {k a : Nat} {e : Entry} (h : EntAt N M k e) (hf : FieldIs M (.obj (N.ent k) 0) (40 : Nat) Ptr (.obj a 0)) :
    Alive M a := by
  rcases h.params with ⟨g, -⟩ | ⟨a', g, g1, g2, -⟩
  · cases Tree.fieldIs_inj hf g
  · cases Tree.fieldIs_inj hf g; exact g2

/-- The parameters of an entry, as an array. -/
theorem EntAt.arr {k : Nat} {e : Entry} (h : EntAt N M k e) (hh : Heap N M) :
    ∃ q, FieldIs M (.obj (N.ent k) 0) (40 : Nat) Ptr q ∧ ArrIn M (N.ent k) 32 e.params.val.length q := by
  rcases h.params with ⟨g, g0⟩ | ⟨a, g, ga, gal, gsz, -⟩
  · exact ⟨_, g, .inl ⟨rfl, by rw [g0]; rfl⟩⟩
  · refine ⟨_, g, .inr ⟨a, rfl, hh.own ga gal, ?_, gsz, fun i blk h1 h2 h3 => hh.kids i blk a _ h1 h2 h3 ga⟩⟩
    obtain ⟨blk, hb, hl⟩ := gal
    rw [blockOf_eq hb]
    exact hh.up a blk _ ga hb hl

/-- The entries of a list, as an array. -/
theorem LstAt.arr {H : Nat → Prop} {j : Nat} {l : Lst} (h : LstAt N H M j l) (hh : Heap N M) :
    ∃ q, FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr q ∧ ArrIn M (N.lst j) 8 l.entries.val.length q := by
  rcases h.entries with ⟨g, g0⟩ | ⟨a, g, ga, gal, gsz, -⟩
  · exact ⟨_, g, .inl ⟨rfl, by rw [g0]; rfl⟩⟩
  · refine ⟨_, g, .inr ⟨a, rfl, hh.own ga gal, ?_, gsz, fun i blk h1 h2 h3 => hh.kids i blk a _ h1 h2 h3 ga⟩⟩
    obtain ⟨blk, hb, hl⟩ := gal
    rw [blockOf_eq hb]
    exact hh.up a blk _ ga hb hl

theorem field_shift {α : Type} [CVal α] {o c : Nat} {v : α} (h : FieldIs M (.obj b (o : Int)) (c : Int) α v) :
    FieldIs M (.obj b 0) ((o + c : Nat) : Int) α v := by
  obtain ⟨blk, h1, h2, h3, h4, h5, h6⟩ := Tree.fieldIs_blk.mp h
  have e : (0 : Int) + ((o + c : Nat) : Int) = (o : Int) + c := by push_cast; omega
  exact Tree.fieldIs_blk.mpr ⟨blk, h1, h2, by rw [e]; exact h3, by rw [e]; exact h4, by rw [e]; exact h5, by rw [e]; exact h6⟩

/-- One more parameter: its 32 bytes written past the last one, and the
number of them. -/
theorem Table.push_par (T : Table N P H M w) {k : Usize} {e e' : Entry} (hk : w.entries.val[k.val]? = some (some e)) {a L : Nat}
    (hf : FieldIs M (.obj (N.ent k.val) 0) (40 : Nat) Ptr (.obj a 0)) (hroom : 32 * (e.params.val.length + 1) ≤ (blockOf M a).data.size)
    {x : Param} (he : e' = { e with params := e'.params }) (hp : e'.params.val = e.params.val ++ [x])
    (hL : Loc M L 32) (hr : N.role L = none) (h1 : BstrF N M L 0 (.part k.val) x.name) (h2 : BstrF N M L 16 (.part k.val) x.value)
    {n' : I32} (hn : n'.toInt = e'.params.val.length) :
    (Mem.storeAgg (.obj a ((32 * e.params.val.length : Nat) : Int)) ⟨bytesAt M L 0 32⟩ 8).run M =
      .ok ((), wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) ∧
    (∀ (α : Type) [CVal α] (o : Nat) (v : α), FieldIs M (.obj (N.ent k.val) 0) (o : Int) α v →
      FieldIs (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (.obj (N.ent k.val) 0) (o : Int) α v) ∧
    (Mem.store (.obj (N.ent k.val) ((48 : Nat) : Int)) n').run (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) =
      .ok ((), wr (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (N.ent k.val) (48 : Nat) (CVal.encode n')) ∧
    Mid [] (fun r => r = .ent k.val ∨ r = .par k.val) N M N
      (wr (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (N.ent k.val) (48 : Nat) (CVal.encode n')) ∧
    Table N P H (wr (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (N.ent k.val) (48 : Nat) (CVal.encode n'))
      (setE w k (some e')) := by
  obtain ⟨hrk, hE, hpar, hpl⟩ := T.ent _ _ hk
  have hpa : ∃ r, N.role a = some (.par k.val) ∧ Alive M a ∧ r = e.params.val ∧ ∀ (i : Nat) (x : Param), r[i]? = some x →
      BstrF N M a (32 * i) (.part k.val) x.name ∧ BstrF N M a (32 * i + 16) (.part k.val) x.value := by
    rcases hE.params with ⟨g, -⟩ | ⟨a', g, ga, gal, -, gc⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact ⟨_, ga, gal, rfl, gc⟩
  obtain ⟨_, ga, gal, rfl, gc⟩ := hpa
  have hown := T.heap.own ga gal
  have hLa : L ≠ a := fun e => by rw [e, ga] at hr; cases hr
  have hacc : AccessOk M a ((32 * e.params.val.length : Nat) : Int) 32 8 true :=
    hown.access (by omega) (.inr ⟨by omega, by decide⟩) true
  have hsrc := hL.access (o := 0) (k := 32) (al := 1) (by omega) (.inl (by omega)) false
  have hsize : (bytesAt M L 0 32).size = 32 := size_bytesAt hsrc
  have hrun : (Mem.storeAgg (.obj a ((32 * e.params.val.length : Nat) : Int)) ⟨bytesAt M L 0 32⟩ 8).run M =
      .ok ((), wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) := by
    unfold Mem.storeAgg
    rw [s_storeBytes (by rw [hsize]; exact hacc)]
    show _ = Except.ok ((), wr M a _ _)
    unfold wr
    rw [ite_eq_left (by omega)]
  have hea : N.ent k.val ≠ a := ne_of_role hrk ga (by simp)
  have hT1 : Table N P H (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) w := by
    refine T.upd (fun r => r = .par k.val) (T.heap.wr _ _ _) T.within (fun _ _ h => h) (fun _ _ => rfl) rfl
      (fun i r hi hx _ => wr_same ga _ _ i r hi hx) (fun i hi => .of_eq (wr_same ga _ _ i _ hi (by simp))) (Nat.le_refl _) rfl
      (fun k' oe h => ?_) fun j ol h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp, rfl⟩
    by_cases ek : k' = k.val
    · subst ek
      rw [hk] at h
      cases h
      refine .inr ⟨hrk, hE.keep_par ⟨fun _ _ h _ => h, fun i r hi hr => .of_eq (wr_same ga _ _ i r hi (by
        rcases hr with rfl | rfl | rfl <;> simp))⟩ T.heap hrk rfl rfl (fun a' hp => ?_), fun blk hb => ?_, hpl⟩
      · obtain ⟨p1, p2, p3, p4⟩ := hp
        refine ⟨p1, (wr_alive ..).mpr p2, by rw [wr_size_block _ _ _ _ _ p2.lt]; exact p3, fun i x hx => ?_⟩
        have hi := (List.getElem?_eq_some_iff.mp hx).1
        have hone : ∀ (o : Nat) (s : Str), o + 16 ≤ 32 * e.params.val.length → BstrF N M a' o (.part k.val) s →
            BstrF N (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) a' o (.part k.val) s :=
          fun o s ho ⟨d, k1, k2, k3, k4⟩ => by
            have h8 : CVal.size Ptr = 8 := rfl
            have h8' : CVal.size U64 = 8 := rfl
            exact ⟨d, Tree.fieldIs_wr_apart k1 (.inr (.inl (by omega))), Tree.fieldIs_wr_apart k2 (.inr (.inl (by omega))), k3,
              region_at_block (wr_same ga _ _ d _ k3 (by simp)) k4⟩
        exact ⟨hone _ _ (by omega) (p4 i x hx).1, hone _ _ (by omega) (p4 i x hx).2⟩
      · obtain ⟨blk0, g1, -, g3⟩ := wr_inv hb
        rw [g3]
        exact hpar blk0 g1
    · exact .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp [ek], rfl⟩
  have hE1 := hT1.entry hk
  have ho1 : Own (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (N.ent k.val) := hE1.own hT1.heap hrk
  have hroom1 := hE1.room
  have hs := (plain_i32 n').size
  have hlen : e'.params.val.length = e.params.val.length + 1 := by rw [hp, List.length_append, List.length_singleton]
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  have hpar1 : ∃ q : Ptr, q = .obj a 0 ∧ ParAt N (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) k.val a e.params.val := by
    have hf1 := Tree.fieldIs_local (wr_same (M := M) ga ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32) _ _ hrk (by simp)) hf
    rcases hE1.params with ⟨g, -⟩ | ⟨a', g, hp⟩
    · cases Tree.fieldIs_inj hf1 g
    · cases Tree.fieldIs_inj hf1 g; exact ⟨_, rfl, hp⟩
  have hlast : ∀ (i : Nat) (y : Param), ¬ i < e.params.val.length → (e.params.val ++ [x])[i]? = some y →
      i = e.params.val.length ∧ y = x := fun i y hi hy => by
    have hi' := (List.getElem?_eq_some_iff.mp hy).1
    rw [List.length_append, List.length_singleton] at hi'
    obtain rfl : i = e.params.val.length := by omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hy
    cases hy
    exact ⟨rfl, rfl⟩
  have hcopy : ∀ (o : Nat) (s : Str), o + 16 ≤ 32 → o % 8 = 0 → BstrF N M L o (.part k.val) s →
      BstrF N (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) a (32 * e.params.val.length + o) (.part k.val) s :=
    fun o s ho h8 ⟨d, k1, k2, k3, k4⟩ => by
      have hc : ∀ (α : Type) [CVal α] (c : Nat) (v : α), FieldIs M (.obj L 0) (c : Int) α v → c + CVal.size α ≤ 32 →
          CVal.align α ≤ 1 ∨ (8 % CVal.align α = 0 ∧ c % CVal.align α = 0) →
          FieldIs (wr M a ((32 * e.params.val.length : Nat) : Int) (bytesAt M L 0 32)) (.obj a 0)
            ((32 * e.params.val.length + c : Nat) : Int) α v := fun α _ c v hv hc hal => by
        have := Tree.fieldIs_wr_copy hv hacc hsrc (by omega) (by omega) (hal.imp_right fun h => ⟨by decide, h⟩)
        exact field_shift this
      refine ⟨d, hc _ _ _ k1 (by simp only [CVal.size]; omega) (.inr ⟨by decide, by simp only [CVal.align]; omega⟩), ?_, k3,
        region_at_block (wr_same ga _ _ d _ k3 (by simp)) k4⟩
      rw [Nat.add_assoc]
      exact hc _ (o + 8) _ k2 (by simp only [CVal.size]; omega) (.inr ⟨by decide, by simp only [CVal.align]; omega⟩)
  refine ⟨hrun, fun α _ o v h => Tree.fieldIs_local (wr_same ga _ _ _ _ hrk (by simp)) h,
    store_field ho1 (Nat.le_trans (by decide) hroom1) (.inr (by decide)) (plain_i32 n'), (mid_wr ga _ _ (.inr rfl)).trans (mid_wr hrk _ _ (.inl rfl)) (fun i r h => T.heap.lt h) fun _ _ _ _ h => h, ?_⟩
  refine hT1.wr_ent hk ?_ (by rw [he]; exact hpl)
  rw [he]
  have hnew := field_wr ho1 (k := 48) (Nat.le_trans (by decide) hroom1) (.inr (by decide)) (plain_i32 n')
  ent_rest hE1 hrk hs
  case num => exact ⟨n', hnew, hn⟩
  case params =>
    refine .inr ⟨a, field_apart hs (Tree.fieldIs_local (wr_same ga _ _ _ _ hrk (by simp)) hf) (by decide), ga,
      (wr_alive ..).mpr ((wr_alive ..).mpr gal), ?_, fun i y hy => ?_⟩
    · rw [wr_size_block _ _ _ _ _ (by rw [wr_size]; exact gal.lt), wr_size_block _ _ _ _ _ gal.lt, hlen]
      exact hroom
    · have hroles : ∀ r : Role, r = .par k.val ∨ r = .part k.val → N.role (N.ent k.val) ≠ some r := fun r hr => by
        rw [hrk]; rcases hr with rfl | rfl <;> simp
      refine ⟨BstrF.apart ?_ (Ne.symm hea) (hroles _ (.inr rfl)), BstrF.apart ?_ (Ne.symm hea) (hroles _ (.inr rfl))⟩ <;>
        rw [hp] at hy <;> by_cases hi : i < e.params.val.length
      · rw [List.getElem?_append_left hi] at hy
        obtain ⟨_, -, -, -, -, g⟩ := hpar1
        exact (g i y hy).1
      · obtain ⟨rfl, rfl⟩ := hlast i y hi hy
        exact hcopy 0 _ (by omega) (by omega) h1
      · rw [List.getElem?_append_left hi] at hy
        obtain ⟨_, -, -, -, -, g⟩ := hpar1
        exact (g i y hy).2
      · obtain ⟨rfl, rfl⟩ := hlast i y hi hy
        exact hcopy 16 _ (by omega) (by omega) h2
end

end Equiv.Playlist
