import CommonEquiv.Tags
import Equiv.SimNames

/-!
# A place taken out of an array of a map

`MP_TARRAY_REMOVE_AT` on `keys` or `values` of a `struct mp_tags`: the
pointers after the place move one down (`Owns.remove`), and the map's
strings keep their blocks. A block's part in the map names its place, so
the blocks after the place are parts of the place before (`shift`).
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonTags

/-- The part a block is once place `i` of the array `s` is gone. -/
def shift (s : Bool) (i : Nat) : Role → Role
  | .str s' k => if s' = s ∧ i < k then .str s' (k - 1) else .str s' k
  | r => r

theorem shift_root {s : Bool} {i : Nat} {r : Role} : shift s i r = .root ↔ r = .root := by
  cases r <;> simp only [shift] <;> first | exact Iff.rfl | (split <;> simp)

theorem shift_arr {s s' : Bool} {i : Nat} {r : Role} : shift s i r = .arr s' ↔ r = .arr s' := by
  cases r <;> simp only [shift] <;> first | exact Iff.rfl | (split <;> simp)

/-- The array of `L` pointers in block `b` once those after place `i` moved one down. -/
def down (M : Mem) (b i L : Nat) : Mem :=
  wr M b ((8 * i : Nat) : Int) (bytesAt M b ((8 * i + 8 : Nat) : Int) (8 * (L - i - 1)))

theorem down_block {M : Mem} {b i L : Nat} {blk : Block} (hb : M.blocks[b]? = some blk) :
    (down M b i L).blocks[b]? = some
      { blk with data := write blk.data (8 * i) (bytesAt M b ((8 * i + 8 : Nat) : Int) (8 * (L - i - 1))) } := by
  unfold down
  rw [wr_getElem?, if_pos ⟨by omega, rfl⟩, hb]
  rfl

/-- A pointer that `memmove` moved down. -/
theorem fieldIs_moved {M : Mem} {b i j L : Nat} {v : Ptr} (h : Own M b) (hL : 8 * L ≤ (blockOf M b).data.size)
    (hij : i ≤ j) (hj : j + 1 < L) (hf : FieldIs M (.obj b 0) ((8 * (j + 1) : Nat) : Int) Ptr v) :
    FieldIs (down M b i L) (.obj b 0) ((8 * j : Nat) : Int) Ptr v := by
  obtain ⟨blk, hb, hl, h0, h1, h2, h3⟩ := Tree.fieldIs_blk.mp hf
  have hsz : CVal.size Ptr = 8 := rfl
  have hal : CVal.align Ptr = 8 := rfl
  rw [blockOf_eq hb] at hL
  have hbs : (bytesAt M b ((8 * i + 8 : Nat) : Int) (8 * (L - i - 1))).size = 8 * (L - i - 1) := by
    simp only [bytesAt, blockOf_eq hb, Array.size_extract]
    omega
  refine Tree.fieldIs_blk.mpr ⟨_, down_block hb, hl, by omega, ?_, ?_, ?_⟩
  · show _ ≤ ((write blk.data _ _).size : Int)
    rw [Loop.size_write, hsz]
    omega
  · rw [hal] at h2 ⊢
    rcases h2 with h2 | ⟨-, h2⟩
    · omega
    · exact .inr ⟨by omega, h2⟩
  · rw [← h3]
    congr 1
    show (write blk.data _ _).extract _ _ = _
    rw [hsz]
    have e1 : ((0 : Int) + ((8 * j : Nat) : Int)).toNat = 8 * j := by omega
    have e2 : ((0 : Int) + ((8 * (j + 1) : Nat) : Int)).toNat = 8 * (j + 1) := by omega
    rw [e1, e2, extract_write_in _ _ _ _ _ (by omega) (by omega) (by omega),
      extract_bytesAt _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    simp only [bytesAt, blockOf_eq hb]
    congr 1 <;> omega

section
variable {m M : Mem} {ρ₀ : Nat → Option Role} {E : List Nat} {n t : Nat} {q : I32} {s : Bool} {i : Nat}
  {xs : Bool → List (Option Str)}

theorem Owns.remove (h : Owns m ρ₀ E n t q xs M) (hi : i < (xs s).length) :
    ∃ b M', FieldIs M (.obj t 0) (off s) Ptr (.obj b 0) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Ptr.add (.obj b ((8 * i : Nat) : Int)) 8 1).run M = .ok (.obj b ((8 * i + 8 : Nat) : Int), M) ∧
      (∀ k : U64, k.toNat = 8 * ((xs s).length - i - 1) →
        (Libc.memmove (.obj b ((8 * i : Nat) : Int)) (.obj b ((8 * i + 8 : Nat) : Int)) k).run M =
          .ok (.obj b ((8 * i : Nat) : Int), M')) ∧
      Owns m ρ₀ E n t q (Equiv.Tags.put xs s ((xs s).eraseIdx i)) M' ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases h7.arr s with ⟨e0, -⟩ | ⟨b, ⟨hb, hb1⟩, hf, hr, hall⟩
  · rw [e0] at hi; simp at hi
  have hown := h7.own b _ hb
  have hbt : b ≠ t := fun e => by rw [e, h7.root] at hb; cases hb
  obtain ⟨blk, hbb, hl, -⟩ := id hown
  have hr' := hr
  rw [blockOf_eq hbb] at hr
  have hget : ∀ j, j ≠ b → (down M b i (xs s).length).blocks[j]? = M.blocks[j]? :=
    fun j hj => Tree.wr_other M _ _ hj
  have hblk : (blockOf (down M b i (xs s).length) b).data.size = blk.data.size := by
    rw [blockOf_eq (down_block hbb)]
    exact Loop.size_write _ _ _
  have hinv : ∀ {j : Nat} {r : Role}, (ρ j).map (shift s i) = some r → ∃ r0, ρ j = some r0 ∧ shift s i r0 = r :=
    fun h => Option.map_eq_some_iff.mp h
  have hnone : ∀ j, (ρ j).map (shift s i) = none ↔ ρ j = none := fun j => Option.map_eq_none_iff
  refine ⟨b, down M b i (xs s).length, hf, ?_, ?_, fun k hk => ?_, ⟨fun j => (ρ j).map (shift s i), by unfold down; rw [wr_size]; exact h1,
    fun j hj h0 => ?_, fun j hj hne => h3 j hj fun e => hne ((hnone j).mpr e), fun j hj => (hnone _).mpr (h4 j hj),
    fun j blk' hj hb' hl' => ?_, parentsIn_iff.mpr fun j blk' p hj hl' hp => ?_, ?_, fun blk' blk0 g1 g2 =>
      h8 blk' blk0 ((hget t (Ne.symm hbt)).symm.trans g1) g2⟩, fun j hj => hget _ fun e => ?_⟩
  · rw [run_add hbb hl (by omega) (by omega)]
    congr 3
    push_cast
    omega
  · rw [run_add hbb hl (by omega) (by omega)]
    rfl
  · have a1 := hown.access (k := 8 * i) (n := 8 * ((xs s).length - i - 1)) (al := 1) (by omega)
      (.inl (Nat.le_refl _)) true
    have a2 := hown.access (k := 8 * i + 8) (n := 8 * ((xs s).length - i - 1)) (al := 1) (by omega)
      (.inl (Nat.le_refl _)) false
    rw [s_memmove' (by rw [hk]; exact a1) (by rw [hk]; exact a2), hk]
    unfold down wr
    rw [if_pos (by omega)]
  · refine (hget j fun e => ?_).trans (h2 j hj h0)
    subst e
    exact h3 j hj (by rw [hb]; simp) h0
  · obtain ⟨blk0, g1, g2, -⟩ := wr_inv hb'
    rcases h5 j blk0 hj g1 (g2 ▸ hl') with e | e
    · exact .inl fun e' => e ((hnone j).mp e')
    · exact .inr e
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hj
    unfold down
    rw [wr_size]
    exact parentsIn_iff.mp h6 j blk0 p g1 (g2 ▸ hl') (g3 ▸ hp)
  · refine ⟨fun j r hj => ?_, fun j blk' p r g1 g2 g3 g4 => ?_, by beta_reduce; rw [h7.root]; rfl,
      by rw [blockOf_local (hget t (Ne.symm hbt))]; exact h7.room, Tree.fieldIs_local (hget t (Ne.symm hbt)) h7.num,
      fun s' => ?_, fun j blk' r g1 g2 g3 => ?_⟩
    · obtain ⟨r0, e, -⟩ := hinv hj
      exact (h7.own j r0 e).wr _ _ _
    · obtain ⟨blk0, k1, k2, k3⟩ := wr_inv g1
      obtain ⟨r0, e, rfl⟩ := hinv g4
      rw [h7.kids j blk0 p r0 k1 (k2 ▸ g2) (k3 ▸ g3) e]
      rfl
    · by_cases e : s' = s
      · subst e
        rw [put_same]
        refine .inr ⟨b, ⟨by beta_reduce; rw [hb]; rfl, fun j hj => ?_⟩, Tree.fieldIs_local (hget t (Ne.symm hbt)) hf, ?_,
          fun j x hj => ?_⟩
        · obtain ⟨r0, e, e'⟩ := hinv hj
          exact hb1 j (e.trans (congrArg some (shift_arr.mp e')))
        · rw [hblk, List.length_eraseIdx_of_lt hi]
          omega
        · rw [List.getElem?_eraseIdx] at hj
          have hbc : ∀ {c k}, ρ c = some (.str s' k) → c ≠ b := fun hc e => by rw [e, hb] at hc; cases hc
          split at hj
          · rename_i hji
            obtain ⟨c, k1, k2, k3⟩ := hall j x hj
            refine ⟨c, ?_, Tree.fieldIs_wr_apart k2 (.inr (.inl ?_)), region_at_block (hget c (hbc k1)) k3⟩
            · beta_reduce
              rw [k1]
              simp only [Option.map_some, shift]
              rw [if_neg (by omega)]
            · have hsz : CVal.size Ptr = 8 := rfl
              rw [hsz]
              omega
          · rename_i hji
            obtain ⟨c, k1, k2, k3⟩ := hall (j + 1) x hj
            have hlt := (List.getElem?_eq_some_iff.mp hj).1
            refine ⟨c, ?_, fieldIs_moved hown hr' (by omega) hlt k2, region_at_block (hget c (hbc k1)) k3⟩
            beta_reduce
            rw [k1]
            simp only [Option.map_some, shift]
            rw [if_pos ⟨trivial, by omega⟩]
            rfl
      · rw [put_other _ e]
        refine (h7.arr s').keep (fun p hp => Tree.fieldIs_local (hget t (Ne.symm hbt)) hp) (fun j r hj hr => ?_)
          fun j hj => ?_
        · have hjb : j ≠ b := fun e' => by
            rw [e', hb] at hj
            cases hj
            rcases hr with hr | ⟨k, hr⟩ <;> cases hr
            exact e rfl
          refine ⟨hget j hjb, ?_⟩
          beta_reduce
          rw [hj]
          rcases hr with rfl | ⟨k, rfl⟩
          · rfl
          · simp only [Option.map_some, shift]
            rw [if_neg (fun h => e h.1)]
        · obtain ⟨r0, e1, e'⟩ := hinv hj
          exact e1.trans (congrArg some (shift_arr.mp e'))
    · obtain ⟨blk0, k1, -, k3⟩ := wr_inv g3
      obtain ⟨r0, e, -⟩ := hinv g1
      exact k3.trans (h7.up j blk0 r0 e g2 k1)
  · have := h4 j hj
    rw [e, hb] at this
    cases this

/-! ## The steps of the C side -/

variable {xs' : Bool → List (Option Str)} {fr : List Slot} {x : Str}

/-- A string of the map freed. -/
theorem free_elem (hS : St (Owns m ρ₀ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hi : (xs s)[i]? = some (some x)) : ∃ b c M',
      (Mem.load Ptr (.obj t (off s))).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj b ((8 * i : Nat) : Int))).run M = .ok (.obj c 0, M) ∧
      (Talloc.ta_free (.obj c 0)).run M = .ok ((), M') ∧
      St (Owns m ρ₀ E n t q (Equiv.Tags.put xs s ((xs s).set i none))) m.blocks.size fr M' := by
  obtain ⟨b, c, M', h1, h2, h3, h4, h5⟩ := hS.world.free hi
  obtain ⟨b', k1, k2, -⟩ := hS.world.slot (List.getElem?_eq_some_iff.mp hi).1
  have e1 := (Tree.FieldIs.runs h1).2
  have e2 := (Tree.FieldIs.runs k1).2
  rw [e1] at e2
  cases e2
  have e3 := (Tree.FieldIs.runs h2).2
  rw [Int.zero_add] at e1 e3
  exact ⟨b, c, M', e1, k2, e3, h3, hS.owned hn h4 h5⟩

/-- A place taken out of an array. -/
theorem remove_elem (hS : St (Owns m ρ₀ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hi : i < (xs s).length) : ∃ b M', (Mem.load Ptr (.obj t (off s))).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Ptr.add (.obj b ((8 * i : Nat) : Int)) 8 1).run M = .ok (.obj b ((8 * i + 8 : Nat) : Int), M) ∧
      (∀ k : U64, k.toNat = 8 * ((xs s).length - i - 1) →
        (Libc.memmove (.obj b ((8 * i : Nat) : Int)) (.obj b ((8 * i + 8 : Nat) : Int)) k).run M =
          .ok (.obj b ((8 * i : Nat) : Int), M')) ∧
      St (Owns m ρ₀ E n t q (Equiv.Tags.put xs s ((xs s).eraseIdx i))) m.blocks.size fr M' := by
  obtain ⟨b, M', h1, h2, h3, h4, h5, h6⟩ := Owns.remove hS.world hi
  have e1 := (Tree.FieldIs.runs h1).2
  rw [Int.zero_add] at e1
  exact ⟨b, M', e1, h2, h3, h4, hS.owned hn h5 h6⟩
end

/-- Both strings freed and both places taken out. -/
theorem erase_pair {ks vs : List Str} {i : Nat} :
    Equiv.Tags.put (Equiv.Tags.put (Equiv.Tags.put (Equiv.Tags.put (lists ks vs) false ((lists ks vs false).set i none)) true
      ((lists ks vs true).set i none)) false (((lists ks vs false).set i none).eraseIdx i)) true
      (((lists ks vs true).set i none).eraseIdx i) = lists (ks.eraseIdx i) (vs.eraseIdx i) := by
  funext s
  cases s <;> simp [Equiv.Tags.put, lists, List.eraseIdx_set_eq, List.eraseIdx_map]

section
variable {ks : List Str} {n0 : I32} {n : Nat}

theorem place_u64 (hn : n0.toInt = n) : (SInt.toU 64 n0).toNat = n := by
  have h1 : n0.toInt < 2 ^ 31 := by
    have := BitVec.toInt_lt (x := n0.bv)
    simpa [SInt.toInt] using this
  simp only [SInt.toU, UInt.ofInt, UInt.toNat, BitVec.toNat_ofInt, hn] at h1 ⊢
  omega

theorem count_u64 (h : ks.length < allocBound) : (SInt.toU 64 (count ks)).toNat = ks.length :=
  place_u64 (count_int h)

/-- The assertion before a place is taken out. -/
theorem place_lt (hn : n0.toInt = n) (hi : n < ks.length) (h : ks.length < allocBound) :
    (decide (SInt.toU 64 n0 < SInt.toU 64 (count ks))) = true := by
  rw [decide_eq_true_iff]
  show (SInt.toU 64 n0).toNat < (SInt.toU 64 (count ks)).toNat
  rw [place_u64 hn, count_u64 h]
  exact hi

theorem place_int (hn : n0.toInt = n) : UInt.toInt (SInt.toU 64 n0) = (n : Int) :=
  congrArg Nat.cast (place_u64 hn)

/-- The bytes `memmove` moves. -/
theorem moved_size (hn : n0.toInt = n) (hi : n < ks.length) (h : ks.length < allocBound) :
    (((SInt.toU 64 (count ks) - SInt.toU 64 n0) - SInt.toU 64 (1 : I32)) * (8 : U64)).toNat =
      8 * (ks.length - n - 1) := by
  have e1 := count_u64 h
  have e2 := place_u64 hn
  have e3 : (SInt.toU 64 (1 : I32)).toNat = 1 := rfl
  have e4 : (8 : U64).toNat = 8 := rfl
  unfold allocBound at h
  show ((_ - _ - _ : BitVec 64) * _).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [UInt.toNat] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  omega

theorem count_erase (hi : n < ks.length) (h : ks.length < allocBound) :
    SInt.sub (count ks) 1 = .ok (count (ks.eraseIdx n)) := by
  have h1 : (1 : I32).toInt = 1 := rfl
  have h2 := count_int h
  unfold allocBound at h
  simp only [SInt.sub, SInt.checked, h1, h2]
  rw [if_pos (by omega)]
  simp only [count, List.length_eraseIdx_of_lt hi]
  congr 2
  omega
end

/-! ## The port -/

section
open Aeneas.Std rmpv_common
variable {v : tags.MpTags} {key : Slice Aeneas.Std.U8}

/-- What a step of the port gives is what the step's result gives. -/
theorem bex {α : Type} {x y : Result α} {P : α → Prop} (h : x = y) :
    (∃ o, x = .ok o ∧ P o) ↔ ∃ o, y = .ok o ∧ P o := by rw [h]

/-- The list but for the one at `at`, for the places from `i` on. -/
def without {α : Type} (l : List α) (a i : Nat) : List α :=
  if i ≤ a then (l.drop i).eraseIdx (a - i) else l.drop i

theorem remove_at_loop (l : Slice Tags.Str) (a : Usize) (hl : l.val.length < allocBound) (k : Nat) :
    ∀ (i : Usize) (o : alloc.vec.Vec Tags.Str), l.val.length - i.val = k → i.val ≤ l.val.length →
      o.val.length ≤ i.val → ∃ o', tags.remove_at_loop l a o i = .ok o' ∧
        o'.val = o.val ++ without l.val a.val i.val := by
  induction k with
  | zero =>
    intro i o hk hi ho
    rw [tags.remove_at_loop.eq_def, ite_eq_right (by scalar_tac)]
    refine ⟨o, rfl, ?_⟩
    have : l.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    unfold without
    rw [this]
    split <;> simp
  | succ k ih =>
    intro i o hk hi ho
    have hlt : i.val < l.val.length := by omega
    obtain ⟨i2, h1, h2⟩ := IcyPort.usize_add (x := i) (y := 1#usize) (by
      unfold allocBound at hl
      scalar_tac)
    have h2 : i2.val = i.val + 1 := h2
    have hd : l.val.drop i.val = l.val[i.val] :: l.val.drop (i.val + 1) := List.drop_eq_getElem_cons hlt
    have hx : Slice.index_usize l i = .ok l.val[i.val] := by
      simp [Slice.index_usize, hlt]
    rw [tags.remove_at_loop.eq_def, ite_eq_left (by scalar_tac)]
    by_cases hc : i = a
    · subst hc
      rw [ite_eq_right (by simp), h1]
      refine (bex (port_ok _ _)).mpr ((bex (port_ok _ _)).mpr ?_)
      obtain ⟨o', h3, h4⟩ := ih i2 o (by omega) (by omega) (by omega)
      refine ⟨o', h3, h4.trans ?_⟩
      unfold without
      rw [if_neg (by omega), if_pos (Nat.le_refl _), hd, h2]
      simp
    · have hne : i.val ≠ a.val := fun e => hc (UScalar.eq_of_val_eq e)
      obtain ⟨o1, h3, h4⟩ := push_eq o l.val[i.val] (by omega)
      rw [ite_eq_left (by simpa using hc), hx, h1]
      refine (bex ((congrArg (· >>= _) ((port_ok _ _).trans (by rw [Equiv.clone_name]; exact port_ok _ _))).trans
        ((congrArg (· >>= _) h3).trans ((port_ok _ _).trans (port_ok _ _))))).mpr ?_
      obtain ⟨o', h5, h6⟩ := ih i2 o1 (by omega) (by omega) (by rw [h4]; simp; omega)
      refine ⟨o', h5, h6.trans ?_⟩
      rw [h4, List.append_assoc]
      congr 1
      unfold without
      rw [hd, h2]
      by_cases hle : i.val ≤ a.val
      · rw [if_pos (by omega), if_pos hle, show a.val - i.val = (a.val - (i.val + 1)) + 1 by omega]
        rfl
      · rw [if_neg (by omega), if_neg hle]
        rfl

/-- The port's list without one place. -/
theorem remove_at_eq (l : alloc.vec.Vec Tags.Str) (a : Usize) (hl : l.val.length < allocBound) :
    ∃ o, tags.remove_at (alloc.vec.Vec.deref l) a = .ok o ∧ o.val = l.val.eraseIdx a.val := by
  have hd : (alloc.vec.Vec.deref l).val = l.val := Tree.deref_val l
  obtain ⟨o, h1, h2⟩ := remove_at_loop (alloc.vec.Vec.deref l) a (by rw [hd]; exact hl) _ 0#usize
    (alloc.vec.Vec.new _) rfl (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨o, h1, h2.trans ?_⟩
  rw [hd]
  simp [without, alloc.vec.Vec.new]

/-- What the port makes of the two lists its loop gives. -/
def paired (p : alloc.vec.Vec Tags.Str × alloc.vec.Vec Tags.Str) : Result tags.MpTags :=
  .ok { keys := p.1, values := p.2 }

theorem remove_eq : tags.mp_tags_remove_bstr v key = tags.mp_tags_remove_bstr_loop v key 0#usize >>= paired := rfl

theorem remove_last {n : Usize} (hn : ¬ n.val < v.keys.val.length) :
    (tags.mp_tags_remove_bstr_loop v key n >>= paired) = .ok v := by
  rw [tags.mp_tags_remove_bstr_loop.eq_def, ite_eq_right (by scalar_tac)]
  exact port_ok _ _

theorem remove_round {n : Usize} (hn : n.val < v.keys.val.length) (hv : v.values.val.length = v.keys.val.length)
    (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, ∃ v1 : tags.MpTags, n1.val = n.val + 1 ∧ v1.keys.val = v.keys.val.eraseIdx n.val ∧
      v1.values.val = v.values.val.eraseIdx n.val ∧ (tags.mp_tags_remove_bstr_loop v key n >>= paired) =
      (rmpv_common.rmpv_misc.bstr.bstrcasecmp0 key (v.keys.val[n.val]'hn).deref >>= fun c =>
        if c = 0#i32 then tags.mp_tags_remove_bstr_loop v1 key n1 >>= paired
        else tags.mp_tags_remove_bstr_loop v key n1 >>= paired) := by
  obtain ⟨n1, h1, h2⟩ := usize_succ hn hs
  obtain ⟨k1, h3, h4⟩ := remove_at_eq v.keys n hs
  obtain ⟨k2, h5, h6⟩ := remove_at_eq v.values n (hv ▸ hs)
  refine ⟨n1, ⟨k1, k2⟩, h2, h4, h6, ?_⟩
  have hlt : n < alloc.vec.Vec.len v.keys := by scalar_tac
  rw [tags.mp_tags_remove_bstr_loop.eq_def]
  simp only [hlt, ite_true]
  rw [Tree.vec_index_ok v.keys n hn, h1, h3, h5]
  refine (port_assoc _ _ _).trans ((port_ok _ _).trans ?_)
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun c => ?_))
  by_cases hc : c = 0#i32
  · rw [ite_eq_left hc, ite_eq_left hc]
    refine congrArg (· >>= paired) ?_
    have h : ((Result.ok k1 >>= fun v3 => Result.ok k2 >>= fun v4 => Result.ok (v3, v4)) : Result _) = .ok (k1, k2) :=
      (port_ok _ _).trans (port_ok _ _)
    refine (congrArg (Bind.bind · _) h).trans ((port_ok _ _).trans (port_ok _ _))
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact congrArg (· >>= paired) ((port_ok _ _).trans (port_ok _ _))
end

end Equiv.CommonTags
