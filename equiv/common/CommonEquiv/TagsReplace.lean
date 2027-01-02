import CommonEquiv.TagsClear
import Equiv.SimCStr
import Equiv.Regrow
import Equiv.ReadStr

/-!
# A map filled with the tags of another

`mp_tags_replace`: the map is made empty, both arrays get room for every
tag of the other map at once (`fresh_array`), and each place is then filled
with a copy (`new_str`). `part` is an array of which the first places are
filled.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonTags

section
variable {m M : Mem} {ρ₀ : Nat → Option Role} {E : List Nat} {n t b : Nat} {q : I32} {s : Bool}
  {xs : Bool → List (Option Str)} {fr : List Slot}

/-- A field holds one value. -/
theorem field_one {α : Type} [CVal α] {p : Ptr} {o : Int} {x y : α} (hx : FieldIs M p o α x) (hy : FieldIs M p o α y) :
    x = y := by
  obtain ⟨q1, h1, h2⟩ := hx
  obtain ⟨q2, h3, h4⟩ := hy
  rw [h1] at h3
  cases h3
  rw [h2] at h4
  cases h4
  rfl

/-- Places that hold nothing yet, as far as the array has room. -/
theorem Owns.widen (h : Owns m ρ₀ E n t q xs M) (hf : FieldIs M (.obj t 0) (off s) Ptr (.obj b 0)) {k : Nat}
    (hr : 8 * ((xs s).length + k) ≤ (blockOf M b).data.size) :
    Owns m ρ₀ E n t q (Equiv.Tags.put xs s (xs s ++ List.replicate k none)) M := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨ρ, h1, h2, h3, h4, h5, h6, ⟨h7.own, h7.kids, h7.root, h7.room, h7.num, fun s' => ?_, h7.up⟩, h8⟩
  by_cases e : s' = s
  · subst e
    rw [put_same]
    rcases h7.arr s' with ⟨-, hn, -⟩ | ⟨b', hb, hf', -, hall⟩
    · cases field_one hf hn
    · cases field_one hf hf'
      refine .inr ⟨b, hb, hf, by rw [List.length_append, List.length_replicate]; exact hr, fun i x hi => hall i x ?_⟩
      rw [List.getElem?_append] at hi
      split at hi
      · exact hi
      · rw [List.getElem?_replicate] at hi
        split at hi <;> cases hi
  · rw [put_other _ e]
    exact h7.arr s'

/-- NULL stored over NULL. -/
theorem Owns.store_null (h : Owns m ρ₀ E n t q xs M) (hf : FieldIs M (.obj t 0) (off s) Ptr .null) :
    ∃ M', (Mem.store (.obj t (off s)) Ptr.null).run M = .ok ((), M') ∧ Owns m ρ₀ E n t q xs M' ∧
      (∀ s', FieldIs M (.obj t 0) (off s') Ptr .null → FieldIs M' (.obj t 0) (off s') Ptr .null) ∧
      ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hto := h7.own t _ h7.root
  have htr := h7.room
  obtain ⟨o1, o2⟩ := off_bounds s
  have hget : ∀ j, j ≠ t → (wr M t (off s) (CVal.encode Ptr.null)).blocks[j]? = M.blocks[j]? :=
    fun j hj => Tree.wr_other M _ _ hj
  have hself : FieldIs (wr M t (off s) (CVal.encode Ptr.null)) (.obj t 0) (off s) Ptr .null := by
    have a := hto.access (k := 0) (n := 24) (al := 8) (by omega) (.inr (by omega)) true
    exact Tree.fieldIs_wr_encode a rfl (by simp) (by omega) (by simp only [CVal.size]; omega)
      (.inr ⟨by decide, by decide, by simpa [CVal.align] using o2⟩) (CStr.size_encode_ptr _) decode_encode_null
  have hother : ∀ {s' p}, s' ≠ s → FieldIs M (.obj t 0) (off s') Ptr p →
      FieldIs (wr M t (off s) (CVal.encode Ptr.null)) (.obj t 0) (off s') Ptr p := fun {s' p} e hp => by
    refine Tree.fieldIs_wr_apart hp (.inr ?_)
    rw [CStr.size_encode_ptr]
    have := off_ne e
    simp only [CVal.size]
    omega
  have hrun : (Mem.store (.obj t (off s)) Ptr.null).run M = .ok ((), wr M t (off s) (CVal.encode Ptr.null)) := by
    have a := hto.access (k := off s) (n := 8) (al := 8) (by omega) (.inr (by omega)) true
    unfold wr
    rw [ite_eq_left (by omega)]
    exact s_storeBytes (by rw [CStr.size_encode_ptr]; exact a)
  refine ⟨_, hrun, ⟨ρ, by rw [wr_size]; exact h1,
    fun j hj h0 => ?_, h3, h4, fun j blk' hj hb' hl => ?_,
    parentsIn_iff.mpr fun j blk' p hj hl hp => ?_, ?_, fun blk' blk0 g1 g2 => by
      obtain ⟨blk1, k1, -, k3⟩ := wr_inv g1
      exact k3.trans (h8 blk1 blk0 k1 g2)⟩, fun s' hs' => ?_, fun j hj => ?_⟩
  · exact (hget j fun e => h3 j hj (by rw [e, h7.root]; simp) h0).trans (h2 j hj h0)
  · obtain ⟨blk0, g1, g2, -⟩ := wr_inv hb'
    exact h5 j blk0 hj g1 (g2 ▸ hl)
  · obtain ⟨blk0, g1, g2, g3⟩ := wr_inv hj
    rw [wr_size]
    exact parentsIn_iff.mp h6 j blk0 p g1 (g2 ▸ hl) (g3 ▸ hp)
  · refine ⟨fun j r hj => (h7.own j r hj).wr _ _ _, fun j blk' p r g1 g2 g3 g4 => ?_, h7.root, ?_,
      Tree.fieldIs_wr_apart h7.num (.inr (.inr (by rw [CStr.size_encode_ptr]; omega))), fun s' => ?_,
      fun j blk' r g1 g2 g3 => ?_⟩
    · obtain ⟨blk0, k1, k2, k3⟩ := wr_inv g1
      exact h7.kids j blk0 p r k1 (k2 ▸ g2) (k3 ▸ g3) g4
    · obtain ⟨blk', k1, -, k2, -⟩ := Tree.wr_block M t (CVal.encode Ptr.null)
          (o := off s) (by omega) (Array.getElem?_eq_getElem hto.lt)
      rw [blockOf_eq k1, k2, ← blockOf_eq (Array.getElem?_eq_getElem hto.lt)]
      exact htr
    · by_cases e : s' = s
      · subst e
        rcases h7.arr s' with ⟨e0, -, hno⟩ | ⟨b', -, hf', -⟩
        · exact .inl ⟨e0, hself, hno⟩
        · cases field_one hf hf'
      · refine (h7.arr s').keep (fun p hp => hother e hp) (fun j r hj hr => ⟨hget j fun e' => ?_, hj⟩) fun _ h => h
        rw [e', h7.root] at hj
        cases hj
        rcases hr with hr | ⟨k, hr⟩ <;> cases hr
    · obtain ⟨blk0, k1, -, k3⟩ := wr_inv g3
      exact k3.trans (h7.up j blk0 r g1 g2 k1)
  · by_cases e : s' = s
    · rw [e]; exact hself
    · exact hother e hs'
  · exact hget _ fun e => by have := h4 j hj; rw [e, h7.root] at this; cases this

/-- `MP_RESIZE_ARRAY` of an array that is NULL to `k` places: NULL again for
none, else a new allocation under the struct. -/
theorem fresh_array (hS : St (Owns m ρ₀ E n t q xs) m.blocks.size fr M) (hn : fr.length = n) (hx : xs s = [])
    (hf : FieldIs M (.obj t 0) (off s) Ptr .null) {k : Nat} (hk : k < allocBound) {size : U64}
    (hs : size.toNat = 8 * k) : ∃ p M1 M',
      (Mem.load Ptr (.obj t (off s))).run M = .ok (.null, M) ∧
      (Talloc.ta_xrealloc_size (.obj t 0) .null size).run M = .ok (p, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc p loc).run M1 = .ok (p, M1)) ∧
      (Mem.store (.obj t (off s)) p).run M1 = .ok ((), M') ∧
      St (Owns m ρ₀ E n t q (Equiv.Tags.put xs s (List.replicate k none))) m.blocks.size fr M' ∧
      ∀ s', s' ≠ s → FieldIs M (.obj t 0) (off s') Ptr .null → FieldIs M' (.obj t 0) (off s') Ptr .null := by
  have hload := (Tree.FieldIs.runs hf).2
  rw [Int.zero_add] at hload
  have hw := hS.world
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨M', g1, g2, g3, g4⟩ := Owns.store_null hw hf
    refine ⟨.null, M, M', hload, ?_, fun loc => rfl, g1, hS.owned hn ?_ g4, fun s' _ h => g3 s' h⟩
    · unfold Talloc.ta_xrealloc_size Talloc.ta_realloc_size
      rw [ite_eq_right (by unfold Mem.allocLimit; omega), ite_eq_left (by omega)]
      rfl
    · have : Equiv.Tags.put xs s (List.replicate 0 none) = xs := by
        funext s'
        by_cases e : s' = s
        · subst e; rw [put_same, hx]; rfl
        · rw [put_other _ e]
      rw [this]
      exact g2
  · obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := id hw
    have hto := h7.own t _ h7.root
    have hno : ∀ i, ρ i ≠ some (.arr s) := by
      rcases h7.arr s with ⟨-, -, hno⟩ | ⟨b', -, hf', -⟩
      · exact hno
      · cases field_one hf hf'
    unfold allocBound at hk
    have hlim : size.toNat < Mem.allocLimit := by unfold Mem.allocLimit; omega
    have hpush : ∀ j, j ≠ M.blocks.size → ∀ blk : Block,
        ({ M with blocks := M.blocks.push blk } : Mem).blocks[j]? = M.blocks[j]? := fun j hj blk => by
      rw [Array.getElem?_push, ite_eq_right hj]
    have hnew : ∀ blk : Block, ({ M with blocks := M.blocks.push blk } : Mem).blocks[M.blocks.size]? =
        some blk := fun blk => by simp
    have hrun := run_ta_realloc_null hto.parent size (by omega) hlim
    have hown : ∀ blk : Block, blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧ blk.align = 16 ∧
        blk.dtor = none → Own ({ M with blocks := M.blocks.push blk } : Mem) M.blocks.size := fun blk h =>
      ⟨_, hnew _, h⟩
    obtain ⟨M', g1, g2, g3⟩ := Owns.rearr (M1 := { M with blocks := M.blocks.push (
          { data := Array.replicate size.bv.toNat .undef, align := 16, kind := .talloc,
            parent := parentOf (.obj t 0) } : Block) }) (b := M.blocks.size) (s := s) h1 h2 h3 h4 h5 h6 h7 h8 (by simp)
      (fun j hj _ => hpush j hj _) (fun j blk hj hj' _ => absurd hj' (hno j)) (hown _ ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (.inr (Nat.le_refl _))
      (fun blk p hb hp => by
        rw [hnew] at hb
        cases hb
        cases hp
        exact ⟨.inr h7.root, hto.lt⟩)
      (fun blk hb => by rw [hnew] at hb; cases hb; rfl)
      (by
        rw [blockOf_eq (hnew _), hx]
        simp only [Array.size_replicate, List.length_nil]
        have : size.bv.toNat = 8 * k := hs
        omega)
      fun i x hi => by rw [hx] at hi; cases hi
    have hM' : M' = wr { M with blocks := M.blocks.push (
          { data := Array.replicate size.bv.toNat .undef, align := 16, kind := .talloc,
            parent := parentOf (.obj t 0) } : Block) } t (off s) (CVal.encode (Ptr.obj M.blocks.size 0)) := by
      obtain ⟨o1, o2⟩ := off_bounds s
      have hts := hpush t (by have := hto.lt; omega) (
          { data := Array.replicate size.bv.toNat .undef, align := 16, kind := .talloc,
            parent := parentOf (.obj t 0) } : Block)
      have := run_store_ptr (hto.same hts) (k := off s) (by rw [blockOf_local hts]; have := h7.room; omega) o2 M.blocks.size
      rw [this] at g1
      cases g1
      rfl
    have hbt : M.blocks.size ≠ t := by have := hto.lt; omega
    refine ⟨_, _, M', hload, hrun, fun loc => run_ta_dbg_set_loc (hown _ ⟨rfl, rfl, rfl, rfl, rfl⟩).parent loc, g1,
      hS.owned hn ?_ g3, fun s' e hp => ?_⟩
    · have hf' : FieldIs M' (.obj t 0) (off s) Ptr (.obj M.blocks.size 0) := by
        obtain ⟨o1, o2⟩ := off_bounds s
        have hts := hpush t (by omega) (
          { data := Array.replicate size.bv.toNat .undef, align := 16, kind := .talloc,
            parent := parentOf (.obj t 0) } : Block)
        rw [hM']
        exact fieldIs_wr_ptr (hto.same hts) (by rw [blockOf_local hts]; have := h7.room; omega) o2 _
      have := Owns.widen g2 hf' (k := k - 1) (by
        rw [put_same, hx, hM', blockOf_local (Tree.wr_other _ _ _ hbt), blockOf_eq (hnew _)]
        simp only [Array.size_replicate, List.length_nil, List.length_append, List.length_singleton]
        have : size.bv.toNat = 8 * k := hs
        omega)
      have e : Equiv.Tags.put (Equiv.Tags.put xs s (xs s ++ [none])) s
          (Equiv.Tags.put xs s (xs s ++ [none]) s ++ List.replicate (k - 1) none) =
          Equiv.Tags.put xs s (List.replicate k none) := by
        funext s'
        by_cases e : s' = s
        · subst e
          rw [put_same, put_same, put_same, hx]
          show none :: List.replicate (k - 1) none = _
          rw [← List.replicate_succ, show k - 1 + 1 = k by omega]
        · rw [put_other _ e, put_other _ e, put_other _ e]
      rw [e] at this
      exact this
    · rw [hM']
      refine Tree.fieldIs_wr_apart (Tree.fieldIs_local (hpush t (Ne.symm hbt) _) hp) (.inr ?_)
      rw [CStr.size_encode_ptr]
      have := off_ne e
      simp only [CVal.size]
      omega
end

/-! ## A string copied -/

/-- `talloc_strdup` of a string of the port, under the struct. -/
theorem new_str {M : Mem} {t c : Nat} {x : Str} (ht : TallocParent M (.obj t 0))
    (hx : IsCStr M (.obj c 0) (Aeneas.Std.alloc.vec.Vec.deref x))
    (hl : (Aeneas.Std.alloc.vec.Vec.deref x).length < allocBound) :
    ∃ r M1 w y, (Talloc.ta_xstrdup (.obj t 0) (.obj c 0)).run M = .ok (r, M1) ∧ NewStr M M1 (some t) r y ∧
      rmpv_common.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref x) = .ok w ∧
      rmpv_common.rmpv_misc.bstr.bstrdup0 w = .ok y := by
  obtain ⟨w, h1, h2⟩ := Equiv.bstr0_ok (Aeneas.Std.alloc.vec.Vec.deref x)
  obtain ⟨y, h3, h4⟩ := Equiv.Regrow.bstrdup0_ok w
  have h4' : y.val = Loop.cnt (Aeneas.Std.alloc.vec.Vec.deref x).val := by
    rw [h4, h2, Equiv.Regrow.cnt_self (Equiv.Regrow.cnt_no_nul _)]
  have hr := Equiv.Regrow.run_ta_xstrdup ht (Equiv.Read.region_cnt hx) (Equiv.Regrow.cnt_no_nul _)
    (Nat.lt_of_le_of_lt (Loop.cnt_length_le _) hl)
  refine ⟨_, _, w, y, hr, ⟨M.blocks.size, _, rfl, Nat.le_refl _, Array.getElem?_push_size, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_,
    fun i hi => by rw [Array.getElem?_push, ite_eq_right (by omega)], fun i b' hi hne hb => ?_⟩,
    (show @rmpv_common.rmpv_misc.bstr.bstr0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl) ▸ h1,
    (show @rmpv_common.rmpv_misc.bstr.bstrdup0 = @rmpv_misc.bstr.bstrdup0 by with_unfolding_all rfl) ▸ h3⟩
  · rw [h4']
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega

/-! ## An array filled in part, and the port -/

/-- An array of `k` places of which the first hold `l`. -/
def part (l : List Str) (k : Nat) : List (Option Str) := l.map some ++ List.replicate (k - l.length) none

theorem part_len {l : List Str} {k : Nat} (h : l.length ≤ k) : (part l k).length = k := by
  simp [part]
  omega

theorem part_set {l : List Str} {k : Nat} (h : l.length < k) (x : Str) :
    (part l k).set l.length (some x) = part (l ++ [x]) k := by
  unfold part
  rw [List.set_append_right _ _ (by simp), List.length_map, Nat.sub_self,
    show k - l.length = (k - (l ++ [x]).length) + 1 by simp; omega, List.replicate_succ, List.set_cons_zero]
  simp

theorem part_full {l : List Str} {k : Nat} (h : l.length = k) : part l k = l.map some := by
  simp [part, h]

/-- Both arrays, filled in part. -/
def parts (ks vs : List Str) (k : Nat) : Bool → List (Option Str) := fun s => part (if s then vs else ks) k

theorem parts_start (k : Nat) : Equiv.Tags.put (Equiv.Tags.put (lists [] []) false (List.replicate k none)) true
    (List.replicate k none) = parts [] [] k := by
  funext s
  cases s <;> simp [Equiv.Tags.put, parts, part]

theorem parts_key {ks vs : List Str} {k : Nat} (h : ks.length < k) (x : Str) :
    Equiv.Tags.put (parts ks vs k) false ((parts ks vs k false).set ks.length (some x)) = parts (ks ++ [x]) vs k := by
  funext s
  cases s
  · exact (put_same _).trans (part_set h x)
  · exact put_other _ (by decide)

theorem parts_value {ks vs : List Str} {k : Nat} (h : vs.length < k) (x : Str) :
    Equiv.Tags.put (parts ks vs k) true ((parts ks vs k true).set vs.length (some x)) = parts ks (vs ++ [x]) k := by
  funext s
  cases s
  · exact put_other _ (by decide)
  · exact (put_same _).trans (part_set h x)

theorem parts_full {ks vs : List Str} {k : Nat} (h1 : ks.length = k) (h2 : vs.length = k) :
    parts ks vs k = lists ks vs := by
  funext s
  cases s
  · exact part_full h1
  · exact part_full h2

theorem count_same {ks ks' : List Str} (h : ks.length = ks'.length) : count ks = count ks' := by
  unfold count
  rw [h]

/-- The size of an array with a place for each tag. -/
theorem array_size {ks : List Str} (h : ks.length < allocBound) : ∃ size : U64, size.toNat = 8 * ks.length ∧
    ∀ M, (Talloc.ta_calc_array_size 8 (SInt.toU 64 (count ks))).run M = .ok (size, M) := by
  have hc : (SInt.toU 64 (count ks)).toNat = ks.length := by
    have e := count_int h
    unfold allocBound at h
    simp only [SInt.toU, UInt.ofInt, UInt.toNat, BitVec.toNat_ofInt, e]
    omega
  unfold allocBound at h
  refine ⟨8 * SInt.toU 64 (count ks), ?_, fun M => ?_⟩
  · show ((8 : U64).bv * _).toNat = _
    rw [BitVec.toNat_mul]
    have e1 : (8 : U64).bv.toNat = 8 := rfl
    simp only [UInt.toNat] at hc
    rw [hc, e1]
    omega
  · have e1 : (8 : U64).toNat = 8 := rfl
    unfold Talloc.ta_calc_array_size
    rw [e1, hc, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

section
open Aeneas.Std rmpv_common
variable {dst src : tags.MpTags} {n : Usize}

/-- A step of the port whose result is known. -/
theorem port_step {α β : Type} {x : Result α} {f : α → Result β} {a : α} (h : x = .ok a) : (x >>= f) = f a := by
  rw [h]
  exact port_ok _ _

theorem replace_last (hn : n.val = src.keys.val.length) : tags.mp_tags_replace_loop dst src n = .ok dst := by
  rw [tags.mp_tags_replace_loop.eq_def, ite_eq_right (by scalar_tac)]

theorem replace_round (hn : n.val < src.keys.val.length) (hv : src.values.val.length = src.keys.val.length)
    (hs : src.keys.val.length < allocBound) {w1 w2 : Slice Aeneas.Std.U8} {y1 y2 : Tags.Str}
    (h1 : rmpv_common.rmpv_misc.bstr.bstr0 (src.keys.val[n.val]'hn).deref = .ok w1)
    (h2 : rmpv_common.rmpv_misc.bstr.bstrdup0 w1 = .ok y1)
    (h3 : rmpv_common.rmpv_misc.bstr.bstr0 (src.values.val[n.val]'(hv ▸ hn)).deref = .ok w2)
    (h4 : rmpv_common.rmpv_misc.bstr.bstrdup0 w2 = .ok y2) (hk : dst.keys.val.length < allocBound)
    (hl : dst.values.val.length < allocBound) :
    ∃ n1 : Usize, ∃ d : tags.MpTags, n1.val = n.val + 1 ∧ d.keys.val = dst.keys.val ++ [y1] ∧
      d.values.val = dst.values.val ++ [y2] ∧
      tags.mp_tags_replace_loop dst src n = tags.mp_tags_replace_loop d src n1 := by
  obtain ⟨n1, e1, e2⟩ := usize_succ hn hs
  obtain ⟨k1, e3, e4⟩ := push_eq dst.keys y1 hk
  obtain ⟨v1, e5, e6⟩ := push_eq dst.values y2 hl
  refine ⟨n1, ⟨k1, v1⟩, e2, e4, e6, ?_⟩
  have hlt : n < alloc.vec.Vec.len src.keys := by scalar_tac
  rw [tags.mp_tags_replace_loop.eq_def, ite_eq_left hlt, Tree.vec_index_ok src.keys n hn,
    Tree.vec_index_ok src.values n (by omega), e1]
  exact (port_ok _ _).trans ((port_step h1).trans ((port_step h2).trans ((port_step e3).trans ((port_ok _ _).trans
    ((port_step h3).trans ((port_step h4).trans ((port_step e5).trans (port_ok _ _))))))))
end

end Equiv.CommonTags
