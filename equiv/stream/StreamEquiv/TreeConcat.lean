import StreamEquiv.TreeInner

/-! # The streams that `stream_concat.c` strings together

Its `priv` keeps an array of streams and the number of the one it reads.
`Loose.concat` is what a function finds there: the member `streams`, the
stream at each place as an `Inner`, and that it may store another number.
-/

namespace Equiv
open Achates

theorem flatten_at {α : Type} (L : List (List α)) {j : Nat} (h : j < L.length) :
    L.flatten = (L.take j).flatten ++ L[j] ++ (L.drop (j + 1)).flatten := by
  conv => lhs; rw [← List.take_append_drop j L, List.drop_eq_getElem_cons h]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

theorem flatten_set {α : Type} (L : List (List α)) {j : Nat} (h : j < L.length) (x : List α) :
    (L.set j x).flatten = (L.take j).flatten ++ x ++ (L.drop (j + 1)).flatten := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]
  simp

/-- An element of an array of pointers. -/
theorem FieldIs.index {m : Mem} {b j : Nat} {p : Ptr} (h : FieldIs m (.obj b 0) (8 * j : Nat) Ptr p) :
    (Ptr.add (.obj b 0) 8 (j : Int)).run m = .ok (.obj b (8 * j : Nat), m) := by
  have h1 := ((Equiv.fieldIs_obj_iff m b 0 _ p).mp h).1
  have he : Ptr.add (.obj b 0) 8 (j : Int) = Ptr.add (.obj b 0) 1 ((8 * j : Nat) : Int) := by
    unfold Ptr.add
    simp only [show (j : Int) * (8 : Nat) = ((8 * j : Nat) : Int) * (1 : Nat) by omega]
  rw [he, run_add_if, if_pos h1]
  simp

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N N' A B P : List Nat} {W W' : Nat → Nat → Prop} {b : Nat} {q pp ip : Ptr}
  {v iv iv' : stream_h.Stream} {n : Nums}

/-- The port's `streams[i]`, and what puts it back. -/
theorem port_stream_at {t : Aeneas.Std.alloc.vec.Vec stream_h.Stream} {i : Aeneas.Std.Usize}
    (h : i.val < t.val.length) :
    Aeneas.Std.alloc.vec.Vec.index_mut (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice stream_h.Stream) t i =
      .ok (t.val[i.val], t.set i) := by
  rw [Aeneas.Std.alloc.vec.Vec.index_mut_slice_index]
  unfold Aeneas.Std.alloc.vec.Vec.index_mut_usize Aeneas.Std.alloc.vec.Vec.index_usize
  rw [show t[i.val]? = some t.val[i.val] from List.getElem?_eq_getElem h]
  simp

/-- A read of nothing wrote nothing. -/
theorem Span.zero (p : Ptr) {n : Nat} (hn : n = 0) : ∀ i j, ¬ Span p n i j := by
  subst hn
  intro i j h
  cases p with
  | obj b o => obtain ⟨-, h1, h2⟩ := h; omega
  | null => exact h
  | fn s => exact h
  | addr n => exact h

/-- The port's buffer after a read of nothing. -/
theorem Got.none {p : Ptr} {len : Int} {x : Achates.I32} {t t' : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Got p len t.val x m 0#i32 t'.val) : t' = t := by
  obtain ⟨hx, -, hF⟩ := h
  have h0 : SInt.toInt x = 0 := by rw [show x = imI32 0#i32 by rw [hx, imI32_i32]]; decide
  have := hF.rest
  rw [h0] at this
  exact Aeneas.Std.Slice.ext _ _ (by simpa using this)

theorem withPriv_self {p : backend.Priv} (h : v.priv_ = p) : withPriv v p = v := by
  cases v; cases h; rfl

/-- The port's `&streams[i]`. -/
theorem port_stream_in {t : Aeneas.Std.alloc.vec.Vec stream_h.Stream} {i : Aeneas.Std.Usize}
    (h : i.val < t.val.length) :
    Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice stream_h.Stream) t i =
      .ok t.val[i.val] := by
  rw [Aeneas.Std.alloc.vec.Vec.index_slice_index]
  unfold Aeneas.Std.alloc.vec.Vec.index_usize
  rw [show t[i.val]? = some t.val[i.val] from List.getElem?_eq_getElem h]

/-- The `priv` of `stream_concat.c`: a block of its own, and the port's `Concat`. -/
theorem Loose.concat (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hf : v.fill_buffer = .ConcatFillBuffer ∨ v.seek = .ConcatSeek ∨ v.get_size = .ConcatGetSize) :
    ∃ (c : Nat) (st : Aeneas.Std.alloc.vec.Vec stream_h.Stream) (sz : Aeneas.Std.I64) (cur : Aeneas.Std.I32),
      pp = .obj c 0 ∧ v.priv_ = .Concat ⟨st, sz, cur⟩ := by
  rcases h.back with hb | ⟨c, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ |
    ⟨c, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ | ⟨c, ⟨st, sz, cur⟩, ab, ps, Ns, rfl, rfl, h1, -⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;>
      (rcases hf with hf | hf | hf <;> simp [hf] at h1 h2 h3)
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  · exact ⟨c, st, sz, cur, rfl, h1⟩

/-- What a function finds in the `priv` of `stream_concat.c`: its members, the
stream at each place, and that it may store another number. -/
theorem Loose.strung {c : Nat} {st : Aeneas.Std.alloc.vec.Vec stream_h.Stream} {sz : Aeneas.Std.I64}
    {cur : Aeneas.Std.I32}
    (h : Loose init wd K (d + 1) m0 N0 W b q (.obj c 0) P (withPriv v (.Concat ⟨st, sz, cur⟩)) n m)
    (hf : v.fill_buffer = .ConcatFillBuffer ∨ v.seek = .ConcatSeek ∨ v.get_size = .ConcatGetSize) :
    ∃ (ab : Nat) (num : Aeneas.Std.I32), StructAt m c 32 ∧
      FieldIs m (.obj c 0) 0 Ptr (.obj ab 0) ∧ FieldIs m (.obj c 0) 8 Achates.I32 (imI32 num) ∧
      num.val = st.val.length ∧ st.val.length < 2 ^ 20 ∧
      FieldIs m (.obj c 0) 24 Achates.I32 (imI32 cur) ∧ 0 ≤ cur.val ∧ cur.val < st.val.length ∧
      (∀ j : Aeneas.Std.Usize, (hj : j.val < st.val.length) → ∃ ip A N B,
        FieldIs m (.obj ab 0) (8 * j.val : Nat) Ptr ip ∧
        Inner wd K d m b (.obj c 0) P v.fill_buffer v.seek v.get_size (.Concat ⟨st, sz, cur⟩) ip st.val[j.val] A N B
          (fun i => .Concat ⟨st.set j i, sz, cur⟩)) ∧
      ∀ x : Aeneas.Std.I32, 0 ≤ x.val → x.val < st.val.length →
        ∃ m', (Mem.store (.obj c 24) (imI32 x)).run m = .ok ((), m') ∧
          Loose init wd K (d + 1) m0 N0 W b q (.obj c 0) P (withPriv v (.Concat ⟨st, sz, x⟩)) n m' := by
  have hnd := h.nodup
  have hap := h.apart
  rcases h.back with hb | ⟨_, w, ip, iv, N, -, -, h1, -⟩ | ⟨_, w, ip, a, iv, N, -, -, h1, -⟩ |
    ⟨c', w, ab, ps, Ns, hc', hP, h1, h2, h3, h4, h5, ⟨g1, g2⟩, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;>
      (rcases hf with hf | hf | hf <;> simp [withPriv, hf] at h1 h2 h3)
  · exact absurd h1 (by simp [withPriv])
  · exact absurd h1 (by simp [withPriv])
  cases hc'
  cases hP
  obtain rfl : _ = w := by injection h1
  replace h10 : cur.val < st.val.length := h10
  replace h12 : st.val.length < 2 ^ 20 := h12
  replace h13 : ps.length = st.val.length := h13
  replace h14 : Ns.length = st.val.length := h14
  have hnum : (⟨BitVec.ofInt 32 st.val.length⟩ : Aeneas.Std.I32).val = st.val.length := by
    change (BitVec.ofInt 32 _).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨ab, _, h5, h7, h11, hnum, h12, g2, h9, h10, fun j hj => ?_, fun x hx hx' => ?_⟩
  · have hp : j.val < ps.length := by omega
    have hN : j.val < Ns.length := by omega
    obtain ⟨k1, k2⟩ := h15 j.val hj hp hN
    have hsp : c :: Ns.flatten = (c :: (Ns.take j.val).flatten) ++ Ns[j.val] ++ (Ns.drop (j.val + 1)).flatten := by
      rw [flatten_at Ns hN]; simp
    refine ⟨ps[j.val], c :: (Ns.take j.val).flatten, Ns[j.val], (Ns.drop (j.val + 1)).flatten, k1, hsp, fun _ => by same_record, ?_, ?_⟩
    · refine Node.tree k2 ?_ fun i hi => hap i (by rw [hsp]; simp [hi])
      rw [hsp] at hnd
      simp only [List.nodup_cons, List.nodup_append] at hnd
      exact hnd.2.1.2.1
    · intro m' iv' N' W' hm hoff hW hT
      have hdis : ∀ k (hk : k < Ns.length), k ≠ j.val → ∀ i ∈ Ns[k], i ∉ Ns[j.val] := by
        have := (List.nodup_flatten.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2
        rw [List.pairwise_iff_getElem] at this
        intro k hk hne i hi hc
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · exact this k j.val hk hN hl hi hc
        · exact this j.val k hN hk hl hc hi
      have hmem : ∀ k (hk : k < Ns.length), ∀ i ∈ Ns[k], i ∈ b :: c :: Ns.flatten := fun k hk i hi =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hi⟩))
      have hc : c ∉ Ns[j.val] := fun hc => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        (List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hc⟩)
      have hs := hm.same h5.lt hc (hW c (by simp))
      have hab := hm.same (hoff ab h8.1).1 (hoff ab h8.1).2.1 (hoff ab h8.1).2.2
      have h8' : K ab ∧ HeldBy m' (.obj c 0) ab := ⟨h8.1, h8.2.moved hm⟩
      have hl : (st.set j iv').val.length = st.val.length := by simp
      refine .inr (.inr (.inr ⟨c, ⟨st.set j iv', sz, cur⟩, ab, ps, Ns.set j.val N', rfl, ?_, rfl,
        h2, h3, h4, h5.same hs, ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2⟩, fieldIs_of_block hs h7, h8',
        h9, by change cur.val < ((st.set j iv').val.length : Int); rw [hl]; exact h10, ?_, by change (st.set j iv').val.length < 2 ^ 20; rw [hl]; exact h12, h13.trans hl.symm, by rw [List.length_set]; exact h14.trans hl.symm, ?_⟩))
      · rw [flatten_set Ns hN]; simp
      · change FieldIs m' (.obj c 0) 8 Achates.I32 (SInt.ofInt 32 (st.set j iv').val.length)
        rw [hl]; exact fieldIs_of_block hs h11
      · intro k hv hp' hN'
        change k < (st.set j iv').val.length at hv
        rw [hl] at hv
        have hk : k < Ns.length := by omega
        obtain ⟨e1, e2⟩ := h15 k hv hp' hk
        refine ⟨fieldIs_of_block hab e1, ?_⟩
        by_cases hkj : k = j.val
        · subst hkj
          simpa using hT.node
        · have := e2.moved hm hoff (fun hB => Backing.moved hm hoff hB) fun i hi =>
            ⟨hdis k hk hkj i hi, hW i (hmem k hk i hi)⟩
          simpa [List.getElem_set, Ne.symm hkj] using this
  · have hsz := Equiv.CStr.size_encode_sint (imI32 x)
    obtain ⟨e1, e2⟩ := h5.store (k := 24) (imI32 x) rfl hsz
      (Equiv.Loop.decode_encode_sint (by decide) _) (by decide) (by decide)
    have hc := hap c (by simp)
    have hbc : b ≠ c := fun hc => by subst hc; simp at hnd
    have hcN : ∀ i ∈ Ns.flatten, i ≠ c := fun i hi hc => by
      subst hc; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hi
    have hint : CVal.size Achates.I32 = 4 := rfl
    have hm : ∀ A W, c ∈ A → Moved m (wr m c 24 (Achates.CVal.encode (imI32 x))) A A W :=
      fun A W hA => moved_wr hA _ _ _
    have h1c := hm [c] Nowhere (by simp)
    have hoff : Off K m [c] Nowhere := h.kept.off (by simpa using hc.2) fun _ _ h => h.elim
    refine ⟨_, e1, (h.struct.moved h1c hoff (by simpa using hbc) (fun _ h => h)).withPriv _ (by same_record), ?_, hnd,
      fun i hi => ⟨h1c.lt (hap i hi).1, (hap i hi).2⟩,
      h.kept.moved h1c (by simpa using hc.2) (fun _ _ h => h.elim), h.moved.trans (hm _ _ (by simp))⟩
    have hab := h1c.same (hoff ab h8.1).1 (hoff ab h8.1).2.1 (hoff ab h8.1).2.2
    refine .inr (.inr (.inr ⟨c, ⟨st, sz, x⟩, ab, ps, Ns, rfl, rfl, rfl, h2, h3, h4, h5.wr _ _,
      ⟨g1.wr_apart (by rw [hsz]; decide), e2⟩, h7.wr_apart (by rw [hsz]; decide), ⟨h8.1, h8.2.moved h1c⟩, hx, hx',
      h11.wr_apart (by rw [hsz]; decide), h12, h13, h14, fun k hv hp hN => ?_⟩))
    obtain ⟨k1, k2⟩ := h15 k hv hp hN
    refine ⟨fieldIs_of_block hab k1, k2.moved h1c hoff (fun hB => Backing.moved h1c hoff hB) fun i hi =>
      ⟨by simpa using hcN i (List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hi⟩), fun _ h => h⟩⟩

/-- The number of a stream as an index into the port's vector. -/
theorem at_usize {x : Aeneas.Std.I32} {l : Nat} (h0 : 0 ≤ x.val) (h : x.val < l) :
    (Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val < l := by
  have := ImageOmega.usize_i32 x h0
  omega

/-- `&p->streams[x]`. -/
theorem _root_.Equiv.FieldIs.at_num {m : Mem} {b : Nat} {p : Ptr} {x : Aeneas.Std.I32} (h0 : 0 ≤ x.val)
    (h : FieldIs m (.obj b 0) (8 * (Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val : Nat) Ptr p) :
    (Ptr.add (.obj b 0) 8 (SInt.toInt (imI32 x))).run m =
      .ok (.obj b (8 * (Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val : Nat), m) := by
  have := h.index
  rwa [ImageOmega.usize_i32 x h0] at this

/-- `n < p->num_streams` as the port counts its vector. -/
theorem len_i32 {t : Aeneas.Std.alloc.vec.Vec stream_h.Stream} {num : Aeneas.Std.I32}
    (h : num.val = t.val.length) (hl : t.val.length < 2 ^ 20) :
    Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.alloc.vec.Vec.len t) = num := by
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [h]
  change (BitVec.setWidth 32 (Aeneas.Std.alloc.vec.Vec.len t).bv).toInt = _
  have h1 : (Aeneas.Std.alloc.vec.Vec.len t).bv.toNat = t.val.length := by
    exact Aeneas.Std.alloc.vec.Vec.len_val t
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega),
    Int.bmod_eq_of_le (by omega) (by omega)]

end StreamGen
end Equiv
