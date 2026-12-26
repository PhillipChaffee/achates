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

/-- The `priv` of `stream_concat.c`. -/
theorem Loose.concat (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hf : v.fill_buffer = .ConcatFillBuffer ∨ v.seek = .ConcatSeek ∨ v.get_size = .ConcatGetSize) :
    ∃ (c ab : Nat) (w : stream_concat.Priv) (num : Aeneas.Std.I32),
      v.priv_ = .Concat w ∧ pp = .obj c 0 ∧ StructAt m c 32 ∧
      FieldIs m (.obj c 0) 0 Ptr (.obj ab 0) ∧ FieldIs m (.obj c 0) 8 Achates.I32 (imI32 num) ∧
      num.val = w.streams.val.length ∧ w.streams.val.length < 2 ^ 20 ∧
      FieldIs m (.obj c 0) 24 Achates.I32 (imI32 w.cur) ∧ 0 ≤ w.cur.val ∧ w.cur.val < w.streams.val.length ∧
      (∀ j : Aeneas.Std.Usize, (hj : j.val < w.streams.val.length) → ∃ ip A N B,
        FieldIs m (.obj ab 0) (8 * j.val : Nat) Ptr ip ∧
        Inner wd K d m b (.obj c 0) P v.fill_buffer v.seek v.get_size ip w.streams.val[j.val] A N B
          (fun i => .Concat ⟨w.streams.set j i, w.size, w.cur⟩)) ∧
      ∀ x : Aeneas.Std.I32, 0 ≤ x.val → x.val < w.streams.val.length →
        ∃ m', (Mem.store (.obj c 24) (imI32 x)).run m = .ok ((), m') ∧
          Loose init wd K (d + 1) m0 N0 W b q pp P (withPriv v (.Concat ⟨w.streams, w.size, x⟩)) n m' := by
  have hb := h.back
  have hnd := h.nodup
  have hap := h.apart
  rcases hb with hb | ⟨c, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ |
    ⟨c, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ |
    ⟨c, w, ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2⟩, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;>
      (rcases hf with hf | hf | hf <;> simp [hf] at h1 h2 h3)
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  have hnum : (⟨BitVec.ofInt 32 w.streams.val.length⟩ : Aeneas.Std.I32).val = w.streams.val.length := by
    change (BitVec.ofInt 32 _).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨c, ab, w, _, h1, rfl, h5, h7, h11, hnum, h12, g2, h9, h10, fun j hj => ?_, fun x hx hx' => ?_⟩
  · have hp : j.val < ps.length := by omega
    have hN : j.val < Ns.length := by omega
    obtain ⟨k1, k2⟩ := h15 j.val hj hp hN
    have hsp : c :: Ns.flatten = (c :: (Ns.take j.val).flatten) ++ Ns[j.val] ++ (Ns.drop (j.val + 1)).flatten := by
      rw [flatten_at Ns hN]; simp
    refine ⟨ps[j.val], c :: (Ns.take j.val).flatten, Ns[j.val], (Ns.drop (j.val + 1)).flatten, k1, hsp, ?_, ?_⟩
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
      have hab := hm.same (hoff ab h8).1 (hoff ab h8).2.1 (hoff ab h8).2.2
      have hl : (w.streams.set j iv').val.length = w.streams.val.length := by simp
      refine .inr (.inr (.inr ⟨c, ⟨w.streams.set j iv', w.size, w.cur⟩, ab, ps, Ns.set j.val N', rfl, ?_, rfl,
        h2, h3, h4, h5.same hs, ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2⟩, fieldIs_of_block hs h7, h8,
        h9, by change w.cur.val < ((w.streams.set j iv').val.length : Int); rw [hl]; exact h10, ?_, by change (w.streams.set j iv').val.length < 2 ^ 20; rw [hl]; exact h12, h13.trans hl.symm, by rw [List.length_set]; exact h14.trans hl.symm, ?_⟩))
      · rw [flatten_set Ns hN]; simp
      · change FieldIs m' (.obj c 0) 8 Achates.I32 (SInt.ofInt 32 (w.streams.set j iv').val.length)
        rw [hl]; exact fieldIs_of_block hs h11
      · intro k hv hp' hN'
        change k < (w.streams.set j iv').val.length at hv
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
    refine ⟨_, e1, (h.struct.moved h1c hoff (by simpa using hbc) (fun _ h => h)).withPriv _, ?_, hnd,
      fun i hi => ⟨h1c.lt (hap i hi).1, (hap i hi).2⟩,
      h.kept.moved h1c (by simpa using hc.2) (fun _ _ h => h.elim), h.moved.trans (hm _ _ (by simp))⟩
    have hab := h1c.same (hoff ab h8).1 (hoff ab h8).2.1 (hoff ab h8).2.2
    refine .inr (.inr (.inr ⟨c, ⟨w.streams, w.size, x⟩, ab, ps, Ns, rfl, rfl, rfl, h2, h3, h4, h5.wr _ _,
      ⟨g1.wr_apart (by rw [hsz]; decide), e2⟩, h7.wr_apart (by rw [hsz]; decide), h8, hx, hx',
      h11.wr_apart (by rw [hsz]; decide), h12, h13, h14, fun k hv hp hN => ?_⟩))
    obtain ⟨k1, k2⟩ := h15 k hv hp hN
    refine ⟨fieldIs_of_block hab k1, k2.moved h1c hoff (fun hB => Backing.moved h1c hoff hB) fun i hi =>
      ⟨by simpa using hcN i (List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hi⟩), fun _ h => h⟩⟩

end StreamGen
end Equiv
