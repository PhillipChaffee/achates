import Equiv.Owned
import Equiv.LoopTactic
/-!
# A caller's buffer that both sides fill from the front

What a read leaves of a caller's buffer is `BufFilled`: the first `n` bytes
hold what the port's buffer holds there, and the port's bytes past them are
those it was handed; the C side's bytes past them may be undefined. It is
`Host.ReadInto` without its frame, which `Moved` says with the rest of what
a read of a stream changes. The rules here grow the filled part: by one
`memcpy` against the port's `copy_from_slice` into a subslice
(`BufFilled.copy`), and by a callee that reads into the rest (`BufFilled.into`).
-/

namespace Equiv
open Achates Host

theorem Host.Writable.sub {m : Mem} {b : Nat} {o : Int} {n : Nat} (h : Writable m (.obj b o) n 1)
    {k l : Nat} (hk : k + l ≤ n) : Writable m (.obj b (o + k)) l 1 := by
  obtain ⟨_, _, he, h⟩ := h
  cases he
  refine ⟨b, o + k, rfl, ?_⟩
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb
    simp only [hb]
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    exact ⟨h1, by omega, by omega, fun _ => h4 rfl, .inl (Nat.le_refl _)⟩
  · exact h.elim

/-- A buffer keeps its block through a call that moved others. -/
theorem Moved.writable {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop}
    (h : Moved m m' A A' W) {b : Nat} {o : Int} {n al : Nat} (hb : b ∉ A)
    (hw : Writable m (.obj b o) n al) : Writable m' (.obj b o) n al := by
  obtain ⟨_, _, he, hw⟩ := hw
  cases he
  refine ⟨b, o, rfl, ?_⟩
  unfold AccessOk at hw ⊢
  split at hw
  · rename_i blk hbk
    have hlt := (Array.getElem?_eq_some_iff.mp hbk).1
    obtain ⟨blk', h1, h2, h3, -⟩ := h.old b hlt hb
    rw [(Array.getElem?_eq_some_iff.mp hbk).2] at h2 h3
    simp only [h1, h3]
    obtain ⟨g1, g2, g3, g4, g5⟩ := hw
    have e1 : blk'.live = blk.live := by rw [← h2]
    have e2 : blk'.readonly = blk.readonly := by rw [← h2]
    have e3 : blk'.align = blk.align := by rw [← h2]
    exact ⟨e1 ▸ g1, g2, g3, fun _ => e2 ▸ g4 rfl, e3 ▸ g5⟩
  · exact hw.elim

/-- `Moved.writable` at any pointer. -/
theorem Host.Writable.moved {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop} {p : Ptr}
    {n al : Nat} (hw : Writable m p n al) (h : Moved m m' A A' W)
    (hA : ∀ b o, p = .obj b o → b ∉ A) : Writable m' p n al := by
  obtain ⟨b, o, rfl, _⟩ := id hw
  exact h.writable (hA b o rfl) hw

theorem Host.Writable.lt {m : Mem} {b : Nat} {o : Int} {n al : Nat} (hw : Writable m (.obj b o) n al) :
    b < m.blocks.size := by
  obtain ⟨_, _, he, hw⟩ := hw
  cases he
  unfold AccessOk at hw
  split at hw
  · rename_i blk hbk; exact (Array.getElem?_eq_some_iff.mp hbk).1
  · exact hw.elim

theorem Host.Writable.nil {m : Mem} {b : Nat} {o : Int} {n al : Nat} (hw : Writable m (.obj b o) n al) :
    Region m (.obj b o) [] := by
  obtain ⟨_, _, he, hw⟩ := hw
  cases he
  unfold AccessOk at hw
  split at hw
  · rename_i blk hbk
    exact ⟨b, o, blk, rfl, hbk, hw.1, hw.2.1, by have := hw.2.2.1; simp; omega, by simp⟩
  · exact hw.elim

/-- Bytes written right after a region make it longer. -/
theorem region_wr_after {m : Mem} {b : Nat} {o o' : Int} {a d : List Aeneas.Std.U8}
    (h : Region m (.obj b o) a) (ho : o' = o + a.length)
    (hok : AccessOk m b o' d.length 1 true) :
    Region (wr m b o' (d.map byte).toArray) (.obj b o) (a ++ d) := by
  subst ho
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  unfold AccessOk at hok
  simp only [hb] at hok
  refine ⟨b, o, { blk with data := write blk.data (o + a.length).toNat (d.map byte).toArray },
    rfl, ?_, hl, h0, ?_, fun i hi => ?_⟩
  · rw [wr_getElem?, if_pos ⟨hok.2.1, rfl⟩, hb]; rfl
  · simp only [Loop.size_write, List.length_append]; have := hok.2.2.1; push_cast; omega
  · simp only [List.length_append] at hi
    rw [Loop.write_get]
    by_cases hin : i < a.length
    · rw [if_neg (by omega), hd i hin, List.getElem_append_left hin]
    · rw [if_pos (by simp only [List.size_toArray, List.length_map]; omega),
        show o.toNat + i - (o + a.length).toNat = i - a.length by omega]
      simp only [List.getElem?_toArray, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega), List.getElem_append_right (by omega)]
      rfl

theorem take_setSlice {s d : List Aeneas.Std.U8} {k n : Nat} (hn : n = d.length)
    (h : k + n ≤ s.length) : (s.setSlice! k d).take (k + n) = s.take k ++ d := by
  subst hn
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_append]
  simp only [List.length_take]
  rw [Nat.min_eq_left (by omega)]
  by_cases h1 : i < k
  · rw [if_pos (by omega), if_pos h1, List.getElem?_take, if_pos h1,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
      List.getElem_setSlice!_prefix s d _ _ ⟨h1, by omega⟩]
  · rw [if_neg h1]
    by_cases h2 : i < k + d.length
    · rw [if_pos h2, List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (l := d) (by omega),
        List.getElem_setSlice!_middle s d _ _ ⟨by omega, by omega, by omega⟩]
    · rw [if_neg h2, List.getElem?_eq_none (by omega)]

theorem drop_setSlice {s d : List Aeneas.Std.U8} {k n : Nat} (hn : n = d.length)
    (h : k + n ≤ s.length) : (s.setSlice! k d).drop (k + n) = s.drop (k + n) := by
  subst hn
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop]
  by_cases h2 : k + d.length + i < s.length
  · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem h2,
      List.getElem_setSlice!_suffix s d _ _ ⟨by omega, h2⟩]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- After a read of `n` of the `len` bytes at `buf`, from the port's buffer
`s` to `s'`: at most `len`, the first `n` (none where `n` is negative) are
those of `s'`, and `s'` past them is `s`. -/
structure BufFilled (m : Mem) (buf : Ptr) (len n : Int) (s s' : List Aeneas.Std.U8) : Prop where
  le : n ≤ len
  length : s'.length = s.length
  region : Region m buf (s'.take n.toNat)
  rest : s'.drop n.toNat = s.drop n.toNat

variable {m m' : Mem} {b : Nat} {o : Int} {len n k : Int} {s s' s1 : List Aeneas.Std.U8}

/-- Nothing read, or an error. -/
theorem BufFilled.none {al : Nat} (hw : Writable m (.obj b o) len.toNat al) (h0 : n ≤ len) (hn : n ≤ 0)
    (s : List Aeneas.Std.U8) : BufFilled m (.obj b o) len n s s :=
  ⟨h0, rfl, by rw [show n.toNat = 0 by omega]; exact hw.nil, rfl⟩

/-- The same at any pointer. -/
theorem BufFilled.none' {al : Nat} {p : Ptr} (hw : Writable m p len.toNat al) (h0 : n ≤ len)
    (hn : n ≤ 0) (s : List Aeneas.Std.U8) : BufFilled m p len n s s := by
  obtain ⟨b, o, rfl, _⟩ := id hw
  exact BufFilled.none hw h0 hn s

theorem BufFilled.moved {A A' : List Nat} {W : Nat → Nat → Prop} (h : BufFilled m (.obj b o) len n s s')
    (hm : Moved m m' A A' W) (hA : b ∉ A) (hW : ∀ j : Nat, o ≤ j → (j : Int) < o + n → ¬ W b j) :
    BufFilled m' (.obj b o) len n s s' := by
  refine ⟨h.le, h.length, ?_, h.rest⟩
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, hd⟩ := h.region
  cases he
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨blk', h1, h2, h3, h4⟩ := hm.old b hlt hA
  rw [(Array.getElem?_eq_some_iff.mp hb).2] at h2 h3 h4
  refine ⟨b, o, blk', rfl, h1, ?_, h0, by rw [h3]; exact hsz, fun i hi => ?_⟩
  · have : blk'.live = blk.live := by rw [← h2]
    rw [this, hl]
  · rw [← hd i hi]
    simp only [List.length_take] at hi
    exact h4 _ (hW _ (by omega) (by omega))

/-- One `memcpy` of `d` right after what is filled. -/
theorem BufFilled.copy (h : BufFilled m (.obj b o) len k s s1) (hk : 0 ≤ k)
    (hw : Writable m (.obj b o) len.toNat 1) (hlen : len ≤ s.length) {r : Nat} {i : Int}
    {d : List Aeneas.Std.U8} (hr : Region m (.obj r i) d) (hbr : b ≠ r) {c : U64}
    (hc : c.toNat = d.length) (hle : k + d.length ≤ len) :
    ∃ m', (Libc.memcpy (.obj b (o + k)) (.obj r i) c).run m = .ok (.obj b (o + k), m') ∧
      BufFilled m' (.obj b o) len (k + d.length) s (s1.setSlice! k.toNat d) ∧
      ∀ A, Moved m m' A A (Span (.obj b (o + k)) d.length) := by
  have hw' : Writable m (.obj b (o + k)) d.length 1 := by
    have := hw.sub (k := k.toNat) (l := d.length) (by omega)
    rwa [Int.toNat_of_nonneg hk] at this
  obtain ⟨_, _, he, hok⟩ := hw'
  cases he
  have hok' : AccessOk m b (o + k) d.length 1 false := by
    unfold AccessOk at hok ⊢
    split at hok
    · exact ⟨hok.1, hok.2.1, hok.2.2.1, nofun, .inl (Nat.le_refl _)⟩
    · exact hok
  have hrk : AccessOk m r i d.length 1 false := by
    obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := hr
    cases he
    unfold AccessOk
    simp only [hb]
    exact ⟨hl, h0, hsz, nofun, .inl (Nat.le_refl _)⟩
  have hby : bytesAt m r i d.length = (d.map byte).toArray := by
    have h1 := bytesAt_region hr 0 d.length (by omega)
    rw [show i + ((0 : Nat) : Int) = i by simp] at h1
    rw [h1]
    simp [List.slice]
  have hkn : (k + d.length).toNat = k.toNat + d.length := by omega
  refine ⟨wr m b (o + k) (d.map byte).toArray, ?_, ⟨hle, ?_, ?_, ?_⟩, fun A => ?_⟩
  · rw [run_memcpy_if, hc, if_pos hok', if_pos hrk, if_neg (fun h => hbr h.1), if_pos hok, hby]
  · rw [List.length_setSlice!]; exact h.length
  · rw [hkn, take_setSlice rfl (by rw [h.length]; omega)]
    refine region_wr_after h.region ?_ hok
    rw [List.length_take, h.length]; omega
  · rw [hkn, drop_setSlice rfl (by rw [h.length]; omega), ← List.drop_drop, h.rest, List.drop_drop]
  · refine moved_wr_at A _ _ fun j h1 h2 => ?_
    simp only [List.size_toArray, List.length_map] at h2
    exact ⟨rfl, h1, h2⟩

/-- A callee's read into the bytes after what is filled: the port hands it
the rest of its buffer and puts back what it returns. -/
theorem BufFilled.into (h : BufFilled m (.obj b o) len k s s1) (hk : 0 ≤ k) {t' : List Aeneas.Std.U8}
    (h' : BufFilled m' (.obj b (o + k)) (len - k) n (s1.drop k.toNat) t') (hn : 0 ≤ n)
    (hlen : len ≤ s.length) (hp : Region m' (.obj b o) (s1.take k.toNat)) :
    BufFilled m' (.obj b o) len (k + n) s (s1.setSlice! k.toNat t') := by
  have hl := h.length
  have hl' := h'.length
  have hle := h.le
  have hle' := h'.le
  rw [List.length_drop] at hl'
  have hkn : (k + n).toNat = k.toNat + n.toNat := by omega
  have hs : s1.setSlice! k.toNat t' = s1.take k.toNat ++ t' := by
    have h1 := take_setSlice (s := s1) (d := t') (k := k.toNat) rfl (by omega)
    rw [← h1, List.take_of_length_le (by rw [List.length_setSlice!]; omega)]
  have htk : (s1.take k.toNat).length = k.toNat := by rw [List.length_take]; omega
  refine ⟨by omega, by rw [List.length_setSlice!, hl], ?_, ?_⟩
  · rw [hs, hkn, List.take_append, htk, List.take_of_length_le (by omega),
      show k.toNat + n.toNat - k.toNat = n.toNat by omega]
    have h2 := h'.region
    obtain ⟨_, _, b1, he1, hb1, hl1, h01, hn1, hx1⟩ := hp
    obtain ⟨_, _, b2, he2, hb2, hl2, h02, hn2, hx2⟩ := h2
    cases he1; cases he2
    rw [hb1] at hb2; cases hb2
    refine ⟨b, o, b1, rfl, hb1, hl1, h01, ?_, fun i hi => ?_⟩
    · rw [List.length_append]; push_cast; omega
    · by_cases hin : i < (s1.take k.toNat).length
      · rw [hx1 i hin, List.getElem_append_left hin]
      · rw [List.length_append] at hi
        have := hx2 (i - k.toNat) (by omega)
        rw [List.getElem_append_right (by omega)]
        simp only [htk]
        rw [← this]
        congr 1
        omega
  · rw [hs, hkn, ← List.drop_drop, List.drop_left' htk, h'.rest, List.drop_drop, Nat.add_comm,
      ← List.drop_drop, Nat.add_comm, ← List.drop_drop]
    rw [List.drop_drop, Nat.add_comm, ← List.drop_drop, h.rest]

/-! ## Out of a ring -/

/-- A pointer into a block or one past it, or undefined. -/
theorem add_or (m : Mem) (b : Nat) (o : Int) (es : Nat) (k : Int) :
    (∃ a m', (Ptr.add (.obj b o) es k).run m = .ok (a, m') ∧
      (a = .obj b (o + k * es) ∧ m' = m ∧ 0 ≤ o + k * es ∧
        o + k * es ≤ (blockOf m b).data.size)) ∨
    ∃ e, (Ptr.add (.obj b o) es k).run m = .error e ∧ Undefined e := by
  rw [run_add_if]
  split
  · rename_i h
    refine .inl ⟨_, _, rfl, rfl, rfl, ?_⟩
    unfold AddOk at h
    split at h
    · rename_i blk hb
      rw [blockOf_eq hb]
      exact h.2
    · exact h.elim
  · exact .inr ⟨_, rfl, trivial⟩

/-- The bytes `i` to `i + n` of a ring, of its first `e`. -/
theorem RingAt.sub {r : Nat} {t : List Aeneas.Std.U8} {e mk : Nat} (h : RingAt m r t e mk)
    {i n : Nat} (h1 : i + n ≤ t.length) (h2 : n = 0 ∨ i + n ≤ e) :
    Region m (.obj r i) ((t.drop i).take n) := by
  obtain ⟨hr, hs, -⟩ := h
  rcases h2 with rfl | h2
  · obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := hr
    cases he
    rw [blockOf_eq hb] at hs
    exact ⟨r, i, blk, rfl, hb, hl, by omega, by simp; omega, by simp⟩
  · have := region_sub (o' := i) hr i n (by simp) (by rw [List.length_take]; omega)
    rwa [List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at this

/-- One `memcpy` of `n` bytes from byte `i` of a ring right after what is
filled: undefined where the ring ends before them. -/
theorem BufFilled.ring (h : BufFilled m (.obj b o) len k s s1) (hk : 0 ≤ k)
    (hw : Writable m (.obj b o) len.toNat 1) (hlen : len ≤ s.length) {r : Nat} {i j : Nat}
    {t : List Aeneas.Std.U8} {e mk : Nat} (hr : RingAt m r t e mk) (hbr : b ≠ r) {c : U64}
    (hc : c.toNat = j) (hle : k + j ≤ len) (he : i + j ≤ t.length → j = 0 ∨ i + j ≤ e) :
    (∃ a m', (Libc.memcpy (.obj b (o + k)) (.obj r i) c).run m = .ok (a, m') ∧
      (i + j ≤ t.length ∧
        BufFilled m' (.obj b o) len (k + j) s (s1.setSlice! k.toNat ((t.drop i).take j)) ∧
        ∀ A, Moved m m' A A (Span (.obj b (o + k)) j))) ∨
    ∃ e, (Libc.memcpy (.obj b (o + k)) (.obj r i) c).run m = .error e ∧ Undefined e := by
  by_cases hin : i + j ≤ t.length
  · have hl : ((t.drop i).take j).length = j := by
      rw [List.length_take, List.length_drop]; omega
    obtain ⟨m', h1, h2, h3⟩ := h.copy hk hw hlen (hr.sub hin (he hin)) hbr (by rw [hl]; exact hc)
      (by rw [hl]; exact hle)
    rw [hl] at h2 h3
    exact .inl ⟨_, m', h1, hin, h2, h3⟩
  · right
    have hn : ¬ AccessOk m r i c.toNat 1 false := by
      obtain ⟨⟨_, _, blk, he, hb, -⟩, hs, -⟩ := hr
      cases he
      rw [blockOf_eq hb] at hs
      unfold AccessOk
      simp only [hb, hc]
      omega
    rw [run_memcpy_if]
    split
    · exact ⟨_, rfl, trivial⟩
    · exact ⟨_, rfl, trivial⟩

/-! ## The port's side of a copy -/

theorem port_index_mut_to {t : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : i.val ≤ t.length) :
    Aeneas.Std.core.slice.index.Slice.index_mut
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) t { «end» := i } =
        .ok (.from (t.val.slice 0 i.val) (by scalar_tac),
          fun s' => .from (List.setSlice! t.val 0 s'.val) (by simp)) := by
  simp only [Aeneas.Std.core.slice.index.Slice.index_mut,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos h]

theorem port_index_mut_range {t : Aeneas.Std.Slice Aeneas.Std.U8} {i j : Aeneas.Std.Usize}
    (h : i.val ≤ j.val ∧ j.val ≤ t.length) :
    Aeneas.Std.core.slice.index.Slice.index_mut
      (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) t
        { start := i, «end» := j } =
        .ok (.from (t.val.slice i.val j.val) (by scalar_tac),
          fun s' => .from (List.setSlice! t.val i.val s'.val) (by simp)) := by
  simp only [Aeneas.Std.core.slice.index.Slice.index_mut,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  exact if_pos h

theorem port_vec_range {t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {i j : Aeneas.Std.Usize}
    (h : i.val ≤ j.val ∧ j.val ≤ t.val.length) :
    Aeneas.Std.alloc.vec.Vec.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) t
        { start := i, «end» := j } = .ok (.from (t.val.slice i.val j.val) (by scalar_tac)) := by
  simp only [Aeneas.Std.alloc.vec.Vec.index, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index]
  exact if_pos h

theorem port_copy {c : Aeneas.Std.core.marker.Copy Aeneas.Std.U8}
    {t t' : Aeneas.Std.Slice Aeneas.Std.U8} (h : t.val.length = t'.val.length) :
    Aeneas.Std.core.slice.Slice.copy_from_slice c t t' = .ok t' := by
  unfold Aeneas.Std.core.slice.Slice.copy_from_slice
  rw [if_pos (Aeneas.Std.UScalar.eq_of_val_eq (by simpa using h))]

/-- The copy of one subslice to another of the same length. -/
theorem port_copy_range {c : Aeneas.Std.core.marker.Copy Aeneas.Std.U8}
    {t u : List Aeneas.Std.U8} {a a' i i' : Nat} {h1 h2} (ha : a' ≤ t.length) (hi : i' ≤ u.length)
    (h : (a' : Int) - a = i' - i) (h0 : a ≤ a') :
    Aeneas.Std.core.slice.Slice.copy_from_slice c (.from (t.slice a a') h1)
      (.from (u.slice i i') h2) = .ok (.from (u.slice i i') h2) := by
  refine port_copy ?_
  rw [Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.from_val]
  simp only [List.slice, List.length_take, List.length_drop]
  omega

/-- What the port's buffer is after it: the bytes `i` to `i + j` of `u` at
`k`. -/
theorem slice_drop {u : List Aeneas.Std.U8} {a a' : Nat} {i j : Int} (h1 : (a : Int) = i)
    (h2 : (a' : Int) = i + j) : u.slice a a' = (u.drop i.toNat).take j.toNat := by
  unfold List.slice
  rw [show i.toNat = a by omega, show j.toNat = a' - a by omega]

theorem usize_i32 {x : Aeneas.Std.I32} (h : 0 ≤ x.val) :
    (Aeneas.Std.IScalar.hcast .Usize x).val = x.val.toNat := by
  rw [Equiv.Loop.hcast_usize x h, Aeneas.Std.UScalar.ofNatCore_val_eq]

/-- A sum of offsets into a buffer, as a `usize`. -/
theorem usize_add_lt {x y : Aeneas.Std.Usize} (h : x.val + y.val < 2 ^ 32) :
    ∃ z : Aeneas.Std.Usize, (x + y : Aeneas.Std.Result Aeneas.Std.Usize) = .ok z ∧
      z.val = x.val + y.val := by
  refine spec_exists (Aeneas.Std.UScalar.add_spec ?_)
  rw [Aeneas.Std.UScalar.max_def]
  have h0 : 32 ≤ Aeneas.Std.UScalarTy.Usize.numBits := by
    show 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  have h1 := Nat.pow_le_pow_right (n := 2) (by decide) h0
  omega

end Equiv
