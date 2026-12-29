import StreamEquiv.TreeFill

/-! # A read into the ring

`stream_read_more` reads into the ring of the stream it reads from. The port
takes the ring out of the stream, hands the callee a stream without one and a
subslice of the ring as the caller's buffer, and puts the ring back. The C
side hands the callee the stream as it is and a pointer into the ring.
`Held.bare` is the stream without its ring, `Ring.writable` the ring as a
caller's buffer, and `Held.filled` the stream with the ring back in it.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b r : Nat} {pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums} {buf : List Aeneas.Std.U8} {e k : Nat}

theorem length_slice {s : List Aeneas.Std.U8} {i j : Nat} (h : j ≤ s.length) : (s.slice i j).length = j - i := by
  simp only [List.slice, List.length_take, List.length_drop]; omega

/-- The stream without its ring, with whatever the port has in its place. -/
theorem Held.bare (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {v' : stream_h.Stream}
    (hv : v' = withNums v n v'.buffer) : Bare wd K d m (.obj b 0) (.obj r 0) v' (b :: P) := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  refine ⟨⟨b, pp, P, rfl, rfl, ?_, ?_⟩, List.nodup_cons.mpr ⟨hnd.1.2, hnd.2.2⟩, fun i hi =>
    h.apart i (by simp only [List.mem_cons] at hi ⊢; exact hi.imp id .inr)⟩
  · rw [hv]; exact h.struct.withNums _ _
  · rw [hv]; exact h.back

/-- The ring is none of the stream's other blocks. -/
theorem Held.outside (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) (o : Int) :
    Outside K (b :: P) (.obj r o) := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rintro c i he
  cases he
  refine ⟨?_, (h.apart r (by simp)).2⟩
  simp only [List.mem_cons, not_or]
  exact ⟨fun h => hnd.1.1 h.symm, hnd.2.1⟩

theorem Ring.block (h : Ring m r buf e k) : ∃ blk, m.blocks[r]? = some blk ∧ blk.live = true ∧
    blk.data.size = buf.length ∧ blk.readonly = false ∧
    ∀ i, i < e → (hi : i < buf.length) → blk.data[i]? = some (byte buf[i]) := by
  obtain ⟨⟨⟨_, _, blk, he, hb, hl, h0, hsz, hd⟩, hs, -⟩, hro⟩ := h
  cases he
  rw [blockOf_eq hb] at hs hro
  refine ⟨blk, hb, hl, hs, hro, fun i h1 h2 => ?_⟩
  have := hd i (by rw [List.length_take]; omega)
  rw [List.getElem_take] at this
  simpa using this

/-- The ring as a caller's buffer. -/
theorem Ring.writable (h : Ring m r buf e k) {i l : Nat} (hl : i + l ≤ buf.length) :
    Host.Writable m (.obj r i) l 1 := by
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := h.block
  refine ⟨r, i, rfl, ?_⟩
  unfold AccessOk
  simp only [hb]
  exact ⟨h1, by omega, by omega, fun _ => h3, .inl (Nat.le_refl _)⟩

/-- A pointer into the ring. -/
theorem Ring.add (h : Ring m r buf e k) {i : Int} (h0 : 0 ≤ i) (hi : i ≤ buf.length) :
    (Ptr.add (.obj r 0) 1 i).run m = .ok (.obj r i, m) := by
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := h.block
  rw [run_add_if, if_pos]
  · simp
  · unfold AddOk
    simp only [hb]
    exact ⟨h1, by omega, by omega⟩

/-- The position after the last byte a ring has. -/
theorem Ring.pos {x y : Aeneas.Std.U32} {pos : Aeneas.Std.I32} (h : Ring m r buf e y.val)
    (hp : x &&& y = Aeneas.Std.IScalar.hcast .U32 pos) (h0 : 0 ≤ pos.val) :
    pos.val = (x.val % buf.length : Nat) := by
  obtain ⟨kk, hkk⟩ := h.1.2.2.2.1.1
  have h1 := h.1.2.2.1
  have := ImageOmega.and_mask x y (h1 ▸ hkk)
  have := Equiv.ImageOmega.u32_i32 pos
  rw [hp] at *
  rw [h1]
  omega

/-- A read of `x` bytes into the ring at the place after its end `e`. -/
theorem Ring.fill {A A' : List Nat} {i l : Nat} {x : Int} {t' : List Aeneas.Std.U8} (h : Ring m r buf e k)
    (hm : Moved m m' A A' (Span (.obj r i) x.toNat)) (hA : r ∉ A) (hi : i = e % buf.length)
    (hl : i + l ≤ buf.length) (hF : BufFilled m' (.obj r i) l x (buf.slice i (i + l)) t') (hx : 0 ≤ x) :
    Ring m' r (buf.setSlice! i t') (e + x.toNat) k := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h.block
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨blk', g1, g2, g3, g4⟩ := hm.old r hlt hA
  rw [(Array.getElem?_eq_some_iff.mp hb).2] at g2 g3 g4
  have hle := hF.le
  have ht : t'.length = l := by rw [hF.length, length_slice hl]; omega
  have hlen : (buf.setSlice! i t').length = buf.length := List.length_setSlice! _ _ _
  obtain ⟨hr, hs⟩ := h
  refine ⟨⟨⟨r, 0, blk', rfl, g1, ?_, Int.le_refl _, ?_, fun j hj => ?_⟩, ?_, by rw [hlen]; exact hr.2.2.1,
    by rw [hlen]; exact hr.2.2.2.1, hm.taLeaf hlt hA hr.2.2.2.2⟩, ?_⟩
  · rw [show blk'.live = blk.live by rw [← g2], h1]
  · rw [List.length_take, hlen, g3, h2]; push_cast; omega
  · rw [List.length_take, hlen] at hj
    have hmod := Nat.mod_lt e (show 0 < buf.length by omega)
    have h_edge : e < buf.length → e % buf.length = e := Nat.mod_eq_of_lt
    rw [List.getElem_take, show (0 : Int).toNat + j = j by simp]
    by_cases hin : i ≤ j ∧ j < i + x.toNat
    · obtain ⟨_, _, blk2, he, hb2, -, -, -, hd⟩ := hF.region
      cases he
      rw [g1] at hb2; cases hb2
      have := hd (j - i) (by rw [List.length_take]; omega)
      rw [show (i : Int).toNat + (j - i) = j by simp; omega] at this
      rw [this, List.getElem_take, List.getElem_setSlice!_middle _ _ _ _ ⟨hin.1, by omega, by omega⟩]
    · rw [g4 j (fun hc => hin ⟨by have := hc.2.1; omega, by have := hc.2.2; omega⟩)]
      rw [h4 j (by omega) (by omega)]
      congr 2
      by_cases h5 : j < i
      · exact (List.getElem_setSlice!_prefix _ _ _ _ ⟨h5, by omega⟩).symm
      by_cases h6 : j < i + l
      · rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
        have h7 : t'[j - i]? = (buf.slice i (i + l))[j - i]? := by
          have := congrArg (fun y => y[j - i - x.toNat]?) hF.rest
          simp only [List.getElem?_drop] at this
          rwa [show x.toNat + (j - i - x.toNat) = j - i by omega] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [length_slice hl]; omega)] at h7
        rw [Option.some.inj h7]
        simp [List.slice, List.getElem_take, List.getElem_drop, show i + (j - i) = j by omega]
      · exact (List.getElem_setSlice!_suffix _ _ _ _ ⟨by omega, by omega⟩).symm
  · rw [blockOf_eq g1, g3, h2, hlen]
  · rw [blockOf_eq g1, show blk'.readonly = blk.readonly by rw [← g2], h3]

/-- A ring has what it had when its end moves back by whole turns. -/
theorem Ring.stop (h : Ring m r buf e k) {e' : Nat} (he : e' ≤ e ∨ buf.length ≤ e) : Ring m r buf e' k := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, h2⟩, h3⟩
  rcases he with he | he
  · have := region_sub (o' := 0) h1 0 (min e' buf.length) (by simp) (by rw [List.length_take]; omega)
    rw [List.drop_zero, List.take_take, Nat.min_eq_left (by omega)] at this
    rwa [List.take_eq_take_min]
  · rw [List.take_of_length_le he] at h1
    have := region_sub (o' := 0) h1 0 (min e' buf.length) (by simp) (by omega)
    rw [List.drop_zero] at this
    rwa [List.take_eq_take_min]

theorem Held.stop (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {e' : Nat}
    (he : e' ≤ e ∨ buf.length ≤ e) : Held init wd K d m0 N0 W b r pp P v n buf e' k m :=
  ⟨h.struct, h.ring.stop he, h.back, h.nodup, h.apart, h.kept, h.moved⟩

/-- The state after a callee read `x` bytes into the ring. -/
theorem Held.filled (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {i l : Nat} {x : Int}
    {t' : List Aeneas.Std.U8} {v' : stream_h.Stream}
    (hb : Bare wd K d m' (.obj b 0) (.obj r 0) v' N)
    (hm : Moved m m' (b :: P) N (Span (.obj r i) x.toNat)) (hi : i = e % buf.length)
    (hl : i + l ≤ buf.length) (hF : BufFilled m' (.obj r i) l x (buf.slice i (i + l)) t') (hx : 0 ≤ x) :
    ∃ pp' P', Held init wd K d m0 N0 W b r pp' P' v' (numsOf v') (buf.setSlice! i t') (e + x.toNat) k m' := by
  have hro := (h.outside i) r i rfl
  have hrK := hro.2
  have hW : ∀ c j, Span (.obj r i) x.toNat c j → ¬ K c := by rintro c j ⟨rfl, -⟩; exact hrK
  have hk := h.kept.moved hm (fun i hi => (h.apart i (by simp at hi ⊢; exact hi.imp id .inr)).2) hW
  have hr := h.ring.fill hm hro.1 hi hl hF hx
  have hrN : r ∉ N := fun hc => (hm.own r hc).elim hro.1 fun h1 => by
    have := (h.apart r (by simp)).1; omega
  obtain ⟨⟨b', pp', P', he, rfl, g1, g2⟩, g4, g5⟩ := hb
  cases he
  simp only [List.nodup_cons, List.mem_cons, not_or] at g4 hrN
  refine ⟨pp', P', g1, hr, g2, ?_, fun c hc => ?_, hk, h.moved.trans ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun h => hrN.1 h.symm, g4.1⟩, hrN.2, g4.2⟩
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact g5 _ (by simp)
    · exact ⟨hm.lt (h.apart _ (by simp)).1, hrK⟩
    · exact g5 _ (by simp [hc])
  · refine hm.widen ?_ ?_ ?_ ?_ ?_
    · simp only [List.mem_cons]; exact fun i hi => hi.imp id .inr
    · simp only [List.mem_cons]; exact fun i hi => hi.imp id .inr
    · simp only [List.mem_cons]
      rintro c (rfl | rfl | hc)
      · exact .inl (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inl (.inr hc)
    · simp only [List.mem_cons, not_or]
      rintro c (rfl | rfl | hc) h1
      · exact absurd rfl h1.1
      · exact absurd rfl h1.2.1
      · exact .inr hc
    · rintro c j ⟨rfl, -⟩; exact .inl (by simp)

/-! ## The port's side -/

/-- A sum of `i32`s that is one. -/
theorem i32_sum {x y : Aeneas.Std.I32} (h : -2 ^ 31 ≤ x.val + y.val ∧ x.val + y.val < 2 ^ 31) :
    ∃ z : Aeneas.Std.I32, (x + y : Aeneas.Std.Result Aeneas.Std.I32) = .ok z ∧ z.val = x.val + y.val := by
  refine spec_exists (Aeneas.Std.IScalar.add_spec ?_ ?_)
  · rw [Aeneas.Std.IScalar.min_def]; exact h.1
  · rw [Aeneas.Std.IScalar.max_def]; change _ ≤ (2 : Int) ^ 31 - 1; omega

/-- A range of a vector as a slice, and the vector with bytes put back in
its place. -/
theorem port_vec_mut {t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {i j : Aeneas.Std.Usize}
    (h : i.val ≤ j.val ∧ j.val ≤ t.val.length) :
    ∃ back : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8,
      Aeneas.Std.alloc.vec.Vec.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) t
          { start := i, «end» := j } =
        .ok (.from (t.val.slice i.val j.val) (by scalar_tac), back) ∧
      ∀ s', (back s').val = List.setSlice! t.val i.val s'.val := by
  refine ⟨fun s' => ⟨.from (List.setSlice! t.val i.val s'.val) (by simp)⟩, ?_, fun s' => ?_⟩
  · simp only [Aeneas.Std.alloc.vec.Vec.index_mut, Aeneas.Std.core.slice.index.Slice.index_mut,
      Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
    rw [if_pos (show i ≤ j ∧ j.val ≤ t.slice.length from h)]
    simp only [Aeneas.Std.bind_tc_ok]
    rfl
  · change (Aeneas.Std.Slice.from (List.setSlice! t.val i.val s'.val) _).val = _
    rw [Aeneas.Std.Slice.from_val]

end Equiv.StreamGen
