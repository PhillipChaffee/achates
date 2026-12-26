import StreamEquiv.TreeCallee
import Equiv.TaGrow

/-! # Reads one after another into a caller's buffer

`Reads` is the state of a loop that fills the buffer at `p` part by part:
the stream as it is now, and the first `k` bytes read. `Wrote.more` adds
what one more call read into the rest.
-/

namespace Equiv.StreamGen
open Achates rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 M M' m : Mem}
  {N0 N N' : List Nat} {c : Nat} {o : Int} {p : Ptr} {len k x : Int} {t t1 t2 : List Aeneas.Std.U8}

/-- Nothing read yet. -/
theorem Wrote.start {l al : Nat} (hw : Host.Writable m0 p l al) (hl : len.toNat = l) (h0 : 0 ≤ len)
    (ho : Outside K N0 p) (t : List Aeneas.Std.U8) : Wrote K m0 N0 p len t m0 N0 0 t := by
  subst hl
  exact ⟨Moved.refl _ _ _, BufFilled.none' hw h0 (Int.le_refl _) t, ho, Int.le_refl _⟩

/-- A read into the bytes past the first `k`. -/
theorem Wrote.more (h : Wrote K m0 N0 (.obj c o) len t M N k t1)
    (h' : Wrote K M N (.obj c (o + k)) (len - k) (t1.drop k.toNat) M' N' x t2) (hlen : len ≤ t.length) :
    Wrote K m0 N0 (.obj c o) len t M' N' (k + x) (t1.setSlice! k.toNat t2) := by
  have h0 := h.nonneg
  have h1 := h'.nonneg
  have hc := (h.out c o rfl).1
  refine ⟨?_, h.filled.into h0 h'.filled h1 hlen ?_, fun b i he => ?_, by omega⟩
  · refine Moved.trans (h.moved.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h)
      (fun _ h _ => h) (fun i j hj => .inr ?_)) (h'.moved.widen (fun _ h => h) (fun _ h => h)
      (fun _ h => .inl h) (fun _ h _ => h) (fun i j hj => .inr ?_))
    · obtain ⟨e, g1, g2⟩ := hj
      exact ⟨e, g1, by omega⟩
    · obtain ⟨e, g1, g2⟩ := hj
      exact ⟨e, by omega, by omega⟩
  · exact (h.filled.moved h'.moved hc fun j _ hj hs => by
      obtain ⟨-, g1, -⟩ := hs
      omega).region
  · cases he
    exact h'.out c (o + k) rfl

theorem Wrote.next {l k' : Int} {s1 t3 : List Aeneas.Std.U8} (h : Wrote K m0 N0 (.obj c o) len t M N k t1)
    (h' : Wrote K M N (.obj c (o + k)) l s1 M' N' x t2) (hlen : len ≤ t.length) (hl : l = len - k)
    (hs : s1 = t1.drop k.toNat) (ht : t3 = t1.setSlice! k.toNat t2) (hk : k' = k + x) :
    Wrote K m0 N0 (.obj c o) len t M' N' k' t3 := by
  subst hl hs ht hk
  exact h.more h' hlen

/-- The state of a loop that has read `k` of the `len` bytes at `p`. -/
def Reads (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (N0 : List Nat)
    (p : Ptr) (len : Int) (t : List Aeneas.Std.U8) (b : Nat) (v : stream_h.Stream) (k : Int)
    (t' : List Aeneas.Std.U8) (M : Mem) : Prop :=
  ∃ r pp P, Wrote K m0 N0 p len t M (b :: r :: P) k t' ∧
    Held init wd K d M (b :: r :: P) Nowhere b r pp P v (numsOf v) v.buffer.val v.buf_end.val v.buffer_mask.val M

/-- The rest of a slice, and the slice with bytes put back in its place. -/
theorem port_slice_from {t : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize} (h : i.val ≤ t.length) :
    ∃ (s1 : Aeneas.Std.Slice Aeneas.Std.U8) (back : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8),
      Aeneas.Std.core.slice.index.Slice.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) t { start := i } =
        .ok (s1, back) ∧ (s1.val = t.val.drop i.val ∧ s1.length + i.val = t.length) ∧ ∀ s', (back s').val = List.setSlice! t.val i.val s'.val := by
  refine ⟨t.drop i, fun s' => .from (t.val.setSlice! i.val s'.val) (by simp), ?_, ⟨by simp, ?_⟩, fun s' => ?_⟩
  · simp only [Aeneas.Std.core.slice.index.Slice.index_mut,
      Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [if_pos (show i.val ≤ t.length from h)]
  · have : (t.drop i).val = t.val.drop i.val := by simp
    change (t.drop i).val.length + i.val = t.val.length
    rw [this, List.length_drop]
    exact Nat.sub_add_cancel h
  · rw [Aeneas.Std.Slice.from_val]

/-- The rest of a buffer that the port only reads. -/
theorem port_slice_at {t : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize} (h : i.val ≤ t.length) :
    ∃ s1 : Aeneas.Std.Slice Aeneas.Std.U8,
      Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) t { start := i } =
        .ok s1 ∧ s1.val = t.val.drop i.val ∧ s1.length + i.val = t.length := by
  refine ⟨t.drop i, ?_, by simp, ?_⟩
  · simp only [Aeneas.Std.core.slice.index.Slice.index,
      Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    rw [if_pos (show i.val ≤ t.length from h)]
  · have : (t.drop i).val = t.val.drop i.val := by simp
    change (t.drop i).val.length + i.val = t.val.length
    rw [this, List.length_drop]
    exact Nat.sub_add_cancel h

/-- What a callee is given of the caller's bytes, by the port's rest of them. -/
theorem region_part {m : Mem} {p : Ptr} {n : Nat} {t s1 : List Aeneas.Std.U8} {q : Prop} (h : s1 = t ∧ q)
    (hr : Region m p (t.take n)) : Region m p (s1.take n) := h.1 ▸ hr

/-- Whether a stream's `write_buffer` is null, as the port asks it. -/
theorem port_has_write (v : rmpv_stream.stream_h.Stream) :
    rmpv_stream.backend.has_write_buffer v = .ok (decide (fn_backend_WriteBufferFn v.write_buffer ≠ .null)) := by
  unfold rmpv_stream.backend.has_write_buffer
  cases v.write_buffer <;> rfl

/-- A place in a buffer moved on. -/
theorem port_place {i j : Aeneas.Std.Usize} (h : i.val + j.val < 2 ^ 32) :
    ∃ z : Aeneas.Std.Usize, (i + j : Aeneas.Std.Result Aeneas.Std.Usize) = .ok z ∧ z.val = i.val + j.val := by
  refine spec_exists (Aeneas.Std.Usize.add_spec ?_)
  exact Nat.le_trans (Nat.le_of_lt_succ h) (by scalar_tac : 4294967295 ≤ Aeneas.Std.Usize.max)

end Equiv.StreamGen
