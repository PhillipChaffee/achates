import Equiv.FrameSteps
import Equiv.StructFrame
import StreamRec

/-!
# The port's side of `stream_aes_ctr.rs`

What `parse_url` returns for the stream (`opened`), and what its two callees
of its own do: `av_aes_init` gives a state for every key size `parse_params`
lets through, and the loop copies the counter block.
-/
namespace Equiv.CtrPort
open Aeneas.Std (Slice U8 I32 Usize Array Result)
open rmpv_stream

/-- The stream `st` with `p` for its `priv` and the path `path`, the rest as
it was. -/
def opened : stream_h.Stream → stream_aes_ctr.Priv → Aeneas.Std.alloc.vec.Vec U8 → stream_h.Stream
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 _ a12 _ a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25
      a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39, p, path =>
    .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (.AesCtr p) a12 path a14 a15 a16 a17 a18 a19 a20 a21 a22
      a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39

/-- The port's copy of a string. -/
theorem clone_bytes (v : Aeneas.Std.alloc.vec.Vec U8) :
    Aeneas.Std.alloc.vec.CloneVec.clone Aeneas.Std.core.clone.CloneU8 v = .ok v := by
  unfold Aeneas.Std.alloc.vec.CloneVec.clone
  simp only [Aeneas.Std.Slice.clone, list_clone_u8, Aeneas.Std.bind_ok, result_bind_ok]
  congr 1
  refine (Aeneas.Std.alloc.vec.Vec.eq_iff _ _).mpr ?_
  exact Aeneas.Std.Slice.from_val _ _

/-- A C string of a vector's bytes, read through the vector's slice. -/
theorem cstr_deref {m : Achates.Mem} {p : Achates.Ptr} {v : Aeneas.Std.alloc.vec.Vec U8}
    (h : IsCStr m p v.slice) : IsCStr m p (Aeneas.Std.alloc.vec.Vec.deref v) := by
  have e : (Aeneas.Std.alloc.vec.Vec.deref v).val = v.val := by
    simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  unfold IsCStr at h ⊢
  rw [e]
  have e2 : v.slice.val = v.val := by
    first | exact Aeneas.Std.Slice.from_val .. | (unfold Aeneas.Std.alloc.vec.Vec.slice; simp) | rfl
  exact e2 ▸ h

theorem deref_len (v : Aeneas.Std.alloc.vec.Vec U8) :
    (Aeneas.Std.alloc.vec.Vec.deref v).length = v.length := by
  show (Aeneas.Std.alloc.vec.Vec.deref v).val.length = v.val.length
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]

theorem bind_ne_none {α β : Type} {x : Result α} {f : α → Result (Option β)}
    (h : ∀ a, f a ≠ .ok none) : (x >>= f) ≠ .ok none := by
  intro he
  obtain ⟨a, -, ha⟩ := Equiv.bind_eq_ok he
  exact h a ha

/-- `av_aes_init` with a key of 128, 192 or 256 bits gives a state. -/
theorem init_ne_none {s : Slice U8} {bits : I32} (h : bits = 128#i32 ∨ bits = 192#i32 ∨ bits = 256#i32) :
    aes.av_aes_init s bits ≠ .ok none := by
  unfold aes.av_aes_init
  rcases h with rfl | rfl | rfl
  all_goals
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, reduceIte]
    repeat refine bind_ne_none fun _ => ?_
    simp

theorem index_inv {α : Type} {v : Aeneas.Std.alloc.vec.Vec α} {i : Usize} {x : α}
    (h : Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok x) : ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [Aeneas.Std.alloc.vec.Vec.index_slice_index] at h
  unfold Aeneas.Std.alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have hy : v.val[i.val]? = some y := hy
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hy
    exact ⟨h1, h2.symm⟩

/-- The loop that copies the counter block: from `i` on, the vector's bytes. -/
theorem copy_iv (iv : Aeneas.Std.alloc.vec.Vec U8) (a a' : Array U8 16#usize) (i : Usize)
    (h : stream_aes_ctr.parse_url_loop iv a i = .ok a')
    (hi : i.val ≤ 16) (hp : a.val.take i.val = iv.val.take i.val) (hl : i.val ≤ iv.val.length) :
    16 ≤ iv.val.length ∧ a'.val = iv.val.take 16 := by
  have hB : stream_aes_ctr.BLOCKSIZE.val = 16 := by unfold stream_aes_ctr.BLOCKSIZE; rfl
  have ha : a.val.length = 16 := a.property
  generalize hn : 16 - i.val = n
  induction n generalizing a i with
  | zero =>
    rw [stream_aes_ctr.parse_url_loop, if_neg (by simp only [Aeneas.Std.UScalar.lt_equiv]; omega)] at h
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have hi' : i.val = 16 := by omega
    rw [hi', List.take_of_length_le (by omega)] at hp
    exact ⟨by omega, hp⟩
  | succ n ih =>
    rw [stream_aes_ctr.parse_url_loop, if_pos (by simp only [Aeneas.Std.UScalar.lt_equiv]; omega)] at h
    obtain ⟨x, hx, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨a1, h1, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨i2, h2, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨hlt, hxe⟩ := index_inv hx
    obtain ⟨h1, -⟩ := Equiv.r_update_ok h1
    have h2 := Equiv.r_uadd_ok h2
    have h2 : i2.val = i.val + 1 := h2
    refine ih a1 i2 h (by omega) ?_ (by omega) a1.property (by omega)
    rw [h2, h1]
    apply List.ext_getElem?
    intro j
    have hj := congrArg (·[j]?) hp
    simp only [List.getElem?_take] at hj ⊢
    rcases Nat.lt_trichotomy j i.val with h3 | h3 | h3
    · rw [if_pos (by omega), if_pos (by omega), List.getElem?_set_ne (by omega)]
      rwa [if_pos h3, if_pos h3] at hj
    · subst h3
      rw [if_pos (by omega), if_pos (by omega), List.getElem?_set_self (by omega),
        List.getElem?_eq_getElem hlt, hxe]
    · rw [if_neg (by omega), if_neg (by omega)]

end Equiv.CtrPort
