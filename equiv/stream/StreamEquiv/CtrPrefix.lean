import Equiv.LavfPort
import Equiv.SimCtr
import Equiv.Regrow
import Equiv.CStrMoved

/-!
# The port's keystream over part of a buffer

`stream_aes_ctr.c`'s `fill_buffer` hands `apply_keystream` the caller's whole
buffer and the number of bytes the read left there. Past those the C side's
bytes are unknown. The port's function changes the first `len` bytes alone:
on `d ++ t` it does what it does on `d`, and leaves `t` (`keystream_prefix`).
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice Result)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

/-- Two continuations that agree on what a call returned. -/
theorem congr_ok {α β : Type} {x : Result α} {f g : α → Result β} (h : ∀ a, x = .ok a → f a = g a) :
    Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x using Aeneas.Std.Result.cases with
  | ret a =>
    show Aeneas.Std.bind (.ok a) f = Aeneas.Std.bind (.ok a) g
    rw [Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    exact h a rfl
  | vis e k =>
    show (Result.vis e k >>= f) = (Result.vis e k >>= g)
    rw [Aeneas.Std.bind_tc_vis, Aeneas.Std.bind_tc_vis]
    refine congrArg (Result.vis e) (funext fun y => ?_)
    cases e <;> exact y.elim
  | div =>
    show (Result.div >>= f) = (Result.div >>= g)
    simp

theorem i32_bounds (x : Aeneas.Std.I32) : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 := by
  have := x.hBounds
  simpa using this

theorem iadd_val {x y z : Aeneas.Std.I32} (h : (x + y : Result Aeneas.Std.I32) = .ok z) : z.val = x.val + y.val := by
  have := Aeneas.Std.IScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

theorem iadd_in {x y : Aeneas.Std.I32} (h1 : -2 ^ 31 ≤ x.val + y.val) (h2 : x.val + y.val < 2 ^ 31) :
    ∃ z, (x + y : Result Aeneas.Std.I32) = .ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz⟩  : ∃ z, (x + y : Result Aeneas.Std.I32) = .ok z := ⟨_, Moved.iadd_some x y h1 h2⟩
  exact ⟨z, hz, iadd_val hz⟩

theorem isub_val {x y z : Aeneas.Std.I32} (h : (x - y : Result Aeneas.Std.I32) = .ok z) : z.val = x.val - y.val := by
  have := Aeneas.Std.IScalar.sub_equiv x y
  rw [h, Result.match.ok] at this
  exact this.2.1

/-- `d ++ t`, where that is no longer than a slice may be. -/
def ext (t : List Aeneas.Std.U8) (d : Slice Aeneas.Std.U8) : Slice Aeneas.Std.U8 :=
  if h : (d.val ++ t).length ≤ Aeneas.Std.Usize.max then .from (d.val ++ t) h else d

theorem ext_val {t : List Aeneas.Std.U8} {d : Slice Aeneas.Std.U8}
    (h : (d.val ++ t).length ≤ Aeneas.Std.Usize.max) : (ext t d).val = d.val ++ t := by
  unfold ext
  rw [dif_pos h]
  exact Slice.from_val ..

section
variable {t : List Aeneas.Std.U8} {d : Slice Aeneas.Std.U8}

theorem ext_index (h : (d.val ++ t).length ≤ Aeneas.Std.Usize.max) {i : Aeneas.Std.Usize} (hi : i.val < d.length) :
    Slice.index_usize (ext t d) i = Slice.index_usize d i := by
  have e : (ext t d)[i]? = d[i]? := by
    show (ext t d).val[i.val]? = d.val[i.val]?
    rw [ext_val h, List.getElem?_append_left hi]
  unfold Slice.index_usize
  rw [e]

theorem ext_update (h : (d.val ++ t).length ≤ Aeneas.Std.Usize.max) {i : Aeneas.Std.Usize} (hi : i.val < d.length)
    (x : Aeneas.Std.U8) : ∃ d1, Slice.update d i x = .ok d1 ∧ d1.length = d.length ∧
      Slice.update (ext t d) i x = .ok (ext t d1) := by
  have h1 : d.val[i.val]? = some d.val[i.val] := List.getElem?_eq_getElem hi
  have h2 : (ext t d).val[i.val]? = some d.val[i.val] := by
    rw [ext_val h, List.getElem?_append_left hi, h1]
  have hl : (d.val.set i.val x).length ≤ Aeneas.Std.Usize.max := by
    rw [List.length_set]
    exact d.property
  refine ⟨.from (d.val.set i.val x) hl, ?_, ?_, ?_⟩
  · unfold Slice.update
    rw [h1]
  · show (Slice.from _ _).val.length = _
    rw [Slice.from_val, List.length_set]
  · unfold Slice.update
    rw [h2]
    refine congrArg Result.ok (Slice.ext _ _ ?_)
    have hv : (Slice.from (d.val.set i.val x) hl).val = d.val.set i.val x := Slice.from_val ..
    have hv2 := ext_val (t := t) (d := Slice.from (d.val.set i.val x) hl) (by rw [hv]; simpa using h)
    refine (Slice.from_val ..).trans ?_
    rw [hv2, hv, ext_val h, List.set_append_left _ _ hi]

/-- `xor_keystream` on `d ++ t`. -/
theorem xor_prefix {ks : Slice Aeneas.Std.U8} {at' : Aeneas.Std.Usize} {off n : Aeneas.Std.I32} :
    ∀ (k : Nat) (i : Aeneas.Std.I32) (d : Slice Aeneas.Std.U8), (n.val - i.val).toNat = k → 0 ≤ i.val →
      at'.val + n.val ≤ d.length → (d.val ++ t).length ≤ Aeneas.Std.Usize.max →
      stream_aes_ctr.xor_keystream_loop (ext t d) at' ks off n i =
        Aeneas.Std.bind (stream_aes_ctr.xor_keystream_loop d at' ks off n i) fun y => .ok (ext t y) := by
  intro k
  induction k with
  | zero =>
    intro i d hk h0 hb hm
    have hn : ¬ i < n := fun h => by
      have : i.val < n.val := h
      omega
    rw [stream_aes_ctr.xor_keystream_loop, ite_eq_right hn]
    rw [stream_aes_ctr.xor_keystream_loop, ite_eq_right hn, Aeneas.Std.bind_ok]
  | succ k ih =>
    intro i d hk h0 hb hm
    have hn : i < n := by
      show i.val < n.val
      omega
    have hn' : i.val < n.val := hn
    rw [stream_aes_ctr.xor_keystream_loop, ite_eq_left hn]
    conv => rhs; rw [stream_aes_ctr.xor_keystream_loop, ite_eq_left hn]
    simp only [Aeneas.Std.bind_assoc]
    refine step_congr _ fun i1 => step_congr _ fun i2 => step_congr _ fun i3 => ?_
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    have hc : ((Aeneas.Std.IScalar.hcast .Usize i).val : Int) = i.val   := by
      rw [Equiv.Loop.hcast_usize i h0, Aeneas.Std.UScalar.ofNatCore_val_eq]
      omega
    obtain ⟨i5, h5, h5v⟩ := usize_add_in d (a := at') (b := Aeneas.Std.IScalar.hcast .Usize i) (by omega)
    have hi5 : i5.val < d.length := by omega
    simp only [h5, Aeneas.Std.bind_ok]
    rw [ext_index hm hi5]
    refine step_congr _ fun i6 => ?_
    obtain ⟨d1, hu1, hu2, hu3⟩ := ext_update hm hi5 (i6 ^^^ i3)
    rw [hu1, hu3, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    have hn31 : n.val < 2 ^ 31 := (i32_bounds n).2
    obtain ⟨i8, h8, h8v⟩ := iadd_in (x := i) (y := 1#i32) (by simp; omega) (by simp; omega)
    rw [h8, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
    have h8v' : i8.val = i.val + 1 := by simpa using h8v
    have hl : d1.val.length = d.val.length := hu2
    exact ih i8 d1 (by omega) (by omega) (by rw [hu2]; exact hb) (by
      rw [List.length_append, hl, ← List.length_append]; exact hm)

/-- It keeps the length. -/
theorem xor_length {ks : Slice Aeneas.Std.U8} {at' : Aeneas.Std.Usize} {off n : Aeneas.Std.I32} :
    ∀ (k : Nat) (i : Aeneas.Std.I32) (d y : Slice Aeneas.Std.U8), (n.val - i.val).toNat = k →
      stream_aes_ctr.xor_keystream_loop d at' ks off n i = .ok y → y.length = d.length := by
  intro k
  induction k with
  | zero =>
    intro i d y hk h
    have hn : ¬ i < n := fun h => by
      have : i.val < n.val := h
      omega
    rw [stream_aes_ctr.xor_keystream_loop, ite_eq_right hn] at h
    cases Aeneas.Std.Result.ok_injective h
    rfl
  | succ k ih =>
    intro i d y hk h
    have hn : i < n := by
      show i.val < n.val
      omega
    rw [stream_aes_ctr.xor_keystream_loop, ite_eq_left hn] at h
    obtain ⟨i1, -, h⟩ := r_bind_ok h
    obtain ⟨i2, -, h⟩ := r_bind_ok h
    obtain ⟨i3, -, h⟩ := r_bind_ok h
    obtain ⟨i4, -, h⟩ := r_bind_ok h
    obtain ⟨i5, -, h⟩ := r_bind_ok h
    obtain ⟨i6, -, h⟩ := r_bind_ok h
    obtain ⟨i7, -, h⟩ := r_bind_ok h
    obtain ⟨d1, h1, h⟩ := r_bind_ok h
    obtain ⟨i8, h8, h⟩ := r_bind_ok h
    have hv : i8.val = i.val + 1 := by simpa using iadd_val h8
    have h2 : d1.length = d.length := by
      unfold Slice.update at h1
      split at h1
      · cases congrArg Result.match h1
      · cases Aeneas.Std.Result.ok_injective h1
        show (Slice.from _ _).val.length = _
        rw [Slice.from_val, List.length_set]
    exact (ih i8 d1 y (by omega) h).trans h2

/-- `apply_keystream`'s loop on `d ++ t`. -/
theorem loop_prefix {ci : aes.AvAes} {hi lo : Aeneas.Std.U64} :
    ∀ (k : Nat) (len off : Aeneas.Std.I32) (ix : Aeneas.Std.U64) (at' : Aeneas.Std.Usize)
      (ks : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (d : Slice Aeneas.Std.U8), len.val.toNat ≤ k →
      0 ≤ off.val → off.val < 4096 → at'.val + len.val.toNat ≤ d.length →
      (d.val ++ t).length ≤ Aeneas.Std.Usize.max →
      stream_aes_ctr.apply_keystream_with_loop ci (ext t d) ks hi lo ix off len at' =
        Aeneas.Std.bind (stream_aes_ctr.apply_keystream_with_loop ci d ks hi lo ix off len at') fun y => .ok (ext t y) := by
  intro k
  induction k with
  | zero =>
    intro len off ix at' ks d hk h0 h1 hb hm
    have hn : ¬ len > 0#i32 := fun h => by
      have : (0#i32 : Aeneas.Std.I32).val < len.val := h
      simp at this
      omega
    rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_right hn]
    rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_right hn, Aeneas.Std.bind_ok]
  | succ k ih =>
    intro len off ix at' ks d hk h0 h1 hb hm
    by_cases hn : len > 0#i32
    rotate_left
    · rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_right hn]
      rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_right hn, Aeneas.Std.bind_ok]
    have hn' : 0 < len.val := by
      have : (0#i32 : Aeneas.Std.I32).val < len.val := hn
      simpa using this
    rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_left hn]
    conv => rhs; rw [stream_aes_ctr.apply_keystream_with_loop, ite_eq_left hn]
    simp only [Aeneas.Std.bind_assoc, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair,
      Aeneas.Std.alloc.vec.Vec.deref_mut, stream_aes_ctr.xor_keystream]
    refine congr_ok fun i hi => congr_ok fun n hmin => ?_
    have hiv : i.val = 4096 - off.val := by simpa using isub_val hi
    have hnv : 0 < n.val ∧ n.val ≤ len.val := by
      unfold stream.min_int at hmin
      split at hmin
      · rename_i hc
        have hc' : i.val < len.val := hc
        cases Aeneas.Std.Result.ok_injective hmin
        omega
      · cases Aeneas.Std.Result.ok_injective hmin
        omega
    refine step_congr _ fun i1 => step_congr _ fun i2 => step_congr _ fun bl => step_congr _ fun s1 =>
      step_congr _ fun s3 => ?_
    rw [xor_prefix (t := t) _ 0#i32 d rfl (by simp) (by omega) hm, Aeneas.Std.bind_assoc]
    refine congr_ok fun d1 hd1 => ?_
    have hl : d1.length = d.length := xor_length _ 0#i32 d d1 rfl hd1
    have hl' : d1.val.length = d.val.length := hl
    rw [Aeneas.Std.bind_ok]
    refine congr_ok fun at1 ha => congr_ok fun len1 hlen => ?_
    have hcn : ((Aeneas.Std.IScalar.hcast .Usize n).val : Int) = n.val := by
      rw [Equiv.Loop.hcast_usize n (by omega), Aeneas.Std.UScalar.ofNatCore_val_eq]
      omega
    obtain ⟨at2, h2, h2v⟩ := usize_add_in d (a := at') (b := Aeneas.Std.IScalar.hcast .Usize n) (by omega)
    obtain rfl : at2 = at1 := Aeneas.Std.Result.ok_injective (h2.symm.trans ha)
    have hlv : len1.val = len.val - n.val := isub_val hlen
    exact ih len1 0#i32 _ at2 _ d1 (by omega) (by simp) (by simp) (by rw [hl]; omega) (by
      rw [List.length_append, hl', ← List.length_append]; exact hm)

/-- `apply_keystream` on `d ++ t` for no more bytes than `d` has. -/
theorem keystream_prefix {p : stream_aes_ctr.Priv} {pos : Aeneas.Std.U64} {len : Aeneas.Std.I32}
    (hb : len.val ≤ d.length) (hm : (d.val ++ t).length ≤ Aeneas.Std.Usize.max) :
    stream_aes_ctr.apply_keystream p pos (ext t d) len =
      Aeneas.Std.bind (stream_aes_ctr.apply_keystream p pos d len) fun y => .ok (ext t y) := by
  unfold stream_aes_ctr.apply_keystream stream_aes_ctr.apply_keystream_with
  cases p.aes with
  | none =>
    simp only [Aeneas.Std.bind_fail]
  | some ci =>
    simp only [Aeneas.Std.bind_assoc, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    refine step_congr _ fun ks => step_congr _ fun hi => step_congr _ fun lo => step_congr _ fun ix => congr_ok fun o ho => ?_
    have ho' : o.val < 16 := by
      obtain ⟨z, hz, hv⟩ := spec_exists (Aeneas.Std.UScalar.rem_spec pos (y := 16#u64) (by decide))
      cases Aeneas.Std.Result.ok_injective (hz.symm.trans ho)
      rw [hv]
      exact Nat.mod_lt _ (by simp)
    have ho2 : (Aeneas.Std.UScalar.hcast .I32 o).val = (o.val : Int) := by
      rw [Aeneas.Std.UScalar.hcast_val_eq]
      simp only [Aeneas.Std.IScalarTy.numBits]
      rw [Int.bmod_def]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      omega
    exact loop_prefix _ len _ _ 0#usize _ d (Nat.le_refl _) (by omega) (by omega) (by simp; omega) hm

end

end Equiv.StreamGen
