import Equiv.PrintPort
import Equiv.ArrayMember
import Equiv.Offsets
import Equiv.SimIcyRun
/-!
# The port's parser of an ICY stream

What `icy_data`, `icy_len` and `icy_meta` of `crates/stream/src/network.rs`
return, a state of the parser each: the numbers by their values, the
metadata collected and the text made of it by their bytes.
-/
namespace Equiv.IcyPort
open Aeneas.Std (Slice U8 U64 Usize UScalar Result)
open rmpv_stream.network

theorem set_setSlice {l xs : List U8} {k : Nat} (x : U8) (h : k + 1 + xs.length ≤ l.length) :
    (l.set k x).setSlice! (k + 1) xs = l.setSlice! k (x :: xs) := by
  apply List.ext_getElem?
  intro j
  have h2 : (x :: xs).length = xs.length + 1 := List.length_cons
  have h3 : (l.set k x).length = l.length := List.length_set ..
  rcases Nat.lt_trichotomy j k with hj | rfl | hj
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
      List.setSlice!_getElem?_prefix _ _ _ _ hj, List.getElem?_set_ne (by omega)]
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
      List.setSlice!_getElem?_middle _ _ _ _ (by omega), List.getElem?_set_self (by omega),
      Nat.sub_self, List.getElem?_cons_zero]
  · by_cases hj' : j < k + 1 + xs.length
    · rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega),
        List.setSlice!_getElem?_middle _ _ _ _ (by omega),
        show j - k = (j - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega),
        List.setSlice!_getElem?_suffix _ _ _ _ (by omega), List.getElem?_set_ne (by omega)]

theorem slice_cons {l : List U8} {a b : Nat} (h : a < b) (hb : b ≤ l.length) :
    l.slice a b = l[a] :: l.slice (a + 1) b := by
  unfold List.slice
  rw [List.drop_eq_getElem_cons (by omega), show b - a = (b - (a + 1)) + 1 by omega,
    List.take_succ_cons]

theorem usize_sub {x y : Usize} (h : y.val ≤ x.val) :
    ∃ z : Usize, (x - y : Result Usize) = .ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, h1⟩ := spec_exists (Usize.sub_spec h)
  exact ⟨z, hz, by omega⟩

theorem usize_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y : Result Usize) = .ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, h1⟩ := spec_exists (Usize.add_spec h)
  exact ⟨z, hz, by omega⟩

/-- The metadata's bytes, copied one by one. -/
theorem copy_loop (i : Usize) (buf : Slice U8) (pos take : Usize) (hi : i.val + take.val ≤ 4081)
    (hp : pos.val + take.val ≤ buf.length) :
    ∀ (d : Nat) (n : Usize) (a : Aeneas.Std.Array U8 4081#usize), take.val - n.val = d → n.val ≤ take.val →
      ∃ a', icy_meta_loop i a buf pos take n = .ok a' ∧
        a'.val = a.val.setSlice! (i.val + n.val) (buf.val.slice (pos.val + n.val) (pos.val + take.val)) := by
  have hbuf := buf.property
  intro d
  induction d with
  | zero =>
    intro n a hd hn
    rw [icy_meta_loop, if_neg (by show ¬ (n.val < take.val); omega)]
    refine ⟨a, rfl, ?_⟩
    rw [show n.val = take.val by omega]
    simp [List.slice, List.setSlice!]
  | succ d ih =>
    intro n a hd hn
    have hlt : n.val < take.val := by omega
    have hbl : buf.length = buf.val.length := rfl
    obtain ⟨i1, h1, v1⟩ := usize_add (x := pos) (y := n) (by omega)
    obtain ⟨i3, h3, v3⟩ := usize_add (x := i) (y := n) (by have := usize_max_ge; omega)
    obtain ⟨n1, h4, v4⟩ := usize_add (x := n) (y := 1#usize) (by
      have := usize_max_ge
      show n.val + 1 ≤ _
      omega)
    replace v4 : n1.val = n.val + 1 := v4
    obtain ⟨i2, h2, v2⟩ := spec_exists (Slice.index_usize_spec buf i1 (by rw [v1]; omega))
    have hal : a.val.length = 4081 := a.property
    obtain ⟨a', ha', hv'⟩ := ih n1 (put a i3.val i2) (by omega) (by omega)
    rw [icy_meta_loop, if_pos (show n < take from hlt)]
    refine ⟨a', ?_, ?_⟩
    · rw [h1, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok,
        update_put a i3 i2 (by rw [v3]; show _ < 4081; omega), Aeneas.Std.bind_ok, h4,
        Aeneas.Std.bind_ok]
      exact ha'
    · rw [hv', put_val, slice_cons (show pos.val + n.val < pos.val + take.val by omega) (by omega),
        v4, v3, show i.val + (n.val + 1) = i.val + n.val + 1 by omega, set_setSlice]
      · congr 2
        rw [v2]
        simp only [v1]
      · rw [List.slice_length]
        omega

/-- `%s`: the string up to its first NUL. -/
theorem conv_s_all (v : Slice U8) :
    ∃ y, rmpv_stream.printf.conv_s v (-1)#i32 = .ok y ∧ y.val = Loop.cnt v.val := by
  unfold rmpv_stream.printf.conv_s
  rw [PrintPort.strlen_ok, Aeneas.Std.bind_ok, ite_eq_right (by decide), Aeneas.Std.bind_ok]
  obtain ⟨y, hy, hv⟩ := index_to_ok v (UScalar.ofNatCore (Loop.cnt v.val).length (Loop.cnt_lt v))
    (by rw [UScalar.ofNatCore_val_eq]; exact Loop.cnt_length_le _)
  refine ⟨y, hy, hv.trans ?_⟩
  rw [UScalar.ofNatCore_val_eq]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

/-- The smaller of two numbers. -/
theorem mpmin_ok (x y : Usize) : ∃ z, mpmin x y = .ok z ∧ z.val = min x.val y.val := by
  unfold mpmin
  split
  · rename_i h
    replace h : y.val < x.val := h
    exact ⟨y, rfl, by omega⟩
  · rename_i h
    replace h : ¬ y.val < x.val := h
    exact ⟨x, rfl, by omega⟩

/-- The bytes of a range. -/
theorem range_ok (s : Slice U8) {i j : Usize} (h1 : i.val ≤ j.val) (h2 : j.val ≤ s.length) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := i, «end» := j } = .ok y ∧
      y.val = s.val.slice i.val j.val :=
  ⟨subslice s i j, index_range_ok s i j h1 h2, Slice.from_val ..⟩

section
variable {C F : Type} (inst : MpIcyWriteFn F C) (v : MpIcy) (buf : Slice U8) (len pos : Usize)

/-- `icy_data`: the bytes before the next piece of metadata go to the
callback. -/
theorem data_ok (h64 : Aeneas.Std.UScalarTy.Usize.numBits = 64) (hl : len.val ≤ buf.length)
    (hp : pos.val < len.val) (cb : F) (c : C) :
    ∃ (take pos1 : Usize) (s : Slice U8),
      take.val = min (len.val - pos.val) (v.metaint.bv - v.data_read.bv).toNat ∧
      pos1.val = pos.val + take.val ∧ s.val = buf.val.slice pos.val (pos.val + take.val) ∧
      ∀ c', inst.call cb c s = .ok c' → icy_data inst v buf len pos cb c =
        .ok (pos1, { v with
          data_read := ⟨v.data_read.bv + BitVec.ofNat 64 take.val⟩
          state := if v.data_read.bv + BitVec.ofNat 64 take.val = v.metaint.bv then .Len
            else v.state }, c') := by
  have hbuf := buf.property
  have hbl : buf.length = buf.val.length := rfl
  obtain ⟨i2, h2, v2⟩ := usize_sub (x := len) (y := pos) (by omega)
  have hb : (UScalar.cast .Usize (Aeneas.Std.core.num.U64.wrapping_sub v.metaint v.data_read)).val =
      (v.metaint.bv - v.data_read.bv).toNat := by
    rw [UScalar.cast_val_eq, h64]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  obtain ⟨take, h3, v3⟩ := mpmin_ok i2
    (UScalar.cast .Usize (Aeneas.Std.core.num.U64.wrapping_sub v.metaint v.data_read))
  rw [v2, hb] at v3
  obtain ⟨pos1, h4, v4⟩ := usize_add (x := pos) (y := take) (by omega)
  obtain ⟨s, h5, v5⟩ := range_ok buf (i := pos) (j := pos1) (by omega) (by omega)
  refine ⟨take, pos1, s, v3, v4, by rw [v5, v4], fun c' hc => ?_⟩
  have h6 : Aeneas.Std.core.num.U64.wrapping_add v.data_read (UScalar.cast .U64 take) =
      (⟨v.data_read.bv + BitVec.ofNat 64 take.val⟩ : U64) := by
    have hc : (UScalar.cast .U64 take : U64).bv = BitVec.ofNat 64 take.val := by
      apply BitVec.eq_of_toNat_eq
      exact (UScalar.cast_val_eq .U64 take).trans (BitVec.toNat_ofNat ..).symm
    exact congrArg (fun b : BitVec 64 => (⟨v.data_read.bv + b⟩ : U64)) hc
  unfold icy_data
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, h2, h3, h4, h5, hc, h6]
  by_cases h : v.data_read.bv + BitVec.ofNat 64 take.val = v.metaint.bv
  · rw [if_pos (by rw [h]), if_pos h, Aeneas.Std.bind_ok]
  · rw [if_neg (fun he => h (congrArg UScalar.bv he)), if_neg h, Aeneas.Std.bind_ok]

/-- `icy_len`: the byte that says how long the next piece of metadata is. -/
theorem len_ok (hp : pos.val < buf.length) :
    ∃ pos1 : Usize, pos1.val = pos.val + 1 ∧
      (buf.val[pos.val]'hp = 0#u8 → icy_len v buf pos =
        .ok (pos1, { v with data_read := 0#u64, state := .Data })) ∧
      (buf.val[pos.val]'hp ≠ 0#u8 → ∃ p : Usize, p.val = (buf.val[pos.val]'hp).val * 16 ∧
        icy_len v buf pos =
          .ok (pos1, { v with state := .Meta, meta_pending := p, meta_pos := 0#usize })) := by
  have hbuf := buf.property
  have hbl : buf.length = buf.val.length := rfl
  obtain ⟨n, h1, v1⟩ := spec_exists (Slice.index_usize_spec buf pos hp)
  replace v1 : n = buf.val[pos.val]'hp := v1
  obtain ⟨pos1, h2, v2⟩ := usize_add (x := pos) (y := 1#usize) (by
    show pos.val + 1 ≤ _
    omega)
  rw [← v1]
  refine ⟨pos1, v2, fun h => ?_, fun h => ?_⟩
  · unfold icy_len
    rw [h1, Aeneas.Std.bind_ok, if_pos h, Aeneas.Std.bind_ok]
    simp only [h2, Aeneas.Std.bind_ok]
    rfl
  · have hn : (UScalar.cast .Usize n).val = n.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le n.bv.isLt ?_)
      exact Nat.pow_le_pow_right (by decide) (by
        rw [Aeneas.Std.UScalarTy.Usize_numBits_eq]
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide)
    have hlt : n.val < 256 := n.bv.isLt
    obtain ⟨p, h3, v3⟩ := spec_exists (Usize.mul_spec (x := UScalar.cast .Usize n) (y := 16#usize) (by
      have := usize_max_ge
      rw [hn]
      show n.val * 16 ≤ _
      omega))
    refine ⟨p, ?_, ?_⟩
    · rw [← hn]
      exact v3
    · unfold icy_len
      rw [h1, Aeneas.Std.bind_ok, if_neg h]
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, h2, h3]
      rfl

/-- `icy_meta`: some of a piece of metadata, and its text at its end. -/
theorem meta_ok (hl : len.val ≤ buf.length) (hp : pos.val ≤ len.val)
    (hm : v.meta_pos.val + v.meta_pending.val ≤ 4080) :
    ∃ (take pos1 mpos pend : Usize) (a : Aeneas.Std.Array U8 4081#usize),
      take.val = min (len.val - pos.val) v.meta_pending.val ∧ pos1.val = pos.val + take.val ∧
      mpos.val = v.meta_pos.val + take.val ∧ pend.val = v.meta_pending.val - take.val ∧
      a.val = v.meta_buf.val.setSlice! v.meta_pos.val
        (buf.val.slice pos.val (pos.val + take.val)) ∧
      (pend.val ≠ 0 → icy_meta v buf len pos =
        .ok (pos1, { v with meta_pending := pend, meta_pos := mpos, meta_buf := a })) ∧
      (pend.val = 0 → ∃ (a' : Aeneas.Std.Array U8 4081#usize) (w : Aeneas.Std.alloc.vec.Vec U8),
        a'.val = a.val.set mpos.val 0#u8 ∧ w.val = Loop.cnt a'.val ++ [10#u8] ∧
        icy_meta v buf len pos = .ok (pos1, { v with
          data_read := 0#u64
          state := .Data
          meta_pending := pend
          meta_pos := mpos
          meta_buf := a'
          packet := w
          dirty := true })) := by
  have hbuf := buf.property
  have hbl : buf.length = buf.val.length := rfl
  have h_ge := usize_max_ge
  obtain ⟨i1, h1, v1⟩ := usize_sub (x := len) (y := pos) hp
  obtain ⟨take, h2, v2⟩ := mpmin_ok i1 v.meta_pending
  rw [v1] at v2
  obtain ⟨a, h3, v3⟩ := copy_loop v.meta_pos buf pos take (by omega) (by omega) take.val 0#usize
    v.meta_buf rfl (Nat.zero_le _)
  obtain ⟨mpos, h4, v4⟩ := usize_add (x := v.meta_pos) (y := take) (by omega)
  obtain ⟨pend, h5, v5⟩ := usize_sub (x := v.meta_pending) (y := take) (by omega)
  obtain ⟨pos1, h6, v6⟩ := usize_add (x := pos) (y := take) (by omega)
  refine ⟨take, pos1, mpos, pend, a, v2, v6, v4, v5, v3, fun h => ?_, fun h => ?_⟩
  · unfold icy_meta
    rw [h1, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok, h4,
      Aeneas.Std.bind_ok, h5, Aeneas.Std.bind_ok,
      if_neg (fun he : pend = 0#usize => h (by rw [he]; rfl)), Aeneas.Std.bind_ok]
    simp only [h6, Aeneas.Std.bind_ok]
    rfl
  · have hp0 : pend = 0#usize := UScalar.eq_of_val_eq h
    have hal : (put a mpos.val 0#u8).val.length = 4081 := (put a mpos.val 0#u8).property
    have hsl : (Aeneas.Std.Array.to_slice (put a mpos.val 0#u8)).val = (put a mpos.val 0#u8).val := by
      simp
    obtain ⟨s1, h7, v7⟩ := conv_s_all (Aeneas.Std.Array.to_slice (put a mpos.val 0#u8))
    have hs1 : s1.length ≤ 4081 := by
      show s1.val.length ≤ _
      rw [v7, hsl]
      refine Nat.le_trans (Loop.cnt_length_le _) (Nat.le_of_eq ?_)
      exact hal
    have hs1' : s1.val.length = s1.length := rfl
    obtain ⟨t1, h8, f8, v8⟩ := PrintPort.put_ok
      { out := Aeneas.Std.alloc.vec.Vec.new U8, fits := true } s1 rfl (by simp; omega)
    have v8' : t1.out.val = s1.val := by rw [v8]; simp
    obtain ⟨t2, h9, f9, v9⟩ := PrintPort.put_ok t1
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [10#u8])) f8 (by
        rw [v8']
        show _ + 1 < _
        omega)
    obtain ⟨w, h10⟩ := (⟨_, extend_from_slice_u8 (Aeneas.Std.alloc.vec.Vec.new U8)
      (Aeneas.Std.alloc.vec.Vec.deref t2.out) (by
        rw [PrintPort.deref_val, v9, v8', List.length_append]
        show 0 + (_ + 1) ≤ _
        omega)⟩ : ∃ w, Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8
          (Aeneas.Std.alloc.vec.Vec.new U8) (Aeneas.Std.alloc.vec.Vec.deref t2.out) = .ok w)
    refine ⟨put a mpos.val 0#u8, w, put_val .., ?_, ?_⟩
    rotate_left
    · unfold icy_meta
      rw [h1, Aeneas.Std.bind_ok, h2, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok, h4,
        Aeneas.Std.bind_ok, h5, Aeneas.Std.bind_ok, if_pos hp0,
        update_put a mpos 0#u8 (by rw [v4]; show _ < 4081; omega)]
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.lift, rmpv_stream.printf.text_new, h7, h8, h9,
        rmpv_stream.printf.done, f9, if_true, h10, h6]
      rfl
    · rw [PrintPort.extend_val h10, PrintPort.deref_val, v9, v8', v7, hsl]
      rfl

end

/-- The port's struct by the values C keeps. -/
abbrev ofPort (v : MpIcy) : Icy :=
  ⟨v.metaint, v.data_read, IcyState.casesOn v.state 0 1 2, v.meta_pending, v.meta_pos,
    v.meta_buf.val, v.headers.val, v.packet.val, v.dirty⟩

/-- What the parser has left to do at `pos` of `len` bytes: a round takes a
byte, or takes none and leaves the state it is in, for one that takes a
byte. -/
def rank (v : MpIcy) (len pos : Nat) : Nat :=
  2 * (len - pos) + match v.state with
    | .Data => if v.data_read.bv = v.metaint.bv then 1 else 0
    | .Len => 0
    | .Meta => if v.meta_pending.val = 0 then 1 else 0

theorem rank_at_data {v : MpIcy} {len pos : Nat} (h : v.state = .Data) : rank v len pos =
    2 * (len - pos) + if v.data_read.bv = v.metaint.bv then 1 else 0 := by unfold rank; rw [h]

theorem rank_at_len {v : MpIcy} {len pos : Nat} (h : v.state = .Len) :
    rank v len pos = 2 * (len - pos) := by unfold rank; rw [h]; rfl

theorem rank_at_meta {v : MpIcy} {len pos : Nat} (h : v.state = .Meta) : rank v len pos =
    2 * (len - pos) + if v.meta_pending.val = 0 then 1 else 0 := by unfold rank; rw [h]

theorem rank_le (v : MpIcy) (len pos : Nat) : rank v len pos ≤ 2 * (len - pos) + 1 := by
  unfold rank
  split
  · split <;> omega
  · omega
  · split <;> omega

theorem rank_ge (v : MpIcy) (len pos : Nat) : 2 * (len - pos) ≤ rank v len pos := by
  unfold rank
  omega

/-- A round on the stream's own bytes. -/
theorem rank_data {v v' : MpIcy} {len pos take : Nat} (hs : v.state = .Data) (hp : pos < len)
    (ht : take = min (len - pos) (v.metaint.bv - v.data_read.bv).toNat)
    (hd : v'.data_read = ⟨v.data_read.bv + BitVec.ofNat 64 take⟩)
    (hn : v'.state = if v.data_read.bv + BitVec.ofNat 64 take = v.metaint.bv then .Len
      else v.state) : rank v' len (pos + take) < rank v len pos := by
  by_cases h0 : take = 0
  · have he : v.data_read.bv = v.metaint.bv := by
      have h1 : (v.metaint.bv - v.data_read.bv).toNat = (0#64).toNat := by
        show _ = 0
        omega
      have h2 : v.metaint.bv - v.data_read.bv = 0#64 := BitVec.eq_of_toNat_eq h1
      have h3 : v.metaint.bv = 0#64 + v.data_read.bv := BitVec.sub_eq_iff_eq_add.mp h2
      rw [h3, BitVec.zero_add]
    have h2 : v'.state = .Len := by
      rw [hn, if_pos (by rw [h0, he]; exact BitVec.add_zero _)]
    rw [rank_at_len h2, rank_at_data hs, if_pos he, h0]
    omega
  · have := rank_le v' len (pos + take)
    have := rank_ge v len pos
    omega

/-- A round on a piece of metadata. -/
theorem rank_meta {v v' : MpIcy} {len pos take : Nat} (hs : v.state = .Meta) (hp : pos < len)
    (ht : take = min (len - pos) v.meta_pending.val) (hm : v'.metaint.bv ≠ 0#64)
    (hn : take = 0 → v'.state = .Data ∧ v'.data_read.bv = 0#64) :
    rank v' len (pos + take) < rank v len pos := by
  by_cases h0 : take = 0
  · obtain ⟨h1, h2⟩ := hn h0
    rw [rank_at_data h1, rank_at_meta hs, if_neg (fun h => hm (h.symm.trans h2)),
      if_pos (by omega), h0]
    omega
  · have := rank_le v' len (pos + take)
    have := rank_ge v len pos
    omega

end Equiv.IcyPort
