import Equiv.LocalCStr
import Equiv.PortLen
import Equiv.FrameSteps
import Equiv.StructFrame
import Equiv.HexLen
import Equiv.SimKept
import Equiv.TreeKey
import Equiv.Host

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

/-- `MSGL_ERR`, as C passes it. -/
theorem lev_err : i32 (1 : Achates.I32) = rmpv_stream.msg.MSGL_ERR := by
  first | rfl | decide | (unfold rmpv_stream.msg.MSGL_ERR; rfl)

theorem stream_error : rmpv_stream.stream_h.STREAM_ERROR = 0#i32 := by
  first | rfl | (unfold rmpv_stream.stream_h.STREAM_ERROR; rfl)

theorem stream_ok : rmpv_stream.stream_h.STREAM_OK = 1#i32 := by
  first | rfl | (unfold rmpv_stream.stream_h.STREAM_OK; rfl)

/-- C's test of a length against a constant. -/
theorem len_ne {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (Achates.UInt.ofNat 64 k != Achates.UInt.ofNat 64 n) = decide (k ≠ n) := by
  have : (Achates.UInt.ofNat 64 k = Achates.UInt.ofNat 64 n) ↔ k = n := by
    constructor
    · intro h
      have := congrArg Achates.UInt.toNat h
      rwa [LocalCStr.toNat_ofNat64, LocalCStr.toNat_ofNat64, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] at this
    · rintro rfl; rfl
  by_cases h : k = n
  · subst h; simp
  · simp only [bne, h, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_true',
      beq_eq_false_iff_ne]
    exact fun h' => h (this.mp h')

theorem len_not {k n : Nat} {c : Achates.I32} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64)
    (hc : Achates.SInt.toU 64 c = Achates.UInt.ofNat 64 n) :
    (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 c) = true ↔ ¬ k = n := by
  rw [hc, len_ne hk hn, decide_eq_true_iff]

/-- None of C's three tests lets the key through. -/
theorem key_out {k : Nat} (hk : k < 2 ^ 64)
    (h1 : (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (32 : Achates.I32)) = true)
    (h2 : (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (48 : Achates.I32)) = true)
    (h3 : ¬ (!(Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (64 : Achates.I32))) = true) :
    ¬ (k = 32 ∨ k = 48 ∨ k = 64) := by
  have h3 : (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (64 : Achates.I32)) = true := by
    simpa using h3
  have := (len_not hk (n := 32) (by decide) rfl).mp h1
  have := (len_not hk (n := 48) (by decide) rfl).mp h2
  have := (len_not hk (n := 64) (by decide) rfl).mp h3
  omega

theorem key_in {k : Nat} (hk : k < 2 ^ 64)
    (h : ¬ (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (32 : Achates.I32)) = true ∨
      ¬ (Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (48 : Achates.I32)) = true ∨
      (!(Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (64 : Achates.I32))) = true) :
    k = 32 ∨ k = 48 ∨ k = 64 := by
  rcases h with h | h | h
  · rw [len_not hk (n := 32) (by decide) rfl] at h; omega
  · rw [len_not hk (n := 48) (by decide) rfl] at h; omega
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, len_not hk (n := 64) (by decide) rfl] at h; omega

/-- C's test of the counter block's digits. -/
theorem iv_in {k : Nat} (hk : k < 2 ^ 64) :
    (!(Achates.UInt.ofNat 64 k != Achates.SInt.toU 64 (32 : Achates.I32))) = true ↔ k = 32 := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, len_not hk (n := 32) (by decide) rfl, not_not]

theorem deref_slice (v : Aeneas.Std.alloc.vec.Vec U8) :
    (Aeneas.Std.alloc.vec.Vec.deref v).val = v.slice.val := by
  have e2 : v.slice.val = v.val := by
    first | exact Aeneas.Std.Slice.from_val .. | (unfold Aeneas.Std.alloc.vec.Vec.slice; simp) | rfl
  rw [e2]
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]

theorem slice_len (v : Aeneas.Std.alloc.vec.Vec U8) : v.slice.length = v.length := by
  show v.slice.val.length = v.val.length
  rw [← deref_slice]
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]

theorem not_neg_of {r : Achates.I32} (h : 0 ≤ Achates.SInt.toInt r) :
    ¬ decide (r < 0) = true := by
  simp only [decide_eq_true_eq]
  intro h'
  have h' : Achates.SInt.toInt r < Achates.SInt.toInt (0 : Achates.I32) := by
    first | exact h' | exact sint_lt_iff.mp h'
  have h0 : Achates.SInt.toInt (0 : Achates.I32) = 0 := rfl
  omega

/-- A slot that may be written may be read. -/
theorem any_write {m : Achates.Mem} {b n al : Nat} {o : Int} (h : AccessOk m b o n al true)
    (w : Bool) : AccessOk m b o n al w := by
  unfold AccessOk at h ⊢
  split at h
  · exact ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2.1 rfl, h.2.2.2.2⟩
  · exact h.elim

/-- One string as the arguments of a message. -/
theorem msg_args {m : Achates.Mem} {p : Achates.Ptr} {s : Slice U8} (ty : String)
    (h : IsCStr m p s) :
    Host.ArgsAre m [Achates.VArg.ptr ty p]
      (Aeneas.Std.Array.make 1#usize
        [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)]).to_slice.val := by
  have e : (Aeneas.Std.Array.make 1#usize
      [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)]).to_slice.val =
        [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)] := by simp
  rw [e]
  exact ⟨h, trivial⟩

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

theorem bind_def {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl

/-- The loop returns where the vector has the bytes. -/
theorem copy_iv_ok (iv : Aeneas.Std.alloc.vec.Vec U8) (a : Array U8 16#usize) (i : Usize)
    (hl : 16 ≤ iv.val.length) : ∃ a', stream_aes_ctr.parse_url_loop iv a i = .ok a' := by
  have hB : stream_aes_ctr.BLOCKSIZE.val = 16 := by unfold stream_aes_ctr.BLOCKSIZE; rfl
  generalize hn : 16 - i.val = n
  induction n generalizing a i with
  | zero =>
    rw [stream_aes_ctr.parse_url_loop, if_neg (by simp only [Aeneas.Std.UScalar.lt_equiv]; omega)]
    exact ⟨_, rfl⟩
  | succ n ih =>
    rw [stream_aes_ctr.parse_url_loop, if_pos (by simp only [Aeneas.Std.UScalar.lt_equiv]; omega)]
    obtain ⟨x, hx, -⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec iv i (by
      show i.val < iv.val.length; omega))
    obtain ⟨a1, h1, -⟩ := spec_exists (Aeneas.Std.Array.update_spec a i x (by
      show i.val < a.val.length; rw [a.property]; show i.val < 16; omega))
    obtain ⟨i2, h2, hv⟩ := spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by
      have := usize_max_ge; show i.val + 1 ≤ _; omega))
    obtain ⟨a', ha'⟩ := ih a1 i2 (by have : i2.val = i.val + 1 := hv; omega)
    refine ⟨a', ?_⟩
    rw [Aeneas.Std.alloc.vec.Vec.index_slice_index, hx]
    simp only [bind_def, Aeneas.Std.bind_ok, h1, h2, ha']

/-- `decode_len`, of this crate's copy of the port. -/
theorem half_len {s : Slice U8} {v : Aeneas.Std.alloc.vec.Vec U8}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_decode_hex s = .ok (some v)) (hs : s.length < 2 ^ 31) :
    v.val.length = s.length / 2 :=
  decode_len hs ((show @rmpv_stream.rmpv_misc.bstr.bstr_decode_hex = @_root_.rmpv_misc.bstr.bstr_decode_hex by
    with_unfolding_all rfl) ▸ h)

/-- The key's size in bits, on both sides, for the three lengths. -/
theorem key_bits {k : Aeneas.Std.alloc.vec.Vec U8} {n : Nat} (hk : k.val.length = n / 2)
    (hn : n = 32 ∨ n = 48 ∨ n = 64) :
    ∃ b : Usize, (Aeneas.Std.alloc.vec.Vec.len k * 8#usize : Result Usize) = .ok b ∧
      Aeneas.Std.UScalar.hcast .I32 b =
        i32 (Achates.UInt.toS 32 (Achates.UInt.ofNat 64 k.length * Achates.SInt.toU 64 (8 : Achates.I32))) ∧
      (Aeneas.Std.UScalar.hcast .I32 b = 128#i32 ∨ Aeneas.Std.UScalar.hcast .I32 b = 192#i32 ∨
        Aeneas.Std.UScalar.hcast .I32 b = 256#i32) := by
  have hl : (Aeneas.Std.alloc.vec.Vec.len k).val = n / 2 := by
    rw [← hk]; simp
  obtain ⟨z, hz, h1⟩ := spec_exists (Usize.mul_spec (x := Aeneas.Std.alloc.vec.Vec.len k)
    (y := 8#usize) (by have := usize_max_ge; rw [hl]; show n / 2 * 8 ≤ _; omega))
  have h1 : z.val = n / 2 * 8 := by rw [h1, hl]; rfl
  have hk' : k.length = n / 2 := hk
  have h2 := hcast_small (z := z) (by omega)
  refine ⟨z, hz, Aeneas.Std.IScalar.eq_of_val_eq ?_, ?_⟩
  · rw [hk', h2, h1]
    rcases hn with rfl | rfl | rfl <;> decide
  · rcases hn with rfl | rfl | rfl
    · exact .inl (Aeneas.Std.IScalar.eq_of_val_eq (h2.trans (by rw [h1]; rfl)))
    · exact .inr (.inl (Aeneas.Std.IScalar.eq_of_val_eq (h2.trans (by rw [h1]; rfl))))
    · exact .inr (.inr (Aeneas.Std.IScalar.eq_of_val_eq (h2.trans (by rw [h1]; rfl))))

/-! ## The port's steps, in C's order -/

/-- `parse_url`'s message where the path has no `key:iv@URL`. -/
abbrev badUrl : Slice U8 :=
  (Aeneas.Std.Array.make 36#usize [
    69#u8, 120#u8, 112#u8, 101#u8, 99#u8, 116#u8, 101#u8, 100#u8, 32#u8, 97#u8, 101#u8, 115#u8,
    45#u8, 99#u8, 116#u8, 114#u8, 58#u8, 47#u8, 47#u8, 107#u8, 101#u8, 121#u8, 58#u8, 105#u8,
    118#u8, 64#u8, 85#u8, 82#u8, 76#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8]).to_slice

/-- Its message for a key. -/
abbrev badKey : Slice U8 :=
  (Aeneas.Std.Array.make 48#usize [
    84#u8, 104#u8, 101#u8, 32#u8, 107#u8, 101#u8, 121#u8, 32#u8, 109#u8, 117#u8, 115#u8, 116#u8,
    32#u8, 104#u8, 97#u8, 118#u8, 101#u8, 32#u8, 51#u8, 50#u8, 44#u8, 32#u8, 52#u8, 56#u8, 32#u8,
    111#u8, 114#u8, 32#u8, 54#u8, 52#u8, 32#u8, 104#u8, 101#u8, 120#u8, 32#u8, 100#u8, 105#u8,
    103#u8, 105#u8, 116#u8, 115#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8]).to_slice

/-- Its message for a counter block. -/
abbrev badIv : Slice U8 :=
  (Aeneas.Std.Array.make 37#usize [
    84#u8, 104#u8, 101#u8, 32#u8, 73#u8, 86#u8, 32#u8, 109#u8, 117#u8, 115#u8, 116#u8, 32#u8,
    104#u8, 97#u8, 118#u8, 101#u8, 32#u8, 51#u8, 50#u8, 32#u8, 104#u8, 101#u8, 120#u8, 32#u8,
    100#u8, 105#u8, 103#u8, 105#u8, 116#u8, 115#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8,
    10#u8]).to_slice

/-- The port with a message for `st`'s URL logged. -/
def refused {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream) (text : Slice U8) :
    Result (I32 × H × stream_h.Stream) := do
  let h1 ← inst.mp_msg h st.log msg.MSGL_ERR text
    (Aeneas.Std.Array.make 1#usize
      [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref st.url))]).to_slice
  .ok (stream_h.STREAM_ERROR, h1, st)

/-- The port from the key's state on. -/
def finish {H : Type} (h : H) (st : stream_h.Stream) (p : stream_aes_ctr.Priv) (inner : Slice U8)
    (iv : Aeneas.Std.alloc.vec.Vec U8) (cipher : Option aes.AvAes) :
    Result (I32 × H × stream_h.Stream) :=
  if cipher.isNone then .ok (stream_h.STREAM_ERROR, h, opened st p st.path)
  else do
    let a ← stream_aes_ctr.parse_url_loop iv p.iv 0#usize
    let v ← rmpv_stream.rmpv_misc.bstr.bstrto0 inner
    .ok (stream_h.STREAM_OK, h, opened st ⟨p.inner, cipher, a⟩ v)

/-- The port from the two buffers on. -/
def install {H : Type} (h : H) (st : stream_h.Stream) (p : stream_aes_ctr.Priv) (inner : Slice U8)
    (key iv : Aeneas.Std.alloc.vec.Vec U8) : Result (I32 × H × stream_h.Stream) := do
  let bits ← Aeneas.Std.alloc.vec.Vec.len key * 8#usize
  let cipher ← aes.av_aes_init (Aeneas.Std.alloc.vec.Vec.deref key)
    (Aeneas.Std.UScalar.hcast .I32 bits)
  finish h st p inner iv cipher

theorem install_bits {H : Type} (h : H) (st : stream_h.Stream) (p : stream_aes_ctr.Priv)
    (inner : Slice U8) (key iv : Aeneas.Std.alloc.vec.Vec U8) {bits : Usize} {b : I32}
    (hb : (Aeneas.Std.alloc.vec.Vec.len key * 8#usize : Result Usize) = .ok bits)
    (hc : Aeneas.Std.UScalar.hcast .I32 bits = b) :
    install h st p inner key iv =
      Aeneas.Std.bind (aes.av_aes_init (Aeneas.Std.alloc.vec.Vec.deref key) b)
        (finish h st p inner iv) := by
  unfold install
  rw [hb]
  simp only [bind_def, Aeneas.Std.bind_ok, hc]

/-- With a state and 16 bytes of the counter block, what is left is the
copy of the path. -/
theorem finish_some {H : Type} (h : H) (st : stream_h.Stream) (p : stream_aes_ctr.Priv)
    (inner : Slice U8) (iv : Aeneas.Std.alloc.vec.Vec U8) (k : aes.AvAes)
    (hl : 16 ≤ iv.val.length) :
    ∃ a : Array U8 16#usize, a.val = iv.val.take 16 ∧ finish h st p inner iv (some k) =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 inner)
        (fun v => .ok (stream_h.STREAM_OK, h, opened st ⟨p.inner, some k, a⟩ v)) := by
  obtain ⟨a, ha⟩ := copy_iv_ok iv p.iv 0#usize hl
  refine ⟨a, (copy_iv iv p.iv a 0#usize ha (Nat.zero_le _) (by simp) (Nat.zero_le _)).2, ?_⟩
  unfold finish
  simp only [Option.isNone_some, Bool.false_eq_true, reduceIte, bind_def, ha, Aeneas.Std.bind_ok]

/-- The port from the counter block's digits on. -/
def fromIv {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream) (p : stream_aes_ctr.Priv)
    (inner iv : Slice U8) (key : Aeneas.Std.alloc.vec.Vec U8) :
    Result (I32 × H × stream_h.Stream) :=
  if iv.length = 32 then do
    let r ← rmpv_stream.rmpv_misc.bstr.bstr_decode_hex iv
    match r with
    | none => refused inst h st badIv
    | some b => install h st p inner key b
  else refused inst h st badIv

/-- The port from the key's digits on. -/
def fromKey {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream)
    (p : stream_aes_ctr.Priv) (inner key iv : Slice U8) : Result (I32 × H × stream_h.Stream) :=
  if key.length = 32 ∨ key.length = 48 ∨ key.length = 64 then do
    let r ← rmpv_stream.rmpv_misc.bstr.bstr_decode_hex key
    match r with
    | none => refused inst h st badKey
    | some k => fromIv inst h st p inner iv k
  else refused inst h st badKey

/-- `parse_url` with `parse_params` in its place. -/
def steps {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream)
    (p : stream_aes_ctr.Priv) : Result (I32 × H × stream_h.Stream) := do
  let s ← rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref st.path)
  let x ← rmpv_stream.rmpv_misc.bstr.bstr_split_tok s (Aeneas.Std.Array.make 1#usize [64#u8]).to_slice
  if x.1 = true ∧ ¬ x.2.2.length = 0 then do
    let y ← rmpv_stream.rmpv_misc.bstr.bstr_split_tok x.2.1 (Aeneas.Std.Array.make 1#usize [58#u8]).to_slice
    fromKey inst h st p x.2.2 y.2.1 y.2.2
  else refused inst h st badUrl

theorem url_error_eq {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream)
    (text : Slice U8) : (stream_aes_ctr.url_error inst h st text >>= fun x => .ok (x.1, x.2, st)) =
      refused inst h st text := by
  unfold stream_aes_ctr.url_error refused
  simp only [bind_def, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]

theorem len_ne_lit (s : Slice U8) (n : Usize) :
    ((Aeneas.Std.Slice.len s != n) = true) = ¬ s.length = n.val := by
  rw [bne_iff_ne, ne_eq, Aeneas.Std.UScalar.eq_equiv]
  rfl

/-- C's three tests of the key's length are one. -/
theorem key_lens {α : Type} (n : Nat) (x y : α) :
    (if ¬ n = (32#usize).val then if ¬ n = (48#usize).val then if ¬ n = (64#usize).val then y else x
      else x else x) = if n = 32 ∨ n = 48 ∨ n = 64 then x else y := by
  have h1 : (32#usize).val = 32 := rfl
  have h2 : (48#usize).val = 48 := rfl
  have h3 : (64#usize).val = 64 := rfl
  rw [h1, h2, h3]
  by_cases a : n = 32 <;> by_cases b : n = 48 <;> by_cases c : n = 64 <;> simp [a, b, c]

theorem iv_digits : 2#usize * stream_aes_ctr.BLOCKSIZE = (Result.ok 32#usize : Result Usize) := by
  unfold stream_aes_ctr.BLOCKSIZE
  obtain ⟨z, hz, h1⟩ := spec_exists (Usize.mul_spec (x := 2#usize) (y := 16#usize) (by scalar_tac))
  exact hz.trans (congrArg Result.ok ((Aeneas.Std.UScalar.eq_equiv _ _).mpr h1))

theorem error_ne : (stream_h.STREAM_ERROR != stream_h.STREAM_OK) = true := by
  rw [stream_error, stream_ok]; decide

theorem parse_url_steps {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream)
    (p : stream_aes_ctr.Priv) (hb : st.priv_ = .AesCtr p) :
    stream_aes_ctr.parse_url inst h st = steps inst h st p := by
  have he := url_error_eq inst h st
  simp only [bind_def] at he
  unfold stream_aes_ctr.parse_url steps
  rw [clone_bytes]
  simp only [bind_def, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine congrArg (Aeneas.Std.bind _) (funext fun s => ?_)
  refine congrArg (Aeneas.Std.bind _) (funext fun x => ?_)
  obtain ⟨b, l, u⟩ := x
  simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.core.slice.Slice.is_empty,
    Aeneas.Std.bind_ok, decide_eq_true_eq]
  cases b
  · exact he badUrl
  by_cases hu : u.length = 0
  · simp only [hu, not_true_eq_false, and_false, reduceIte]
    exact he badUrl
  simp only [hu, not_false_eq_true, and_self, reduceIte, hb]
  unfold stream_aes_ctr.parse_params
  simp only [bind_def, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
  refine congrArg (Aeneas.Std.bind _) (funext fun y => ?_)
  obtain ⟨b, key, iv⟩ := y
  simp only [Aeneas.Std.uncurry_apply_pair, len_ne_lit]
  have hee : ∀ (text : Slice U8) (K : (I32 × Aeneas.Std.alloc.vec.Vec U8 ×
      Aeneas.Std.alloc.vec.Vec U8) × H → Result (I32 × H × stream_h.Stream)),
      (∀ v w h1, K ((stream_h.STREAM_ERROR, v, w), h1) = .ok (stream_h.STREAM_ERROR, h1, st)) →
      Aeneas.Std.bind (Aeneas.Std.bind (stream_aes_ctr.url_error inst h st text) (Aeneas.Std.uncurry
        fun r h1 => .ok ((r, Aeneas.Std.alloc.vec.Vec.new U8, Aeneas.Std.alloc.vec.Vec.new U8), h1))) K =
        refused inst h st text := by
    intro text K hK
    unfold stream_aes_ctr.url_error refused
    simp only [bind_def, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, hK,
      Aeneas.Std.uncurry_apply_pair]
  simp only [Aeneas.Std.bind_assoc _ _ (Aeneas.Std.uncurry _), key_lens]
  unfold fromKey
  split
  · refine congrArg (Aeneas.Std.bind _) (funext fun r => ?_)
    cases r with
    | none =>
      exact hee badKey _ fun v w h1 => by
        simp only [Aeneas.Std.uncurry_apply_pair, error_ne, reduceIte]
    | some k => 
      simp only [iv_digits, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc _ _ (Aeneas.Std.uncurry _)]
      unfold fromIv
      have e : (Aeneas.Std.Slice.len iv = 32#usize) = (iv.length = 32) := by
        rw [Aeneas.Std.UScalar.eq_equiv]; rfl
      simp only [e]
      split
      · refine congrArg (Aeneas.Std.bind _) (funext fun r => ?_)
        cases r with
        | none =>
          exact hee badIv _ fun v w h1 => by
            simp only [Aeneas.Std.uncurry_apply_pair, error_ne, reduceIte]
        | some b2 =>
          simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair, bne_self_eq_false,
            Bool.false_eq_true, reduceIte]
          unfold install finish
          cases st
          rfl
      · rw [Aeneas.Std.bind_ok]
        exact hee badIv _ fun v w h1 => by
          simp only [Aeneas.Std.uncurry_apply_pair, error_ne, reduceIte]
  · rw [Aeneas.Std.bind_ok]
    exact hee badKey _ fun v w h1 => by
      simp only [Aeneas.Std.uncurry_apply_pair, error_ne, reduceIte]

/-! ## The caller's memory at the end -/

section
open Achates (Mem Ptr CVal MByte)

/-- What the three stores and the new path leave: the caller's memory
changed in the two members alone, which hold the key's state, the counter
block and the new path. -/
theorem url_done {m M9 M' : Mem} {stream pb n : Nat} {ax q : Ptr} {cs : _root_.Array MByte}
    {iv : List U8} {s : Slice U8} (hp : AccessOk m pb 8 24 8 true)
    (hs : AccessOk m stream 96 8 8 true) (hne : pb ≠ stream)
    (hd : CVal.decode (α := Ptr) (CVal.encode ax) = .ok ax) (hc : cs.size = 16)
    (hr : Region (wr (wr m pb 8 (CVal.encode ax)) pb 16 cs) (.obj pb 16) iv)
    (hq : IsCStr M9 q s) (hn : ∃ b o, q = .obj b o ∧ m.blocks.size + n ≤ b)
    (hG : Grown (wr (wr (wr m pb 8 (CVal.encode ax)) pb 16 cs) stream 96 (CVal.encode q)) M'
      (.obj stream 0))
    (hsame : ∀ i, m.blocks.size + n ≤ i →
      M'.blocks[i]? = (wr M9 stream 96 (CVal.encode q)).blocks[i]?) :
    GrownIn m M' (.obj stream 0) [(.obj stream 96, 8), (.obj pb 8, 24)] ∧
      FieldIs M' (.obj pb 0) 8 Ptr ax ∧ Region M' (.obj pb 16) iv ∧
      FieldIs M' (.obj stream 0) 96 Ptr q ∧ IsCStr M' q s ∧ Tree.NewBlk m q := by
  obtain ⟨qb, qo, rfl, hqb⟩ := hn
  have hb1 := accessOk_lt hp
  have hb2 := accessOk_lt hs
  have hold : ∀ i, i < m.blocks.size → M'.blocks[i]? =
      (wr (wr (wr m pb 8 (CVal.encode ax)) pb 16 cs) stream 96
        (CVal.encode (Ptr.obj qb qo))).blocks[i]? := fun i hi => by
    have hi' : i < (wr (wr (wr m pb 8 (CVal.encode ax)) pb 16 cs) stream 96
      (CVal.encode (Ptr.obj qb qo))).blocks.size := by simpa only [wr_size] using hi
    rw [hG.2.1 i hi', Array.getElem?_eq_getElem hi']
  have hpp : ∀ (b : Nat) (bs : _root_.Array MByte) (o : Int) (M : Mem), b ≠ stream →
      (wr M stream o bs).blocks[b]? = M.blocks[b]? := fun b bs o M h => by
    rw [wr_getElem?, if_neg (fun h' => h h'.2.symm)]
  refine ⟨grownIn_of_writes ?_ (by simp only [wr_size]) hG, ?_, ?_, ?_, ?_, _, _, rfl, by omega⟩
  · refine unchangedIn_wr (unchangedIn_wr (unchangedIn_wr (unchangedIn_refl _ _)
      (o0 := 8) (n := 24) (by simp) (by omega) ?_) (o0 := 8) (n := 24) (by simp) (by omega) ?_)
      (o0 := 96) (n := 8) (by simp) (by omega) ?_
    · rw [CStr.size_encode_ptr]; decide
    · rw [hc]; decide
    · rw [CStr.size_encode_ptr]
  · refine fieldIs_on ((hold pb hb1).trans (hpp _ _ _ _ hne)) ?_
    refine Tree.fieldIs_wr_apart (fieldIs_put (accessOk_part hp 0 8 8 (by omega) (.inr (by decide))) hd)
      (.inr (.inl ?_))
    simp [CVal.size]
  · exact region_at_block ((hold pb hb1).trans (hpp _ _ _ _ hne)) hr
  · exact fieldIs_on (hold stream hb2) (fieldIs_put (by simpa only [accessOk_wr] using hs)
      (CStr.decode_encode_obj _ _))
  · exact region_at_block ((hsame qb hqb).trans (hpp _ _ _ _ (by omega))) hq

end

end Equiv.CtrPort
