import Equiv.BstrRef
import Equiv.Copy
import Equiv.LoopTactic
/-!
A loop over a `struct bstr` the C side reads and writes through a pointer
(`bstr_decode_partial_utf8`'s `s->start++; s->len--` in each pass),
against the port's loop over the slice and a position in it. Only the
theorems of that shape import this module (`src/equiv/sides/modules.rs`),
so the steps, closers and leaves it adds change no other theorem.

* `setBstr m b o p n`: the caller's memory `m` with the 16 bytes at
  `(b, o)` written as a `bstr` of start `p` and length `n`, by two stores,
  as the C side writes the two members. The loop's invariant says the
  memory is `Unchanged` from it, with the start and the length the port's
  position gives.
* `unchanged_setBstr_store`: a pass that writes the two members again
  keeps that form, with the new start and length.
* `unchangedIn_setBstr`, `bstrIn_setBstr`: what the theorem says after
  the loop: the caller's memory changed in the 16 bytes alone, and they
  hold the rest of the slice from the position.
* `ViewStays m m' p`: the view the `bstr` at `p` holds points into the
  same block after as before. A caller that passes its local copy of a
  `bstr` argument and copies the copy back through an out pointer
  (`bstr_decode_utf8`'s `*out_next = s`) needs it: the out pointer's
  block is not the argument's, so it is not the copy's either. The
  callee's theorem says it in such callers alone (`slotloop::restate`).
* `bstrIn_copy_back`, `unchangedIn_copy_back`, `unchanged_drop_local`:
  what such a caller's theorem says after the copy back and the end of
  the copy, or after the end alone.
-/
open Achates
namespace Equiv

/-! ## Two stores of 8 bytes -/

/-- A store over the bytes of an earlier one at the same place leaves the
later one's. -/
theorem write_write_same (d : Array MByte) (a : Nat) (X Y : Array MByte) (h : X.size ≤ Y.size) :
    write (write d a X) a Y = write d a Y := by
  apply Array.ext_getElem?
  intro j
  simp only [Loop.write_get, Loop.size_write]
  by_cases h1 : a ≤ j ∧ j < a + Y.size ∧ j < d.size
  · simp only [if_pos h1]
  · have h2 : ¬(a ≤ j ∧ j < a + X.size ∧ j < d.size) := by omega
    simp only [if_neg h1, if_neg h2]

/-- Stores at places apart from each other may be made in either order. -/
theorem write_write_comm (d : Array MByte) (a c : Nat) (X Y : Array MByte)
    (h : a + X.size ≤ c ∨ c + Y.size ≤ a) :
    write (write d a X) c Y = write (write d c Y) a X := by
  apply Array.ext_getElem?
  intro j
  simp only [Loop.write_get, Loop.size_write]
  by_cases h1 : c ≤ j ∧ j < c + Y.size ∧ j < d.size
  · have h2 : ¬(a ≤ j ∧ j < a + X.size ∧ j < d.size) := by omega
    simp only [if_pos h1, if_neg h2]
  · by_cases h2 : a ≤ j ∧ j < a + X.size ∧ j < d.size
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]

/-- The two members of a `bstr` written, then written again: the second
pair of stores. -/
theorem write_bstr_twice (d : Array MByte) (a : Nat) (P L P' L' : Array MByte)
    (hP : P.size = 8) (hL : L.size = 8) (hP' : P'.size = 8) (hL' : L'.size = 8) :
    write (write (write (write d a P) (a + 8) L) a P') (a + 8) L' =
      write (write d a P') (a + 8) L' := by
  rw [write_write_comm (write d a P) (a + 8) a L P' (Or.inr (by omega)),
    write_write_same (write (write d a P) a P') (a + 8) L L' (by omega),
    write_write_same d a P P' (by omega)]

/-! ## The memory with a `bstr` written in a caller's block -/

/-- The caller's memory `m` with the 16 bytes at `(b, o)` written as a
`struct bstr` of start `p` and length `n`: the start, then the length, as
the C side's two stores leave it. -/
def setBstr (m : Mem) (b : Nat) (o : Int) (p : Ptr) (n : U64) : Mem :=
  { m with blocks := (m.blocks.modify b fun blk =>
      { blk with data := write blk.data o.toNat (CVal.encode p) }).modify b fun blk =>
      { blk with data := write blk.data (o + 8).toNat (CVal.encode n) } }

theorem setBstr_size (m : Mem) (b : Nat) (o : Int) (p : Ptr) (n : U64) :
    (setBstr m b o p n).blocks.size = m.blocks.size := by
  simp [setBstr]

/-- The block of the 16 bytes. -/
theorem setBstr_get {m : Mem} {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk) (o : Int)
    (p : Ptr) (n : U64) :
    (setBstr m b o p n).blocks[b]? = some { blk with
      data := write (write blk.data o.toNat (CVal.encode p)) (o + 8).toNat (CVal.encode n) } := by
  simp [setBstr, Array.getElem?_modify, hb]

/-- Any other block. -/
theorem setBstr_get_ne {m : Mem} {b i : Nat} (h : b ≠ i) (o : Int) (p : Ptr) (n : U64) :
    (setBstr m b o p n).blocks[i]? = m.blocks[i]? := by
  simp [setBstr, Array.getElem?_modify, h]

/-- A pass that writes the two members again, in a memory `Unchanged` from
the form: the form with the new members. -/
theorem unchanged_setBstr_store {m m' : Mem} {b : Nat} {o : Int} {p p' : Ptr} {n n' : U64}
    (h : Unchanged (setBstr m b o p n) m') (ho : 0 ≤ o) :
    Unchanged (setBstr m b o p' n')
      { m' with blocks := (m'.blocks.modify b fun blk =>
          { blk with data := write blk.data o.toNat (CVal.encode p') }).modify b fun blk =>
          { blk with data := write blk.data (o + 8).toNat (CVal.encode n') } } := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [setBstr_size] at h1
  refine ⟨by simp only [setBstr_size, Array.size_modify]; exact h1, fun i hi => ?_,
    fun i hi hk => ?_⟩
  · rw [setBstr_size] at hi
    have hm := h2 i (by rw [setBstr_size]; exact hi)
    rw [← Array.getElem?_eq_getElem] at hm ⊢
    simp only [Array.getElem?_modify]
    by_cases hb : b = i
    · subst hb
      obtain ⟨blk, hblk⟩ : ∃ blk, m.blocks[b]? = some blk := ⟨_, Array.getElem?_eq_getElem hi⟩
      rw [setBstr_get hblk] at hm
      rw [setBstr_get hblk, hm]
      simp only [↓reduceIte, Option.map_some]
      have e : (o + 8).toNat = o.toNat + 8 := by omega
      rw [e, write_bstr_twice _ _ _ _ _ _ (Loop.size_encode_ptr p) (by simp [Loop.size_encode_uint])
        (Loop.size_encode_ptr p') (by simp [Loop.size_encode_uint])]
    · rw [setBstr_get_ne hb] at hm
      rw [setBstr_get_ne hb]
      simp only [hb, ↓reduceIte, hm]
  · simp only [Array.size_modify, setBstr_size] at hi hk ⊢
    have := h3 i hi (by rw [setBstr_size]; exact hk)
    by_cases hb : b = i <;> simp [Array.getElem_modify, hb, this]

/-- A region in another block than the 16 bytes', in a memory `Unchanged`
from the form. -/
theorem region_setBstr {m m' : Mem} {b vb : Nat} {o vo : Int} {p : Ptr} {n : U64}
    {bs : List Aeneas.Std.U8} (h : Unchanged (setBstr m b o p n) m')
    (hr : Region m (.obj vb vo) bs) (hne : b ≠ vb) : Region m' (.obj vb vo) bs := by
  refine region_frame_at hr fun hlt => ?_
  rw [unchanged_frame h vb (by rw [setBstr_size]; exact hlt), setBstr_get_ne hne]

/-- The block of the 16 bytes in a memory `Unchanged` from the form. -/
theorem setBstr_block {m m' : Mem} {b : Nat} {blk : Block} {o : Int} {p : Ptr} {n : U64}
    (h : Unchanged (setBstr m b o p n) m') (hb : m.blocks[b]? = some blk) :
    m'.blocks[b]? = some { blk with
      data := write (write blk.data o.toNat (CVal.encode p)) (o + 8).toNat (CVal.encode n) } :=
  Loop.unchanged_get h (setBstr_get hb o p n)

/-! ## After the loop -/

/-- The caller's memory changed in the 16 bytes alone. -/
theorem unchangedIn_setBstr {m m' : Mem} {b : Nat} {o : Int} {p : Ptr} {n : U64}
    (h : Unchanged (setBstr m b o p n) m') (ho : 0 ≤ o) :
    UnchangedIn m m' [(.obj b o, 16)] := by
  refine unchangedIn_unchanged ?_ h
  have e : setBstr m b o p n = wr (wr m b o (CVal.encode p)) b (o + 8) (CVal.encode n) := by
    simp [setBstr, wr, ho, show 0 ≤ o + 8 by omega]
  rw [e]
  refine unchangedIn_wr_of (unchangedIn_wr_of (unchangedIn_refl _ _) ?_) ?_
  · simp only [Covers, Loop.size_encode_ptr, or_false, true_and]
    omega
  · simp only [Covers, Loop.size_encode_uint, or_false, true_and]
    omega

theorem extract_bstr_start (d : Array MByte) (o : Int) (p : Ptr) (n : U64) (ho : 0 ≤ o)
    (hs : o + 16 ≤ d.size) :
    (write (write d o.toNat (CVal.encode p)) (o + 8).toNat (CVal.encode n)).extract o.toNat
      (o.toNat + 8) = CVal.encode p := by
  have h0 : o.toNat + 8 ≤ (o + 8).toNat ∨ (o + 8).toNat + (CVal.encode n).size ≤ o.toNat :=
    Or.inl (by omega)
  have h1 : o.toNat + 8 = o.toNat + (CVal.encode p).size := by rw [Loop.size_encode_ptr]
  have h2 : o.toNat + 8 ≤ d.size := by omega
  rw [Loop.extract_write_other _ _ _ _ _ h0, Loop.extract_write_same _ _ _ _ h1 h2]

theorem extract_bstr_len (d : Array MByte) (o : Int) (p : Ptr) (n : U64) (ho : 0 ≤ o)
    (hs : o + 16 ≤ d.size) :
    (write (write d o.toNat (CVal.encode p)) (o + 8).toNat (CVal.encode n)).extract (o + 8).toNat
      ((o + 8).toNat + 8) = CVal.encode n := by
  have h1 : (o + 8).toNat + 8 = (o + 8).toNat + (CVal.encode n).size := by
    rw [Loop.size_encode_uint]
  have h2 : (o + 8).toNat + 8 ≤ (write d o.toNat (CVal.encode p)).size := by
    rw [Loop.size_write]; omega
  exact Loop.extract_write_same _ _ _ _ h1 h2

/-- The length member, read after a store of the start alone. -/
theorem extract_bstr_len_old (d : Array MByte) (o : Int) (p : Ptr) (ho : 0 ≤ o) :
    (write d o.toNat (CVal.encode p)).extract (o + 8).toNat ((o + 8).toNat + 8) =
      d.extract (o + 8).toNat ((o + 8).toNat + 8) :=
  Loop.extract_write_other _ _ _ _ _ (Or.inr (by rw [Loop.size_encode_ptr]; omega))

/-- The 16 bytes hold the rest of the slice from the position `k`, whose
bytes are in another block. -/
theorem bstrIn_setBstr {m m' : Mem} {b vb : Nat} {o vo : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {k : Aeneas.Std.Usize}
    (h : Unchanged (setBstr m b o (.obj vb (vo + (k.val : Int)))
      (UInt.ofNat 64 (s.val.length - k.val))) m')
    (ha : AccessOk m b o 16 8 true) (hr : Region m (.obj vb vo) s.val) (hne : b ≠ vb)
    (hk : k.val ≤ s.val.length) :
    BstrIn m' (.obj b o) (s.drop k) := by
  have hlt := accessOk_lt ha
  obtain ⟨blk, hblk⟩ : ∃ blk, m.blocks[b]? = some blk :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hm' := setBstr_block h hblk
  have ha' := ha
  unfold AccessOk at ha'
  rw [hblk] at ha'
  obtain ⟨hl, h0, hn, hro, hal⟩ := ha'
  have h8 : (o + 8).toNat = o.toNat + 8 := by omega
  have hstart : CVal.decode ((write (write blk.data o.toNat (CVal.encode (Ptr.obj vb (vo + (k.val : Int)))))
      (o + 8).toNat (CVal.encode (UInt.ofNat 64 (s.val.length - k.val) : U64))).extract o.toNat
      (o.toNat + 8)) = .ok (Ptr.obj vb (vo + (k.val : Int))) := by
    rw [extract_bstr_start _ _ _ _ h0 hn, Loop.decode_encode_obj]
  have hlen : CVal.decode (α := U64) ((write (write blk.data o.toNat
      (CVal.encode (Ptr.obj vb (vo + (k.val : Int)))))
      (o + 8).toNat (CVal.encode (UInt.ofNat 64 (s.val.length - k.val) : U64))).extract
      (o.toNat + 8) (o.toNat + 8 + 8)) = .ok (UInt.ofNat 64 (s.val.length - k.val)) := by
    rw [← h8, extract_bstr_len _ _ _ _ h0 hn, Loop.decode_encode_uint (by decide)]
  refine ⟨b, o, ⟨(write (write blk.data o.toNat (CVal.encode (Ptr.obj vb (vo + (k.val : Int)))))
      (o + 8).toNat (CVal.encode (UInt.ofNat 64 (s.val.length - k.val) : U64))).extract o.toNat
      (o.toNat + 16)⟩, rfl, ?_, ?_, ⟨?_, Ptr.obj vb (vo + (k.val : Int)), ?_, ?_, ?_⟩, ?_⟩
  · unfold AccessOk
    rw [hm']
    exact ⟨hl, h0, by simp only [Loop.size_write]; exact hn, hro, hal⟩
  · simp only [bytesAt, blockOf, hm', Option.getD_some]
  · simp only [Array.size_extract, Loop.size_write]
    omega
  · show CVal.decode ((Array.extract _ o.toNat (o.toNat + 16)).extract 0 (0 + 8)) = _
    rw [extract_extract16 _ _ 0 8 (by omega), Nat.add_zero]
    exact hstart
  · show CVal.decode ((Array.extract _ o.toNat (o.toNat + 16)).extract 8 (8 + 8)) = _
    rw [extract_extract16 _ _ 8 8 (by omega), hlen]
    simp [Loop.slice_drop_val_length]
  · rw [Loop.slice_drop_val]
    exact region_setBstr h (Loop.region_drop hr k.val hk) hne
  · intro b1 o1 b2 o2 hp hq
    cases hp
    change CVal.decode ((Array.extract _ o.toNat (o.toNat + 16)).extract 0 (0 + 8)) = _ at hq
    rw [extract_extract16 _ _ 0 8 (by omega), Nat.add_zero, hstart] at hq
    injection hq with hq
    injection hq with hb2
    subst hb2
    exact hne

-- The start, then the length, read back after the two stores.
attribute [equiv_loop] extract_bstr_len_old extract_bstr_start extract_bstr_len except_throw

/-- The leaf's `bstr`: `bstrIn_setBstr` with the start and the length as
the pass left them, equal to the position's. -/
theorem bstrIn_setBstr' {m m' : Mem} {b vb : Nat} {o vo : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {k : Aeneas.Std.Usize} {p : Ptr} {n : U64}
    (h : Unchanged (setBstr m b o p n) m') (ha : AccessOk m b o 16 8 true)
    (hr : Region m (.obj vb vo) s.val) (hne : b ≠ vb)
    (hp : p = .obj vb (vo + (k.val : Int))) (hn : n = UInt.ofNat 64 (s.val.length - k.val))
    (hk : k.val ≤ s.val.length) : BstrIn m' (.obj b o) (s.drop k) := by
  subst hp hn
  exact bstrIn_setBstr h ha hr hne hk

/-- The length the C side counts down, one less than the count. -/
theorem uint_ofNat_sub_one_eq {w a b : Nat} (h1 : 1 ≤ a) (h2 : a - 1 = b) :
    UInt.ofNat w a - 1 = UInt.ofNat w b := by
  subst h2
  show (⟨BitVec.ofNat w a - BitVec.ofNat w 1⟩ : UInt w) = ⟨BitVec.ofNat w (a - 1)⟩
  have h : BitVec.ofNat w a = BitVec.ofNat w (a - 1) + BitVec.ofNat w 1 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h1]
  rw [h, BitVec.add_sub_cancel]

/-! ## The tests of a pass, as numbers -/

@[equiv_loop_nat] theorem toU32_cU8_toNat (x : Aeneas.Std.U8) :
    (UInt.toU 32 (Loop.cU8 x)).bv.toNat = x.bv.toNat := by
  have h : x.bv.toNat < 256 := x.bv.isLt
  simp only [UInt.toU, Loop.cU8, BitVec.toNat_setWidth]
  omega

@[equiv_loop_nat] theorem cast_u32_u8_toNat (x : Aeneas.Std.U8) :
    (Aeneas.Std.UScalar.cast .U32 x).bv.toNat = x.bv.toNat := by
  have h := x.bv.isLt
  simp only [Aeneas.Std.UScalar.cast, BitVec.toNat_setWidth, BitVec.zeroExtend,
    Aeneas.Std.UScalarTy.numBits] at h ⊢
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))

/-- The count's test: the C side's `n < bytes` is the port's. -/
@[equiv_loop_nat] theorem cI32_lt_c (i : Aeneas.Std.I32) (a : I32) :
    (Loop.cI32 i < a) ↔ i < (⟨a.bv⟩ : Aeneas.Std.I32) := Iff.rfl

/-- A byte widened to `int` and masked, as the port widens it to `u32`. -/
@[equiv_loop_nat] theorem toS_cU8_band_toNat (y : Aeneas.Std.U8) (k : BitVec 32) :
    ((UInt.toS 32 (Loop.cU8 y)).band ⟨k⟩).bv.toNat = y.bv.toNat &&& k.toNat := by
  simp only [SInt.band, UInt.toS, Loop.cU8, BitVec.toNat_and, BitVec.toNat_setWidth]
  have := y.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

@[equiv_loop_nat] theorem cast_band_toNat (y : Aeneas.Std.U8) (k : Aeneas.Std.U32) :
    (Aeneas.Std.UScalar.cast .U32 y &&& k).bv.toNat = y.bv.toNat &&& k.bv.toNat := by
  show (BitVec.zeroExtend 32 y.bv &&& k.bv).toNat = _
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have := y.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `pass_yield` for a Rust state of four parts. -/
theorem pass_yield4 {β γ σ₁ σ₂ σ₃ σ₄ : Type} {rf : σ₁ × σ₂ × σ₃ × σ₄ → Aeneas.Std.Result γ}
    {Inv : β → Mem → σ₁ × σ₂ × σ₃ × σ₄ → Prop} {μ : σ₁ × σ₂ × σ₃ × σ₄ → Nat}
    {Q : β → Mem → γ → Prop} {bound : Nat} {b' : β} {m' : Mem}
    (s₁ : σ₁) (s₂ : σ₂) (s₃ : σ₃) (s₄ : σ₄)
    (h : Inv b' m' (s₁, s₂, s₃, s₄)) (hμ : μ (s₁, s₂, s₃, s₄) < bound) :
    Pass rf Inv μ Q bound (.ok (.yield b', m')) (rf (s₁, s₂, s₃, s₄)) :=
  pass_yield _ h hμ

/-! ## A signed `1 << n` -/

theorem shl_ofInt_eq {w : Nat} (a : BitVec w) (k : Nat) (h : 0 ≤ a.toInt) :
    BitVec.ofInt w (a.toInt * 2 ^ k) = a <<< k := by
  have hlt := a.isLt
  have ha : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    by_cases hc : 2 * a.toNat < 2 ^ w
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc] at h; omega
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have : ((a.toNat : Int) * 2 ^ k) = ((a.toNat * 2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [this, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

/-- C's signed left shift, with its value as the bits shifted: the three
tests that make it undefined come first, as the definition has them. -/
theorem c_sshl {w : Nat} (a : SInt w) (n : Int) :
    SInt.shl a n =
      if n < 0 ∨ n ≥ w then .error (.ub s!"shift by {n} of a {w}-bit value")
      else if a.bv.toInt < 0 then .error (.ub "left shift of a negative value")
      else if -(2 ^ (w - 1) : Int) ≤ a.bv.toInt * 2 ^ n.toNat ∧
          a.bv.toInt * 2 ^ n.toNat < (2 ^ (w - 1) : Int) then
        .ok ⟨a.bv <<< n.toNat⟩
      else .error (.ub s!"signed overflow in {"left shift"}: {a.bv.toInt * 2 ^ n.toNat} does not fit in {w} bits") := by
  unfold SInt.shl SInt.checked
  simp only [SInt.toInt]
  by_cases h1 : n < 0 ∨ n ≥ w
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.bv.toInt < 0
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (-(2 ^ (w - 1) : Int) ≤ a.bv.toInt * 2 ^ n.toNat ∧
          a.bv.toInt * 2 ^ n.toNat < (2 ^ (w - 1) : Int))
      · simp only [h3, ↓reduceIte, and_self]
        show Except.ok (SInt.ofInt w (a.bv.toInt * 2 ^ n.toNat)) = _
        rw [SInt.ofInt, shl_ofInt_eq _ _ (by omega)]
      · simp only [h3, ↓reduceIte]; rfl

/-- `1 << n` on an `int`: undefined from 31 on, the bit `n` below. Its
tests are on `n` alone, so `omega` reads them. -/
theorem c_sshl_one (n : Int) :
    SInt.shl (1 : SInt 32) n =
      if n < 0 ∨ n ≥ ((32 : Nat) : Int) then .error (.ub s!"shift by {n} of a {32}-bit value")
      else if (31 : Int) ≤ n then
        .error (.ub s!"signed overflow in {"left shift"}: {(1 : SInt 32).bv.toInt * 2 ^ n.toNat} does not fit in {32} bits")
      else .ok ⟨(1 : SInt 32).bv <<< n.toNat⟩ := by
  rw [c_sshl]
  have h1 : (1 : SInt 32).bv.toInt = 1 := rfl
  by_cases ha : n < 0 ∨ n ≥ ((32 : Nat) : Int)
  · rw [ite_eq_left ha, ite_eq_left ha]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right (by rw [h1]; decide)]
    by_cases hb : (31 : Int) ≤ n
    · have h31 : n.toNat = 31 := by omega
      rw [ite_eq_left hb, ite_eq_right]
      rw [h1, h31]; decide
    · have hlt : n.toNat < 31 := by omega
      have hp : (2 : Int) ^ n.toNat < 2 ^ 31 := by
        have := Nat.pow_lt_pow_right (a := 2) (by decide) hlt
        exact_mod_cast this
      have hp0 : (0 : Int) < 2 ^ n.toNat := Int.pow_pos (by decide)
      rw [ite_eq_right hb, ite_eq_left]
      rw [h1, Int.one_mul]
      exact ⟨by omega, hp⟩

/-- Where the C side is undefined, any Rust side agrees. -/
theorem slot_agree_ub {α β : Type} (R : α → Mem → β → Prop) (msg : String)
    (r : Aeneas.Std.Result β) : Agree R (.error (.ub msg)) r :=
  Or.inr (Or.inl ⟨_, rfl, trivial⟩)


/-! ## A caller's local copy of the `bstr` -/

/-- The view a `struct bstr` at `p` holds in `m'` is the end of the one it
held in `m`: it points into the same block, and it ends where that one
ended. So how far the start moved is how much shorter the view is. -/
def ViewStays (m m' : Mem) (p : Ptr) : Prop :=
  ∀ b o qb qo, p = .obj b o → CVal.decode (α := Ptr) (bytesAt m b o 8) = .ok (.obj qb qo) →
    ∃ qo', CVal.decode (α := Ptr) (bytesAt m' b o 8) = .ok (.obj qb qo') ∧
      ∀ n : U64, CVal.decode (α := U64) (bytesAt m b (o + 8) 8) = .ok n →
        ∃ n' : U64, CVal.decode (α := U64) (bytesAt m' b (o + 8) 8) = .ok n' ∧
          qo' + (n'.bv.toNat : Int) = qo + (n.bv.toNat : Int)

theorem viewStays_refl (m : Mem) (p : Ptr) : ViewStays m m p :=
  fun _ _ _ qo _ h => ⟨qo, h, fun n hn => ⟨n, hn, rfl⟩⟩

/-- The 16 bytes written with the view from the position `k` of the slice
they held: the start in the block the old start was in, `k` bytes on, and
the length `k` less. -/
theorem viewStays_setBstr {m m' : Mem} {b vb : Nat} {blk : Block} {o vo : Int} {p : Ptr}
    {n : U64} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {k : Aeneas.Std.Usize}
    (h : Unchanged (setBstr m b o p n) m') (hb : m.blocks[b]? = some blk)
    (h0 : 0 ≤ o) (hn : o + 16 ≤ blk.data.size)
    (hf : CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = Agg.get Ptr v 0)
    (hs : Agg.get Ptr v 0 = .ok (.obj vb vo))
    (hf8 : CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      Agg.get U64 v 8)
    (hl : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.val.length))
    (hp : p = .obj vb (vo + (k.val : Int))) (hk' : n = UInt.ofNat 64 (s.val.length - k.val))
    (hk : k.val ≤ s.val.length) : ViewStays m m' (.obj b o) := by
  subst hp hk'
  intro b' o' qb qo hp hq
  cases hp
  simp only [bytesAt, blockOf_eq hb] at hq
  rw [hf, hs] at hq
  cases hq
  refine ⟨vo + (k.val : Int), ?_, fun n0 hn0 =>
    ⟨UInt.ofNat 64 (s.val.length - k.val), ?_, ?_⟩⟩
  · simp only [bytesAt, blockOf_eq (setBstr_block h hb)]
    rw [extract_bstr_start _ _ _ _ h0 hn, Loop.decode_encode_obj]
  · simp only [bytesAt, blockOf_eq (setBstr_block h hb)]
    rw [extract_bstr_len _ _ _ _ h0 hn, Loop.decode_encode_uint (by decide)]
  · simp only [bytesAt, blockOf_eq hb] at hn0
    rw [hf8, hl] at hn0
    cases hn0
    have hlt := slice_length_lt s
    have h64 : s.val.length < 2 ^ 64 := Nat.lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> omega))
    simp only [UInt.ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h64]
    omega

/-- A leaf's `bstr` and where its view points, from the same facts: the
start and the length as the pass left them, equal to the position's. -/
theorem bstrIn_stays_setBstr {m m' : Mem} {b vb : Nat} {blk : Block} {o vo : Int} {p : Ptr}
    {n : U64} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {k : Aeneas.Std.Usize}
    (h : Unchanged (setBstr m b o p n) m') (ha : AccessOk m b o 16 8 true)
    (hr : Region m (.obj vb vo) s.val) (hne : b ≠ vb) (hb : m.blocks[b]? = some blk)
    (h0 : 0 ≤ o) (hn : o + 16 ≤ blk.data.size)
    (hf : CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = Agg.get Ptr v 0)
    (hs : Agg.get Ptr v 0 = .ok (.obj vb vo))
    (hf8 : CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      Agg.get U64 v 8)
    (hl : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.val.length))
    (hp : p = .obj vb (vo + (k.val : Int))) (hk' : n = UInt.ofNat 64 (s.val.length - k.val))
    (hk : k.val ≤ s.val.length) :
    BstrIn m' (.obj b o) (s.drop k) ∧ ViewStays m m' (.obj b o) :=
  ⟨bstrIn_setBstr' h ha hr hne hp hk' hk, viewStays_setBstr h hb h0 hn hf hs hf8 hl hp hk' hk⟩

/-- The caller's local copy of a `bstr` value `v`, which points into
block `b`, as a callee's `bstr` through a pointer. -/
theorem BstrIn.push {m : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o : Int}
    (hsz : v.bytes.size = 16) (hstart : Agg.get Ptr v 0 = .ok (.obj b o))
    (hlen : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.val.length)) (hr : Region m (.obj b o) s.val) :
    BstrIn { m with blocks := m.blocks.push { data := v.bytes, align := 8, kind := .stack } }
      (.obj m.blocks.size 0) s := by
  have hlt := region_lt hr
  refine ⟨m.blocks.size, 0, v, rfl, ?_, ?_, ⟨hsz, _, hstart, hlen, region_push _ hr⟩, ?_⟩
  · simp only [AccessOk, Array.getElem?_push_size]
    simp [hsz]
  · simp only [bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some]
    rw [← hsz]
    simp
  · intro b1 o1 b2 o2 hp hq
    cases hp
    rw [hstart] at hq
    cases hq
    omega

theorem accessOk_read {m : Mem} {b : Nat} {o : Int} {n al : Nat} (h : AccessOk m b o n al true) :
    AccessOk m b o n al false := by
  unfold AccessOk at h ⊢
  cases hb : m.blocks[b]? with
  | none => rw [hb] at h; exact h.elim
  | some blk =>
    rw [hb] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun h' => absurd h' (by decide), h.2.2.2.2⟩

/-- The read of a whole `bstr` through a pointer. -/
theorem BstrIn.loadAgg {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m (.obj b o) s) :
    ∃ v : Agg, (Mem.loadAgg (.obj b o) 16 8).run m = .ok (v, m) ∧ IsBstr m v s ∧
      OtherView (.obj b o) v ∧ bytesAt m b o 16 = v.bytes := by
  obtain ⟨b', o', v, hp, ha, hby, hv, hov⟩ := h
  cases hp
  refine ⟨v, ?_, hv, hov, hby⟩
  rw [s_loadAgg (accessOk_read ha)]
  simp only [bytesAt] at hby
  rw [hby]

/-- Writes of two different blocks, in either order. -/
theorem modify_comm {α : Type} (a : Array α) {i j : Nat} (h : i ≠ j) (f g : α → α) :
    (a.modify i f).modify j g = (a.modify j g).modify i f := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.getElem?_modify]
  by_cases hi : i = k <;> by_cases hj : j = k
  · omega
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- A callee changed the caller's local copy alone, and the caller ended
the copy: the caller's blocks are as they were. -/
theorem unchanged_drop_local {m m2 : Mem} {blk : Block}
    (hu : UnchangedIn { m with blocks := m.blocks.push blk } m2 [(.obj m.blocks.size 0, 16)]) :
    Unchanged m { m2 with blocks := m2.blocks.modify m.blocks.size kill } := by
  obtain ⟨h1, h2, h3⟩ := hu
  simp only [Array.size_push] at h1 h2 h3
  refine ⟨by simp only [Array.size_modify]; omega, fun i hi => ?_, fun i hi hk => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hd⟩ := h2 i (by omega)
    have hm1 : (m.blocks.push blk)[i]'(by simp; omega) = m.blocks[i] := by
      simp [Array.getElem_push, hi]
    simp only [hm1] at he hsz hd
    have hdata : blk'.data = m.blocks[i].data := by
      apply Array.ext_getElem?
      intro j
      apply hd j
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      simp only [ApartAt]
      omega
    simp only [Array.getElem?_modify, show ¬ (m.blocks.size = i) by omega, ite_false, hb']
    obtain ⟨d, a, l, ro, k, p, dt⟩ := blk'
    simp only at hdata he ⊢
    subst hdata
    rw [he]
  · simp only [Array.size_modify] at hi
    by_cases he : i = m.blocks.size
    · subst he
      simp [Array.getElem_modify, kill]
    · have := h3 i hi (by omega)
      simp only [Array.getElem_modify, show ¬ (m.blocks.size = i) by omega, ite_false]
      exact this

/-- An access to a block of the caller's, in a memory `UnchangedIn` from
it with a block pushed. -/
theorem accessOk_unchangedIn {m m2 : Mem} {blk : Block} {rs : List (Ptr × Nat)} {b : Nat} {o : Int}
    {n al : Nat} {w : Bool}
    (hu : UnchangedIn { m with blocks := m.blocks.push blk } m2 rs) (ha : AccessOk m b o n al w) :
    AccessOk m2 b o n al w := by
  have hlt := accessOk_lt ha
  obtain ⟨-, h2, -⟩ := hu
  obtain ⟨blk', hb', he, hsz, -⟩ := h2 b (by simp; omega)
  have hm1 : ({ m with blocks := m.blocks.push blk } : Mem).blocks[b]'(by simp; omega) =
      m.blocks[b] := by
    simp [Array.getElem_push, hlt]
  rw [hm1] at he hsz
  unfold AccessOk at ha ⊢
  rw [hb']
  rw [Array.getElem?_eq_getElem hlt] at ha
  obtain ⟨d, a, l, ro, k, p, dt⟩ := blk'
  simp only at he hsz ⊢
  rw [← he] at ha
  simp only at ha
  rw [hsz]
  exact ha

/-- The store of the 16 bytes `bs` into block `ob`, then the end of the
local block `k`: the store into the memory with the local ended. -/
theorem copy_back_eq (m2 : Mem) {k ob : Nat} (h : ob ≠ k) {oo : Int} (h0 : 0 ≤ oo)
    (bs : Array MByte) :
    ({ m2 with blocks := (m2.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat bs }).modify k kill } : Mem) =
      wr { m2 with blocks := m2.blocks.modify k kill } ob oo bs := by
  simp only [wr, h0, ↓reduceIte]
  rw [modify_comm _ h]

/-- The caller's memory after a callee changed its local copy of a `bstr`
alone, and the caller stored 16 bytes into block `ob` and ended the copy:
changed in those 16 bytes alone. -/
theorem unchangedIn_copy_back {m m2 : Mem} {blk : Block} {ob : Nat} {oo : Int}
    {bs : Array MByte}
    (hu : UnchangedIn { m with blocks := m.blocks.push blk } m2 [(.obj m.blocks.size 0, 16)])
    (ha : AccessOk m ob oo 16 8 true) (hbs : bs.size = 16) :
    UnchangedIn m { m2 with blocks := (m2.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat bs }).modify m.blocks.size kill }
      [(.obj ob oo, 16)] := by
  have hlt := accessOk_lt ha
  rw [copy_back_eq m2 (by omega) (accessOk_facts ha).1]
  refine unchangedIn_wr_of (unchanged_unchangedIn (unchanged_drop_local hu)
    (unchangedIn_refl _ _)) ?_
  simp only [Covers, hbs, or_false, true_and]
  omega

/-- The `bstr` a callee left in the caller's local copy of `v0`, copied
back into block `ob` before the copy ends: the view points into the block
`v0` pointed into (`ViewStays`), which is not `ob`. -/
theorem bstrIn_copy_back {m m2 : Mem} {v0 v : Agg} {ob sb : Nat} {oo so : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hst : ViewStays { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m2 (.obj m.blocks.size 0))
    (hv0 : Agg.get Ptr v0 0 = .ok (.obj sb so))
    (hv : IsBstr m2 v s) (hov : OtherView (.obj m.blocks.size 0) v)
    (hby : bytesAt m2 m.blocks.size 0 16 = v.bytes)
    (hne : ob ≠ sb) (ha : AccessOk m2 ob oo 16 8 true) (hlt : ob < m.blocks.size) :
    BstrIn { m2 with blocks := (m2.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat v.bytes }).modify m.blocks.size kill }
      (.obj ob oo) s := by
  obtain ⟨hsz, p, hp, hlen, hr⟩ := hv
  have h0 : CVal.decode (α := Ptr) (bytesAt { m with blocks := (m.blocks.push
      { data := v0.bytes, align := 8, kind := .stack }) } m.blocks.size 0 8) =
        .ok (.obj sb so) := by
    simp only [bytesAt, blockOf, Array.getElem?_push_size, Option.getD_some]
    exact hv0
  obtain ⟨qo, hq, -⟩ := hst _ _ _ _ rfl h0
  have e : Agg.get Ptr v 0 = CVal.decode (α := Ptr) (bytesAt m2 m.blocks.size 0 8) := by
    show CVal.decode (v.bytes.extract 0 (0 + 8)) = _
    rw [← hby, extract_bytesAt _ _ _ _ _ _ (le_refl _) (by omega) (by omega)]
    rfl
  rw [e, hq] at hp
  cases hp
  have hne2 : m.blocks.size ≠ sb := hov _ _ _ _ rfl (e.trans hq)
  have hf := accessOk_facts ha
  rw [copy_back_eq m2 (by omega) hf.1]
  obtain ⟨blk, hb⟩ : ∃ blk, m2.blocks[ob]? = some blk :=
    ⟨_, Array.getElem?_eq_getElem (accessOk_lt ha)⟩
  have hk : ({ m2 with blocks := m2.blocks.modify m.blocks.size kill } : Mem).blocks[ob]? =
      some blk := by
    rw [kill_get_ne m2 (by omega), hb]
  rw [blockOf_eq hb] at hf
  refine ⟨ob, oo, v, rfl, ?_, ?_, ⟨hsz, _, e.trans hq, hlen, ?_⟩, ?_⟩
  · rw [accessOk_wr]
    unfold AccessOk at ha ⊢
    rw [hk]
    rw [hb] at ha
    exact ha
  · rw [bytesAt_wr_in _ _ _ _ _ _ hk hf.1 (le_refl _) (by omega) (by omega)]
    simp only [sub_self, Int.toNat_zero, Nat.zero_add]
    rw [← hsz, Array.extract_size]
  · refine region_frame_at hr fun _ => ?_
    rw [wr_getElem?]
    simp [Array.getElem?_modify, hne, hne2]
  · intro b1 o1 b2 o2 h1 h2
    cases h1
    rw [e, hq] at h2
    cases h2
    exact hne

/-- The caller's store through its out pointer, in the memory a callee
left. -/
theorem run_store_back {m m2 : Mem} {blk : Block} {rs : List (Ptr × Nat)} {ob : Nat} {oo : Int}
    {bs : Array MByte} (hu : UnchangedIn { m with blocks := m.blocks.push blk } m2 rs)
    (ha : BstrSlot m (.obj ob oo)) (hsz : bs.size = 16) :
    (Mem.storeBytes (.obj ob oo) bs 8).run m2 = .ok ((), { m2 with blocks := (m2.blocks.modify ob
      fun blk => { blk with data := write blk.data oo.toNat bs }) }) :=
  s_storeBytes (by rw [hsz]; exact accessOk_unchangedIn hu (BstrSlot.access ha))

end Equiv

/-! ## Steps and closers

They extend the loop tier's (`Equiv/LoopTactic.lean`), in the files that
import this module alone. -/

/-- A pass that moved the `bstr` (a yield of a Rust state of four parts):
the invariant again, the measure smaller. -/
macro_rules
  | `(tactic| pass_leaf) => `(tactic| (
      (with_reducible refine Equiv.pass_yield4 _ _ _ _ ?_ ?_)
      · inv_close
      · loop_arith))

/-- The invariant at the start or after a pass: the memory is the start's
with the `bstr` written (`setBstr`), the same or written again. -/
macro_rules
  | `(tactic| inv_close) => `(tactic| (
      dsimp only
      repeat (apply Exists.intro)
      refine ⟨by first
        | assumption
        | exact Equiv.unchanged_setBstr_store (by assumption) (by assumption), ?_⟩
      repeat' (apply And.intro)
      all_goals inv_fact))

open Lean Elab Tactic Meta in
/-- In a pass of a loop over a `bstr` in a caller's block: from the
invariant's `Unchanged (setBstr m b o p n) m'`, the block `b` of `m'` and
each region of `m` in another block, as facts of `m'`. Fails when it adds
nothing. -/
elab "slot_facts" : tactic => withMainContext do
  let mut added := false
  let add (stx : TSyntax `term) : TacticM Bool := do
    let saved ← saveState
    try
      let e ← Term.withSynthesize (elabTerm stx none)
      let t ← instantiateMVars (← inferType e)
      if t.hasExprMVar then throwError "slot_facts: not determined"
      for d in ← getLCtx do
        if (← instantiateMVars d.type) == t then throwError "slot_facts: known"
      let g ← getMainGoal
      let g' ← (← g.assert `hslot t e).intro1P
      replaceMainGoal [g'.2]
      return true
    catch e =>
      if e.isRuntime then throw e
      saved.restore
      return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
    let src := ty.getArg! 0
    unless src.isAppOfArity ``Equiv.setBstr 5 do continue
    let m := src.getArg! 0
    let h ← Term.exprToSyntax d.toExpr
    if ← add (← `(Equiv.setBstr_block $h (by assumption))) then added := true
    for r in ← getLCtx do
      if r.isImplementationDetail then continue
      let rty := (← instantiateMVars r.type).consumeMData
      unless rty.isAppOfArity ``Equiv.Region 3 do continue
      unless rty.getArg! 0 == m do continue
      let hr ← Term.exprToSyntax r.toExpr
      if ← add (← `(Equiv.region_setBstr $h $hr (by assumption))) then added := true
  unless added do throwError "slot_facts: nothing new"

macro_rules
  | `(tactic| sym_step_loop) => `(tactic| slot_facts)

/-- The length after a pass: one less, as a number. -/
macro_rules
  | `(tactic| inv_fact) => `(tactic| (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith))

/-- The C side's locals after a pass, the port's values: the bits are the
same once the signed conversions are read as bits. -/
macro_rules
  | `(tactic| inv_fact) => `(tactic| (
      goal_has Achates.SInt.toU
      simp only [Prod.mk.injEq, eq_self_iff_true, true_and, and_true, Achates.SInt.toU,
        Achates.UInt.ofInt, Achates.SInt.toInt, BitVec.ofInt_toInt]
      (try rw [BitVec.sshiftRight_eq_of_msb_false (by decide)])
      first | rfl | (refine ⟨?_, ?_⟩ <;> rfl)))

/-- The result of a leaf: the two sides' values, equal as bits. -/
macro "slot_at_result" : tactic => `(tactic| first
    | rfl
    | (simp only [equiv_unfold, Equiv.Loop.cU8]; with_reducible rfl)
    | (simp_all only [equiv_unfold, Equiv.Loop.cU8, equiv_nat, equiv_loop_nat]; done))

/-- The `bstr` at a leaf: the caller's, or the 16 bytes as the pass left
them. -/
macro "slot_at_bstr" : tactic => `(tactic| first
    | assumption
    | (refine Equiv.bstrIn_setBstr' (by first | assumption | exact Equiv.unchanged_refl _)
         (Equiv.BstrIn.access (by assumption)) (by assumption) (by assumption) ?_ ?_ ?_
       · first | rfl | (simp only [Achates.Ptr.obj.injEq, true_and]; loop_arith)
       · first | rfl | (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith)
       · loop_arith))

/-- Where the `bstr`'s view points at a leaf: into the block it pointed
into, with the 16 bytes as they were or as the pass left them. -/
macro "slot_at_stays" : tactic => `(tactic| exact Equiv.viewStays_refl _ _)

/-- The `bstr` at a leaf with where its view points, where the pass wrote
the 16 bytes: both from the start and the length it left. -/
macro "slot_at_both" : tactic => `(tactic| (
    refine Equiv.bstrIn_stays_setBstr (by first | assumption | exact Equiv.unchanged_refl _)
      (Equiv.BstrIn.access (by assumption)) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) ?_ ?_ ?_
    · first | rfl | (simp only [Achates.Ptr.obj.injEq, true_and]; loop_arith)
    · first | rfl | (refine Equiv.uint_ofNat_sub_one_eq ?_ ?_ <;> loop_arith)
    · loop_arith))

/-- A leaf: the memory is the caller's, or the caller's with the 16 bytes
written (`setBstr`); the result is the port's; the `bstr` holds the port's
slice from the position, and where a caller needs it, its view points into
the block it pointed into. -/
macro "slot_at_leaf" : tactic => `(tactic| (
    (try simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok])
    refine ⟨?_, ?_, ?_⟩
    · first
      | exact Equiv.unchangedIn_refl _ _
      | exact Equiv.unchangedIn_setBstr (by first | assumption | exact Equiv.unchanged_refl _)
          (by assumption)
    · slot_at_result
    · first
      | slot_at_bstr
      | slot_at_both
      | (refine ⟨?_, ?_⟩
         · slot_at_bstr
         · slot_at_stays)))

/-- `loop_intro`, with the shifts of both sides unfolded: the C side's
`>>` of an `int`, the port's `>>>` of a `u32` by an `i32`. -/
syntax "slot_intro" "[" Lean.Parser.Tactic.simpLemma,* "]" term : tactic
macro_rules
  | `(tactic| slot_intro [$xs,*] $n) => `(tactic|
      loop_intro [$xs,*, Achates.SInt.shr, Equiv.r_shr_ui, Aeneas.Std.UScalar.shiftRight_IScalar,
        Aeneas.Std.UScalar.shiftRight] $n)

open Lean Elab Tactic Meta in
/-- The loop rule where the Rust side starts with a call of its loop
function `f`: the function of the state and the start are read off that
call, whose first `fixed` arguments stay fixed. The pass unfolds `xs` and
the shifts of both sides; after the rule the Rust loop's result is `y`,
taken apart. -/
elab "slot_loop" "(" &"f" ":=" f:ident ")" "(" &"fixed" ":=" k:num ")"
    "(" &"inv" ":=" inv:term ")" "(" &"post" ":=" post:term ")"
    "(" &"measure" ":=" mu:term ")"
    "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  evalTactic (← `(tactic| try simp only [bind_assoc, Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_ok,
    Aeneas.Std.bind_tc_ok]))
  withMainContext do
  let fn ← realizeGlobalConstNoOverload f
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "slot_loop: not an Agree goal"
  let r := Equiv.Slot.head (goal.getArg! 4)
  unless r.isAppOf fn do throwError "slot_loop: the Rust side does not start with {fn}"
  let args := r.getAppArgs
  let nfix := k.getNat
  let fixed := args.extract 0 nfix
  let st := args.extract nfix args.size
  if st.size == 0 then throwError "slot_loop: no state"
  let tys ← st.mapM fun e => inferType e
  let mut stTy := tys.back!
  for t in (tys.pop).reverse do
    stTy ← mkAppM ``Prod #[t, stTy]
  let rf ← withLocalDeclD `st stTy fun s => do
    let mut projs : Array Expr := #[]
    let mut cur := s
    for _ in [0:st.size - 1] do
      projs := projs.push (← mkAppM ``Prod.fst #[cur])
      cur ← mkAppM ``Prod.snd #[cur]
    projs := projs.push cur
    mkLambdaFVars #[s] (mkAppN r.getAppFn (fixed ++ projs))
  let mut s0 := st.back!
  for a in (st.pop).reverse do
    s0 ← mkAppM ``Prod.mk #[a, s0]
  let rfS ← Term.exprToSyntax rf
  let s0S ← Term.exprToSyntax s0
  let eqS := mkIdent (fn ++ `eq_1)
  let y := mkIdent `y
  evalTactic (← `(tactic| loop_rule (rf := $rfS) (inv := $inv) (post := $post) (measure := $mu)
    (start := $s0S) (eq := $eqS) (out := $y) [$xs,*, Achates.UInt.shl, Equiv.r_shl_ui,
      Aeneas.Std.UScalar.shiftLeft_IScalar, Aeneas.Std.UScalar.shiftLeft, Bool.false_eq_true]))
  evalTactic (← `(tactic| destruct_prod $y))
  evalTactic (← `(tactic| simp only [] at *))

/-- The C side is undefined here: the goal holds. -/
macro "ub_close" : tactic => `(tactic| first
    | with_reducible exact Equiv.slot_agree_ub _ _ _
    | (simp only [Equiv.except_bind_error]; with_reducible exact Equiv.slot_agree_ub _ _ _))

open Lean Elab Tactic Meta in
/-- Rewrites the goal's `toInt` of a sum, difference or product that a
test taken before says does not overflow into the sum, difference or
product of the `toInt`s, so that `omega` reads the tests that follow.
Fails when it rewrites nothing. -/
elab "ovf_lin" : tactic => withMainContext do
  let mut done := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some p := ty.not? | continue
    let some (_, lhs, rhs) := p.eq? | continue
    unless rhs.isConstOf ``Bool.true do continue
    let lem? : Option Name :=
      if lhs.isAppOfArity ``BitVec.smulOverflow 3 then some ``BitVec.toInt_mul_of_not_smulOverflow
      else if lhs.isAppOfArity ``BitVec.ssubOverflow 3 then some ``BitVec.toInt_sub_of_not_ssubOverflow
      else if lhs.isAppOfArity ``BitVec.saddOverflow 3 then some ``BitVec.toInt_add_of_not_saddOverflow
      else none
    let some lem := lem? | continue
    let pf ← mkAppM lem #[.fvar d.fvarId]
    let g ← getMainGoal
    try
      let r ← g.rewrite (← g.getType) pf
      let g' ← g.replaceTargetEq r.eNew r.eqProof
      replaceMainGoal (g' :: r.mvarIds)
      done := true
    catch _ => pure ()
  unless done do throwError "ovf_lin: nothing to rewrite"
  evalTactic (← `(tactic| try simp only [BitVec.reduceToInt]))

/-- A step after the loop: `sym_step_loop`'s, where an undefined C side
closes at once and a test is refuted by the tests before it alone
(`split_contra`, `omega`), never by bit-blasting the context. -/
macro "slot_step" : tactic => `(tactic| first
    | ub_close
    | ovf_lin
    | ((casesm _ ∨ _) <;> (try casesm* _ ∧ _) <;> subst_vars)
    | sym_step_rg
    | sym_step_mem
    | (goal_has Aeneas.Std.uncurry
       simp only [Aeneas.Std.uncurry_apply_pair])
    | (split <;> (rename_i hsplit; (try simp only [equiv_nat, equiv_loop_nat, BitVec.ofNat_eq_ofNat,
          Aeneas.Std.U8.bv, Aeneas.Std.U16.bv, Aeneas.Std.U32.bv, Aeneas.Std.U64.bv,
          Aeneas.Std.Usize.bv, Aeneas.Std.I8.bv, Aeneas.Std.I16.bv, Aeneas.Std.I32.bv,
          Aeneas.Std.I64.bv] at hsplit); try subst_var_eq hsplit) <;>
        try (exfalso; first | split_contra | omega)))

/-- After the loop: the Rust values in the hypotheses as the tests read
them (`r_uval`), `xs` and the joint normal forms unfolded (`1 << n` by
`c_sshl_one`), the steps run, and each leaf closed. -/
syntax "slot_rest" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| slot_rest [$xs,*]) => `(tactic| (
      try simp only [Equiv.r_uval, Equiv.r_ival, Aeneas.Std.UScalarTy.numBits,
        Aeneas.Std.IScalarTy.numBits] at *
      try simp only [$xs,*]
      try simp only [Equiv.c_sshl_one]
      simp only [equiv_unfold, BitVec.shiftLeft_eq, BitVec.signExtend_eq, BitVec.ofNat_eq_ofNat,
        Aeneas.Std.U8.bv, Aeneas.Std.U16.bv, Aeneas.Std.U32.bv, Aeneas.Std.U64.bv,
        Aeneas.Std.Usize.bv, Aeneas.Std.I8.bv, Aeneas.Std.I16.bv, Aeneas.Std.I32.bv,
        Aeneas.Std.I64.bv]
      repeat' slot_step
      all_goals slot_at_leaf))

/-- What the caller's statement says of the `bstr` copied back, from the
callee's facts: that the callee's view stays in its block, the copy read
whole, that it is no view of itself, and its bytes. A statement that says
more adds a rule. -/
syntax "copy_back_fact " ident ident ident ident : tactic

macro_rules
  | `(tactic| copy_back_fact $hys $hv $hov $hby) => `(tactic|
      exact Equiv.bstrIn_copy_back $hys (by assumption) $hv $hov $hby (by assumption)
        (Equiv.accessOk_unchangedIn (by assumption) (Equiv.BstrSlot.access (by assumption)))
        (by assumption))

open Lean Elab Tactic Meta in
/-- The rest of a caller that passed its local copy of a `bstr` argument
to a callee whose theorem says where the view points (`ViewStays`), from
the callee's result on: where the result is not negative, the C side
copies the copy back through its out pointer and the port returns the
callee's slice; else both return the argument as it was. -/
elab "slot_copy_back" : tactic => withMainContext do
  -- The callee's facts whole: its result is taken apart first.
  let mut found : Option (Expr × Expr × Expr) := none
  -- The facts where a module the proof imports took them apart
  -- (`written_slot_facts`, `Equiv/LocalSlot.lean`): each by itself.
  let mut stays : Option Expr := none
  let mut inAt : Option (Expr × Expr) := none
  let mut res : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Equiv.ViewStays 3 then stays := some d.toExpr
    if ty.isAppOfArity ``Equiv.BstrIn 3 then inAt := some (d.toExpr, ty.getArg! 1)
    if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isFVar && rhs.isAppOfArity ``Equiv.i32 1 then res := some (rhs.getArg! 0)
    unless ty.isAppOfArity ``And 2 do continue
    let rest := ty.getArg! 1
    unless rest.isAppOfArity ``And 2 && (rest.getArg! 1).isAppOfArity ``Equiv.ViewStays 3 do
      continue
    let some (_, lhs, rhs) := (ty.getArg! 0).eq? | continue
    unless lhs.isAppOfArity ``Prod.fst 3 && rhs.isAppOfArity ``Equiv.i32 1 do continue
    found := some (d.toExpr, lhs.getArg! 2, rhs.getArg! 0)
  let (hyb, hys) := (mkIdent `hyb, mkIdent `hys)
  let r ← match found, stays, inAt, res with
    | some (h, y, r), _, _, _ =>
      unless y.isFVar do throwError "slot_copy_back: the callee's result is not a local"
      let hs ← Term.exprToSyntax h
      let ys ← Term.exprToSyntax y
      evalTactic (← `(tactic| (
        obtain ⟨hy1, $hyb, $hys⟩ := $hs
        rcases hy : $ys with ⟨y1, y2⟩
        subst hy
        try dsimp only at hy1
        try dsimp only at $hyb:ident
        subst hy1)))
      pure r
    | none, some s, some (b, _), some r =>
      let ss ← Term.exprToSyntax s
      let bs ← Term.exprToSyntax b
      evalTactic (← `(tactic| (
        have $hys := $ss
        have $hyb := $bs)))
      pure r
    | _, _, _, _ => throwError "slot_copy_back: no callee result that says `ViewStays`"
  let rs ← Term.exprToSyntax r
  evalTactic (← `(tactic| (
    by_cases hr : 0 ≤ Achates.SInt.toInt $rs
    · have hc : $rs ≥ 0 := hr
      have hrust : Equiv.i32 $rs ≥ 0#i32 := hr
      obtain ⟨v, hrun, hv, hov, hby⟩ := Equiv.BstrIn.loadAgg $hyb
      simp only [hc, decide_true, Bool.true_and, Bool.and_true, ↓reduceIte, StateT.run_bind, hrun,
        Equiv.except_bind_ok]
      rw [Equiv.run_store_back (by assumption) (by assumption) hv.1]
      simp only [Aeneas.Std.uncurry_apply_pair, hrust, ↓reduceIte, Equiv.except_bind_ok,
        StateT.run_pure, Equiv.except_pure, Equiv.agree_ok_ok]
      exact ⟨Equiv.unchangedIn_copy_back (by assumption) (Equiv.BstrSlot.access (by assumption))
        hv.1, trivial, fun _ => by copy_back_fact $hys hv hov hby, fun _ => absurd hr (by omega)⟩
    · have hc : ¬ ($rs ≥ 0) := hr
      have hrust : ¬ (Equiv.i32 $rs ≥ 0#i32) := hr
      simp only [hc, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Aeneas.Std.uncurry_apply_pair, hrust, StateT.run_pure, Equiv.except_pure,
        Equiv.except_bind_ok, Equiv.agree_ok_ok]
      exact ⟨Equiv.unchanged_unchangedIn (Equiv.unchanged_drop_local (by assumption))
        (Equiv.unchangedIn_refl _ _), trivial, fun h => absurd h hr,
        fun _ => ⟨Equiv.unchanged_drop_local (by assumption), trivial⟩⟩)))

/-- A caller's leaf after a callee that moved the caller's local copy of a
`bstr` argument. -/
macro_rules
  | `(tactic| slot_leaf) => `(tactic| slot_copy_back)

/-- A callee's `bstr` through a pointer: the caller's local copy of its
`bstr` argument. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| (
      target_is Equiv.BstrIn
      exact Equiv.BstrIn.push (by assumption) (by assumption) (by assumption) (by assumption)))
