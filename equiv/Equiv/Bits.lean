import Equiv.Struct
/-!
# A bit-field the C side writes

C stores a bit-field (`s->seekable = true` on `unsigned int seekable : 1`)
by reading the bytes that hold it, changing the field's bits and writing
the bytes back (`Mem.storeBits`). When the field fits in one byte:

* `run_storeBits_byte`: the store is a write of one byte, `newByte`, the
  old byte with the field's bits set; it needs the old byte to hold a
  value (`ByteDef`), as a byte some earlier store wrote does.
* `run_loadBits_wr_bits_other`, `run_loadBits_wr_bits_same`: a read of a
  bit-field of that byte after the write: another field reads as before,
  the field written reads the value stored.
* `byteDef_*`: a byte holds a value after writes elsewhere, pushes and
  ended blocks, and after the store itself.

Only the theorems whose C side stores a bit-field import this module.
-/
open Achates
namespace Equiv

/-- The byte at byte `o` of block `b` holds a value, as a bit-field in it
needs: `storeBits` keeps the bits around the field, which a byte never
written does not have. -/
def ByteDef (M : Mem) (b : Nat) (o : Int) : Prop := ∃ x : UInt8, bytesAt M b o 1 = #[.byte x]

/-- The byte `storeBits` writes for the bit-field of `w` bits at bit `s` of
a byte that held `x`, set to `v`. -/
def setBitsNat (x s w v : Nat) : Nat :=
  x - (x &&& ((2 ^ w - 1) <<< s) % 256) + ((v % 2 ^ w) <<< s) % 256



theorem pow_le_256 {s w : Nat} (h : s + w ≤ 8) : 2 ^ w * 2 ^ s ≤ 256 := by
  rw [← Nat.pow_add]
  calc 2 ^ (w + s) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 256 := by decide

theorem mask_lt {s w : Nat} (h : s + w ≤ 8) : (2 ^ w - 1) <<< s < 256 := by
  rw [Nat.shiftLeft_eq]
  have h1 : (2 ^ w - 1) * 2 ^ s < 2 ^ w * 2 ^ s :=
    Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := w); omega) (Nat.two_pow_pos s)
  have := pow_le_256 h
  omega

theorem field_lt {s w : Nat} (v : Nat) (h : s + w ≤ 8) : (v % 2 ^ w) <<< s < 256 := by
  rw [Nat.shiftLeft_eq]
  have h1 : v % 2 ^ w * 2 ^ s < 2 ^ w * 2 ^ s :=
    Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.two_pow_pos s)
  have := pow_le_256 h
  omega

theorem land_mask (x s w : Nat) : x &&& (2 ^ w - 1) <<< s = 2 ^ s * (x / 2 ^ s % 2 ^ w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : s ≤ i
  · have : i - s + s = i := by omega
    simp only [ge_iff_le, h, decide_true, Bool.true_and, this]
    cases Nat.testBit x i <;> simp
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

theorem setBitsNat_eq (x s w v : Nat) (h : s + w ≤ 8) :
    setBitsNat x s w v = 2 ^ s * (2 ^ w * (x / 2 ^ (s + w)) + v % 2 ^ w) + x % 2 ^ s := by
  unfold setBitsNat
  rw [Nat.mod_eq_of_lt (mask_lt h), Nat.mod_eq_of_lt (field_lt v h), land_mask,
    Nat.shiftLeft_eq]
  have h1 := Nat.div_add_mod x (2 ^ s)
  have h2 := Nat.div_add_mod (x / 2 ^ s) (2 ^ w)
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at h2
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  generalize x / 2 ^ (s + w) = q at h2 ⊢
  generalize x / 2 ^ s % 2 ^ w = c at h2 ⊢
  generalize x / 2 ^ s = d at h1 h2 ⊢
  rw [← h2, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add] at h1
  rw [Nat.mul_comm (v % 2 ^ w) (2 ^ s)]
  omega

theorem testBit_setBitsNat (x s w v : Nat) (h : s + w ≤ 8) (j : Nat) :
    Nat.testBit (setBitsNat x s w v) j =
      if s ≤ j ∧ j < s + w then Nat.testBit v (j - s) else Nat.testBit x j := by
  rw [setBitsNat_eq x s w v h, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos s))]
  by_cases hj : j < s
  · simp only [hj, ite_true, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
    have : ¬ (s ≤ j ∧ j < s + w) := by omega
    simp only [this, ite_false]
  · simp only [hj, ite_false]
    rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos w))]
    by_cases hw : j - s < w
    · have : s ≤ j ∧ j < s + w := by omega
      simp only [hw, ite_true, this, and_self, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
    · have : ¬ (s ≤ j ∧ j < s + w) := by omega
      simp only [hw, ite_false, this, Nat.testBit_div_two_pow]
      congr 1
      omega

/-- A bit-field read in the byte a bit-field store wrote, apart from the
field it stored: what the byte held. -/
theorem getBits_setBits_other (x : UInt8) (s w v s' w' : Nat) (h : s + w ≤ 8) (h' : s' + w' ≤ 8)
    (hd : s' + w' ≤ s ∨ s + w ≤ s') :
    ((UInt8.ofNat (setBitsNat x.toNat s w v)).toNat >>> s') % 2 ^ w' = (x.toNat >>> s') % 2 ^ w' := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < w'
  · have h8 : s' + i < 8 := by omega
    have hn : ¬ (s ≤ s' + i ∧ s' + i < s + w) := by omega
    simp only [hi, decide_true, Bool.true_and, h8, testBit_setBitsNat _ _ _ _ h, hn, ite_false]
  · simp only [hi, decide_false, Bool.false_and]

/-- The bit-field a bit-field store wrote, read: what it stored. -/
theorem getBits_setBits_same (x : UInt8) (s w v : Nat) (h : s + w ≤ 8) :
    ((UInt8.ofNat (setBitsNat x.toNat s w v)).toNat >>> s) % 2 ^ w = v % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < w
  · have h8 : s + i < 8 := by omega
    have hn : s ≤ s + i ∧ s + i < s + w := by omega
    have hs : s + i - s = i := by omega
    simp only [hi, decide_true, Bool.true_and, h8, testBit_setBitsNat _ _ _ _ h, hn, and_self,
      ite_true, hs]
  · simp only [hi, decide_false, Bool.false_and]


/-- A byte with the bit-field of `w` bits at bit `s` set to `v`; a byte
that holds no value stays as it is. -/
def setByteBits : MByte → Nat → Nat → Nat → MByte
  | .byte x, s, w, v => .byte (UInt8.ofNat (setBitsNat x.toNat s w v))
  | y, _, _, _ => y

/-- The byte a store into the bit-field of `w` bits at bit `s` of the byte
at byte `o` of block `b` writes: the byte with the field set to `v`. -/
def newByte (M : Mem) (b : Nat) (o : Int) (s w v : Nat) : MByte :=
  setByteBits ((bytesAt M b o 1)[0]?.getD .undef) s w v

/-- What a read of a bit-field gives from its byte `y`, which no memory
changes. -/
def bitsOf (y : MByte) (s w : Nat) : Except Err (Nat × Mem) :=
  (Mem.bitByte y).run {} >>= fun p => .ok ((p.1 >>> s) % 2 ^ w, p.2)

/-- Why a store into a bit-field of one byte stops, where it does: the read
of the byte, or the write. -/
def bitsMsg (M : Mem) (b : Nat) (o : Int) : String :=
  if AccessOk M b o 1 1 false then accessMsg M b o 1 1 true else accessMsg M b o 1 1 false

theorem accessOk_read_of_write {M : Mem} {b : Nat} {o : Int} {n al : Nat}
    (h : AccessOk M b o n al true) : AccessOk M b o n al false := by
  unfold AccessOk at h ⊢
  split at h
  · obtain ⟨h1, h2, h3, -, h5⟩ := h
    exact ⟨h1, h2, h3, fun h => absurd h (by simp), h5⟩
  · exact h.elim

/-- A store into a bit-field that lies in one byte, a byte that holds a
value: the byte with the field's bits replaced. -/
theorem run_storeBits_byte (M : Mem) (b : Nat) (o : Int) (s w v : Nat)
    (hk : Mem.bitBytes s w = 1) (hmask : ((2 ^ w - 1) <<< s >>> (8 * 0)) % 256 ≠ 255)
    (hd : ByteDef M b o) :
    (Mem.storeBits (.obj b o) s w v).run M =
      if AccessOk M b o 1 1 true then
        .ok (v % 2 ^ w, wr M b o #[newByte M b o s w v])
      else .error (.ub (bitsMsg M b o)) := by
  obtain ⟨x, hx⟩ := hd
  unfold Mem.storeBits
  simp only [hk, StateT.run_bind, run_loadBytes_if]
  by_cases hr : AccessOk M b o 1 1 false
  · simp only [hr, ite_true, Equiv.except_bind_ok, hx]
    rw [Array.mapM_eq_mapM_toList]
    simp only [Array.toList_range, List.range_succ, List.range_zero, List.nil_append,
      List.mapM_cons, List.mapM_nil, Nat.mul_zero, hmask, ite_false]
    have hb : newByte M b o s w v = .byte (UInt8.ofNat (setBitsNat x.toNat s w v)) := by
      simp [newByte, hx, setByteBits]
    simp only [StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.getD_some, Mem.bitByte,
      StateT.run_pure, Nat.shiftRight_zero, run_storeBytes_if, hb, setBitsNat, List.size_toArray,
      List.length_cons, List.length_nil, Nat.zero_add]
    simp only [pure_bind, map_pure, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add]
    split
    · rfl
    · simp only [bitsMsg, hr, ite_true]
      rfl
  · have hw : ¬ AccessOk M b o 1 1 true := fun h => hr (accessOk_read_of_write h)
    simp only [hr, ite_false, hw, bitsMsg]
    rfl


theorem accessMsg_wr (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (o' : Int)
    (n al : Nat) (w : Bool) : accessMsg (wr M b o bs) b' o' n al w = accessMsg M b' o' n al w := by
  unfold accessMsg
  rw [run_access_same (sameShape_wr M b o bs)]
  cases (Mem.access (.obj b' o') n al w).run M <;> rfl

/-- The bytes a read of one byte gives, where it is defined: one. -/
theorem bytesAt_one {M : Mem} {b : Nat} {o : Int} (h : AccessOk M b o 1 1 false) :
    bytesAt M b o 1 = #[(bytesAt M b o 1)[0]?.getD .undef] := by
  have hs := size_bytesAt h
  apply Array.ext_getElem?
  intro i
  by_cases hi : i = 0
  · subst hi; simp [Array.getElem?_eq_getElem (show 0 < (bytesAt M b o 1).size by omega)]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by simp; omega)]

/-- The byte a write of one byte wrote, read back. -/
theorem bytesAt_wr_one {M : Mem} {b : Nat} {o : Int} (y : MByte) (h : AccessOk M b o 1 1 false) :
    bytesAt (wr M b o #[y]) b o 1 = #[y] := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    obtain ⟨-, h0, h1, -, -⟩ := h
    rw [bytesAt_wr_in M b o o #[y] 1 hb h0 (le_refl _) (by simp) h1]
    simp
  · exact h.elim

/-- A read of a bit-field in one byte: the bits of that byte. -/
theorem run_loadBits_one (M : Mem) (b : Nat) (o : Int) (s w : Nat) (hk : Mem.bitBytes s w = 1)
    (y : MByte) (hy : bytesAt M b o 1 = #[y]) (ha : AccessOk M b o 1 1 false) :
    (Mem.loadBits (.obj b o) s w).run M = withMem (bitsOf y s w) M := by
  unfold Mem.loadBits
  simp only [hk, StateT.run_bind, run_loadBytes_if, ha, ite_true, except_bind_ok, hy]
  rw [← Array.foldrM_toList]
  simp only [List.foldrM_cons, List.foldrM_nil]
  cases y with
  | byte x => simp [Mem.bitByte, bitsOf] <;> rfl
  | _ => rfl

/-- A bit-field read in the byte a store into another bit-field of it
wrote: what the byte held there. -/
theorem run_loadBits_wr_bits_other (M : Mem) (b : Nat) (o : Int) (s w v s' w' : Nat)
    (h : s + w ≤ 8) (h' : s' + w' ≤ 8) (hw' : 0 < w') (hd : s' + w' ≤ s ∨ s + w ≤ s') :
    (Mem.loadBits (.obj b o) s' w').run (wr M b o #[newByte M b o s w v]) =
      withMem ((Mem.loadBits (.obj b o) s' w').run M) (wr M b o #[newByte M b o s w v]) := by
  have hk : Mem.bitBytes s' w' = 1 := by unfold Mem.bitBytes; omega
  by_cases ha : AccessOk M b o 1 1 false
  · obtain ⟨y, hy⟩ : ∃ y, bytesAt M b o 1 = #[y] := ⟨_, bytesAt_one ha⟩
    have ha' : AccessOk (wr M b o #[newByte M b o s w v]) b o 1 1 false := (accessOk_wr ..).mpr ha
    rw [run_loadBits_one _ _ _ _ _ hk _ (bytesAt_wr_one _ ha) ha',
      run_loadBits_one _ _ _ _ _ hk _ hy ha, withMem_withMem]
    have hn : newByte M b o s w v = setByteBits y s w v := by simp [newByte, hy]
    rw [hn]
    cases y with
    | byte x =>
      simp only [setByteBits, bitsOf, Mem.bitByte, StateT.run_pure, pure_bind, withMem_ok]
      rw [getBits_setBits_other x s w v s' w' h h' hd]
    | _ => rfl
  · have ha' : ¬ AccessOk (wr M b o #[newByte M b o s w v]) b o 1 1 false := fun h =>
      ha ((accessOk_wr ..).mp h)
    unfold Mem.loadBits
    simp only [hk, StateT.run_bind, run_loadBytes_if, ha, ha', ite_false, accessMsg_wr]
    rfl

/-- A result with its value replaced by `y`. -/
def setVal {α β : Type} (y : β) : Except Err (α × Mem) → Except Err (β × Mem)
  | .ok (_, m) => .ok (y, m)
  | .error e => .error e

theorem setVal_ok {α β : Type} (y : β) (x : α) (m : Mem) : setVal y (.ok (x, m)) = .ok (y, m) := rfl
theorem setVal_error {α β : Type} (y : β) (e : Err) :
    setVal (α := α) y (.error e) = .error e := rfl

/-- The bit-field a store wrote, read back: what it stored, where a read
of it before the store gives a value. -/
theorem run_loadBits_wr_bits_same (M : Mem) (b : Nat) (o : Int) (s w v : Nat)
    (h : s + w ≤ 8) (hw : 0 < w) :
    (Mem.loadBits (.obj b o) s w).run (wr M b o #[newByte M b o s w v]) =
      setVal (v % 2 ^ w)
        (withMem ((Mem.loadBits (.obj b o) s w).run M) (wr M b o #[newByte M b o s w v])) := by
  have hk : Mem.bitBytes s w = 1 := by unfold Mem.bitBytes; omega
  by_cases ha : AccessOk M b o 1 1 false
  · obtain ⟨y, hy⟩ : ∃ y, bytesAt M b o 1 = #[y] := ⟨_, bytesAt_one ha⟩
    have ha' : AccessOk (wr M b o #[newByte M b o s w v]) b o 1 1 false := (accessOk_wr ..).mpr ha
    rw [run_loadBits_one _ _ _ _ _ hk _ (bytesAt_wr_one _ ha) ha',
      run_loadBits_one _ _ _ _ _ hk _ hy ha, withMem_withMem]
    have hn : newByte M b o s w v = setByteBits y s w v := by simp [newByte, hy]
    rw [hn]
    cases y with
    | byte x =>
      simp only [setByteBits, bitsOf, Mem.bitByte, StateT.run_pure, pure_bind, withMem_ok,
        setVal_ok]
      rw [getBits_setBits_same x s w v h]
    | _ => rfl
  · have ha' : ¬ AccessOk (wr M b o #[newByte M b o s w v]) b o 1 1 false := fun h =>
      ha ((accessOk_wr ..).mp h)
    unfold Mem.loadBits
    simp only [hk, StateT.run_bind, run_loadBytes_if, ha, ha', ite_false, accessMsg_wr]
    rfl

/-! ### Which bytes hold a value -/

theorem byteDef_of_loadBits {M M' : Mem} {b : Nat} {o : Int} {s w n : Nat}
    (hk : Mem.bitBytes s w = 1) (h : (Mem.loadBits (.obj b o) s w).run M = .ok (n, M')) :
    ByteDef M b o := by
  by_cases ha : AccessOk M b o 1 1 false
  · obtain ⟨y, hy⟩ : ∃ y, bytesAt M b o 1 = #[y] := ⟨_, bytesAt_one ha⟩
    rw [run_loadBits_one _ _ _ _ _ hk _ hy ha] at h
    cases y with
    | byte x => exact ⟨x, hy⟩
    | _ => cases h
  · unfold Mem.loadBits at h
    simp only [hk, StateT.run_bind, run_loadBytes_if, ha, ite_false] at h
    cases h

theorem byteDef_wr_apart {M : Mem} {b b' : Nat} {o o' : Int} {bs : Array MByte}
    (h : ByteDef M b o) (h0 : 0 ≤ o) (ha : b' ≠ b ∨ o + 1 ≤ o' ∨ o' + bs.size ≤ o) :
    ByteDef (wr M b' o' bs) b o := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  unfold bytesAt at hx ⊢
  unfold blockOf at hx ⊢
  rw [wr_getElem?]
  split
  · rename_i hc
    obtain ⟨h0', rfl⟩ := hc
    cases hb : M.blocks[b']? with
    | none => simp [hb] at hx ⊢; exact hx
    | some blk =>
      simp only [hb, Option.map_some, Option.getD_some] at hx ⊢
      rw [Loop.extract_write_other _ _ _ _ _ (by omega)]
      exact hx
  · exact hx

theorem byteDef_push {M : Mem} {b : Nat} {o : Int} (x : Block) (h : ByteDef M b o)
    (hb : b < M.blocks.size) : ByteDef { M with blocks := M.blocks.push x } b o := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [bytesAt_push M x hb]; exact hy⟩

theorem byteDef_kill {M : Mem} {b k : Nat} {o : Int} (h : ByteDef M b o) (hk : k ≠ b) :
    ByteDef { M with blocks := M.blocks.modify k kill } b o := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [bytesAt_local (kill_get_ne M hk)]; exact hy⟩

theorem byteDef_wr_new {M : Mem} {b : Nat} {o : Int} {s w v : Nat} (h : ByteDef M b o) :
    ByteDef (wr M b o #[newByte M b o s w v]) b o := by
  obtain ⟨x, hx⟩ := h
  by_cases h0 : 0 ≤ o
  · have hn : newByte M b o s w v = .byte (UInt8.ofNat (setBitsNat x.toNat s w v)) := by
      simp [newByte, hx, setByteBits]
    refine ⟨UInt8.ofNat (setBitsNat x.toNat s w v), ?_⟩
    rw [hn]
    have hsz : (bytesAt M b o 1).size = 1 := by rw [hx]; rfl
    unfold bytesAt at hsz ⊢
    unfold blockOf at hsz ⊢
    rw [wr_getElem?]
    simp only [h0, true_and, ite_true]
    cases hb : M.blocks[b]? with
    | none =>
      simp only [hb, Option.getD_none, Array.size_extract] at hsz
      have : (default : Block).data.size = 0 := rfl
      omega
    | some blk =>
      simp only [hb, Option.map_some, Option.getD_some] at hsz ⊢
      simp only [Array.size_extract] at hsz
      rw [Loop.extract_write_same _ _ _ _ (by simp) (by omega)]
  · exact ⟨x, by rw [show wr M b o _ = M by simp [wr, h0]]; exact hx⟩

/-- A member read of the byte, as the struct tier keeps it (`Known`). -/
theorem byteDef_of_known {M M' : Mem} {b : Nat} {o : Int} {s w n : Nat}
    (h : Known ((Mem.loadBits (.obj b o) s w).run M = .ok (n, M'))) (hk : Mem.bitBytes s w = 1) :
    ByteDef M b o :=
  byteDef_of_loadBits hk h

/-! ### The written byte as a value

A write of `#[newByte M b o s w v]` has a size the struct tier's arithmetic
cannot see. The same write as the encoding of a `uint8_t` value has one
it knows (`size_encode_uint`), so the reads and writes of the members
after it reduce. -/

/-- The value the byte at byte `o` of block `b` holds, or 0 where it holds
none. -/
def oldByte (M : Mem) (b : Nat) (o : Int) : UInt8 :=
  match (bytesAt M b o 1)[0]? with
  | some (MByte.byte x) => x
  | _ => 0

/-- The byte a store into the bit-field of `w` bits at bit `s` writes, as a
`uint8_t` value. -/
def bitsByte (M : Mem) (b : Nat) (o : Int) (s w v : Nat) : UInt 8 :=
  UInt.ofNat 8 (setBitsNat (oldByte M b o).toNat s w v)

theorem encode_bitsByte {M : Mem} {b : Nat} {o : Int} (s w v : Nat) (h : ByteDef M b o) :
    CVal.encode (bitsByte M b o s w v) = #[newByte M b o s w v] := by
  obtain ⟨x, hx⟩ := h
  have ho : oldByte M b o = x := by simp [oldByte, hx]
  have hn : newByte M b o s w v = .byte (UInt8.ofNat (setBitsNat x.toNat s w v)) := by
    simp [newByte, hx, setByteBits]
  rw [hn, bitsByte, ho]
  have hm : ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n := fun n => by
    apply UInt8.toNat.inj
    simp
  simp only [CVal.encode, leBytes, UInt.ofNat, UInt.toNat, BitVec.toNat_ofNat]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_ofFn] at h1
    have : i = 0 := by omega
    subst this
    simp [Array.getElem_ofFn, hm]

/-- `run_storeBits_byte`, with the byte written as a value. -/
theorem run_storeBits_val (M : Mem) (b : Nat) (o : Int) (s w v : Nat)
    (hk : Mem.bitBytes s w = 1) (hmask : ((2 ^ w - 1) <<< s >>> (8 * 0)) % 256 ≠ 255)
    (hd : ByteDef M b o) :
    (Mem.storeBits (.obj b o) s w v).run M =
      if AccessOk M b o 1 1 true then
        .ok (v % 2 ^ w, wr M b o (CVal.encode (bitsByte M b o s w v)))
      else .error (.ub (bitsMsg M b o)) := by
  rw [encode_bitsByte s w v hd]
  exact run_storeBits_byte M b o s w v hk hmask hd

/-- `run_loadBits_wr_bits_other`, with the byte written as a value. -/
theorem run_loadBits_wr_val_other (M : Mem) (b : Nat) (o : Int) (s w v s' w' : Nat)
    (h : s + w ≤ 8) (h' : s' + w' ≤ 8) (hw' : 0 < w') (hd : s' + w' ≤ s ∨ s + w ≤ s')
    (hb : ByteDef M b o) :
    (Mem.loadBits (.obj b o) s' w').run (wr M b o (CVal.encode (bitsByte M b o s w v))) =
      withMem ((Mem.loadBits (.obj b o) s' w').run M)
        (wr M b o (CVal.encode (bitsByte M b o s w v))) := by
  rw [encode_bitsByte s w v hb]
  exact run_loadBits_wr_bits_other M b o s w v s' w' h h' hw' hd

/-- `run_loadBits_wr_bits_same`, with the byte written as a value. -/
theorem run_loadBits_wr_val_same (M : Mem) (b : Nat) (o : Int) (s w v : Nat)
    (h : s + w ≤ 8) (hw : 0 < w) (hb : ByteDef M b o) :
    (Mem.loadBits (.obj b o) s w).run (wr M b o (CVal.encode (bitsByte M b o s w v))) =
      setVal (v % 2 ^ w)
        (withMem ((Mem.loadBits (.obj b o) s w).run M)
          (wr M b o (CVal.encode (bitsByte M b o s w v)))) := by
  rw [encode_bitsByte s w v hb]
  exact run_loadBits_wr_bits_same M b o s w v h hw

theorem byteDef_wr_val {M : Mem} {b : Nat} {o : Int} {s w v : Nat} (h : ByteDef M b o) :
    ByteDef (wr M b o (CVal.encode (bitsByte M b o s w v))) b o := by
  rw [encode_bitsByte s w v h]
  exact byteDef_wr_new h

end Equiv

/-! ## The step -/

/-- `ByteDef M b o`, as a bit-field store at byte `o` of block `b` needs
it: from a member read of the byte in the caller's memory (`Known`),
through the writes apart from it or to its bits, and the blocks pushed
and ended since. -/
syntax "byte_def" : tactic

namespace Equiv.Bits
open Lean Elab Tactic Meta

/-- `ByteDef M b o` from a member read of a bit-field of that byte in `M`
that the context keeps (`Known`), found by its form: `assumption` would
unfold every other read to compare it. -/
elab "byte_known" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Equiv.ByteDef 3 do throwError "byte_known: not ByteDef"
  let M := t.getArg! 0
  let b := t.getArg! 1
  let o := t.getArg! 2
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Known 1 && (ty.getArg! 0).isAppOfArity ``Eq 3 do continue
    let lhs := (ty.getArg! 0).getArg! 1
    unless lhs.isAppOfArity ``StateT.run 5 && (lhs.getArg! 3).isAppOfArity ``Achates.Mem.loadBits 3
      do continue
    let p := (lhs.getArg! 3).getArg! 0
    unless p.isAppOfArity ``Achates.Ptr.obj 2 do continue
    unless ← withReducible (isDefEq (p.getArg! 0) b) do continue
    unless ← withReducible (isDefEq (p.getArg! 1) o) do continue
    unless ← withReducible (isDefEq (lhs.getArg! 4) M) do continue
    let s ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| exact Equiv.byteDef_of_known $h (by decide)))
      return
    catch _ => s.restore
  throwError "byte_known: no read of the byte"

/-- The first bit-field store to an object that the goal runs on a known
memory (`StateT.run (Mem.storeBits (.obj b o) s w v) M`). -/
def storeBitsAt? (t : Expr) : Option Expr :=
  t.find? fun e =>
    e.isAppOfArity ``StateT.run 5 && !e.hasLooseBVars &&
      (e.getArg! 3).isAppOfArity ``Achates.Mem.storeBits 4 &&
      ((e.getArg! 3).getArg! 0).isAppOfArity ``Achates.Ptr.obj 2

/-- A bit-field store of one byte at the goal's C side: where the access
is defined, a write of the byte with the field's bits set
(`run_storeBits_val`), on which the struct tier then splits. -/
elab "bits_store" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := storeBitsAt? t | throwError "bits_store: no bit-field store"
  let act := e.getArg! 3
  let p := act.getArg! 0
  let M ← Term.exprToSyntax (e.getArg! 4)
  let b ← Term.exprToSyntax (p.getArg! 0)
  let o ← Term.exprToSyntax (p.getArg! 1)
  let s ← Term.exprToSyntax (act.getArg! 1)
  let w ← Term.exprToSyntax (act.getArg! 2)
  let v ← Term.exprToSyntax (act.getArg! 3)
  evalTactic (← `(tactic|
    rw [Equiv.run_storeBits_val $M $b $o $s $w $v (by decide) (by decide) (by byte_def)]))

end Equiv.Bits

macro_rules | `(tactic| byte_def) => `(tactic| first
  | byte_known
  | (mem_form wr; refine Equiv.byteDef_wr_apart ?_ (by wr_disch) (by wr_disch); byte_def)
  | (mem_form wr; refine Equiv.byteDef_wr_val ?_; byte_def)
  | (mem_form push; refine Equiv.byteDef_push _ ?_ (by wr_disch); byte_def)
  | (mem_form kill; refine Equiv.byteDef_kill ?_ (by wr_disch); byte_def))

macro_rules | `(tactic| struct_case) => `(tactic| bits_store)

/-- The side condition of the reads through a bit-field store. -/
macro_rules | `(tactic| wr_disch) => `(tactic| (goal_is [Equiv.ByteDef]; byte_def))
