import Equiv.Mem
import Equiv.LoopAttr
/-!
Locals that are written more than once, as a loop does: what a store
leaves in a block (`write`), read back by a load of the same or of another
place; that every scalar reads back as stored; and the memory after a store
to a call's local in a normal form, the caller's blocks followed by one
pushed block per local.
-/
open Achates
namespace Equiv.Loop

/-! ## `write` -/

theorem write_range_size (d bs : Array MByte) (off k : Nat) :
    ((List.range k).foldl (init := d) fun d i =>
      d.setIfInBounds (off + i) (bs[i]?.getD .undef)).size = d.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append]; simpa using ih

@[equiv_loop] theorem size_write (d : Array MByte) (off : Nat) (bs : Array MByte) :
    (write d off bs).size = d.size := write_range_size d bs off bs.size

theorem write_range_get (d bs : Array MByte) (off k : Nat) (hk : k ≤ bs.size) (j : Nat) :
    ((List.range k).foldl (init := d) fun d i =>
      d.setIfInBounds (off + i) (bs[i]?.getD .undef))[j]? =
      if off ≤ j ∧ j < off + k ∧ j < d.size then bs[j - off]? else d[j]? := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_setIfInBounds, ih (by omega), write_range_size]
    by_cases hj : off + k = j
    · subst hj
      simp only [true_and, Nat.le_add_right, Nat.add_sub_cancel_left, ite_true,
        Nat.lt_irrefl, false_and, ite_false]
      by_cases hd : off + k < d.size
      · simp [hd, Array.getElem?_eq_getElem (show k < bs.size by omega)]
      · simp [hd]
    · rw [if_neg hj]
      by_cases h : off ≤ j ∧ j < off + k ∧ j < d.size
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

theorem write_get (d : Array MByte) (off : Nat) (bs : Array MByte) (j : Nat) :
    (write d off bs)[j]? = if off ≤ j ∧ j < off + bs.size ∧ j < d.size then bs[j - off]? else d[j]? :=
  write_range_get d bs off bs.size (Nat.le_refl _) j

/-- A store over all of an object leaves the stored bytes. -/
@[equiv_loop] theorem write_all (d bs : Array MByte) (h : bs.size = d.size) : write d 0 bs = bs := by
  apply Array.ext_getElem?
  intro j
  rw [write_get]
  by_cases hj : j < bs.size
  · rw [if_pos (by omega)]; simp
  · rw [if_neg (by omega), Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- A load of the bytes a store wrote. -/
@[equiv_loop] theorem extract_write_same (d : Array MByte) (off k : Nat) (bs : Array MByte)
    (hk : k = off + bs.size) (hd : k ≤ d.size) : (write d off bs).extract off k = bs := by
  subst hk
  apply Array.ext_getElem?
  intro j
  rw [Array.getElem?_extract, size_write]
  by_cases hj : j < bs.size
  · rw [if_pos (by omega), write_get, if_pos (by omega)]; simp
  · rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]

/-- A load of bytes a store did not touch. -/
@[equiv_loop] theorem extract_write_other (d : Array MByte) (off : Nat) (bs : Array MByte) (j k : Nat)
    (h : k ≤ off ∨ off + bs.size ≤ j) : (write d off bs).extract j k = d.extract j k := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, Array.getElem?_extract, size_write]
  split
  · rw [write_get, if_neg (by omega)]
  · rfl

/-- A member of an aggregate that a store wrote to, as a load. -/
@[equiv_loop] theorem agg_get_write (α : Type) [CVal α] (d : Array MByte) (off : Nat)
    (bs : Array MByte) (k : Nat) :
    Agg.get α ⟨write d off bs⟩ k = CVal.decode ((write d off bs).extract k (k + CVal.size α)) := rfl

/-- A member of an aggregate that a store did not touch. -/
theorem agg_get_write_other (α : Type) [CVal α] (d : Array MByte) (off : Nat)
    (bs : Array MByte) (k : Nat) (h : k + CVal.size α ≤ off ∨ off + bs.size ≤ k) :
    Agg.get α ⟨write d off bs⟩ k = Agg.get α ⟨d⟩ k := by
  show CVal.decode ((write d off bs).extract k (k + CVal.size α)) = CVal.decode (d.extract k (k + CVal.size α))
  rw [extract_write_other _ _ _ _ _ h]

/-- A load from a local whose bytes are `d`, as a member of `d` as an aggregate. -/
theorem decode_ptr_at0 (d : Array MByte) :
    CVal.decode (α := Ptr) (d.extract 0 8) = Agg.get Ptr ⟨d⟩ 0 := rfl
theorem decode_u64_at8 (d : Array MByte) :
    CVal.decode (α := U64) (d.extract 8 16) = Agg.get U64 ⟨d⟩ 8 := rfl

/-! ## Scalars read back as stored -/

theorem leNat_bytes (l : List UInt8) :
    (l.map MByte.byte).foldrM (init := 0) (fun (b : MByte) (acc : Nat) =>
      (match b with
      | .byte v => pure (acc * 256 + v.toNat)
      | .undef =>
        if (l.map MByte.byte).toArray.size = 1 then
          throw (.unsupported "read of an uninitialised byte through a character type (unspecified value)")
        else throw (.ub "read of uninitialised memory")
      | .frag _ _ => throw (.unsupported "read of a stored pointer's bytes as an integer")
      | .va _ _ => throw (.unsupported "read of a va_list object's bytes as an integer") : Except Err Nat)) =
      .ok (l.foldr (fun v acc => acc * 256 + v.toNat) 0) := by
  generalize (l.map MByte.byte).toArray.size = sz
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldrM_cons, ih, List.foldr_cons]; rfl

theorem leBytes_eq (n v : Nat) :
    leBytes n v = ((List.ofFn fun (i : Fin n) => UInt8.ofNat (v >>> (8 * i.val))).map MByte.byte).toArray := by
  unfold leBytes
  apply Array.ext_getElem?
  intro i
  simp [Array.getElem?_ofFn, List.getElem?_ofFn]

theorem foldr_ofFn_bytes (n v : Nat) :
    (List.ofFn fun (i : Fin n) => UInt8.ofNat (v >>> (8 * i.val))).foldr
      (fun v acc => acc * 256 + v.toNat) 0 = v % 2 ^ (8 * n) := by
  induction n generalizing v with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    have : (fun (i : Fin n) => UInt8.ofNat (v >>> (8 * (i.succ : Fin (n + 1)).val))) =
        fun (i : Fin n) => UInt8.ofNat ((v >>> 8) >>> (8 * i.val)) := by
      funext i
      rw [← Nat.shiftRight_add]
      congr 2
      simp only [Fin.val_succ]; omega
    rw [this, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat']
    rw [Nat.shiftRight_eq_div_pow, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add,
      Nat.mod_mul]
    norm_num
    omega

theorem leNat_leBytes (n v : Nat) : leNat (leBytes n v) = .ok (v % 2 ^ (8 * n)) := by
  rw [leBytes_eq]
  unfold leNat
  rw [← Array.foldrM_toList]
  exact (leNat_bytes _).trans (by rw [foldr_ofFn_bytes])

@[equiv_loop] theorem size_leBytes (n v : Nat) : (leBytes n v).size = n := by simp [leBytes]

@[equiv_loop] theorem decode_encode_uint {w : Nat} (h : 8 * (w / 8) = w) (v : UInt w) :
    CVal.decode (α := UInt w) (CVal.encode v) = .ok v := by
  change (do pure (UInt.ofNat w (← leNat (leBytes (w / 8) v.toNat))) : Except Err (UInt w)) = _
  rw [leNat_leBytes, h]
  change Except.ok (UInt.ofNat w (v.bv.toNat % 2 ^ w)) = _
  rw [Nat.mod_eq_of_lt v.bv.isLt]
  cases v; simp [UInt.ofNat]

@[equiv_loop] theorem decode_encode_sint {w : Nat} (h : 8 * (w / 8) = w) (v : SInt w) :
    CVal.decode (α := SInt w) (CVal.encode v) = .ok v := by
  change (do pure (⟨BitVec.ofNat w (← leNat (leBytes (w / 8) v.bv.toNat))⟩ : SInt w) : Except Err (SInt w)) = _
  rw [leNat_leBytes, h]
  change Except.ok (⟨BitVec.ofNat w (v.bv.toNat % 2 ^ w)⟩ : SInt w) = _
  rw [Nat.mod_eq_of_lt v.bv.isLt]
  cases v; simp

@[equiv_loop] theorem decode_encode_obj (b : Nat) (o : Int) :
    CVal.decode (α := Ptr) (CVal.encode (Ptr.obj b o)) = .ok (.obj b o) := by
  change Ptr.decode (Array.ofFn (n := 8) fun i => MByte.frag (Ptr.obj b o) i.val) = _
  unfold Ptr.decode
  simp [List.range, List.range.loop]
  rfl

@[equiv_loop] theorem size_encode_uint {w : Nat} (v : UInt w) : (CVal.encode v).size = w / 8 :=
  size_leBytes _ _
@[equiv_loop] theorem size_encode_sint {w : Nat} (v : SInt w) : (CVal.encode v).size = w / 8 :=
  size_leBytes _ _
/-- A load of an `int` local, whose bytes are those a store of `v` wrote. -/
@[equiv_loop] theorem load_encode_i32 (v : Achates.I32) :
    CVal.decode (α := Achates.I32) ((CVal.encode v).extract 0 4) = .ok v := by
  rw [Equiv.extract_all _ _ (size_encode_sint v), decode_encode_sint (by decide)]
@[equiv_loop] theorem load_encode_i32' (v : Achates.I32) :
    CVal.decode (α := Achates.I32) (CVal.encode v) = .ok v :=
  decode_encode_sint (by decide) v
@[equiv_loop] theorem size_encode_ptr (p : Ptr) : (CVal.encode p).size = 8 := by
  cases p <;> simp [CVal.encode, leBytes]

/-- A scalar store is a store of its bytes. -/
@[equiv_loop] theorem store_uint {w : Nat} (p : Ptr) (v : UInt w) :
    Mem.store p v = Mem.storeBytes p (CVal.encode v) (w / 8) := rfl
@[equiv_loop] theorem store_sint {w : Nat} (p : Ptr) (v : SInt w) :
    Mem.store p v = Mem.storeBytes p (CVal.encode v) (w / 8) := rfl
@[equiv_loop] theorem store_ptr (p q : Ptr) :
    Mem.store p q = Mem.storeBytes p (CVal.encode q) 8 := rfl

attribute [equiv_loop] Mem.undefine Mem.fill

/-! ## The memory after a store to a local -/

/-- A store to the block pushed last. -/
@[equiv_loop] theorem modify_push_last {α : Type} (a : Array α) (x : α) (i : Nat) (f : α → α)
    (h : i = a.size) : (a.push x).modify i f = a.push (f x) := by
  subst h
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_modify, Array.getElem?_push]
  by_cases hj : j = a.size <;> simp [hj, eq_comm]

/-- A store to a block pushed earlier. -/
@[equiv_loop] theorem modify_push_lt {α : Type} (a : Array α) (x : α) (i : Nat) (f : α → α)
    (h : i < a.size) : (a.push x).modify i f = (a.modify i f).push x := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_modify, Array.getElem?_push, Array.size_modify]
  by_cases hj : j = a.size
  · subst hj
    have : i ≠ a.size := by omega
    simp [this]
  · simp [hj]

attribute [equiv_loop] Nat.lt_add_one Nat.lt_irrefl Nat.le_refl

end Equiv.Loop
