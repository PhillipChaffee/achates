import Equiv.Alloc
import Equiv.Kin
/-!
# Parents of allocations through a copy of a string

What `kin_run` (`Equiv/Kin.lean`) needs of the library's reads of strings and
of `talloc_strndup`, which makes its copy under no parent and puts it under
the caller's after.
-/
namespace Equiv
open Achates

section
variable {α β : Type} {par : Option Nat} {k : Nat}

theorem Reads.bind {f : Achates.M α} {g : α → Achates.M β} (hf : Reads f)
    (hg : ∀ a, Reads (g a)) : Reads (f >>= g) := by
  intro M b M2 h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    rw [hg a M1 b M2 h, hf M a M1 hfm]

theorem Reads.never {f : Achates.M α} (h : ∀ M x, f.run M ≠ .ok x) : Reads f :=
  fun M a M' hr => absurd hr (h M _)

theorem Reads.pure (a : α) : Reads (Pure.pure a : Achates.M α) := fun _ _ _ h => by cases h; rfl

theorem Reads.ub (s : String) : Reads (Achates.ub s : Achates.M α) :=
  .never fun _ _ h => by cases h

theorem Reads.unsupported (s : String) : Reads (Achates.unsupported s : Achates.M α) :=
  .never fun _ _ h => by cases h

theorem Reads.live (p : Ptr) : Reads (Ptr.live p) := fun M a M' h => by
  cases p with
  | obj b off => exact (live_ok h).1
  | _ => cases h; rfl

theorem Reads.add (p : Ptr) (es : Nat) (i : Int) : Reads (Ptr.add p es i) := by
  unfold Ptr.add
  refine .bind (.live p) fun o => ?_
  split
  · dsimp only
    split
    · exact .bind (.ub _) fun _ => .pure _
    · exact .pure _
  · split
    · exact .ub _
    · exact .ub _

theorem Reads.loadByte (p : Ptr) : Reads (Mem.loadByte p) := by
  unfold Mem.loadByte
  refine .bind (reads_loadBytes _ _ _) fun b => ?_
  split
  · exact .pure _
  all_goals exact .unsupported _

theorem Reads.cstr_go (s : Ptr) : ∀ (n i : Nat) (acc : List UInt8),
    Reads (Libc.cstr.go s n i acc) := by
  intro n
  induction n with
  | zero => exact fun _ _ => .ub _
  | succ n ih =>
    intro i acc
    unfold Libc.cstr.go
    refine .bind (.add _ _ _) fun p => .bind (.loadByte p) fun c => ?_
    split
    · exact .pure _
    · exact ih _ _

theorem Reads.cstr (s : Ptr) : Reads (Libc.cstr s) := by
  unfold Libc.cstr
  refine .bind (.live s) fun o => ?_
  split
  · exact .cstr_go _ _ _ _
  · exact .ub _

theorem Reads.mapM {f : α → Achates.M β} (h : ∀ a, Reads (f a)) :
    ∀ l : List α, Reads (l.mapM f) := by
  intro l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind (h a) fun _ => .bind ih fun _ => .pure _

theorem Reads.bytesAt (p : Ptr) (n : Nat) : Reads (Libc.bytesAt p n) := by
  unfold Libc.bytesAt
  exact .mapM (fun i => .bind (.add _ _ _) fun q => .loadByte q) _

theorem KeepsKin.cstr (s : Ptr) : KeepsKin par k (Libc.cstr s) := (Reads.cstr s).keeps

theorem KeepsKin.bytesAt (p : Ptr) (n : Nat) : KeepsKin par k (Libc.bytesAt p n) :=
  (Reads.bytesAt p n).keeps

theorem Reads.strlen (p : Ptr) : Reads (Libc.strlen p) := by
  unfold Libc.strlen
  exact Reads.bind (Reads.cstr p) fun _ => Reads.pure _

theorem Reads.strchr (p : Ptr) (c : I32) : Reads (Libc.strchr p c) := by
  unfold Libc.strchr
  refine Reads.bind (Reads.cstr p) fun _ => ?_
  split
  · exact Reads.add _ _ _
  · exact Reads.pure _

theorem Reads.memcmp (p q : Ptr) (n : U64) : Reads (Libc.memcmp p q n) := by
  have hc : ∀ a k, Reads (Libc.checkRange "memcmp" a k) := fun a k => by
    unfold Libc.checkRange
    split
    · exact Reads.never fun _ _ h => by cases h
    · exact Reads.bind (reads_loadBytes _ _ _) fun _ => Reads.pure _
  unfold Libc.memcmp
  exact Reads.bind (hc _ _) fun _ => Reads.bind (hc _ _) fun _ => Reads.bind (Reads.bytesAt _ _) fun _ =>
    Reads.bind (Reads.bytesAt _ _) fun _ => Reads.pure _

theorem KeepsKin.strlen (p : Ptr) : KeepsKin par k (Libc.strlen p) :=
  (Reads.strlen p).keeps

theorem KeepsKin.strchr (p : Ptr) (c : I32) : KeepsKin par k (Libc.strchr p c) :=
  (Reads.strchr p c).keeps

theorem KeepsKin.memcmp (p q : Ptr) (n : U64) : KeepsKin par k (Libc.memcmp p q n) :=
  (Reads.memcmp p q n).keeps

theorem Reads.strnBytes (s : Ptr) : ∀ (n i : Nat) (acc : List UInt8),
    Reads (Talloc.strnBytes s n i acc) := by
  intro n
  induction n with
  | zero =>
    intro i acc
    unfold Talloc.strnBytes
    exact .pure _
  | succ n ih =>
    intro i acc
    unfold Talloc.strnBytes
    refine .bind (.add _ _ _) fun p => .bind (.loadByte p) fun c => ?_
    split
    · exact .pure _
    · exact ih _ _

theorem KeepsKin.ta_xstrndup {ctx s : Ptr} {n : U64} (hc : parentOf ctx = par) :
    KeepsKin par k (Talloc.ta_xstrndup ctx s n) := by
  unfold Talloc.ta_xstrndup
  split
  · exact .pure _
  refine .bind (Reads.strnBytes _ _ _ _).keeps fun bs => ⟨fun _ M a M' _ h => ?_⟩
  simp only [StateT.run_bind] at h
  by_cases hs : (UInt.ofNat 64 (bs.length + 1)).toNat < Mem.allocLimit
  case neg =>
    unfold Talloc.ta_alloc_size at h
    simp only [StateT.run_bind, run_discard (run_block (.inl rfl) _), except_bind_ok] at h
    unfold Mem.alloc at h
    rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
    cases h
  rw [run_ta_alloc_size (.inl rfl) _ hs] at h
  simp only [except_bind_ok] at h
  -- The bytes and the parent are of the new block.
  generalize hM1 : ({ M with blocks := M.blocks.push _ } : Mem) = M1 at h
  have hb1 : ∃ x : Block, M1.blocks = M.blocks.push x ∧ x.kind = .talloc ∧
      x.live = true ∧ x.dtor = none := ⟨_, by rw [← hM1], rfl, rfl, rfl⟩
  cases hst : (Mem.storeBytes (.obj M.blocks.size 0)
      ((bs ++ [0]).toArray.map MByte.byte)).run M1 with
  | error e => rw [hst] at h; cases h
  | ok p =>
    obtain ⟨_, M2⟩ := p
    rw [hst] at h
    simp only [except_bind_ok] at h
    have hM2 := storeBytes_ok hst
    obtain ⟨x, hx, hxk, hxd⟩ := hb1
    obtain ⟨y, hy, hyl, hyk, hyd⟩ : ∃ y : Block, M2.blocks = M.blocks.push y ∧ y.live = true ∧
        y.kind = .talloc ∧ y.dtor = none := by
      refine ⟨{ x with data := write x.data (0 : Int).toNat ((bs ++ [0]).toArray.map MByte.byte) },
        ?_, hxd.1, hxk, hxd.2⟩
      rw [hM2, hx, push_modify_size]
    have hq : TallocParent M2 (.obj M.blocks.size 0) :=
      .inr ⟨_, y, rfl, by rw [hy]; exact Array.getElem?_push_size, hyl, hyk⟩
    unfold Talloc.ta_set_parent at h
    simp only [StateT.run_bind, run_block hq, except_bind_ok, parentOf] at h
    by_cases hp : TallocParent M2 ctx
    · rw [run_block hp] at h
      simp only [except_bind_ok] at h
      cases h
      refine KinStep.push (x := { y with parent := parentOf ctx }) ?_ (fun _ => hc) hyd
      show M2.blocks.modify M.blocks.size (fun blk => { blk with parent := parentOf ctx }) = _
      rw [hy, push_modify_size]
    · obtain ⟨s, hs'⟩ := run_block_ub hp "ta_set_parent"
      rw [hs'] at h
      cases h

end

end Equiv
