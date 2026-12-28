import Equiv.SimKept
import Equiv.Kin
import Equiv.Dups
import Stream

/-!
# A function whose kept allocations have no destructor

`Keeping` (`Equiv/SimKept.lean`) is the world of a function that keeps what
its callees allocated. `Bred` says in addition that no allocation made since
the call has a destructor. A caller that frees the parent of those
allocations needs that: the memory model runs the destructor of
`stream_aes_ctr.c` alone. Every step of `Keeping` has its counterpart here; a
callee's own allocations have none by the run of its body (`Equal.kin`).
-/

namespace Equiv
open Achates

/-- `Keeping`, and no allocation made since the call has a destructor. -/
structure Bred (par : Option Nat) (rs : List (Nat × List Aeneas.Std.U8)) (m : Mem) (n : Nat) (M : Mem) : Prop
    extends Keeping par rs m n M where
  bare : NoDtorFrom (m.blocks.size + n) M

section
variable {par : Option Nat} {m M M' : Mem} {n j k : Nat} {rs : List (Nat × List Aeneas.Std.U8)} {fr : List Slot}

theorem NoDtorFrom.after (hB : NoDtorFrom k M) (h : NoDtorFrom M.blocks.size M')
    (hs : ∀ i, k ≤ i → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) : NoDtorFrom k M' := fun i blk hi hb hl => by
  by_cases hM : i < M.blocks.size
  · exact hB i blk hi ((hs i hi hM).symm.trans hb) hl
  · exact h i blk (Nat.le_of_not_lt hM) hb hl

theorem NoDtorFrom.none (M : Mem) : NoDtorFrom M.blocks.size M := fun i _ hi hb _ => by
  have := (Array.getElem?_eq_some_iff.mp hb).1; omega

theorem NoDtorFrom.quiet (hB : NoDtorFrom k M) (hU : Unchanged M M') : NoDtorFrom k M' :=
  hB.after (fun i blk hi hb hl => by
      obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [hU.2.2 i h1 hi] at hl; cases hl)
    fun i _ hM => (hU.2.1 i hM).trans (Array.getElem?_eq_getElem hM).symm

/-- A callee whose allocations have no destructor, with a run that ended no block. -/
theorem KinStep.bred (h : KinStep par M.blocks.size M M') (hl : ∀ i, i < M.blocks.size → LiveAt M i → LiveAt M' i) :
    NoDtorFrom M.blocks.size M' := h.plain hl (.none M)

theorem Grown.live {ctx : Ptr} (h : Grown M M' ctx) : ∀ i, i < M.blocks.size → LiveAt M i → LiveAt M' i := fun i hi ⟨blk, hb, hl⟩ => by
  rw [Array.getElem?_eq_getElem hi] at hb; cases hb
  exact ⟨_, h.2.1 i hi, hl⟩

theorem GrownIn.live {ctx : Ptr} {ws : List (Ptr × Nat)} (h : GrownIn M M' ctx ws) : ∀ i, i < M.blocks.size → LiveAt M i → LiveAt M' i :=
  fun i hi ⟨blk, hb, hl⟩ => by
    rw [Array.getElem?_eq_getElem hi] at hb; cases hb
    obtain ⟨blk', h1, h2, -⟩ := h.2.1 i hi
    exact ⟨blk', h1, (congrArg Block.live h2).trans hl⟩

instance : Quiet (Bred par rs m n) m :=
  ⟨fun h => Quiet.size h.toKeeping, fun h => Quiet.old h.toKeeping, fun h hU => ⟨Quiet.call h.toKeeping hU, h.bare.quiet hU⟩⟩

theorem St.unbred (hS : St (Bred par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) : St (Keeping par rs m n) k fr M :=
  ⟨hS.world.toKeeping, hS.slots, fun _ _ _ hj hd hW => by subst hk; exact hW.modify (hn ▸ hj) hd⟩

theorem St.bred (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (hB : NoDtorFrom (m.blocks.size + n) M) : St (Bred par rs m n) k fr M :=
  ⟨⟨hS.world, hB⟩, hS.slots, fun M1 j f hj hd hW => by
    subst hk
    refine ⟨hW.toKeeping.modify (hn ▸ hj) hd, fun i blk hi hb hl => ?_⟩
    rw [Array.getElem?_modify, ite_eq_right (by omega)] at hb
    exact hW.bare i blk hi hb hl⟩

theorem St.breeding (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) (hm : ParentsIn m) (par : Option Nat) :
    St (Bred par [] m n) m.blocks.size fr M :=
  (hS.keeping hn hm par).bred rfl hn (hS.world.size ▸ .none M)

theorem St.bred_grown (hS : St (Bred par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) {ctx : Ptr} (hc : parentOf ctx = par)
    (hP : ∀ c, par = some c → c < m.blocks.size) (hG : Grown M M' ctx) (hB : KinStep par M.blocks.size M M') : St (Bred par rs m n) k fr M' :=
  ((hS.unbred hk hn).kept_grown hc hP hG).bred hk hn
    (hS.world.bare.after (hB.bred hG.live) fun i _ hM => (hG.2.1 i hM).trans (Array.getElem?_eq_getElem hM).symm)

theorem St.bred_new {Q : Array MByte → Prop} {ctx : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Bred par rs m n) m.blocks.size fr M) (hn : fr.length = n) (hj : fr[j]? = some (slotS 16 8 Q)) (hc : parentOf ctx = par)
    (hP : ∀ c, par = some c → c < m.blocks.size) (hG : GrownIn M M' ctx [(.obj (m.blocks.size + j) 0, 16)])
    (hB : BstrIn M' (.obj (m.blocks.size + j) 0) y) (hN : StartNew M M' (.obj (m.blocks.size + j) 0)) (hK : KinStep par M.blocks.size M M') :
    ∃ v b, St (Bred par ((b, y.val) :: rs) m n) m.blocks.size (fr.set j (aggS v)) M' ∧
      Agg.get Ptr v 0 = .ok (.obj b 0) ∧ Agg.get U64 v 8 = .ok (UInt.ofNat 64 y.length) ∧ IsBstr M' v y := by
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨v, b, h1, h2⟩ := (hS.unbred rfl hn).keep_new hn hj hc hP hG hB hN
  refine ⟨v, b, h1.bred rfl (by simpa using hn) (hS.world.bare.after (hK.bred hG.live) fun i hi hM => ?_), h2⟩
  obtain ⟨blk', hb', he, -, hd⟩ := hG.2.1 i hM
  have hdata : blk'.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q (by
    intro r hr
    obtain rfl : r = _ := by simpa using hr
    exact Or.inl (by omega))
  rw [hb', Array.getElem?_eq_getElem hM, ← he, ← hdata]

theorem NoDtorFrom.wr (h : NoDtorFrom k M) (b : Nat) (off : Int) (bs : Array MByte) : NoDtorFrom k (wr M b off bs) := fun i blk hi hb hl => by
  rw [wr_getElem?] at hb
  split at hb
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact h i x hi hx hl
  · exact h i blk hi hb hl

theorem St.bred_ptr (hS : St (Bred par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) {b : Nat}
    {off : Int} (ha : AccessOk m b off 8 8 true) (x : Ptr) :
    (Mem.store (.obj b off) x).run M = .ok ((), Equiv.wr M b off (CVal.encode x)) ∧
      St (Bred par rs (Equiv.wr m b off (CVal.encode x)) n) k fr (Equiv.wr M b off (CVal.encode x)) := by
  obtain ⟨h1, h2⟩ := (hS.unbred hk hn).put_ptr hk hn ha x
  exact ⟨h1, h2.bred (by rw [wr_size]; exact hk) hn (by rw [wr_size]; exact hS.world.bare.wr _ _ _)⟩

theorem St.bred_copy (hS : St (Bred par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) {b c : Nat}
    {off : Int} {bs : List Aeneas.Std.U8} {len : U64} (hr : (c, bs) ∈ rs)
    (hl : len.toNat ≤ bs.length) (ha : ∀ w, AccessOk m b off len.toNat 1 w) :
    (Libc.memcpy (.obj b off) (.obj c 0) len).run M = .ok (.obj b off, Equiv.wr M b off (bytesAt M c 0 len.toNat)) ∧
      (bytesAt M c 0 len.toNat).size = len.toNat ∧
      St (Bred par rs (Equiv.wr m b off (bytesAt M c 0 len.toNat)) n) k fr (Equiv.wr M b off (bytesAt M c 0 len.toNat)) ∧
      Region (Equiv.wr m b off (bytesAt M c 0 len.toNat)) (.obj b off) (bs.take len.toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := (hS.unbred hk hn).copy_old hk hn hr hl ha
  exact ⟨h1, h2, h3.bred (by rw [wr_size]; exact hk) hn (by rw [wr_size]; exact hS.world.bare.wr _ _ _), h4⟩

/-- The end of the function. -/
theorem St.left_bred {α γ : Type} {R : α → Mem → γ → Prop} {a : α} {r : Aeneas.Std.Result γ} {y : γ}
    {ps : List Ptr} (hS : St (Bred par rs m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) {ctx : Ptr}
    (hc : parentOf ctx = par) (hps : ps = localsOf k n) (hr : r = .ok y)
    (h : ∀ M', Grown m M' ctx → NoDtorFrom m.blocks.size M' →
      (∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]?) → R a M' y) : Left ps R a M r := by
  subst hps hk
  obtain ⟨M', hrun, hG, hsame⟩ := (hS.unbred rfl hn).pop_kept rfl hc
  refine ⟨y, hr, M', hrun, h M' hG (fun i blk hi hb hl => ?_) hsame⟩
  by_cases hi2 : m.blocks.size + n ≤ i
  · exact hS.world.bare i blk hi2 ((hsame i (.inr hi2)).symm.trans hb) hl
  · obtain ⟨M1, hrun', -, hget⟩ := run_popFrame M m.blocks.size n
    rw [hrun] at hrun'; cases hrun'
    rw [hget, ite_eq_left (by omega)] at hb
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    cases hl

/-! ## A copy of a string -/

/-- `ta_xstrndup` makes no block for a null string, and else one under the parent it is given. -/
theorem KeepsKin.ta_xstrndup {ctx : Ptr} (hc : parentOf ctx = par) (s : Ptr) (x : U64) : KeepsKin par k (Talloc.ta_xstrndup ctx s x) := by
  unfold Talloc.ta_xstrndup
  split
  · exact KeepsKin.pure _
  refine KeepsKin.bind (Reads.strnBytes _ _ _ _).keeps fun bs => ⟨fun _ M a M' _ h => ?_⟩
  simp only [StateT.run_bind] at h
  by_cases hs : (UInt.ofNat 64 (bs.length + 1)).toNat < Mem.allocLimit
  · rw [run_ta_alloc_size (tallocParent_null M) _ hs] at h
    simp only [except_bind_ok] at h
    generalize hx : ({ data := _, align := 16, kind := .talloc, parent := _ } : Block) = x at h
    have hxd : x.dtor = none ∧ x.live = true ∧ x.kind = .talloc := by rw [← hx]; exact ⟨rfl, rfl, rfl⟩
    cases h1 : (Mem.storeBytes (.obj M.blocks.size 0) ((bs ++ [0]).toArray.map .byte)).run
        { M with blocks := M.blocks.push x } with
    | error e => rw [h1] at h; cases h
    | ok p =>
      obtain ⟨u, M2⟩ := p
      rw [h1] at h
      simp only [except_bind_ok] at h
      have h2 := storeBytes_ok h1
      simp only [push_modify_size] at h2
      generalize hy : ({ x with data := _ } : Block) = y at h2
      have hyd : y.dtor = none ∧ y.live = true ∧ y.kind = .talloc := by rw [← hy]; exact hxd
      have hby : M2.blocks[M.blocks.size]? = some y := by rw [h2]; exact Array.getElem?_push_size
      unfold Talloc.ta_set_parent at h
      simp only [StateT.run_bind, run_block (.inr ⟨_, y, rfl, hby, hyd.2.1, hyd.2.2⟩), except_bind_ok] at h
      by_cases hct : TallocParent M2 ctx
      · simp only [parentOf, StateT.run_bind, run_block hct, except_bind_ok] at h
        cases h
        refine KinStep.push (x := { y with parent := parentOf ctx }) ?_ (fun _ => hc) hyd.1
        simp only [h2, push_modify_size]
        rfl
      · obtain ⟨e, he⟩ := run_block_ub hct "ta_set_parent"
        simp only [parentOf, StateT.run_bind, he] at h
        cases h
  · unfold Talloc.ta_alloc_size at h
    simp only [StateT.run_bind, run_discard (run_block (tallocParent_null M) _), except_bind_ok] at h
    unfold Mem.alloc at h
    rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
    cases h

theorem Reads.cstr_go (s : Ptr) : ∀ (k i : Nat) (acc : List UInt8), Reads (Libc.cstr.go s k i acc)
  | 0, _, _ => Reads.never fun _ _ h => by cases h
  | k + 1, i, acc => by
    unfold Libc.cstr.go
    exact Reads.bind (Reads.add _ _ _) fun q => Reads.bind (Reads.loadByte q) fun c => Reads.ite (Reads.pure _) (Reads.cstr_go s k _ _)

theorem Reads.cstr (s : Ptr) : Reads (Libc.cstr s) := by
  unfold Libc.cstr
  refine Reads.bind (fun M a M' h => ?_) fun o => ?_
  · cases s with
    | obj b off => exact (live_ok h).1
    | _ => cases h; rfl
  · split
    · exact Reads.cstr_go _ _ _ _
    · exact Reads.never fun _ _ h => by cases h

theorem KeepsKin.ta_xstrdup {ctx : Ptr} (hc : parentOf ctx = par) (s : Ptr) : KeepsKin par k (Talloc.ta_xstrdup ctx s) := by
  unfold Talloc.ta_xstrdup
  split
  · exact KeepsKin.pure _
  exact KeepsKin.bind (Reads.cstr s).keeps fun _ => KeepsKin.ta_xstrndup hc _ _

/-- `bstrto0` makes one allocation, the copy, under the parent it is given. -/
theorem KeepsKin.bstrto0 {ctx : Ptr} (hc : parentOf ctx = par) (f : Nat) (s : Agg) : KeepsKin par k (Stream.Misc.Bstr_h.bstrto0 f ctx s) := by
  unfold Stream.Misc.Bstr_h.bstrto0 Stream.Misc.Bstr_h.bstrdup0
  repeat with_reducible first
    | exact KeepsKin.pure _
    | exact KeepsKin.ta_xstrndup hc _ _
    | exact KeepsKin.ta_xstrdup hc _
    | exact KeepsKin.storeAgg _ _ _
    | exact KeepsKin.loadAgg _ _ _
    | exact KeepsKin.load _
    | exact KeepsKin.alloca _ _
    | exact KeepsKin.popFrame _
    | exact (Reads.add _ _ _).keeps
    | refine KeepsKin.bind ?_ fun _ => ?_
    | split

end
end Equiv
