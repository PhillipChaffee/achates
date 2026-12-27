import Equiv.Fill
import Equiv.Host
import Equiv.SimAvio
import Equiv.SimHandOn
import Equiv.SimCStr
import Equiv.SimPair
import Equiv.TreeBuild
import Equiv.SimHeld
import Equiv.LocalCStr
import Equiv.TreeMap

/-!
# A function that keeps what its callees made, and then writes its caller's structs

A function that gets buffers from its callees, reads them, and stores into
the caller's structs (`parse_url` of `stream_aes_ctr.c`).

* `Keeping par rs m n` is the world of such a function: its callees allocate
  under `par`, and each `(b, bs)` of `rs` is one of those buffers, the block
  `b` with the bytes `bs` at its start. It is `Quiet`, so the steps of the
  other worlds hold in it.
* A store into the caller's memory moves the memory the world is over: the
  state over `m` becomes the state over `m` with the same store
  (`St.put_old`, `St.copy_old`). So the steps after it are the steps before
  it, and what holds of `m` is carried once, over the store.
* `grownIn_of_writes` puts the two together at the end.
-/

namespace Equiv
open Achates

/-- The world of a function called at `m`, with `n` locals, that keeps the
buffers `rs` its callees allocated under `par`. -/
structure Keeping (par : Option Nat) (rs : List (Nat × List Aeneas.Std.U8)) (m : Mem) (n : Nat)
    (M : Mem) : Prop where
  world : Making par m n M
  kept : ∀ r ∈ rs, m.blocks.size + n ≤ r.1 ∧ Region M (.obj r.1 0) r.2
  parents : ParentsIn M

section
variable {par : Option Nat} {m M M' : Mem} {n j k : Nat} {rs : List (Nat × List Aeneas.Std.U8)}
  {fr : List Slot}

theorem region_at_block {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : M'.blocks[b]? = M.blocks[b]?) (hr : Region M (.obj b o) bs) : Region M' (.obj b o) bs := by
  obtain ⟨b1, o1, blk, he, hb, rest⟩ := hr
  cases he
  exact ⟨b, o, blk, rfl, h.trans hb, rest⟩

theorem ParentsIn.modified {i : Nat} {f : Block → Block} (h : ParentsIn M)
    (hf : ∀ blk, M.blocks[i]? = some blk → (f blk).live = blk.live ∧ (f blk).parent = blk.parent) :
    ParentsIn { M with blocks := M.blocks.modify i f } := by
  intro c hc hl q hq
  simp only [Array.size_modify] at hc ⊢
  simp only [Array.getElem_modify] at hl hq
  split at hl
  · rename_i he
    subst he
    obtain ⟨h1, h2⟩ := hf _ (Array.getElem?_eq_getElem hc)
    rw [ite_eq_left rfl, h2] at hq
    exact h _ hc (h1 ▸ hl) q hq
  · rename_i he
    rw [ite_eq_right he] at hq
    exact h _ hc hl q hq

theorem Keeping.modify {f : Block → Block} (h : Keeping par rs m n M) (hj : j < n)
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Keeping par rs m n { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine ⟨h.world.modify hj f, fun r hr => ⟨(h.kept r hr).1, region_at_block ?_ (h.kept r hr).2⟩,
    h.parents.modified fun blk hb => ?_⟩
  · have := (h.kept r hr).1
    rw [Array.getElem?_modify, ite_eq_right (by omega)]
  · have := hd blk hb
    exact ⟨(congrArg Block.live this :), (congrArg Block.parent this :)⟩

instance : Quiet (Keeping par rs m n) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.world.size, fun h => h.world.old, fun h hU =>
    ⟨h.world.trans hU, fun r hr => ⟨(h.kept r hr).1, region_sameOld (sameOld_of_unchanged hU)
      (h.kept r hr).2⟩, h.parents.unchanged hU⟩⟩

/-- The state of a function once its locals are made, as one that keeps what
its callees will allocate under `par`. -/
theorem St.keeping (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) (par : Option Nat) : St (Keeping par [] m n) m.blocks.size fr M :=
  ⟨⟨(hS.making hn par).world, fun r hr => (by cases hr), hS.parents hm⟩, hS.slots,
    fun _ _ _ hj hd hW => hW.modify (by omega) hd⟩

/-- A buffer the world keeps. -/
theorem St.kept (hS : St (Keeping par rs m n) k fr M) {b : Nat} {bs : List Aeneas.Std.U8}
    (h : (b, bs) ∈ rs) : Region M (.obj b 0) bs := (hS.world.kept _ h).2

/-- A member of a struct of the caller's: its address, and a read of it. -/
theorem St.field_at {W : Mem → Prop} [Quiet W m] (hS : St W k fr M) {b : Nat} {o : Int} {α : Type}
    [CVal α] {x : α} (h : FieldIs m (.obj b 0) o α x) :
    (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) ∧
      (Mem.load α (.obj b o)).run M = .ok (x, M) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off', he, rfl, hok⟩ := run_add_ok_obj hq
  cases he
  simp only [Nat.cast_one, Int.mul_one, Int.zero_add] at hl
  have hb : b < m.blocks.size := by
    unfold AddOk at hok
    split at hok
    · rename_i blk hb
      exact (Array.getElem?_eq_some_iff.mp hb).1
    · exact hok.elim
  have hP : PastIn [] b m M := PastIn.of_eq (Quiet.old hS.world b hb)
  refine ⟨?_, hP.load (fun _ h => by cases h) hl⟩
  have := s_add (hP.addOk hok)
  simpa only [Nat.cast_one, Int.mul_one, Int.zero_add] using this

/-- The parents after a callee that allocated under `ctx`. -/
theorem parentsIn_grownIn {ctx : Ptr} {ws : List (Ptr × Nat)} (h : ParentsIn M)
    (hG : GrownIn M M' ctx ws) (hc : ∀ c, parentOf ctx = some c → c < M.blocks.size) :
    ParentsIn M' := by
  obtain ⟨h1, h2, h3⟩ := hG
  intro i hi hl q hq
  by_cases hM : i < M.blocks.size
  · obtain ⟨blk', hb', he, -⟩ := h2 i hM
    rw [Array.getElem?_eq_getElem hi] at hb'
    cases Option.some.inj hb'
    have e1 : M'.blocks[i].live = M.blocks[i].live := (congrArg Block.live he :)
    have e2 : M'.blocks[i].parent = M.blocks[i].parent := (congrArg Block.parent he :)
    exact Nat.lt_of_lt_of_le (h i hM (e1 ▸ hl) q (e2 ▸ hq)) h1
  · rw [(h3 i hi (by omega) hl).2] at hq
    exact Nat.lt_of_lt_of_le (hc q hq) h1

theorem Grown.grownIn {ctx : Ptr} (h : Grown M M' ctx) (ws : List (Ptr × Nat)) :
    GrownIn M M' ctx ws :=
  ⟨h.1, fun i hi => ⟨_, h.2.1 i hi, rfl, rfl, fun _ _ => rfl⟩, h.2.2⟩

/-- The state after a callee that allocated under `ctx` and wrote nothing. -/
theorem St.kept_grown (hS : St (Keeping par rs m n) k fr M) {ctx : Ptr} (hc : parentOf ctx = par)
    (hP : ∀ c, par = some c → c < m.blocks.size) (hG : Grown M M' ctx) :
    St (Keeping par rs m n) k fr M' := by
  have hW := hS.world
  have hsz := hW.world.size
  refine ⟨⟨hW.world.grown hc hG, fun r hr => ⟨(hW.kept r hr).1, region_at_block ?_
    (hW.kept r hr).2⟩, parentsIn_grownIn hW.parents (hG.grownIn []) fun c h => ?_⟩, fun j s hj => ?_,
    hS.keep⟩
  · obtain ⟨_, _, _, he, hb, -⟩ := (hW.kept r hr).2
    cases he
    have := (Array.getElem?_eq_some_iff.mp hb).1
    rw [hG.2.1 _ this, Array.getElem?_eq_getElem this]
  · have := hP c (hc ▸ h)
    omega
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact ⟨_, hG.2.1 _ hlt, hs⟩

/-- The state after a callee that left in the function's local `j` a
`struct bstr` of a buffer it allocated under `ctx`: the function keeps the
buffer. -/
theorem St.keep_new {Q : Array MByte → Prop} {ctx : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hS : St (Keeping par rs m n) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS 16 8 Q)) (hc : parentOf ctx = par)
    (hP : ∀ c, par = some c → c < m.blocks.size)
    (hG : GrownIn M M' ctx [(.obj (m.blocks.size + j) 0, 16)])
    (hB : BstrIn M' (.obj (m.blocks.size + j) 0) y)
    (hN : StartNew M M' (.obj (m.blocks.size + j) 0)) :
    ∃ v b, St (Keeping par ((b, y.val) :: rs) m n) m.blocks.size (fr.set j (aggS v)) M' ∧
      Agg.get Ptr v 0 = .ok (.obj b 0) ∧ Agg.get U64 v 8 = .ok (UInt.ofNat 64 y.length) ∧
      IsBstr M' v y := by
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨b1, o1, v, hp, -, hby, hv, -⟩ := hB
  cases hp
  obtain ⟨b1, o1, v1, c, hp, hby1, hc0, hcM⟩ := hN
  cases hp
  obtain rfl : v1 = v := by
    cases v
    cases v1
    exact congrArg Agg.mk (hby1.symm.trans hby)
  obtain ⟨-, q, hq, hlen, hreg⟩ := id hv
  obtain rfl := Except.ok.inj (hq.symm.trans hc0)
  have hW := hS.world
  have hsz := hW.world.size
  obtain ⟨blk, hb, hl, hro, hal, hbz, -⟩ := hS.slots _ _ hj
  have hsame : ∀ i, i < M.blocks.size → i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
    intro i hi hne
    obtain ⟨blk', hb', he, -, hd⟩ := hG.2.1 i hi
    have hdata : blk'.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q (by
      intro r hr
      obtain rfl : r = _ := by simpa using hr
      exact Or.inl hne)
    rw [hb', Array.getElem?_eq_getElem hi, ← he, ← hdata]
  refine ⟨v1, c, ⟨⟨⟨Nat.le_trans hsz hG.1, fun i hi => ?_, fun i blk1 hi hb1 hlv => ?_, hW.world.dead⟩,
    fun r hr => ?_, parentsIn_grownIn hW.parents hG fun c h => ?_⟩, fun i s hi => ?_,
    fun M' j f hj' hd hW => hW.modify (hn ▸ (by simpa using hj')) hd⟩, hc0, hlen, hv⟩
  · rw [hsame i (by omega) (by omega)]
    exact hW.world.old i hi
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
    by_cases hM : i < M.blocks.size
    · exact hW.world.past i _ hi ((hsame i hM (by omega)).symm.trans hb1) hlv
    · rw [← hc]
      exact hG.2.2 i hlt (by omega) hlv
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨by dsimp only; omega, hreg⟩
    · refine ⟨(hW.kept r hr).1, region_at_block (hsame _ ?_ ?_) (hW.kept r hr).2⟩
      · obtain ⟨_, _, _, he, hb, -⟩ := (hW.kept r hr).2
        cases he
        exact (Array.getElem?_eq_some_iff.mp hb).1
      · have := (hW.kept r hr).1
        omega
  · have := hP c (hc ▸ h)
    omega
  · rw [List.getElem?_set] at hi
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (hn ▸ hjn)] at hi
      cases hi
      obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨blk', hb', he, hsz', -⟩ := hG.2.1 _ hlt
      rw [hblk] at he hsz'
      refine ⟨blk', hb', (congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
        (congrArg Block.align he).trans hal, hsz'.trans hbz, ?_⟩
      rw [← hby]
      simp only [bytesAt, blockOf, hb', Option.getD_some]
      exact (extract_all _ _ (hsz'.trans hbz)).symm
    · rw [ite_eq_right h] at hi
      obtain ⟨blk1, hb1, hs⟩ := hS.slots i s hi
      exact ⟨blk1, (hsame _ (Array.getElem?_eq_some_iff.mp hb1).1 (by omega)).trans hb1, hs⟩

/-! ## Stores into the caller's memory -/

theorem accessOk_same_block {b : Nat} {off : Int} {sz al : Nat} {w : Bool}
    (h : M.blocks[b]? = m.blocks[b]?) (ha : AccessOk m b off sz al w) : AccessOk M b off sz al w := by
  unfold AccessOk at ha ⊢
  rw [h]
  exact ha

/-- The state over a memory with the same bytes written into the same block
of the caller's. -/
theorem St.wr_old (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) {b : Nat}
    (hb : b < m.blocks.size) (off : Int) (bs : Array MByte) :
    St (Keeping par rs (wr m b off bs) n) k fr (wr M b off bs) := by
  subst hk
  have hW := hS.world
  have hne : ∀ i, i ≠ b → (wr M b off bs).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [wr_getElem?, ite_eq_right (fun h => hi h.2.symm)]
  refine ⟨⟨⟨?_, fun i hi => ?_, fun i blk hi hb1 => ?_, hW.world.dead⟩, fun r hr => ?_, ?_⟩,
    fun i s hi => ?_, fun M' j f hj hd hW => ?_⟩
  · simpa only [wr_size] using hW.world.size
  · rw [wr_size] at hi
    rw [wr_getElem?, wr_getElem?, hW.world.old i hi]
  · rw [wr_size] at hi
    rw [hne i (by omega)] at hb1
    exact hW.world.past i blk hi hb1
  · have := (hW.kept r hr).1
    exact ⟨by rw [wr_size]; exact this, region_at_block (hne _ (by omega)) (hW.kept r hr).2⟩
  · unfold wr
    split
    · exact hW.parents.modified fun _ _ => ⟨rfl, rfl⟩
    · exact hW.parents
  · obtain ⟨blk, hb1, hs⟩ := hS.slots i s hi
    exact ⟨blk, (hne _ (by omega)).trans hb1, hs⟩
  · have := hW.modify (n := n) (j := j) (f := f) (hn ▸ hj) (by rw [wr_size]; exact hd)
    rw [wr_size] at this
    exact this

/-- A store into the caller's memory. -/
theorem St.put_old (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) {b : Nat}
    {off : Int} {bs : Array MByte} {al : Nat} (ha : AccessOk m b off bs.size al true) :
    (Mem.storeBytes (.obj b off) bs al).run M = .ok ((), wr M b off bs) ∧
      St (Keeping par rs (wr m b off bs) n) k fr (wr M b off bs) := by
  subst hk
  have hb := accessOk_lt ha
  refine ⟨?_, hS.wr_old rfl hn hb off bs⟩
  rw [run_storeBytes_if, ite_eq_left (accessOk_same_block (hS.world.world.old b hb) ha)]

/-- `memcpy` from a buffer the function keeps into the caller's memory. -/
theorem St.copy_old (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) {b c : Nat}
    {off : Int} {bs : List Aeneas.Std.U8} {len : U64} (hr : (c, bs) ∈ rs)
    (hl : len.toNat ≤ bs.length) (ha : ∀ w, AccessOk m b off len.toNat 1 w) :
    (Libc.memcpy (.obj b off) (.obj c 0) len).run M =
        .ok (.obj b off, wr M b off (bytesAt M c 0 len.toNat)) ∧
      (bytesAt M c 0 len.toNat).size = len.toNat ∧
      St (Keeping par rs (wr m b off (bytesAt M c 0 len.toNat)) n) k fr
        (wr M b off (bytesAt M c 0 len.toNat)) ∧
      Region (wr m b off (bytesAt M c 0 len.toNat)) (.obj b off) (bs.take len.toNat) := by
  subst hk
  have hb := accessOk_lt (ha true)
  obtain ⟨hk1, hk2⟩ := hS.world.kept _ hr
  dsimp only at hk1 hk2
  have ha' : ∀ w, AccessOk M b off len.toNat 1 w := fun w =>
    accessOk_same_block (hS.world.world.old b hb) (ha w)
  have hs : AccessOk M c 0 len.toNat 1 false := by
    have := LocalCStr.access_of_region (n := len.toNat) hk2 hl
    exact this
  have hz := size_bytesAt hs
  refine ⟨?_, hz, hS.wr_old rfl hn hb off _, ?_⟩
  · rw [run_memcpy_if, ite_eq_left (ha' _), ite_eq_left hs, ite_eq_right (fun h => by omega),
      ite_eq_left (ha' _)]
  · have hby := bytesAt_region hk2 0 len.toNat (by omega)
    simp only [Nat.cast_zero, Int.add_zero, Nat.zero_add] at hby
    rw [hby]
    have hw := ha true
    unfold AccessOk at hw
    split at hw
    · rename_i blk hbk
      obtain ⟨h1, h2, h3, -⟩ := hw
      refine ⟨b, off, { blk with data := write blk.data off.toNat ((List.slice 0 len.toNat bs).map byte).toArray }, rfl, ?_, h1, h2, ?_, fun i hi => ?_⟩
      · rw [wr_getElem?, ite_eq_left ⟨h2, rfl⟩, hbk]
        rfl
      · rw [size_write, List.length_take]
        omega
      · rw [List.length_take] at hi
        rw [Loop.write_get, ite_eq_left (by simp [List.slice]; omega)]
        simp [List.slice, show i < bs.length by omega, show i < len.toNat by omega]
    · exact hw.elim

/-- A pointer stored into the caller's memory. -/
theorem St.put_ptr (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) {b : Nat}
    {off : Int} (ha : AccessOk m b off 8 8 true) (x : Ptr) :
    (Mem.store (.obj b off) x).run M = .ok ((), wr M b off (CVal.encode x)) ∧
      St (Keeping par rs (wr m b off (CVal.encode x)) n) k fr
        (wr M b off (CVal.encode x)) :=
  hS.put_old hk hn (by rw [CStr.size_encode_ptr]; exact ha)

/-- The address of a slot of a struct of the caller's. -/
theorem St.addr {W : Mem → Prop} [Quiet W m] (hS : St W k fr M) {b : Nat} {o : Int} {s al : Nat}
    {w : Bool} (h : AccessOk m b o s al w) :
    (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) := by
  have hb := accessOk_lt h
  have h2 : AddOk M b 0 1 o := by
    unfold AccessOk at h
    unfold AddOk
    rw [hS.old b hb]
    split at h
    · obtain ⟨hl, h0, hn, -, -⟩ := h
      simp only [Nat.cast_one, Int.mul_one, Int.zero_add]
      exact ⟨hl, h0, by omega⟩
    · exact h.elim
  have := s_add h2
  simpa only [Nat.cast_one, Int.mul_one, Int.zero_add] using this

/-- A part of a slot, for a read or a write. -/
theorem accessOk_sub {b : Nat} {o : Int} {n al : Nat} {w : Bool} (h : AccessOk m b o n al w)
    (k n' al' : Nat) (hkn : k + n' ≤ n) (hal : al' ≤ 1 ∨ (1 < al ∧ al' ∣ al ∧ al' ∣ k)) :
    AccessOk m b (o + k) n' al' w := by
  have h2 := Tree.accessOk_slot (k := (k : Int)) (n' := n') (al' := al') h (by omega) (by omega)
    (hal.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, Nat.mod_eq_zero_of_dvd h2,
      Nat.mod_eq_zero_of_dvd (by simpa using h3)⟩)
  unfold AccessOk at h h2 ⊢
  split at h
  · rename_i blk hb
    rw [hb] at h2
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h.2.2.2.1, h2.2.2.2.2⟩
  · exact h.elim

/-- The slot a pointer was stored in holds it, for a pointer that reads
back as itself. -/
theorem fieldIs_put {b : Nat} {o : Int} (ha : AccessOk m b o 8 8 true) {x : Ptr}
    (hd : CVal.decode (α := Ptr) (CVal.encode x) = .ok x) :
    FieldIs (wr m b o (CVal.encode x)) (.obj b 0) o Ptr x := by
  have h := Tree.fieldIs_wr_encode (o' := o) (k := 0) ha (rfl : x = x) (by simp) (Int.le_refl _)
    (by simp [CVal.size]) (.inr ⟨by decide, by decide, by simp⟩)
    (by rw [CStr.size_encode_ptr]; rfl) hd
  rw [fieldIs_obj_iff] at h ⊢
  refine ⟨(addOk_wr ..).mpr ?_, by simpa using h.2⟩
  unfold AccessOk at ha
  unfold AddOk
  split at ha
  · obtain ⟨hl, h0, hn, -, -⟩ := ha
    simp only [Nat.cast_one, Int.mul_one, Int.zero_add]
    exact ⟨hl, h0, by omega⟩
  · exact ha.elim

theorem staticsReady_wr {init : Achates.M Unit} (h : StaticsReady init m) {b : Nat} {o : Int}
    (hb : NotStatic init (.obj b o)) (off : Int) (bs : Array MByte) :
    StaticsReady init (wr m b off bs) := by
  obtain ⟨m0, h0, hz, he⟩ := h
  refine ⟨m0, h0, by rw [wr_size]; exact hz, fun i hi => ?_⟩
  have := hb m0 h0 _ _ rfl
  rw [wr_getElem?, ite_eq_right (fun h => by omega)]
  exact he i hi

theorem tallocParent_wr {ctx : Ptr} (h : TallocParent m ctx) (b : Nat) (off : Int)
    (bs : Array MByte) : TallocParent (wr m b off bs) ctx := by
  rcases h with h | ⟨i, blk, rfl, hi, hl, hk⟩
  · exact .inl h
  · refine .inr ⟨i, ?_⟩
    rw [wr_getElem?]
    split
    · rw [hi]
      exact ⟨_, rfl, rfl, hl, hk⟩
    · exact ⟨_, rfl, hi, hl, hk⟩

theorem isBstr_wr {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v s) {b : Nat}
    {o : Int} (hb : OtherView (.obj b o) v) (off : Int) (bs : Array MByte) :
    IsBstr (wr m b off bs) v s := by
  obtain ⟨hz, p, hp, hl, hr⟩ := h
  obtain ⟨c, x, rfl⟩ := region_obj hr
  have := hb _ _ _ _ rfl hp
  exact ⟨hz, _, hp, hl, region_at_block (by rw [wr_getElem?, ite_eq_right (fun h => this h.2)]) hr⟩

/-- A view into the block of a C string is not in another block. -/
theorem otherView_same {a v : Agg} {p q : Ptr} (h : SameBlock [a] v) (ha : PtrBlock [p] a)
    (hq : OtherBlock q p) : OtherView q v := by
  obtain ⟨_, hm, b, o, o', h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hm
  obtain ⟨c, x, x', h3, h4⟩ := ha
  obtain rfl := List.mem_singleton.mp h3
  rw [h1] at h4
  cases h4
  rintro b1 o1 b2 o2 he h5
  rw [h2] at h5
  cases h5
  exact hq _ _ _ _ he rfl

/-- What the function's stores and its callees' allocations come to. -/
theorem grownIn_of_writes {mb : Mem} {ctx : Ptr} {ws : List (Ptr × Nat)} (hU : UnchangedIn m mb ws)
    (hs : mb.blocks.size = m.blocks.size) (hG : Grown mb M' ctx) : GrownIn m M' ctx ws := by
  obtain ⟨h1, h2, h3⟩ := hG
  refine ⟨hs ▸ h1, fun i hi => ?_, fun i hi hk hl => h3 i hi (by omega) hl⟩
  obtain ⟨blk', hb', he, hz, hd⟩ := hU.2.1 i hi
  refine ⟨blk', ?_, he, hz, hd⟩
  rw [h2 i (by omega), ← Array.getElem?_eq_getElem, hb']

/-- The end of the function. -/
theorem St.pop_kept (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size) {ctx : Ptr}
    (hc : parentOf ctx = par) :
    ∃ M', (Mem.popFrame (localsOf k n)).run M = .ok ((), M') ∧ Grown m M' ctx ∧
      ∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? := by
  subst hk
  have hT : St (Making par m n) m.blocks.size [] M :=
    ⟨hS.world.world, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  exact hT.pop_making hc

theorem St.left_kept {α γ : Type} {R : α → Mem → γ → Prop} {a : α} {r : Aeneas.Std.Result γ} {y : γ}
    {ps : List Ptr} (hS : St (Keeping par rs m n) k fr M) (hk : k = m.blocks.size) {ctx : Ptr}
    (hc : parentOf ctx = par) (hps : ps = localsOf k n) (hr : r = .ok y)
    (h : ∀ M', Grown m M' ctx →
      (∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]?) →
      R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hG, hsame⟩ := hS.pop_kept hk hc
  exact ⟨y, hr, M', hrun, h M' hG hsame⟩

/-- A C string of a vector's bytes, read through the vector's slice. -/
theorem cstr_deref {m : Achates.Mem} {p : Achates.Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (h : IsCStr m p v.slice) : IsCStr m p (Aeneas.Std.alloc.vec.Vec.deref v) := by
  have e : (Aeneas.Std.alloc.vec.Vec.deref v).val = v.val := by
    simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val]
  unfold IsCStr at h ⊢
  rw [e]
  have e2 : v.slice.val = v.val := by
    first | exact Aeneas.Std.Slice.from_val .. | (unfold Aeneas.Std.alloc.vec.Vec.slice; simp) | rfl
  exact e2 ▸ h

end
end Equiv
