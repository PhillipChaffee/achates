import Equiv.Write
/-!
Copies: a local variable the C side makes and ends, a `struct` copied into
it, and `memcpy` against the port's slice copies.

A function's local is a block `Mem.alloca` pushes at the end of the
caller's memory (`s_alloca`) and `Mem.popFrame` ends (`s_popFrame`). Every
step on another block gives in the memory with the push, or with the block
ended, what it gave before (`run_add_push`, `run_load_kill`, ...): what the
C side does on a block depends on that block alone (`run_add_local`). So
the facts the hypotheses give about the caller's memory keep serving, as
they do through writes.

A `struct` copied whole (`Mem.loadAgg`, then `Mem.storeAgg`) holds the
bytes of its source: a read of a member of the copy gives what the same
read of the source gave (`run_load_wr_bytesAt`). A `memcpy` into a buffer
leaves there the source's bytes, as the port's `copy_from_slice` into a
subslice leaves them (`region_wr_copy`).

At the end, the regions and members the function did not write are as
they were (`region_push`, `region_kill`, ...), and `UnchangedIn` holds
through blocks made and ended (`UnchangedExcept`).
-/
namespace Equiv
open Achates

/-! ## A step on one block -/

theorem run_live_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int) :
    (Ptr.live (.obj b off)).run m' = withMem ((Ptr.live (.obj b off)).run m) m' := by
  unfold Ptr.live
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind]
  rw [hb]
  cases m.blocks[b]? with
  | none => rfl
  | some blk =>
    dsimp only
    split <;> rfl

/-- Pointer arithmetic on block `b` depends on block `b` alone. -/
theorem run_add_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (es : Nat) (i : Int) :
    (Ptr.add (.obj b off) es i).run m' = withMem ((Ptr.add (.obj b off) es i).run m) m' := by
  unfold Ptr.add
  simp only [StateT.run, bind, StateT.bind]
  have hl := run_live_local hb off
  simp only [StateT.run] at hl
  rw [hl]
  cases (Ptr.live (.obj b off)) m with
  | error e => rfl
  | ok r =>
    obtain ⟨v, m1⟩ := r
    rcases v with _ | ⟨b', off', sz⟩
    · rfl
    · simp only [withMem, Except.bind]
      split <;> rfl

theorem run_access_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (n al : Nat) (w : Bool) :
    (Mem.access (.obj b off) n al w).run m' = withMem ((Mem.access (.obj b off) n al w).run m) m' := by
  unfold Mem.access
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind]
  rw [hb]
  cases m.blocks[b]? with
  | none => rfl
  | some blk =>
    dsimp only
    split_ifs <;> rfl

theorem accessOk_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (n al : Nat) (w : Bool) : AccessOk m' b off n al w ↔ AccessOk m b off n al w := by
  unfold AccessOk; rw [hb]

theorem addOk_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (es : Nat) (i : Int) : AddOk m' b off es i ↔ AddOk m b off es i := by
  unfold AddOk; rw [hb]

theorem blockOf_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) :
    blockOf m' b = blockOf m b := by
  unfold blockOf; rw [hb]

theorem bytesAt_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (o : Int) (n : Nat) :
    bytesAt m' b o n = bytesAt m b o n := by
  unfold bytesAt; rw [blockOf_local hb]

theorem run_loadBytes_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (n al : Nat) :
    (Mem.loadBytes (.obj b off) n al).run m' = withMem ((Mem.loadBytes (.obj b off) n al).run m) m' := by
  by_cases hok : AccessOk m b off n al false
  · have hok' : AccessOk m' b off n al false := (accessOk_local hb off n al false).mpr hok
    rw [s_loadBytes hok, s_loadBytes hok', blockOf_local hb]
    rfl
  · obtain ⟨s, hs⟩ := access_ub hok
    unfold Mem.loadBytes
    simp only [StateT.run, bind, StateT.bind]
    have ha := run_access_local hb off n al false
    simp only [StateT.run] at ha hs
    rw [ha, hs]
    rfl

theorem run_load_local {α : Type} [CVal α] {m m' : Mem} {b : Nat}
    (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int) :
    (Mem.load α (.obj b off)).run m' = withMem ((Mem.load α (.obj b off)).run m) m' := by
  unfold Mem.load
  simp only [StateT.run, bind, StateT.bind]
  have hl := run_loadBytes_local (al := CVal.align α) hb off (CVal.size α)
  simp only [StateT.run] at hl
  rw [hl]
  cases (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rfl
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    simp only [withMem, Except.bind, MonadLift.monadLift, liftM, monadLift]
    cases CVal.decode (α := α) bs <;> rfl

/-- A fold whose steps do not use the memory does not either. -/
theorem foldrM_run_free {β : Type} (f : MByte → β → M β)
    (hf : ∀ x acc (m m' : Mem), (f x acc).run m' = withMem ((f x acc).run m) m') (l : List MByte)
    (init : β) (m m' : Mem) :
    (l.foldrM f init).run m' = withMem ((l.foldrM f init).run m) m' := by
  induction l generalizing m m' with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldrM_cons, StateT.run_bind]
    rw [ih m m']
    cases (l.foldrM f init).run m with
    | error e => rfl
    | ok r =>
      obtain ⟨acc, m1⟩ := r
      simp only [withMem_ok, except_bind_ok]
      exact hf x acc m1 m'

theorem bind_withMem_pure {β : Type} (r : Except Err (β × Mem)) (m' : Mem) (g : β → Nat) :
    (withMem r m' >>= fun p => (pure (g p.1) : M Nat).run p.2) =
      withMem (r >>= fun p => (pure (g p.1) : M Nat).run p.2) m' := by
  cases r <;> rfl

theorem run_loadBits_local {m m' : Mem} {b : Nat} (hb : m'.blocks[b]? = m.blocks[b]?) (off : Int)
    (s w : Nat) :
    (Mem.loadBits (.obj b off) s w).run m' = withMem ((Mem.loadBits (.obj b off) s w).run m) m' := by
  unfold Mem.loadBits
  simp only [StateT.run_bind]
  rw [run_loadBytes_local hb]
  cases (Mem.loadBytes (.obj b off) (Mem.bitBytes s w)).run m with
  | error e => rfl
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    simp only [withMem_ok, except_bind_ok]
    rw [← Array.foldrM_toList, foldrM_run_free _ ?hf _ _ m1 m']
    · exact bind_withMem_pure _ _ (fun n => n >>> s % 2 ^ w)
    · intro x acc m m'
      simp only [StateT.run_bind]
      cases x <;> rfl

/-! ## A block pushed, a block ended -/

theorem push_get_lt (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) :
    ({ m with blocks := m.blocks.push blk } : Mem).blocks[b]? = m.blocks[b]? := by
  simp only [Array.getElem?_push, Nat.ne_of_lt h, ite_false]

theorem push_get_new (m : Mem) (blk : Block) :
    ({ m with blocks := m.blocks.push blk } : Mem).blocks[m.blocks.size]? = some blk := by
  simp only [Array.getElem?_push, ite_true]

theorem kill_get_ne (m : Mem) {k b : Nat} (h : k ≠ b) :
    ({ m with blocks := m.blocks.modify k kill } : Mem).blocks[b]? = m.blocks[b]? := by
  simp only [Array.getElem?_modify, h, ite_false]

/-- A step on a block the caller's memory has, after a block is pushed. -/
theorem run_add_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) (off : Int)
    (es : Nat) (i : Int) :
    (Ptr.add (.obj b off) es i).run { m with blocks := m.blocks.push blk } =
      withMem ((Ptr.add (.obj b off) es i).run m) { m with blocks := m.blocks.push blk } :=
  run_add_local (push_get_lt m blk h) off es i

theorem run_load_push {α : Type} [CVal α] (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size)
    (off : Int) :
    (Mem.load α (.obj b off)).run { m with blocks := m.blocks.push blk } =
      withMem ((Mem.load α (.obj b off)).run m) { m with blocks := m.blocks.push blk } :=
  run_load_local (push_get_lt m blk h) off

theorem run_loadBits_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) (off : Int)
    (s w : Nat) :
    (Mem.loadBits (.obj b off) s w).run { m with blocks := m.blocks.push blk } =
      withMem ((Mem.loadBits (.obj b off) s w).run m) { m with blocks := m.blocks.push blk } :=
  run_loadBits_local (push_get_lt m blk h) off s w

theorem accessOk_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) (off : Int)
    (n al : Nat) (w : Bool) :
    AccessOk { m with blocks := m.blocks.push blk } b off n al w ↔ AccessOk m b off n al w :=
  accessOk_local (push_get_lt m blk h) off n al w

theorem addOk_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) (off : Int)
    (es : Nat) (i : Int) :
    AddOk { m with blocks := m.blocks.push blk } b off es i ↔ AddOk m b off es i :=
  addOk_local (push_get_lt m blk h) off es i

theorem bytesAt_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) (o : Int) (n : Nat) :
    bytesAt { m with blocks := m.blocks.push blk } b o n = bytesAt m b o n :=
  bytesAt_local (push_get_lt m blk h) o n

theorem blockOf_push (m : Mem) (blk : Block) {b : Nat} (h : b < m.blocks.size) :
    blockOf { m with blocks := m.blocks.push blk } b = blockOf m b :=
  blockOf_local (push_get_lt m blk h)

/-- What an access to the block just pushed needs: the pushed block's own
size, liveness and alignment, which the simplifier then computes. -/
theorem accessOk_push_new (m : Mem) (blk : Block) (off : Int) (n al : Nat) (w : Bool) :
    AccessOk { m with blocks := m.blocks.push blk } m.blocks.size off n al w ↔
      (blk.live = true ∧ 0 ≤ off ∧ off + n ≤ blk.data.size ∧ (w = true → blk.readonly = false) ∧
        (al ≤ 1 ∨ (off.toNat % al = 0 ∧ blk.align % al = 0))) := by
  unfold AccessOk; rw [push_get_new]

theorem addOk_push_new (m : Mem) (blk : Block) (off : Int) (es : Nat) (i : Int) :
    AddOk { m with blocks := m.blocks.push blk } m.blocks.size off es i ↔
      (blk.live = true ∧ 0 ≤ off + i * es ∧ off + i * es ≤ blk.data.size) := by
  unfold AddOk; rw [push_get_new]

theorem run_add_kill (m : Mem) {k b : Nat} (h : k ≠ b) (off : Int) (es : Nat) (i : Int) :
    (Ptr.add (.obj b off) es i).run { m with blocks := m.blocks.modify k kill } =
      withMem ((Ptr.add (.obj b off) es i).run m) { m with blocks := m.blocks.modify k kill } :=
  run_add_local (kill_get_ne m h) off es i

theorem run_load_kill {α : Type} [CVal α] (m : Mem) {k b : Nat} (h : k ≠ b) (off : Int) :
    (Mem.load α (.obj b off)).run { m with blocks := m.blocks.modify k kill } =
      withMem ((Mem.load α (.obj b off)).run m) { m with blocks := m.blocks.modify k kill } :=
  run_load_local (kill_get_ne m h) off

theorem run_loadBits_kill (m : Mem) {k b : Nat} (h : k ≠ b) (off : Int) (s w : Nat) :
    (Mem.loadBits (.obj b off) s w).run { m with blocks := m.blocks.modify k kill } =
      withMem ((Mem.loadBits (.obj b off) s w).run m) { m with blocks := m.blocks.modify k kill } :=
  run_loadBits_local (kill_get_ne m h) off s w

theorem blockOf_kill (m : Mem) {k b : Nat} (h : k ≠ b) :
    blockOf { m with blocks := m.blocks.modify k kill } b = blockOf m b :=
  blockOf_local (kill_get_ne m h)

/-- A read or write of bytes after a write does not change the shape of
the block: `wr` keeps each block's size. -/
theorem blockOf_wr_size (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) :
    (blockOf (wr m b o bs) b').data.size = (blockOf m b').data.size := by
  unfold blockOf
  rw [wr_getElem?]
  split
  · cases m.blocks[b']? <;> simp [Loop.size_write]
  · rfl

/-- A bit-field read of bytes a write did not touch gives what it gave
before. -/
theorem run_loadBits_wr_apart (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat)
    (off : Int) (s w : Nat) (h : b ≠ b' ∨ off + Mem.bitBytes s w ≤ o ∨ o + bs.size ≤ off) :
    (Mem.loadBits (.obj b' off) s w).run (wr M b o bs) =
      withMem ((Mem.loadBits (.obj b' off) s w).run M) (wr M b o bs) := by
  unfold Mem.loadBits
  simp only [StateT.run_bind]
  rw [run_loadBytes_same (sameShape_wr M b o bs) fun h0 =>
    sameBytes_wr M b o bs b' _ _ fun ho => by omega]
  cases (Mem.loadBytes (.obj b' off) (Mem.bitBytes s w)).run M with
  | error e => rfl
  | ok r =>
    obtain ⟨bs', m1⟩ := r
    simp only [withMem_ok, except_bind_ok]
    rw [← Array.foldrM_toList, foldrM_run_free _ ?hf _ _ m1 (wr M b o bs)]
    · exact bind_withMem_pure _ _ (fun n => n >>> s % 2 ^ w)
    · intro x acc m m'
      simp only [StateT.run_bind]
      cases x <;> rfl

theorem withMem_ite {α : Type} (c : Prop) [Decidable c] (x y : Except Err (α × Mem)) (m' : Mem) :
    withMem (if c then x else y) m' = if c then withMem x m' else withMem y m' := by
  split <;> rfl

/-- A C step that is `ub` unless `c` agrees with anything where `c` fails,
so only the case `c` is left: a hypothesis, not a branch to split. -/
theorem agree_ite_ub {α β : Type} (R : α → Mem → β → Prop) (c : Prop) [Decidable c]
    (x : Except Err (α × Mem)) (s : String) (r : Aeneas.Std.Result β) :
    Agree R (if c then x else .error (.ub s)) r ↔ (c → Agree R x r) := by
  by_cases h : c <;> simp [h, agree_ub_iff]

/-- The same, for a step that is `ub` where `c` holds. -/
theorem agree_ite_ub' {α β : Type} (R : α → Mem → β → Prop) (c : Prop) [Decidable c]
    (x : Except Err (α × Mem)) (s : String) (r : Aeneas.Std.Result β) :
    Agree R (if c then .error (.ub s) else x) r ↔ (¬c → Agree R x r) := by
  by_cases h : c <;> simp [h, agree_ub_iff]

/-- `NULL + i` is undefined in C17, even for `i = 0` (a `bstr` with no
bytes whose `start` is NULL, copied from at its `pos`). -/
theorem run_add_null (m : Mem) (es : Nat) (i : Int) :
    (Ptr.add .null es i).run m = .error (.ub "arithmetic on a null pointer") := rfl

/-- A slice's length fits a `usize`, at whichever width that has. -/
theorem slice_length_lt {α : Type} (s : Aeneas.Std.Slice α) :
    s.val.length < 2 ^ System.Platform.numBits := by
  have h := s.property
  rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def] at h
  rcases System.Platform.numBits_eq with h' | h' <;>
    simp only [Aeneas.Std.UScalarTy.numBits, h'] at h ⊢ <;> omega

/-- A vector's likewise. -/
theorem vec_length_lt {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) :
    v.val.length < 2 ^ System.Platform.numBits := by
  have h := v.property
  rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def] at h
  rcases System.Platform.numBits_eq with h' | h' <;>
    simp only [Aeneas.Std.UScalarTy.numBits, h'] at h ⊢ <;> omega

/-- `Mem.alloca` of a local the model can hold, with the bound as a number
`omega` reads. -/
theorem s_alloca_lt (size align : Nat) (m : Mem) (h : size < 67108864) :
    (Mem.alloca size align).run m =
      .ok (.obj m.blocks.size 0,
        { m with blocks := m.blocks.push { data := Array.replicate size .undef, align, kind := .stack } }) :=
  s_alloca size align m h

/-! ## A `struct` copied whole -/

/-- `Mem.loadAgg` of an object, defined or undefined. -/
theorem run_loadAgg_if (m : Mem) (b : Nat) (off : Int) (n al : Nat) :
    (Mem.loadAgg (.obj b off) n al).run m =
      if AccessOk m b off n al false then .ok (⟨bytesAt m b off n⟩, m)
      else .error (.ub (accessMsg m b off n al false)) := by
  unfold Mem.loadAgg
  simp only [StateT.run_bind]
  rw [run_loadBytes_if]
  split <;> rfl

/-- `Mem.load` of an object, defined or undefined. -/
theorem run_load_if {α : Type} [CVal α] (m : Mem) (b : Nat) (off : Int) :
    (Mem.load α (.obj b off)).run m =
      if AccessOk m b off (CVal.size α) (CVal.align α) false then
        match CVal.decode (α := α) (bytesAt m b off (CVal.size α)) with
        | .ok v => .ok (v, m)
        | .error e => .error e
      else .error (.ub (accessMsg m b off (CVal.size α) (CVal.align α) false)) := by
  unfold Mem.load
  simp only [StateT.run_bind]
  rw [run_loadBytes_if]
  split
  · simp only [except_bind_ok, MonadLift.monadLift, liftM, monadLift]
    cases CVal.decode (α := α) (bytesAt m b off (CVal.size α)) <;> rfl
  · rfl

/-- The bytes a defined access reads are as many as it reads. -/
theorem size_bytesAt_of {m : Mem} {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b o n al w) : (bytesAt m b o n).size = n := by
  have := accessOk_facts h
  simp only [bytesAt, Array.size_extract]
  omega

theorem accessOk_lt {m : Mem} {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b o n al w) : b < m.blocks.size := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb; exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact h.elim

theorem addOk_lt {m : Mem} {b : Nat} {o : Int} {es : Nat} {i : Int}
    (h : AddOk m b o es i) : b < m.blocks.size := by
  unfold AddOk at h
  split at h
  · rename_i blk hb; exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact h.elim

/-- The facts a defined `p + i` gives about its block, for `omega`. -/
theorem addOk_facts {m : Mem} {b : Nat} {off : Int} {es : Nat} {i : Int}
    (h : AddOk m b off es i) : 0 ≤ off + i * es ∧ off + i * es ≤ (blockOf m b).data.size := by
  unfold AddOk at h
  split at h
  · rename_i blk hb
    rw [blockOf_eq hb]
    exact ⟨h.2.1, h.2.2⟩
  · exact h.elim

theorem region_lt {m : Mem} {b : Nat} {o : Int} {cs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) cs) : b < m.blocks.size := by
  obtain ⟨_, _, blk, hp, hb, -⟩ := h
  cases hp
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- The facts a region gives about its block, for `omega`. -/
theorem region_facts {m : Mem} {b : Nat} {o : Int} {cs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) cs) : 0 ≤ o ∧ o + cs.length ≤ (blockOf m b).data.size := by
  obtain ⟨_, _, blk, hp, hb, -, h0, hsz, -⟩ := h
  cases hp
  rw [blockOf_eq hb]
  exact ⟨h0, hsz⟩

theorem extract_write_in (d : Array MByte) (o : Nat) (bs : Array MByte) (j k : Nat)
    (h1 : o ≤ j) (h2 : k ≤ o + bs.size) (hd : k ≤ d.size) :
    (write d o bs).extract j k = bs.extract (j - o) (k - o) := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, Array.getElem?_extract, Loop.size_write]
  by_cases hi : i < k - j
  · rw [if_pos (by omega), if_pos (by omega), Loop.write_get, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg (by omega), if_neg (by omega)]

/-- Some of the bytes read from a place, read from the place they are. -/
theorem extract_bytesAt (m : Mem) (b : Nat) (o : Int) (n j k : Nat) (h0 : 0 ≤ o) (hj : j ≤ k)
    (hk : k ≤ n) :
    (bytesAt m b o n).extract j k = bytesAt m b (o + j) (k - j) := by
  simp only [bytesAt, Array.extract_extract]
  congr 1 <;> omega

/-- What a read inside a write gives: the written bytes there. -/
theorem bytesAt_wr_in (M : Mem) (b : Nat) (o off : Int) (bs : Array MByte) (k : Nat) {blk : Block}
    (hb : M.blocks[b]? = some blk) (h0 : 0 ≤ o) (h1 : o ≤ off) (h2 : off + k ≤ o + bs.size)
    (hd : off + k ≤ blk.data.size) :
    bytesAt (wr M b o bs) b off k = bs.extract (off - o).toNat ((off - o).toNat + k) := by
  have hw : (wr M b o bs).blocks[b]? = some { blk with data := write blk.data o.toNat bs } := by
    rw [wr_getElem?]; simp [h0, hb]
  simp only [bytesAt, blockOf_eq hw]
  rw [extract_write_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  congr 1 <;> omega

/-- A read of a member of a `struct` copied whole: what the same read of
the source gives, in the memory the copy was read from. The source bytes
must all be there (`hsz`, which a defined read of them gives). -/
theorem run_load_wr_bytesAt {α : Type} [CVal α] (M m : Mem) (b : Nat) (o off : Int) (b' : Nat)
    (o' : Int) (n : Nat) (h0 : 0 ≤ o) (h1 : o ≤ off) (h2 : off + CVal.size α ≤ o + n) (h0' : 0 ≤ o')
    (hsz : (bytesAt m b' o' n).size = n) :
    (Mem.load α (.obj b off)).run (wr M b o (bytesAt m b' o' n)) =
      if AccessOk M b off (CVal.size α) (CVal.align α) false then
        match CVal.decode (α := α) (bytesAt m b' (o' + (off - o)) (CVal.size α)) with
        | .ok v => .ok (v, wr M b o (bytesAt m b' o' n))
        | .error e => .error e
      else .error (.ub (accessMsg (wr M b o (bytesAt m b' o' n)) b off (CVal.size α) (CVal.align α)
        false)) := by
  rw [run_load_if]
  by_cases hok : AccessOk M b off (CVal.size α) (CVal.align α) false
  · rw [if_pos ((accessOk_wr ..).mpr hok), if_pos hok]
    have hf := accessOk_facts hok
    have hok' := hok
    unfold AccessOk at hok'
    split at hok'
    · rename_i blk hb
      rw [blockOf_eq hb] at hf
      rw [bytesAt_wr_in M b o off _ _ hb h0 h1 (by omega) (by omega),
        extract_bytesAt _ _ _ _ _ _ h0' (by omega) (by omega)]
      congr 3
      · omega
      · omega
    · exact hok'.elim
  · rw [if_neg (fun h => hok ((accessOk_wr ..).mp h)), if_neg hok]

/-! ## Regions and blocks through a block pushed or ended -/

theorem region_push {m : Mem} {p : Ptr} {cs : List Aeneas.Std.U8} (blk : Block) (h : Region m p cs) :
    Region { m with blocks := m.blocks.push blk } p cs :=
  region_frame h fun _ hi => push_get_lt m blk hi

theorem region_kill {m : Mem} {b k : Nat} {o : Int} {cs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) cs) (hk : k ≠ b) :
    Region { m with blocks := m.blocks.modify k kill } (.obj b o) cs := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := h
  cases hp
  exact ⟨b, o, blk, rfl, by rw [kill_get_ne m hk, hb], hl, h0, hsz, hd⟩

/-- A region of the caller's memory is apart from a block the function
pushed. -/
theorem region_apart_new {m : Mem} {p : Ptr} {cs : List Aeneas.Std.U8} (h : Region m p cs) {k : Nat}
    (hk : m.blocks.size ≤ k) (o : Int) (n : Nat) : ApartAt p cs.length (.obj k o) n := by
  obtain ⟨b, off, blk, rfl, hb, -⟩ := h
  have := (Array.getElem?_eq_some_iff.mp hb).1
  simp only [ApartAt]
  omega

/-- `ApartAt` for fewer bytes at `q`. -/
theorem apartAt_mono {p q : Ptr} {n k k' : Nat} (h : ApartAt p n q k) (hk : k' ≤ k) :
    ApartAt p n q k' := by
  cases p <;> cases q <;> simp only [ApartAt] at h ⊢ <;> omega

/-- `ApartAt` for fewer bytes at `p`. -/
theorem apartAt_mono_left {p q : Ptr} {n n' k : Nat} (h : ApartAt p n q k) (hn : n' ≤ n) :
    ApartAt p n' q k := by
  cases p <;> cases q <;> simp only [ApartAt] at h ⊢ <;> omega


/-! ## A `memcpy` into a buffer, against `copy_from_slice` -/

/-- A `memcpy` of the bytes `i` to `j` of the region of `data` into the
region of `cs`, from its `k`-th byte on: the region then holds `cs` with
those bytes in place from the `k`-th on, as the port's `copy_from_slice`
into the subslice of `cs` from `k` leaves it (`List.setSlice!`). -/
theorem region_wr_copy {M m : Mem} {bd bs : Nat} {od o os o0 : Int}
    {cs data : List Aeneas.Std.U8} {n k i j : Nat}
    (hd : Region M (.obj bd od) cs) (hs : Region m (.obj bs o0) data) (ho : o = od + k)
    (hos : os = o0 + i) (hij : i ≤ j) (hj : j ≤ data.length) (hn : n = j - i)
    (hk : k + (j - i) ≤ cs.length) :
    Region (wr M bd o (bytesAt m bs os n)) (.obj bd od) (cs.setSlice! k (data.slice i j)) := by
  subst hos hn
  rw [bytesAt_region hs i (j - i) (by omega), show i + (j - i) = j by omega]
  exact region_wr_in k hd ho (by rw [List.slice_length]; omega)

/-! ## The frame while a function runs

`UnchangedIn` holds of the memory a function leaves, not of the memories
on the way: a block it pushed is live until it ends it. `UnchangedExcept`
is `UnchangedIn` but for the blocks `ks` it pushed and has not ended yet.
The memory at the end is the caller's after pushes, writes and ends, and
each step keeps `UnchangedExcept` (`except_push`, `except_wr_in`,
`except_wr_new`, `except_kill`). -/

def UnchangedExcept (m m' : Mem) (rs : List (Ptr × Nat)) (ks : List Nat) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → i ∉ ks → m'.blocks[i].live = false) ∧
  (∀ k ∈ ks, m.blocks.size ≤ k)

theorem unchangedIn_of_except {m m' : Mem} {rs : List (Ptr × Nat)} (h : UnchangedExcept m m' rs []) :
    UnchangedIn m m' rs :=
  ⟨h.1, h.2.1, fun i hi hi' => h.2.2.1 i hi hi' (List.not_mem_nil)⟩

theorem except_refl (m : Mem) (rs : List (Ptr × Nat)) : UnchangedExcept m m rs [] :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩,
    fun i h h' => absurd h (by omega), fun _ hk => absurd hk List.not_mem_nil⟩

theorem except_push {m M : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} (blk : Block)
    (h : UnchangedExcept m M rs ks) :
    UnchangedExcept m { M with blocks := M.blocks.push blk } rs (M.blocks.size :: ks) := by
  obtain ⟨hs, hk, hd, hks⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun i hi hi' hn => ?_, ?_⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
    exact ⟨blk', by rw [push_get_lt M blk (by omega), hb'], he, hsz, hj⟩
  · simp only [Array.size_push] at hi
    have hne : i ≠ M.blocks.size := fun he => hn (by simp [he])
    have hlt : i < M.blocks.size := by omega
    have := hd i hlt hi' (fun hm => hn (List.mem_cons_of_mem _ hm))
    simp only [Array.getElem_push, hlt, dite_true]
    exact this
  · intro k hk'
    rcases List.mem_cons.mp hk' with rfl | hm
    · exact hs
    · exact hks k hm

theorem except_wr_in {m M : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {b : Nat} {o : Int}
    {bs : Array MByte} (h : UnchangedExcept m M rs ks) (hc : Covers rs b o bs.size) :
    UnchangedExcept m (wr M b o bs) rs ks := by
  obtain ⟨o0, k, hr, h0, h1⟩ := covers_mem hc
  obtain ⟨hs, hk, hd, hks⟩ := h
  by_cases ho : 0 ≤ o
  · refine ⟨by simpa using hs, fun i hi => ?_, fun i hi hi' hn => ?_, hks⟩
    · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
      by_cases hbi : b = i
      · subst hbi
        refine ⟨{ blk' with data := write blk'.data o.toNat bs }, ?_, ?_, ?_, ?_⟩
        · rw [wr_getElem?]; simp [ho, hb']
        · exact he
        · simp only [Loop.size_write]; exact hsz
        · intro j hj'
          rw [Loop.write_get, if_neg ?_]
          · exact hj j hj'
          · have := hj' _ hr
            simp only [ApartAt] at this
            omega
      · refine ⟨blk', ?_, he, hsz, hj⟩
        rw [wr_getElem?]; simp [hbi, hb']
    · simp only [wr_size] at hi
      have := hd i hi hi' hn
      have hg := wr_getElem? M b o bs i
      rw [Array.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi] at hg
      split at hg
      · simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg]; exact this
      · simp only [Option.some.injEq] at hg
        rw [hg]; exact this
  · have : wr M b o bs = M := by simp [wr, ho]
    rw [this]; exact ⟨hs, hk, hd, hks⟩

/-- A write to a block the function pushed. -/
theorem except_wr_new {m M : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {b : Nat} {o : Int}
    {bs : Array MByte} (h : UnchangedExcept m M rs ks) (hb : m.blocks.size ≤ b) :
    UnchangedExcept m (wr M b o bs) rs ks := by
  obtain ⟨hs, hk, hd, hks⟩ := h
  refine ⟨by simpa using hs, fun i hi => ?_, fun i hi hi' hn => ?_, hks⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
    refine ⟨blk', ?_, he, hsz, hj⟩
    rw [wr_getElem?, if_neg (by omega), hb']
  · simp only [wr_size] at hi
    have := hd i hi hi' hn
    have hg := wr_getElem? M b o bs i
    rw [Array.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi] at hg
    split at hg
    · simp only [Option.map_some, Option.some.injEq] at hg
      rw [hg]; exact this
    · simp only [Option.some.injEq] at hg
      rw [hg]; exact this

/-- The end of a block the function pushed. -/
theorem except_kill {m M : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {k : Nat}
    (h : UnchangedExcept m M rs (k :: ks)) :
    UnchangedExcept m { M with blocks := M.blocks.modify k kill } rs ks := by
  obtain ⟨hs, hk, hd, hks⟩ := h
  have hk0 : m.blocks.size ≤ k := hks k List.mem_cons_self
  refine ⟨by simp only [Array.size_modify]; omega, fun i hi => ?_, fun i hi hi' hn => ?_,
    fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
    exact ⟨blk', by rw [kill_get_ne M (by omega), hb'], he, hsz, hj⟩
  · simp only [Array.size_modify] at hi
    simp only [Array.getElem_modify]
    split
    · simp [kill]
    · rename_i hne
      exact hd i hi hi' (fun hm => by
        rcases List.mem_cons.mp hm with he | hm
        · exact hne he.symm
        · exact hn hm)

end Equiv
