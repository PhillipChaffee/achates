import Equiv.LoopStore
/-!
Writes through pointers: what a C function given a struct or a buffer by
pointer stores there, and what it reads after.

The memory after a write is `wr m b o bs`: the bytes `bs` stored from byte
`o` of block `b`, as `Mem.storeBytes` leaves them. A write changes no
block's size, liveness, alignment or kind (`SameShape`), so pointer
arithmetic gives in it what it gave before (`run_add_wr`), and a read of
bytes the write did not touch gives what it gave before
(`run_load_wr_apart`): the facts the hypotheses give about the caller's
memory keep serving after any number of writes. A read of the bytes a
store wrote gives back the value stored (`run_load_wr_same`).

A store, or a `memcpy`, is in any memory either defined, when `AccessOk`
allows each of its accesses, or undefined (`run_storeBytes_if`,
`run_memcpy_if`): a proof splits on it, and the undefined branch agrees
with any Rust result. At the end a region a write landed in holds the
bytes of the port's slice (`region_wr_in`), a region it missed is as it
was (`region_wr_apart`), and the bytes outside the regions the function
may write are unchanged (`unchangedIn_wr`).
-/
namespace Equiv
open Achates

/-! ## Regions a function may write -/

/-- The `n` bytes at `p` and the `k` bytes at `q` share no byte: they are in
different blocks, or their ranges do not meet. A pointer to no object has
no bytes. -/
def ApartAt (p : Ptr) (n : Nat) (q : Ptr) (k : Nat) : Prop :=
  match p, q with
  | .obj b o, .obj b' o' => b ≠ b' ∨ o + n ≤ o' ∨ o' + k ≤ o
  | _, _ => True

/-- What `Unchanged` says, but for the bytes of the regions `rs`, each a
pointer and a length: a function given buffers or structs by pointer may
write them and nothing else. Every block of `m` is in `m'`, with the same
size, liveness and everything but its bytes, and each byte outside the
regions as it was; the blocks the run made are dead. -/
def UnchangedIn (m m' : Mem) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = false)

theorem unchangedIn_refl (m : Mem) (rs : List (Ptr × Nat)) : UnchangedIn m m rs :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩,
    fun i h h' => absurd h (by omega)⟩

/-! ## A write -/

/-- The memory after the bytes `bs` are stored from byte `o` of block `b`,
as `Mem.storeBytes` leaves it. A negative `o` stores nothing: no store the
C side completes has one. -/
def wr (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) : Mem :=
  if 0 ≤ o then
    { m with blocks := m.blocks.modify b fun blk => { blk with data := write blk.data o.toNat bs } }
  else m

theorem wr_getElem? (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (i : Nat) :
    (wr m b o bs).blocks[i]? =
      if 0 ≤ o ∧ b = i then (m.blocks[i]?).map fun blk => { blk with data := write blk.data o.toNat bs }
      else m.blocks[i]? := by
  unfold wr
  by_cases h0 : 0 ≤ o
  · simp only [h0, ite_true, true_and, Array.getElem?_modify]
  · simp only [h0, ite_false, false_and]

@[simp] theorem wr_size (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) :
    (wr m b o bs).blocks.size = m.blocks.size := by
  unfold wr; split <;> simp

/-- A result, with its memory replaced by `m'`: what a step that depends
only on the shape of the memory gives after a write. -/
def withMem {α : Type} : Except Err (α × Mem) → Mem → Except Err (α × Mem)
  | .ok (x, _), m' => .ok (x, m')
  | .error e, _ => .error e

@[simp] theorem withMem_ok {α : Type} (x : α) (m m' : Mem) : withMem (.ok (x, m)) m' = .ok (x, m') := rfl
@[simp] theorem withMem_error {α : Type} (e : Err) (m' : Mem) :
    withMem (α := α) (.error e) m' = .error e := rfl
@[simp] theorem withMem_withMem {α : Type} (x : Except Err (α × Mem)) (m1 m2 : Mem) :
    withMem (withMem x m1) m2 = withMem x m2 := by
  cases x with
  | ok p => rfl
  | error e => rfl

/-! ## The shape a write keeps -/

/-- `m'` is `m` but for the bytes of its blocks: the same blocks, each the
same but for its bytes, of which it has as many. -/
def SameShape (m m' : Mem) : Prop :=
  ∀ b : Nat, (m.blocks[b]? = none ↔ m'.blocks[b]? = none) ∧
    ∀ blk blk' : Block, m.blocks[b]? = some blk → m'.blocks[b]? = some blk' →
      blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
        blk'.data.size = blk.data.size

theorem sameShape_wr (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) : SameShape m (wr m b o bs) := by
  intro i
  rw [wr_getElem?]
  refine ⟨?_, ?_⟩
  · split <;> simp
  · intro blk blk' h h'
    split at h'
    · rw [h] at h'
      simp only [Option.map_some, Option.some.injEq] at h'
      subst h'
      exact ⟨rfl, rfl, rfl, Loop.size_write _ _ _⟩
    · rw [h] at h'
      cases h'
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem sameShape_some {m m' : Mem} (h : SameShape m m') {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧
      blk'.align = blk.align ∧ blk'.data.size = blk.data.size := by
  obtain ⟨hn, hs⟩ := h b
  cases hb' : m'.blocks[b]? with
  | none => exact absurd (hn.mpr hb') (by simp [hb])
  | some blk' => exact ⟨blk', rfl, hs blk blk' hb hb'⟩

theorem sameShape_none {m m' : Mem} (h : SameShape m m') {b : Nat} (hb : m.blocks[b]? = none) :
    m'.blocks[b]? = none := (h b).1.mp hb

theorem run_live_same {m m' : Mem} (h : SameShape m m') (p : Ptr) :
    (Ptr.live p).run m' = withMem ((Ptr.live p).run m) m' := by
  cases p with
  | obj b off =>
    unfold Ptr.live
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, Except.bind]
    cases hb : m.blocks[b]? with
    | none =>
      rw [sameShape_none h hb]
      rfl
    | some blk =>
      obtain ⟨blk', hb', hl, -, -, hsz⟩ := sameShape_some h hb
      rw [hb']
      simp only [hl, hsz]
      split <;> rfl
  | _ => rfl

theorem run_add_same {m m' : Mem} (h : SameShape m m') (p : Ptr) (es : Nat) (i : Int) :
    (Ptr.add p es i).run m' = withMem ((Ptr.add p es i).run m) m' := by
  unfold Ptr.add
  simp only [StateT.run, bind, StateT.bind]
  have hl := run_live_same h p
  simp only [StateT.run] at hl
  rw [hl]
  cases (Ptr.live p) m with
  | error e => rfl
  | ok r =>
    obtain ⟨v, m1⟩ := r
    simp only [withMem, Except.bind]
    split <;> (try split) <;> rfl

/-- Why an access is undefined, when it is: a failed `AccessOk`. -/
theorem access_ub {m : Mem} {b : Nat} {off : Int} {n al : Nat} {w : Bool}
    (h : ¬AccessOk m b off n al w) : ∃ s, (Mem.access (.obj b off) n al w).run m = .error (.ub s) := by
  unfold AccessOk at h
  cases hb : m.blocks[b]? with
  | none =>
    unfold Mem.access
    simp only [StateT.run_bind, StateT.run_get, Equiv.except_bind_ok, Equiv.except_pure, hb]
    exact ⟨_, rfl⟩
  | some blk =>
    rw [hb] at h
    unfold Mem.access
    simp only [StateT.run_bind, StateT.run_get, Equiv.except_bind_ok, Equiv.except_pure, hb]
    split_ifs
    any_goals exact ⟨_, rfl⟩
    rename_i h1 h2 h3 h4
    exfalso
    apply h
    refine ⟨by simpa using h1, by omega, by omega, fun hw => ?_, ?_⟩
    · cases hro : blk.readonly
      · rfl
      · exact absurd ⟨hw, hro⟩ h3
    · by_cases hal : al ≤ 1
      · exact Or.inl hal
      · right
        simp only [gt_iff_lt, bne_iff_ne, ne_eq, not_and, not_or, Decidable.not_not] at h4
        exact h4 (by omega)

theorem run_access_same {m m' : Mem} (h : SameShape m m') (b : Nat) (off : Int) (n al : Nat) (w : Bool) :
    (Mem.access (.obj b off) n al w).run m' = withMem ((Mem.access (.obj b off) n al w).run m) m' := by
  unfold Mem.access
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind]
  cases hb : m.blocks[b]? with
  | none =>
    rw [sameShape_none h hb]
    rfl
  | some blk =>
    obtain ⟨blk', hb', hl, hro, hal, hsz⟩ := sameShape_some h hb
    rw [hb']
    simp only [hl, hro, hal, hsz]
    split_ifs <;> rfl

/-- The bytes of block `b` from `lo` to `hi` are the same in `m` and `m'`. -/
def SameBytes (m m' : Mem) (b lo hi : Nat) : Prop :=
  ∀ blk blk', m.blocks[b]? = some blk → m'.blocks[b]? = some blk' →
    blk'.data.extract lo hi = blk.data.extract lo hi

theorem run_loadBytes_same {m m' : Mem} (h : SameShape m m') {b : Nat} {off : Int} {n al : Nat}
    (hd : 0 ≤ off → SameBytes m m' b off.toNat (off.toNat + n)) :
    (Mem.loadBytes (.obj b off) n al).run m' = withMem ((Mem.loadBytes (.obj b off) n al).run m) m' := by
  by_cases hok : AccessOk m b off n al false
  · have hok' := hok
    unfold AccessOk at hok'
    split at hok'
    · rename_i blk hb
      obtain ⟨hl, h0, hn, -, hal⟩ := hok'
      obtain ⟨blk', hb', hl', -, hal', hsz'⟩ := sameShape_some h hb
      rw [run_loadBytes hb hl h0 hn hal, run_loadBytes hb' (hl'.trans hl) h0 (hsz' ▸ hn) (hal' ▸ hal),
        hd h0 blk blk' hb hb']
      rfl
    · exact hok'.elim
  · obtain ⟨s, hs⟩ := access_ub hok
    unfold Mem.loadBytes
    simp only [StateT.run, bind, StateT.bind]
    have ha := run_access_same h b off n al false
    simp only [StateT.run] at ha hs
    rw [ha, hs]
    rfl

theorem run_load_same {α : Type} [CVal α] {m m' : Mem} (h : SameShape m m') {b : Nat} {off : Int}
    (hd : 0 ≤ off → SameBytes m m' b off.toNat (off.toNat + CVal.size α)) :
    (Mem.load α (.obj b off)).run m' = withMem ((Mem.load α (.obj b off)).run m) m' := by
  unfold Mem.load
  simp only [StateT.run, bind, StateT.bind]
  have hl := run_loadBytes_same (al := CVal.align α) h hd
  simp only [StateT.run] at hl
  rw [hl]
  cases (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rfl
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    simp only [withMem, Except.bind, StateT.run_monadLift, MonadLift.monadLift, liftM, monadLift]
    cases CVal.decode (α := α) bs <;> rfl

theorem sameBytes_wr (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' lo hi : Nat)
    (h : 0 ≤ o → b ≠ b' ∨ hi ≤ o.toNat ∨ o.toNat + bs.size ≤ lo) : SameBytes m (wr m b o bs) b' lo hi := by
  intro blk blk' hb hb'
  rw [wr_getElem?] at hb'
  split at hb'
  · rename_i he
    obtain ⟨h0, rfl⟩ := he
    rw [hb] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    subst hb'
    apply Loop.extract_write_other
    have := h h0
    omega
  · rw [hb] at hb'
    cases hb'
    rfl

/-! ## Steps after a write -/

/-- Pointer arithmetic after a write gives what it gave before. -/
theorem run_add_wr (M : Mem) (b : Nat) (o : Int) (bs : Array MByte) (p : Ptr) (es : Nat)
    (i : Int) : (Ptr.add p es i).run (wr M b o bs) = withMem ((Ptr.add p es i).run M) (wr M b o bs) :=
  run_add_same (sameShape_wr M b o bs) p es i

/-- A read of bytes a write did not touch gives what it gave before. -/
theorem run_load_wr_apart {α : Type} [CVal α] (M : Mem) (b : Nat) (o : Int) (bs : Array MByte)
    (b' : Nat) (off : Int) (h : b ≠ b' ∨ off + CVal.size α ≤ o ∨ o + bs.size ≤ off) :
    (Mem.load α (.obj b' off)).run (wr M b o bs) =
      withMem ((Mem.load α (.obj b' off)).run M) (wr M b o bs) :=
  run_load_same (sameShape_wr M b o bs) fun h0 =>
    sameBytes_wr M b o bs b' _ _ fun ho => by omega

/-! ## Whether an access is defined does not depend on the bytes -/

instance accessOk_decidable (m : Mem) (b : Nat) (off : Int) (n al : Nat) (w : Bool) :
    Decidable (AccessOk m b off n al w) := by
  unfold AccessOk
  split <;> infer_instance

@[simp] theorem accessOk_wr (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (off : Int)
    (n al : Nat) (w : Bool) : AccessOk (wr m b o bs) b' off n al w ↔ AccessOk m b' off n al w := by
  unfold AccessOk
  rw [wr_getElem?]
  by_cases hc : 0 ≤ o ∧ b = b'
  · rw [if_pos hc]
    cases m.blocks[b']? with
    | none => simp
    | some blk => simp only [Option.map_some, Loop.size_write]
  · rw [if_neg hc]

/-- The facts a defined access gives about its block, for `omega`. -/
theorem accessOk_facts {m : Mem} {b : Nat} {off : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b off n al w) : 0 ≤ off ∧ off + n ≤ (blockOf m b).data.size := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    rw [blockOf_eq hb]
    exact ⟨h.2.1, h.2.2.1⟩
  · exact h.elim

/-! ## A store and a `memcpy`, defined or undefined -/

/-- Why the access the C side makes stops, when it is not defined. -/
def accessMsg (m : Mem) (b : Nat) (off : Int) (n al : Nat) (w : Bool) : String :=
  match (Mem.access (.obj b off) n al w).run m with
  | .error (.ub s) => s
  | _ => ""

theorem run_access_if (m : Mem) (b : Nat) (off : Int) (n al : Nat) (w : Bool) :
    (Mem.access (.obj b off) n al w).run m =
      if AccessOk m b off n al w then .ok ((b, off.toNat), m)
      else .error (.ub (accessMsg m b off n al w)) := by
  split
  · rename_i h
    unfold AccessOk at h
    split at h
    · rename_i blk hb
      obtain ⟨hl, h0, hn, hro, hal⟩ := h
      exact run_access hb hl h0 hn hro hal
    · exact h.elim
  · rename_i h
    obtain ⟨s, hs⟩ := access_ub h
    rw [accessMsg, hs]

theorem run_storeBytes_if (m : Mem) (b : Nat) (off : Int) (bs : Array MByte) (al : Nat) :
    (Mem.storeBytes (.obj b off) bs al).run m =
      if AccessOk m b off bs.size al true then .ok ((), wr m b off bs)
      else .error (.ub (accessMsg m b off bs.size al true)) := by
  split
  · rename_i h
    rw [s_storeBytes h]
    have h0 : 0 ≤ off := (accessOk_facts h).1
    simp only [wr, h0, ite_true]
  · rename_i h
    unfold Mem.storeBytes
    simp only [StateT.run, bind, StateT.bind]
    have ha := run_access_if m b off bs.size al true
    simp only [StateT.run] at ha
    rw [ha, if_neg h]
    rfl

/-- A store of a `_Bool` is a store of its byte. -/
theorem store_bool (p : Ptr) (v : Bool) : Mem.store p v = Mem.storeBytes p (CVal.encode v) 1 := rfl

theorem size_encode_bool (v : Bool) : (CVal.encode v).size = 1 := Loop.size_leBytes _ _

theorem decode_encode_bool (v : Bool) : CVal.decode (α := Bool) (CVal.encode v) = .ok v := by
  cases v <;> rfl

/-- `n` bytes of block `b` from byte `o`, as a read of them gives them when
it is defined. -/
def bytesAt (m : Mem) (b : Nat) (o : Int) (n : Nat) : Array MByte :=
  (blockOf m b).data.extract o.toNat (o.toNat + n)

theorem run_loadBytes_if (m : Mem) (b : Nat) (off : Int) (n al : Nat) :
    (Mem.loadBytes (.obj b off) n al).run m =
      if AccessOk m b off n al false then .ok (bytesAt m b off n, m)
      else .error (.ub (accessMsg m b off n al false)) := by
  split
  · exact s_loadBytes ‹_›
  · rename_i h
    unfold Mem.loadBytes
    simp only [StateT.run, bind, StateT.bind]
    have ha := run_access_if m b off n al false
    simp only [StateT.run] at ha
    rw [ha, if_neg h]
    rfl

theorem size_bytesAt {m : Mem} {b : Nat} {o : Int} {n : Nat} (h : AccessOk m b o n 1 false) :
    (bytesAt m b o n).size = n := by
  have := accessOk_facts h
  simp only [bytesAt, Array.size_extract]
  omega

/-- `memcpy` between two objects: each of its accesses defined, and the
two ranges apart, or undefined. -/
theorem run_memcpy_if (m : Mem) (bd bs : Nat) (o1 o2 : Int) (n : U64) :
    (Libc.memcpy (.obj bd o1) (.obj bs o2) n).run m =
      if AccessOk m bd o1 n.toNat 1 false then
        if AccessOk m bs o2 n.toNat 1 false then
          if bd = bs ∧ n.toNat > 0 ∧ o1 < o2 + n.toNat ∧ o2 < o1 + n.toNat then
            .error (.ub "memcpy between overlapping objects")
          else if AccessOk m bd o1 n.toNat 1 true then
            .ok (.obj bd o1, wr m bd o1 (bytesAt m bs o2 n.toNat))
          else .error (.ub (accessMsg m bd o1 n.toNat 1 true))
        else .error (.ub (accessMsg m bs o2 n.toNat 1 false))
      else .error (.ub (accessMsg m bd o1 n.toNat 1 false)) := by
  unfold Libc.memcpy Libc.checkRange
  have hn : (Ptr.obj bd o1 == Ptr.null) = false := rfl
  simp only [StateT.run_bind, hn, Bool.false_eq_true, ite_false]
  have hd : (discard (Mem.loadBytes (.obj bd o1) n.toNat)).run m =
      ((Mem.loadBytes (.obj bd o1) n.toNat).run m >>= fun p => pure ((), p.2)) := rfl
  rw [hd, run_loadBytes_if]
  by_cases h1 : AccessOk m bd o1 n.toNat 1 false
  · simp only [h1, ite_true, except_bind_ok, except_pure]
    rw [run_loadBytes_if]
    by_cases h2 : AccessOk m bs o2 n.toNat 1 false
    · simp only [h2, ite_true, except_bind_ok, except_pure]
      by_cases h3 : bd = bs ∧ n.toNat > 0 ∧ o1 < o2 + n.toNat ∧ o2 < o1 + n.toNat
      · rw [if_pos h3, if_pos h3]
        rfl
      · rw [if_neg h3, if_neg h3]
        simp only [StateT.run_bind]
        rw [run_storeBytes_if, size_bytesAt h2]
        split <;> rfl
    · simp only [h2, ite_false]
      rfl
  · simp only [h1, ite_false]
    rfl

/-- A store of a value with bytes, defined or undefined. -/
theorem run_store_if {α : Type} [CVal α] (M : Mem) (b : Nat) (o : Int) (v : α)
    (hn : CVal.noBytes v = none) :
    (Mem.store (.obj b o) v).run M =
      if AccessOk M b o (CVal.encode v).size (CVal.align α) true then .ok ((), wr M b o (CVal.encode v))
      else .error (.ub (accessMsg M b o (CVal.encode v).size (CVal.align α) true)) := by
  unfold Mem.store
  simp only [hn]
  exact run_storeBytes_if M b o (CVal.encode v) (CVal.align α)

/-- Why `p + i` is undefined, when it is. -/
def addMsg' (m : Mem) (b : Nat) (off : Int) (es : Nat) (i : Int) : String :=
  match (Ptr.add (.obj b off) es i).run m with
  | .error (.ub s) => s
  | _ => ""

instance addOk_decidable (m : Mem) (b : Nat) (off : Int) (es : Nat) (i : Int) :
    Decidable (AddOk m b off es i) := by
  unfold AddOk
  split <;> infer_instance

@[simp] theorem addOk_wr (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (off : Int)
    (es : Nat) (i : Int) : AddOk (wr m b o bs) b' off es i ↔ AddOk m b' off es i := by
  unfold AddOk
  rw [wr_getElem?]
  by_cases hc : 0 ≤ o ∧ b = b'
  · rw [if_pos hc]
    cases m.blocks[b']? with
    | none => simp
    | some blk => simp only [Option.map_some, Loop.size_write]
  · rw [if_neg hc]

/-- `p + i`, defined or undefined. -/
theorem run_add_if (m : Mem) (b : Nat) (off : Int) (es : Nat) (i : Int) :
    (Ptr.add (.obj b off) es i).run m =
      if AddOk m b off es i then .ok (.obj b (off + i * es), m)
      else .error (.ub (addMsg' m b off es i)) := by
  split
  · exact s_add ‹_›
  · rename_i hok
    have : ∃ s, (Ptr.add (.obj b off) es i).run m = .error (.ub s) := by
      unfold AddOk at hok
      unfold Ptr.add Ptr.live
      simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Except.bind]
      cases hb : m.blocks[b]? with
      | none => exact ⟨_, rfl⟩
      | some blk =>
        rw [hb] at hok
        simp only [StateT.pure, pure, Except.pure]
        cases hl : blk.live
        · exact ⟨_, rfl⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, StateT.pure, pure, Except.pure]
          rw [if_pos (by
            by_contra hc
            exact hok ⟨hl, by omega, by omega⟩)]
          exact ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := this
    rw [addMsg', hs]

/-- A pointer `p + i` that is defined: `p` points to an object, and the
result is in the same object, `i` elements on. -/
theorem run_add_ok_obj {p q : Ptr} {es : Nat} {i : Int} {M M' : Mem}
    (h : (Ptr.add p es i).run M = .ok (q, M')) :
    ∃ b off, p = .obj b off ∧ q = .obj b (off + i * es) ∧ AddOk M b off es i := by
  cases p with
  | obj b off =>
    refine ⟨b, off, rfl, ?_⟩
    by_cases hok : AddOk M b off es i
    · rw [s_add hok] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, hok⟩
    · exfalso
      unfold AddOk at hok
      unfold Ptr.add Ptr.live at h
      simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Except.bind] at h
      cases hb : M.blocks[b]? with
      | none => simp [hb] at h; cases h
      | some blk =>
        rw [hb] at hok
        simp only [hb] at h
        cases hl : blk.live
        · simp [hl] at h; cases h
        · simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false] at h
          split at h
          · cases h
          · rename_i heq
            simp only [StateT.pure, pure, Except.pure, Except.ok.injEq] at heq
            subst heq
            simp only at h
            split at h
            · simp [StateT.bind, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
              cases h
            · rename_i hn
              exact hok ⟨hl, by omega, by omega⟩
  | _ =>
    exfalso
    unfold Ptr.add Ptr.live at h
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h

/-- An undefined C step agrees with whatever the Rust side does. -/
theorem agree_ub_iff {α β : Type} (R : α → Mem → β → Prop) (s : String) (r : Aeneas.Std.Result β) :
    Agree R (.error (.ub s)) r ↔ True := by
  simp [Agree, Undefined]

theorem size_bool : CVal.size Bool = 1 := rfl
theorem align_bool : CVal.align Bool = 1 := rfl

/-! ## Reads after writes -/

theorem run_load_wr_same {α : Type} [CVal α] (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (v : α)
    (hacc : AccessOk m b o bs.size (CVal.align α) true) (hsz : bs.size = CVal.size α)
    (hdec : CVal.decode (α := α) bs = .ok v) :
    (Mem.load α (.obj b o)).run (wr m b o bs) = .ok (v, wr m b o bs) := by
  unfold AccessOk at hacc
  split at hacc
  · rename_i blk hb
    obtain ⟨hl, h0, hn, -, hal⟩ := hacc
    have hb' : (wr m b o bs).blocks[b]? = some { blk with data := write blk.data o.toNat bs } := by
      rw [wr_getElem?]; simp [h0, hb]
    apply run_load hb' hl h0 (by simp only [Loop.size_write]; omega) hal
    simp only
    rw [Loop.extract_write_same _ _ _ _ (by omega) (by omega), hdec]
  · exact hacc.elim

theorem run_load_wr_encode {α : Type} [CVal α] (m : Mem) (b : Nat) (o : Int) (v : α)
    (hacc : AccessOk m b o (CVal.encode v).size (CVal.align α) true)
    (hsz : (CVal.encode v).size = CVal.size α) (hdec : CVal.decode (α := α) (CVal.encode v) = .ok v) :
    (Mem.load α (.obj b o)).run (wr m b o (CVal.encode v)) = .ok (v, wr m b o (CVal.encode v)) :=
  run_load_wr_same m b o (CVal.encode v) v hacc hsz hdec

/-! ## Regions and the frame after writes -/

theorem region_wr_apart {m : Mem} {b : Nat} {o : Int} {bs : Array MByte} {p : Ptr}
    {cs : List Aeneas.Std.U8} (h : Region m p cs) (ha : ApartAt p cs.length (.obj b o) bs.size) :
    Region (wr m b o bs) p cs := by
  obtain ⟨b', off, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  simp only [ApartAt] at ha
  by_cases ho : 0 ≤ o
  · by_cases he : b = b'
    · subst he
      refine ⟨b, off, { blk with data := write blk.data o.toNat bs }, rfl, ?_, hl, h0, ?_, ?_⟩
      · rw [wr_getElem?]; simp [ho, hb]
      · simp only [Loop.size_write]; exact hsz
      · intro i hi
        rw [Loop.write_get, if_neg (by omega)]
        exact hd i hi
    · refine ⟨b', off, blk, rfl, ?_, hl, h0, hsz, hd⟩
      rw [wr_getElem?]; simp [he, hb]
  · have : wr m b o bs = m := by simp [wr, ho]
    rw [this]
    exact ⟨b', off, blk, rfl, hb, hl, h0, hsz, hd⟩

/-- No bytes where a region was: the pointer stays in its live block. -/
theorem region_nil_of {m : Mem} {p : Ptr} {cs : List Aeneas.Std.U8} (h : Region m p cs) :
    Region m p [] := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, -⟩ := h
  exact ⟨b, off, blk, rfl, hb, hl, h0, by simp only [List.length_nil] at hsz ⊢; omega,
    fun i hi => absurd hi (by simp)⟩

/-- No bytes stay no bytes through any write: a write changes no block's
size or liveness. -/
theorem region_nil_wr {m : Mem} {b : Nat} {o : Int} {bs : Array MByte} {p : Ptr}
    (h : Region m p []) : Region (wr m b o bs) p [] := by
  obtain ⟨b', off, blk, rfl, hb, hl, h0, hsz, -⟩ := h
  have hd : ∀ i (h : i < ([] : List Aeneas.Std.U8).length), False := fun i hi => absurd hi (by simp)
  by_cases ho : 0 ≤ o
  · by_cases he : b = b'
    · subst he
      refine ⟨b, off, { blk with data := write blk.data o.toNat bs }, rfl, ?_, hl, h0, ?_,
        fun i hi => (hd i hi).elim⟩
      · rw [wr_getElem?]; simp [ho, hb]
      · simp only [Loop.size_write]; exact hsz
    · refine ⟨b', off, blk, rfl, ?_, hl, h0, hsz, fun i hi => (hd i hi).elim⟩
      rw [wr_getElem?]; simp [he, hb]
  · have : wr m b o bs = m := by simp [wr, ho]
    rw [this]
    exact ⟨b', off, blk, rfl, hb, hl, h0, hsz, fun i hi => (hd i hi).elim⟩

/-- A write inside one of the regions `rs` keeps `UnchangedIn`. -/
theorem unchangedIn_wr {m M : Mem} {rs : List (Ptr × Nat)} {b : Nat} {o : Int} {bs : Array MByte}
    (h : UnchangedIn m M rs) {o0 : Int} {n : Nat} (hr : (Ptr.obj b o0, n) ∈ rs) (h0 : o0 ≤ o)
    (h1 : o + bs.size ≤ o0 + n) : UnchangedIn m (wr M b o bs) rs := by
  by_cases ho : 0 ≤ o
  · obtain ⟨hs, hk, hd⟩ := h
    refine ⟨by simpa using hs, fun i hi => ?_, fun i hi hi' => ?_⟩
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
      have := hd i hi hi'
      have hg := wr_getElem? M b o bs i
      rw [Array.getElem?_eq_getElem (by simpa using hi), Array.getElem?_eq_getElem hi] at hg
      split at hg
      · simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg]; exact this
      · simp only [Option.some.injEq] at hg
        rw [hg]; exact this
  · have : wr M b o bs = M := by simp [wr, ho]
    rw [this]; exact h


/-- One of the regions `rs` holds the `n` bytes at byte `o` of block `b`. -/
def Covers : List (Ptr × Nat) → Nat → Int → Nat → Prop
  | [], _, _, _ => False
  | (p, k) :: rs, b, o, n =>
    (match p with
     | .obj b' o' => b' = b ∧ o' ≤ o ∧ o + n ≤ o' + k
     | _ => False) ∨ Covers rs b o n

theorem covers_mem {rs : List (Ptr × Nat)} {b : Nat} {o : Int} {n : Nat} (hc : Covers rs b o n) :
    ∃ o0 k, (Ptr.obj b o0, k) ∈ rs ∧ o0 ≤ o ∧ o + n ≤ o0 + k := by
  induction rs with
  | nil => exact hc.elim
  | cons r rs ih =>
    obtain ⟨p, k⟩ := r
    rcases hc with hc | hc
    · cases p with
      | obj b' o' =>
        obtain ⟨h1, h0, h2⟩ := hc
        subst h1
        exact ⟨o', k, List.mem_cons_self, h0, h2⟩
      | _ => exact hc.elim
    · obtain ⟨o0, k', hr, h0, h1⟩ := ih hc
      exact ⟨o0, k', List.mem_cons_of_mem _ hr, h0, h1⟩

/-- `unchangedIn_wr`, with the region found by `Covers`, which a concrete
list of regions unfolds to arithmetic. -/
theorem unchangedIn_wr_of {m M : Mem} {rs : List (Ptr × Nat)} {b : Nat} {o : Int} {bs : Array MByte}
    (h : UnchangedIn m M rs) (hc : Covers rs b o bs.size) : UnchangedIn m (wr M b o bs) rs := by
  obtain ⟨o0, k, hr, h0, h1⟩ := covers_mem hc
  exact unchangedIn_wr h hr h0 h1


/-! ## Buffers: what a write of bytes leaves in a region -/

/-- The bytes a region holds, as a read of them gives them. -/
theorem bytesAt_region {m : Mem} {b : Nat} {o0 : Int} {cs : List Aeneas.Std.U8}
    (h : Region m (.obj b o0) cs) (k n : Nat) (h1 : k + n ≤ cs.length) :
    bytesAt m b (o0 + k) n = ((cs.slice k (k + n)).map byte).toArray := by
  obtain ⟨b', off, blk, hp, hb, hl, hoff, hsz, hd⟩ := h
  cases hp
  apply Array.ext_getElem?
  intro i
  simp only [bytesAt, blockOf_eq hb, Array.getElem?_extract, List.getElem?_toArray,
    List.getElem?_map]
  by_cases hi : i < n
  · have hj : k + i < cs.length := by omega
    have := hd (k + i) hj
    rw [if_pos (by omega), show (o0 + k).toNat + i = o0.toNat + (k + i) by omega, this]
    simp only [List.slice, List.getElem?_take, List.getElem?_drop]
    rw [if_pos (by omega), List.getElem?_eq_getElem hj]
    rfl
  · rw [if_neg (by omega)]
    simp only [List.slice, List.getElem?_take]
    rw [if_neg (by omega)]
    rfl

/-- A write of the bytes of `ds` inside a region leaves there the region's
bytes with `ds` in place from the `k`-th on, as `List.setSlice!` gives
them: what the port's `copy_from_slice` into a subslice leaves. -/
theorem region_wr_in {m : Mem} {b : Nat} {o0 o : Int} {cs ds : List Aeneas.Std.U8} (k : Nat)
    (h : Region m (.obj b o0) cs) (ho : o = o0 + k) (h1 : k + ds.length ≤ cs.length) :
    Region (wr m b o (ds.map byte).toArray) (.obj b o0) (cs.setSlice! k ds) := by
  obtain ⟨b', off, blk, hp, hb, hl, hoff, hsz, hd⟩ := h
  cases hp
  have hz : 0 ≤ o := by omega
  refine ⟨b, o0, { blk with data := write blk.data o.toNat (ds.map byte).toArray }, rfl, ?_, hl,
    hoff, ?_, ?_⟩
  · rw [wr_getElem?]; simp [hz, hb]
  · simp only [Loop.size_write, List.length_setSlice!]; exact hsz
  · intro i hi
    simp only [List.length_setSlice!] at hi
    rw [Loop.write_get]
    by_cases hin : k ≤ i ∧ i < k + ds.length
    · rw [if_pos (by simp only [List.size_toArray, List.length_map]; omega)]
      have hidx : o0.toNat + i - o.toNat = i - k := by omega
      have hj : i - k < ds.length := by omega
      rw [List.getElem_setSlice!_middle cs ds _ _ ⟨hin.1, hj, hi⟩]
      simp only [hidx, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some]
    · rw [if_neg (by simp only [List.size_toArray, List.length_map]; omega)]
      rw [hd i hi]
      congr 2
      by_cases hlt : i < k
      · rw [List.getElem_setSlice!_prefix cs ds _ _ ⟨hlt, hi⟩]
      · rw [List.getElem_setSlice!_suffix cs ds _ _ ⟨by omega, hi⟩]

/-- A write outside a block leaves what is read there. -/
theorem bytesAt_wr_apart (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (o' : Int)
    (n : Nat) (h : b ≠ b') : bytesAt (wr m b o bs) b' o' n = bytesAt m b' o' n := by
  simp only [bytesAt, blockOf, wr_getElem?, h, and_false, ite_false]

/-- A write beside `n` bytes leaves them: in another block, or apart in
the same one. -/
theorem bytesAt_wr_beside (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) (o' : Int)
    (n : Nat) (h0' : 0 ≤ o') (hp : ApartAt (.obj b' o') n (.obj b o) bs.size) :
    bytesAt (wr m b o bs) b' o' n = bytesAt m b' o' n := by
  by_cases hb : b = b'
  · subst hb
    by_cases h0 : 0 ≤ o
    · simp only [ApartAt] at hp
      simp only [bytesAt, blockOf, wr_getElem?, h0, true_and, ite_true]
      cases hm : m.blocks[b]? with
      | none => simp
      | some blk =>
        simp only [Option.map_some, Option.getD_some]
        exact Loop.extract_write_other _ _ _ _ _ (by omega)
    · simp [wr, h0]
  · exact bytesAt_wr_apart m b o bs b' o' n hb

end Equiv
