import Equiv.FuelMono
import Equiv.Contracts
import Equiv.RingSteps
import Equiv.TaBuf

/-!
# The parent of each allocation a C function makes

`TaGrown` (`Equiv/TaBuf.lean`), what a theorem says of the memory after a
talloc buffer grew, does not name the parent of a new allocation. A
function that grows a buffer of its own and returns it needs the parent:
its caller is told that every allocation it made is under `talloc_ctx`
(`Grown`).

The parent is a fact about the C function alone. `KeepsKin par k f` says
it for the run of `f`: where every live talloc allocation from block `k`
on has the parent `par`, so it has after `f`. `k` is the first block after
the caller's memory and the caller's locals. A move of an allocation
(`ta_realloc_size`) gives the new block the parent of the old one, so the
fact also asks that no block before `k` ended: then the block that moved
was one from `k` on (`KinStep`). The same run gives no allocation a
destructor: a moved one keeps its own, and a new one has none (`NoDtorFrom`).

Each step of a C function keeps the fact, so `kin_run` proves it from the
function's body, as `fuel_mono` proves `FuelMono`: the runtime's
operations have a rule each, and a call of an emitted function is
unfolded.
-/

namespace Equiv
open Achates

/-! ## What one step does -/

/-- The block `i` is live. -/
def LiveAt (M : Mem) (i : Nat) : Prop := ∃ blk, M.blocks[i]? = some blk ∧ blk.live = true

/-- Every live talloc allocation from block `k` on has the parent `par`. -/
def AllKin (par : Option Nat) (k : Nat) (M : Mem) : Prop :=
  ∀ i blk, k ≤ i → M.blocks[i]? = some blk → blk.live = true → blk.kind = .talloc →
    blk.parent = par

/-- No live block from `k` on has a destructor. -/
def NoDtorFrom (k : Nat) (M : Mem) : Prop :=
  ∀ i blk, k ≤ i → M.blocks[i]? = some blk → blk.live = true → blk.dtor = none

/-- What a run from `M` to `M'` does to the blocks: none goes, none that
ended is live again, and `AllKin` holds after if it held before, where no
block before `k` ended. So does `NoDtorFrom`: a function that sets a destructor
has no rule. -/
structure KinStep (par : Option Nat) (k : Nat) (M M' : Mem) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  dead : ∀ i, i < M.blocks.size → LiveAt M' i → LiveAt M i
  kin : (∀ i, i < k → LiveAt M i → LiveAt M' i) → AllKin par k M → AllKin par k M'
  plain : (∀ i, i < k → LiveAt M i → LiveAt M' i) → NoDtorFrom k M → NoDtorFrom k M'

section
variable {par : Option Nat} {k : Nat} {M M' : Mem}

theorem KinStep.refl (par : Option Nat) (k : Nat) (M : Mem) : KinStep par k M M :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ h => h, fun _ h => h⟩

theorem KinStep.trans {M1 M2 : Mem} (hk : k ≤ M.blocks.size) (h1 : KinStep par k M M1)
    (h2 : KinStep par k M1 M2) : KinStep par k M M2 := by
  have hs := h1.size
  refine ⟨Nat.le_trans hs h2.size, fun i hi h => h1.dead i hi (h2.dead i (by omega) h),
    fun hl ha => ?_, fun hl ha => ?_⟩
  · refine h2.kin (fun i hi h => hl i hi (h1.dead i (by omega) h)) (h1.kin (fun i hi h => ?_) ha)
    exact h2.dead i (by omega) (hl i hi h)
  · refine h2.plain (fun i hi h => hl i hi (h1.dead i (by omega) h))
      (h1.plain (fun i hi h => ?_) ha)
    exact h2.dead i (by omega) (hl i hi h)

/-- A block changed in place that keeps its kind, its parent and its
destructor, and is not live where it was not. -/
theorem KinStep.modify {b : Nat} {f : Block → Block} (h : M'.blocks = M.blocks.modify b f)
    (hf : ∀ blk, (f blk).kind = blk.kind ∧ (f blk).parent = blk.parent ∧
      ((f blk).live = true → blk.live = true) ∧ (f blk).dtor = blk.dtor) : KinStep par k M M' := by
  have hg : ∀ (i : Nat) (blk' : Block), M'.blocks[i]? = some blk' →
      ∃ blk : Block, M.blocks[i]? = some blk ∧
      blk'.kind = blk.kind ∧ blk'.parent = blk.parent ∧
      (blk'.live = true → blk.live = true) ∧ blk'.dtor = blk.dtor := by
    intro i blk' hi
    rw [h, Array.getElem?_modify] at hi
    split at hi
    · cases hM : M.blocks[i]? with
      | none => simp [hM] at hi
      | some blk =>
        obtain rfl : f blk = blk' := by simpa [hM] using hi
        exact ⟨blk, rfl, hf blk⟩
    · exact ⟨blk', hi, rfl, rfl, fun h => h, rfl⟩
  refine ⟨by rw [h, Array.size_modify], fun i _ hl => ?_, fun _ ha i blk' hi hb hl hk => ?_,
    fun _ ha i blk' hi hb hl => ?_⟩
  · obtain ⟨blk', hi, hl⟩ := hl
    obtain ⟨blk, hb, -, -, h3, -⟩ := hg i blk' hi
    exact ⟨blk, hb, h3 hl⟩
  · obtain ⟨blk, hb', h1, h2, h3, -⟩ := hg i blk' hb
    rw [h2]
    exact ha i blk hi hb' (h3 hl) (h1 ▸ hk)
  · obtain ⟨blk, hb', -, -, h3, h4⟩ := hg i blk' hb
    rw [h4]
    exact ha i blk hi hb' (h3 hl)

/-- A new block, which is no talloc allocation or has the parent `par`, and
has no destructor. -/
theorem KinStep.push {x : Block} (h : M'.blocks = M.blocks.push x)
    (hx : x.kind = .talloc → x.parent = par) (hd : x.dtor = none) : KinStep par k M M' := by
  refine ⟨by rw [h, Array.size_push]; omega, fun i hi hl => ?_, fun _ ha i blk hi hb hl hk => ?_,
    fun _ ha i blk hi hb hl => ?_⟩
  · obtain ⟨blk, hb, hl⟩ := hl
    rw [h, Array.getElem?_push, ite_eq_right (by omega)] at hb
    exact ⟨blk, hb, hl⟩
  · rw [h, Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact hx hk
    · exact ha i blk hi hb hl hk
  · rw [h, Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact hd
    · exact ha i blk hi hb hl

/-- A callee that leaves its caller's memory as it is. -/
theorem KinStep.unchanged (hU : Unchanged M M') : KinStep par k M M' := by
  obtain ⟨h1, h2, h3⟩ := hU
  refine ⟨h1, fun i hi hl => ?_, fun _ ha i blk hi hb hl hk => ?_, fun _ ha i blk hi hb hl => ?_⟩
  · obtain ⟨blk, hb, hl⟩ := hl
    rw [h2 i hi] at hb
    exact ⟨blk, by rw [Array.getElem?_eq_getElem hi]; exact hb, hl⟩
  · by_cases hlt : i < M.blocks.size
    · rw [h2 i hlt] at hb
      exact ha i blk hi (by rw [Array.getElem?_eq_getElem hlt]; exact hb) hl hk
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [h3 i hlt' (by omega)] at hl
      cases hl
  · by_cases hlt : i < M.blocks.size
    · rw [h2 i hlt] at hb
      exact ha i blk hi (by rw [Array.getElem?_eq_getElem hlt]; exact hb) hl
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [h3 i hlt' (by omega)] at hl
      cases hl

/-- An allocation moved to a new block, its children with it. -/
theorem KinStep.regrown {b : Nat} {old : Block} (hpar : ∀ c, par = some c → c < k)
    (hb : M.blocks[b]? = some old) (hl : old.live = true) (hk : old.kind = .talloc) (n : Nat) :
    KinStep par k M { M with blocks := regrown M.blocks b old n } := by
  have hbl := (Array.getElem?_eq_some_iff.mp hb).1
  -- A live block after the move is not the one that moved, and was live.
  have hg : ∀ i blk, i < M.blocks.size → (Equiv.regrown M.blocks b old n)[i]? = some blk →
      blk.live = true → i ≠ b ∧ ∃ blk0, M.blocks[i]? = some blk0 ∧
        blk = reparent b M.blocks.size blk0 := by
    intro i blk hi hb' hl'
    rw [regrown_getElem?, ite_eq_right (by omega)] at hb'
    have hM : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi
    rw [hM] at hb' ⊢
    split at hb'
    · obtain rfl := Option.some.inj hb'
      cases hl'
    · rename_i hne
      exact ⟨fun h => hne h.symm, _, rfl, (Option.some.inj hb').symm⟩
  refine ⟨by simp only [regrown_size]; omega, fun i hi h => ?_,
    fun hlive ha i blk hi hb' hl' hk' => ?_, fun hlive ha i blk hi hb' hl' => ?_⟩
  · obtain ⟨blk, hb', hl'⟩ := h
    obtain ⟨-, blk0, h0, rfl⟩ := hg i blk hi hb' hl'
    exact ⟨blk0, h0, by rwa [reparent_live] at hl'⟩
  · have hbk : k ≤ b := by
      by_contra hlt
      obtain ⟨blk', hb2, hl2⟩ := hlive b (by omega) ⟨old, hb, hl⟩
      exact (hg b blk' hbl hb2 hl2).1 rfl
    have hsame : ∀ blk0 : Block, blk0.parent = par →
        (reparent b M.blocks.size blk0).parent = par := by
      intro blk0 h0
      unfold reparent
      rw [ite_eq_right ?_]
      · exact h0
      · rw [h0]
        intro he
        rw [Bool.and_eq_true, beq_iff_eq] at he
        have := hpar b he.2
        omega
    by_cases hlt : i < M.blocks.size
    · obtain ⟨-, blk0, h0, rfl⟩ := hg i blk hlt hb' hl'
      rw [reparent_live] at hl'
      rw [reparent_kind] at hk'
      exact hsame blk0 (ha i blk0 hi h0 hl' hk')
    · have hb2 : (Equiv.regrown M.blocks b old n)[i]? = some blk := hb'
      have hi' := (Array.getElem?_eq_some_iff.mp hb2).1
      rw [regrown_size] at hi'
      rw [regrown_getElem?, ite_eq_left (by omega)] at hb2
      obtain rfl := Option.some.inj hb2
      exact hsame _ (ha b old hbk hb hl hk)
  · have hbk : k ≤ b := by
      by_contra hlt
      obtain ⟨blk', hb2, hl2⟩ := hlive b (by omega) ⟨old, hb, hl⟩
      exact (hg b blk' hbl hb2 hl2).1 rfl
    by_cases hlt : i < M.blocks.size
    · obtain ⟨-, blk0, h0, rfl⟩ := hg i blk hlt hb' hl'
      rw [reparent_live] at hl'
      rw [reparent_dtor]
      exact ha i blk0 hi h0 hl'
    · have hb2 : (Equiv.regrown M.blocks b old n)[i]? = some blk := hb'
      have hi' := (Array.getElem?_eq_some_iff.mp hb2).1
      rw [regrown_size] at hi'
      rw [regrown_getElem?, ite_eq_left (by omega)] at hb2
      obtain rfl := Option.some.inj hb2
      rw [reparent_dtor]
      exact ha b old hbk hb hl

end

/-! ## What a computation does -/

/-- Every run of `f` that returns does what `KinStep` says, from a memory
with `k` blocks at least, where `par`'s block is one before `k`. -/
structure KeepsKin {α : Type} (par : Option Nat) (k : Nat) (f : M α) : Prop where
  out : (∀ b, par = some b → b < k) → ∀ M a M', k ≤ M.blocks.size →
    f.run M = .ok (a, M') → KinStep par k M M'

/-- `f` writes nothing. -/
def Reads {α : Type} (f : M α) : Prop := ∀ M a M', f.run M = .ok (a, M') → M' = M

section
variable {α β : Type} {par : Option Nat} {k : Nat}

theorem Reads.keeps {f : M α} (h : Reads f) : KeepsKin par k f :=
  ⟨fun _ M a M' _ hr => by rw [h M a M' hr]; exact KinStep.refl _ _ _⟩

theorem KeepsKin.pure (a : α) : KeepsKin par k (Pure.pure a : M α) :=
  Reads.keeps fun _ _ _ h => by cases h; rfl

theorem KeepsKin.bind {f : M α} {g : α → M β} (hf : KeepsKin par k f)
    (hg : ∀ a, KeepsKin par k (g a)) : KeepsKin par k (f >>= g) := by
  refine ⟨fun hp M b M2 hM h => ?_⟩
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    have h1 := hf.out hp M a M1 hM hfm
    exact h1.trans hM ((hg a).out hp M1 b M2 (Nat.le_trans hM h1.size) h)

/-- A computation that never returns. -/
theorem KeepsKin.never {f : M α} (h : ∀ M x, f.run M ≠ .ok x) : KeepsKin par k f :=
  ⟨fun _ M a M' _ hr => absurd hr (h M (a, M'))⟩

theorem never_bind {f : M α} {g : α → M β} (hg : ∀ a M x, (g a).run M ≠ .ok x) :
    ∀ M x, (f >>= g).run M ≠ .ok x := by
  intro M x h
  simp only [StateT.run_bind] at h
  cases hf : f.run M with
  | error e => rw [hf] at h; cases h
  | ok p => rw [hf] at h; exact hg p.1 p.2 x h

theorem KeepsKin.throw (e : Err) : KeepsKin par k (MonadExcept.throw e : M α) :=
  KeepsKin.never fun _ _ h => by cases h

theorem KeepsKin.ub (s : String) : KeepsKin par k (Achates.ub s : M α) :=
  KeepsKin.never fun _ _ h => by cases h

theorem KeepsKin.unsupported (s : String) : KeepsKin par k (Achates.unsupported s : M α) :=
  KeepsKin.never fun _ _ h => by cases h

theorem KeepsKin.abort : KeepsKin par k Libc.abort :=
  KeepsKin.never fun _ _ h => by cases h

theorem KeepsKin.assert_fail (e f : Ptr) (l : U32) (g : Ptr) :
    KeepsKin par k (Libc.«__assert_fail» e f l g) :=
  KeepsKin.never (never_bind fun _ => never_bind fun _ => never_bind fun _ _ _ h => by cases h)

theorem KeepsKin.lift (e : Except Err α) : KeepsKin par k (liftM e : M α) :=
  Reads.keeps fun _ _ _ h => by
    cases e with
    | error _ => cases h
    | ok a => cases h; rfl

theorem KeepsKin.get : KeepsKin par k (MonadState.get : M Mem) :=
  Reads.keeps fun _ _ _ h => by cases h; rfl

theorem KeepsKin.ite {p : Prop} [Decidable p] {f g : M α} (hf : KeepsKin par k f)
    (hg : KeepsKin par k g) : KeepsKin par k (if p then f else g) := by
  split
  · exact hf
  · exact hg

theorem KeepsKin.loop {body : β → M (ForInStep β)} (h : ∀ b, KeepsKin par k (body b)) :
    ∀ n b, KeepsKin par k (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ => KeepsKin.never fun _ _ hr => by cases hr
  | succ n ih =>
    intro b
    refine KeepsKin.bind (h b) fun x => ?_
    cases x with
    | done b => exact KeepsKin.pure b
    | yield b => exact ih b

theorem KeepsKin.forIn_fuel {n : Nat} {init : β} {f : Unit → β → M (ForInStep β)}
    (h : ∀ u b, KeepsKin par k (f u b)) : KeepsKin par k (forIn (Fuel.mk n) init f) :=
  KeepsKin.loop (h ()) n init

theorem KeepsKin.forIn_once {init : β} {f : Unit → β → M (ForInStep β)}
    (h : ∀ u b, KeepsKin par k (f u b)) : KeepsKin par k (forIn Once.mk init f) := by
  show KeepsKin par k (f () init >>= fun s => match s with
    | .done b => Pure.pure b
    | .yield b => Pure.pure b)
  refine KeepsKin.bind (h () init) fun s => ?_
  cases s <;> exact KeepsKin.pure _

/-! ## The runtime's operations -/

theorem reads_loadBytes (p : Ptr) (n al : Nat) : Reads (Mem.loadBytes p n al) := by
  intro M a M' h
  unfold Mem.loadBytes at h
  simp only [StateT.run_bind] at h
  cases ha : (Mem.access p n al false).run M with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨x, M1⟩ := x
    rw [ha] at h
    obtain ⟨rfl, b, off, rfl, rfl⟩ := access_ok ha
    simp only [except_bind_ok, StateT.run_bind, StateT.run_get, except_pure] at h
    split at h
    · cases h; rfl
    · cases h

theorem KeepsKin.loadBytes (p : Ptr) (n al : Nat) : KeepsKin par k (Mem.loadBytes p n al) :=
  (reads_loadBytes p n al).keeps

theorem KeepsKin.load [CVal α] (p : Ptr) : KeepsKin par k (Mem.load α p) :=
  KeepsKin.bind (KeepsKin.loadBytes _ _ _) fun _ => KeepsKin.lift _

theorem KeepsKin.loadAgg (p : Ptr) (n al : Nat) : KeepsKin par k (Mem.loadAgg p n al) :=
  KeepsKin.bind (KeepsKin.loadBytes _ _ _) fun _ => KeepsKin.pure _

theorem KeepsKin.storeBytes (p : Ptr) (bs : Array MByte) (al : Nat) :
    KeepsKin par k (Mem.storeBytes p bs al) := by
  refine ⟨fun _ M u M' _ h => ?_⟩
  cases p with
  | obj b off => exact KinStep.modify (storeBytes_ok h) fun _ => ⟨rfl, rfl, fun h => h, rfl⟩
  | _ =>
    unfold Mem.storeBytes at h
    simp only [StateT.run_bind] at h
    cases ha : (Mem.access _ bs.size al true).run M with
    | error e => rw [ha] at h; cases h
    | ok x =>
      obtain ⟨_, b, off, hpb, _⟩ := access_ok ha
      cases hpb

theorem KeepsKin.store [CVal α] (p : Ptr) (v : α) : KeepsKin par k (Mem.store p v) :=
  ⟨fun hp M u M' hM h => (KeepsKin.storeBytes p _ _).out hp M u M' hM (store_ok h)⟩

theorem KeepsKin.storeAgg (p : Ptr) (a : Agg) (al : Nat) : KeepsKin par k (Mem.storeAgg p a al) :=
  KeepsKin.storeBytes _ _ _

theorem KeepsKin.zero (p : Ptr) (n : Nat) : KeepsKin par k (Mem.zero p n) :=
  KeepsKin.storeBytes _ _ _

theorem KeepsKin.undefine (p : Ptr) (n : Nat) : KeepsKin par k (Mem.undefine p n) :=
  KeepsKin.storeBytes _ _ _

theorem KeepsKin.alloca (n al : Nat) : KeepsKin par k (Mem.alloca n al) :=
  ⟨fun _ _ _ _ _ h => KinStep.push (alloc_ok h).2 (fun h => by cases h) rfl⟩

theorem KeepsKin.popFrame (ps : List Ptr) : KeepsKin par k (Mem.popFrame ps) := by
  refine ⟨fun _ M u M' hM h => ?_⟩
  rw [s_popFrame] at h
  cases h
  induction ps generalizing M with
  | nil => exact KinStep.refl _ _ _
  | cons p ps ih =>
    rw [List.foldl_cons]
    cases p with
    | obj b off =>
      have h1 : KinStep par k M { M with blocks := M.blocks.modify b kill } :=
        KinStep.modify rfl fun _ => ⟨rfl, rfl, (fun h => by cases h), rfl⟩
      exact h1.trans hM (ih { M with blocks := M.blocks.modify b kill } (Nat.le_trans hM h1.size))
    | _ => exact ih M hM

theorem KeepsKin.live (p : Ptr) : KeepsKin par k (Ptr.live p) :=
  Reads.keeps fun M a M' h => by
    cases p with
    | obj b off => exact (live_ok h).1
    | _ => cases h; rfl

theorem KeepsKin.block (what : String) (p : Ptr) : KeepsKin par k (Talloc.block what p) := by
  refine Reads.keeps fun M a M' h => ?_
  by_cases hp : TallocParent M p
  · rw [run_block hp] at h
    cases h; rfl
  · obtain ⟨s, hs⟩ := run_block_ub hp what
    rw [hs] at h
    cases h

theorem KeepsKin.discard {f : M α} (h : KeepsKin par k f) :
    KeepsKin par k (Functor.discard f) := by
  refine ⟨fun hp M u M' hM hr => ?_⟩
  cases hf : f.run M with
  | error e =>
    have := run_discard_error hf
    rw [this] at hr
    cases hr
  | ok p =>
    have := run_discard hf
    rw [this] at hr
    cases hr
    exact h.out hp M _ _ hM hf

end

/-! ## The tactic -/

open Lean Elab Tactic Meta

/-- The operations with a rule of their own, by the head of the
computation. The rule of a call that is not here is its body. -/
def kinRules : List (Name × Name) := [
  (``Pure.pure, `Equiv.KeepsKin.pure), (``Bind.bind, `Equiv.KeepsKin.bind),
  (``liftM, `Equiv.KeepsKin.lift), (``MonadExcept.throw, `Equiv.KeepsKin.throw),
  (``MonadState.get, `Equiv.KeepsKin.get), (``ite, `Equiv.KeepsKin.ite),
  (``Functor.discard, `Equiv.KeepsKin.discard),
  (``Achates.ub, `Equiv.KeepsKin.ub), (``Achates.unsupported, `Equiv.KeepsKin.unsupported),
  (``Achates.Libc.abort, `Equiv.KeepsKin.abort),
  (``Achates.Libc.«__assert_fail», `Equiv.KeepsKin.assert_fail),
  (``Achates.Mem.loadBytes, `Equiv.KeepsKin.loadBytes),
  (``Achates.Mem.load, `Equiv.KeepsKin.load), (``Achates.Mem.loadAgg, `Equiv.KeepsKin.loadAgg),
  (``Achates.Mem.storeBytes, `Equiv.KeepsKin.storeBytes),
  (``Achates.Mem.store, `Equiv.KeepsKin.store),
  (``Achates.Mem.storeAgg, `Equiv.KeepsKin.storeAgg), (``Achates.Mem.zero, `Equiv.KeepsKin.zero),
  (``Achates.Mem.undefine, `Equiv.KeepsKin.undefine),
  (``Achates.Mem.alloca, `Equiv.KeepsKin.alloca),
  (``Achates.Mem.popFrame, `Equiv.KeepsKin.popFrame), (``Achates.Ptr.live, `Equiv.KeepsKin.live),
  (``Achates.Talloc.block, `Equiv.KeepsKin.block),
  -- These read strings and buffers (`Equiv/RunEnds.lean`).
  (``Achates.Libc.strlen, `Equiv.KeepsKin.strlen), (``Achates.Libc.strchr, `Equiv.KeepsKin.strchr),
  (``Achates.Libc.memcmp, `Equiv.KeepsKin.memcmp),
  (``Achates.Talloc.ta_alloc_size, `Equiv.KeepsKin.ta_alloc_size),
  (``Achates.Talloc.ta_realloc_size, `Equiv.KeepsKin.ta_realloc_size),
  -- `Equiv/KinVa.lean`, which a script with a variadic call imports.
  (``modify, `Equiv.KeepsKin.beside), (``Achates.VaList.enter, `Equiv.KeepsKin.vaEnter),
  (``Achates.VaList.leave, `Equiv.KeepsKin.vaLeave),
  (``Achates.VaList.call, `Equiv.KeepsKin.vaCall),
  (``Achates.VaList.checkEnded, `Equiv.KeepsKin.vaCheckEnded),
  (``Achates.VaList.start, `Equiv.KeepsKin.vaStart),
  (``Achates.VaList.copy, `Equiv.KeepsKin.vaCopy),
  (``Achates.VaList.end, `Equiv.KeepsKin.vaEnd),
  (``Achates.VaList.passing, `Equiv.KeepsKin.vaPassing),
  -- `Equiv/KinCopy.lean`, which a script with a copy of a string imports.
  (``Achates.Libc.cstr, `Equiv.KeepsKin.cstr), (``Achates.Libc.bytesAt, `Equiv.KeepsKin.bytesAt),
  (``Achates.Talloc.ta_xstrndup, `Equiv.KeepsKin.ta_xstrndup)]

/-- `f s ..` for the projection `f` of an instance written out as `s`: the
function that `s` holds. -/
def heldFn? (e : Expr) : MetaM (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? f | return none
  let args := e.getAppArgs
  let some s := args[info.numParams]? | return none
  let s := s.consumeMData
  let some c := s.getAppFn.constName? | return none
  unless (← getEnv).isConstructor c do return none
  let some v := s.getAppArgs[info.numParams + info.i]? | return none
  return some (mkAppN v (args.extract (info.numParams + 1) args.size)).headBeta

/-- Proves `KeepsKin par k f` by the steps of `f`: a rule for the operation
at its head (`kinRules`), a branch, a loop, a hypothesis about a function
from outside the selection (`Ext.f.call`), what an instance of one holds, or
the body of a function. Another predicate of a computation, with as many
arguments as `arity`, the computation the last, may have such rules
(`Equiv/KinParents.lean`). -/
partial def kinRun (pred : Name := ``Equiv.KeepsKin) (arity : Nat := 4)
    (rules : List (Name × Name) := kinRules) : TacticM Unit := withMainContext do
  let again := kinRun pred arity rules
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let t := if t.isForall then t else t.headBeta
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    again
    return
  unless t.isAppOfArity pred arity do
    -- What a rule asks beside its steps: that the parent is the one meant.
    evalTactic (← `(tactic| first | rfl | assumption))
    return
  let f := t.getArg! (arity - 1)
  let f' := Equiv.fuelZeta f
  let set (e : Expr) : TacticM MVarId := do
    let g ← getMainGoal
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! (arity - 1) e))
    replaceMainGoal [g']
    return g'
  if f' != f then
    let _ ← set f'
    again
    return
  let split : TacticM Unit := focus do
    evalTactic (← `(tactic| split))
    allGoals again
  if f.isAppOf ``dite || (← isMatcherApp f) then split; return
  if f.isAppOf ``ForIn.forIn then
    focus do
      evalTactic (← `(tactic| first
        | refine $(mkIdent (pred ++ `forIn_fuel)):ident (fun _ _ => ?_)
        | refine $(mkIdent (pred ++ `forIn_once)):ident (fun _ _ => ?_)))
      allGoals again
    return
  let some op := f.getAppFn.constName? | throwError "kin_run: no step for{indentExpr f}"
  if let some (_, rule) := rules.find? (·.1 == op) then
    let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
    replaceMainGoal gs
    allGoals again
    return
  if (← getEnv).isProjectionFn op then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).getForallBody.isAppOf pred then
        let s ← saveState
        try
          replaceMainGoal (← g.apply d.toExpr)
          if (← getGoals).isEmpty then return
        catch _ => pure ()
        s.restore
    -- The function that an instance written out holds.
    if let some f' ← heldFn? f then
      let _ ← set f'
      again
      return
    throwError "kin_run: no hypothesis about{indentExpr f}"
  let some f' ← delta? f | throwError "kin_run: {op} has no body"
  let _ ← set f'.headBeta
  again

/-- `KeepsKin` of a C function given its arguments. -/
elab "kin_run" : tactic => focus kinRun

end Equiv

/-! ## Moves and new allocations -/

namespace Equiv
open Achates

section
variable {par : Option Nat} {k : Nat}

theorem KeepsKin.ta_free (p : Ptr) : KeepsKin par k (Talloc.ta_free p) := by
  kin_run

theorem KeepsKin.ta_alloc_size {ctx : Ptr} {size : U64} (hc : parentOf ctx = par) :
    KeepsKin par k (Talloc.ta_alloc_size ctx size) := by
  refine ⟨fun _ M p M' _ h => ?_⟩
  by_cases hp : TallocParent M ctx
  · by_cases hs : size.toNat < Mem.allocLimit
    · rw [run_ta_alloc_size hp size hs] at h
      cases h
      exact KinStep.push rfl (fun _ => hc) rfl
    · unfold Talloc.ta_alloc_size at h
      simp only [StateT.run_bind, run_discard (run_block hp _), except_bind_ok] at h
      unfold Mem.alloc at h
      rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
      cases h
  · obtain ⟨s, hs⟩ := run_ta_alloc_size_ub hp size
    rw [hs] at h
    cases h

/-- `talloc_realloc_size` under `ctx`: the allocation keeps its parent as it
moves, and a new one is under `ctx`. -/
theorem KeepsKin.ta_realloc_size {ctx p : Ptr} {size : U64} (hc : parentOf ctx = par) :
    KeepsKin par k (Talloc.ta_realloc_size ctx p size) := by
  refine ⟨fun hpar M q M' hM h => ?_⟩
  by_cases hs : size.toNat < Mem.allocLimit
  case neg =>
    unfold Talloc.ta_realloc_size at h
    rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
    cases h
  by_cases h0 : size.toNat = 0
  · unfold Talloc.ta_realloc_size at h
    rw [ite_eq_right (by omega), ite_eq_left h0] at h
    exact (KeepsKin.bind (KeepsKin.ta_free p) fun _ => KeepsKin.pure _).out hpar M q M' hM h
  by_cases hp : TallocParent M p
  case neg =>
    obtain ⟨s, hs'⟩ := run_block_ub hp "ta_realloc_size"
    unfold Talloc.ta_realloc_size at h
    rw [ite_eq_right (by omega), ite_eq_right h0] at h
    simp only [StateT.run_bind, hs', except_bind_error] at h
    cases h
  rcases hp with rfl | ⟨b, old, rfl, hb, hl, hk⟩
  · by_cases hctx : TallocParent M ctx
    · rw [run_ta_realloc_null hctx size h0 hs] at h
      cases h
      exact KinStep.push rfl (fun _ => hc) rfl
    · obtain ⟨s, hs'⟩ := run_ta_alloc_size_ub hctx size
      unfold Talloc.ta_realloc_size at h
      rw [ite_eq_right (by omega), ite_eq_right h0] at h
      simp only [StateT.run_bind] at h
      rw [show (Talloc.block "ta_realloc_size" Ptr.null).run M = .ok (none, M) from rfl] at h
      simp only [except_bind_ok] at h
      rw [hs'] at h
      cases h
  · by_cases hne : old.data.size = size.toNat
    · have hT : TallocParent M (.obj b 0) := .inr ⟨b, old, rfl, hb, hl, hk⟩
      unfold Talloc.ta_realloc_size at h
      rw [ite_eq_right (by omega), ite_eq_right h0] at h
      simp only [StateT.run_bind, run_block hT, except_bind_ok, parentOf] at h
      simp only [StateT.run_get, except_pure, except_bind_ok, hb] at h
      rw [ite_eq_left hne] at h
      cases h
      exact KinStep.refl _ _ _
    · rw [run_ta_realloc_obj hb hl hk size h0 hs hne] at h
      cases h
      exact KinStep.regrown hpar hb hl hk _

/-- FFmpeg's `av_log2` writes nothing (its contract), so it makes no
allocation. -/
theorem KeepsKin.avLog2 {f : U32 → M I32} {g : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32}
    (h : Contract.avLog2 f g) (v : U32) : KeepsKin par k (f v) := by
  refine ⟨fun _ M a M' _ hr => ?_⟩
  obtain ⟨n, hn⟩ := h M v ⟨v.bv⟩ rfl
  rcases hn n (Nat.le_refl _) with ⟨a', m', h1, y, -, hU, -⟩ | ⟨e, h1, -⟩ | ⟨e, h1, -⟩
  · cases hr.symm.trans h1
    exact KinStep.unchanged hU
  · cases hr.symm.trans h1
  · cases hr.symm.trans h1

end

/-- What a callee's theorem says of its run, with what the run does to the
parents of the allocations. -/
theorem Equal.kin {α β : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} {par : Option Nat} {k : Nat} (h : Equal R c m r)
    (hk : ∀ f, KeepsKin par k (c f)) (hpar : ∀ b, par = some b → b < k)
    (hm : k ≤ m.blocks.size) : Equal (fun a m' y => R a m' y ∧ KinStep par k m m') c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact Or.inl ⟨a, m', h1, y, h2, h3, (hk f).out hpar m a m' hm h1⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Equiv
