import Equiv.Kin
import Equiv.Parents
/-!
# The parents of all blocks stay blocks

A theorem about a function that frees asks that the parent of every block is
a block of the memory (`ParentsIn`). A
caller that made other calls first has it from the runs of those
(`KeepsParents`), by the rules of `kin_run` for the operations a function
without an allocation makes.
-/

namespace Equiv
open Achates

/-- Every run of `f` that returns keeps `ParentsIn`. -/
def KeepsParents {α : Type} (f : M α) : Prop :=
  ∀ M a M', ParentsIn M → f.run M = .ok (a, M') → ParentsIn M'

section
variable {α β : Type}

theorem Reads.parents {f : M α} (h : Reads f) : KeepsParents f := fun M a M' hp hr => by
  rw [h M a M' hr]
  exact hp

theorem KeepsParents.never {f : M α} (h : ∀ M x, f.run M ≠ .ok x) : KeepsParents f :=
  fun M a M' _ hr => absurd hr (h M _)

theorem KeepsParents.pure (a : α) : KeepsParents (Pure.pure a : M α) :=
  Reads.parents fun _ _ _ h => by cases h; rfl

theorem KeepsParents.bind {f : M α} {g : α → M β} (hf : KeepsParents f)
    (hg : ∀ a, KeepsParents (g a)) : KeepsParents (f >>= g) := by
  intro M b M2 hp h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    exact hg a M1 b M2 (hf M a M1 hp hfm) h

theorem KeepsParents.lift (e : Except Err α) : KeepsParents (liftM e : M α) :=
  Reads.parents fun _ _ _ h => by
    cases e with
    | error _ => cases h
    | ok a => cases h; rfl

theorem KeepsParents.throw (e : Err) : KeepsParents (MonadExcept.throw e : M α) :=
  .never fun _ _ h => by cases h

theorem KeepsParents.ub (s : String) : KeepsParents (Achates.ub s : M α) :=
  .never fun _ _ h => by cases h

theorem KeepsParents.unsupported (s : String) : KeepsParents (Achates.unsupported s : M α) :=
  .never fun _ _ h => by cases h

theorem KeepsParents.abort : KeepsParents Libc.abort := .never fun _ _ h => by cases h

theorem KeepsParents.assert_fail (e f : Ptr) (l : U32) (g : Ptr) :
    KeepsParents (Libc.«__assert_fail» e f l g) :=
  .never (never_bind fun _ => never_bind fun _ => never_bind fun _ _ _ h => by cases h)

theorem KeepsParents.get : KeepsParents (MonadState.get : M Mem) :=
  Reads.parents fun _ _ _ h => by cases h; rfl

theorem KeepsParents.ite {p : Prop} [Decidable p] {f g : M α} (hf : KeepsParents f)
    (hg : KeepsParents g) : KeepsParents (if p then f else g) := by
  split
  · exact hf
  · exact hg

theorem KeepsParents.loop {body : β → M (ForInStep β)} (h : ∀ b, KeepsParents (body b)) :
    ∀ n b, KeepsParents (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ => .never fun _ _ hr => by cases hr
  | succ n ih =>
    intro b
    refine .bind (h b) fun x => ?_
    cases x with
    | done b => exact .pure b
    | yield b => exact ih b

theorem KeepsParents.forIn_fuel {n : Nat} {init : β} {f : Unit → β → M (ForInStep β)}
    (h : ∀ u b, KeepsParents (f u b)) : KeepsParents (forIn (Fuel.mk n) init f) :=
  .loop (h ()) n init

theorem KeepsParents.forIn_once {init : β} {f : Unit → β → M (ForInStep β)}
    (h : ∀ u b, KeepsParents (f u b)) : KeepsParents (forIn Once.mk init f) := by
  show KeepsParents (f () init >>= fun s => match s with
    | .done b => Pure.pure b
    | .yield b => Pure.pure b)
  refine .bind (h () init) fun s => ?_
  cases s <;> exact .pure _

/-! ## The runtime's operations -/

theorem parentsIn_iff {M : Mem} : ParentsIn M ↔ ∀ (i : Nat) (blk : Block),
    M.blocks[i]? = some blk → blk.live = true → ∀ q, blk.parent = some q → q < M.blocks.size := by
  refine ⟨fun h i blk hb hl q hq => ?_, fun h i hi hl q hq =>
    h i _ (Array.getElem?_eq_getElem hi) hl q hq⟩
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact h i hi hl q hq

/-- A block changed in place that keeps its parent, or ends. -/
theorem ParentsIn.modify {M : Mem} (hp : ParentsIn M) {b : Nat} {f : Block → Block}
    (hf : ∀ blk, M.blocks[b]? = some blk → (f blk).live = true →
      blk.live = true ∧ (f blk).parent = blk.parent) :
    ParentsIn { M with blocks := M.blocks.modify b f } := by
  rw [parentsIn_iff] at hp ⊢
  intro i blk hb hl q hq
  simp only [Array.size_modify, Array.getElem?_modify] at hb ⊢
  split at hb
  · rename_i h
    subst h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨h1, h2⟩ := hf x hx hl
    exact hp _ x hx h1 q (h2.symm.trans hq)
  · exact hp i blk hb hl q hq

theorem ParentsIn.of_blocks {M M' : Mem} (hp : ParentsIn M) (h : M'.blocks = M.blocks) :
    ParentsIn M' := by
  unfold ParentsIn at hp ⊢
  rw [h]
  exact hp

theorem KeepsParents.loadBytes (p : Ptr) (n al : Nat) : KeepsParents (Mem.loadBytes p n al) :=
  (reads_loadBytes p n al).parents

theorem KeepsParents.load [CVal α] (p : Ptr) : KeepsParents (Mem.load α p) :=
  .bind (.loadBytes _ _ _) fun _ => .lift _

theorem KeepsParents.loadAgg (p : Ptr) (n al : Nat) : KeepsParents (Mem.loadAgg p n al) :=
  .bind (.loadBytes _ _ _) fun _ => .pure _

theorem KeepsParents.storeBytes (p : Ptr) (bs : Array MByte) (al : Nat) :
    KeepsParents (Mem.storeBytes p bs al) := by
  intro M u M' hp h
  cases p with
  | obj b off =>
    exact (hp.modify (f := fun blk => { blk with data := write blk.data off.toNat bs })
      fun _ _ h => ⟨h, rfl⟩).of_blocks (storeBytes_ok h)
  | _ =>
    unfold Mem.storeBytes at h
    simp only [StateT.run_bind] at h
    cases ha : (Mem.access _ bs.size al true).run M with
    | error e => rw [ha] at h; cases h
    | ok x =>
      obtain ⟨_, b, off, hpb, _⟩ := access_ok ha
      cases hpb

theorem KeepsParents.store [CVal α] (p : Ptr) (v : α) : KeepsParents (Mem.store p v) :=
  fun M u M' hp h => KeepsParents.storeBytes p _ _ M u M' hp (store_ok h)

theorem KeepsParents.storeAgg (p : Ptr) (a : Agg) (al : Nat) :
    KeepsParents (Mem.storeAgg p a al) := .storeBytes _ _ _

theorem KeepsParents.zero (p : Ptr) (n : Nat) : KeepsParents (Mem.zero p n) := .storeBytes _ _ _

theorem KeepsParents.undefine (p : Ptr) (n : Nat) : KeepsParents (Mem.undefine p n) :=
  .storeBytes _ _ _

theorem ParentsIn.push {M : Mem} (hp : ParentsIn M) {blk : Block} (hb : blk.parent = none) :
    ParentsIn { M with blocks := M.blocks.push blk } := by
  rw [parentsIn_iff] at hp ⊢
  intro i x hx hl q hq
  simp only [Array.size_push, Array.getElem?_push] at hx ⊢
  split at hx
  · cases hx
    rw [hb] at hq
    cases hq
  · exact Nat.lt_succ_of_lt (hp i x hx hl q hq)

theorem KeepsParents.alloca (n al : Nat) : KeepsParents (Mem.alloca n al) :=
  fun _ _ _ hp h => ParentsIn.of_blocks (hp.push rfl) (alloc_ok h).2

theorem KeepsParents.popFrame (ps : List Ptr) : KeepsParents (Mem.popFrame ps) := by
  intro M u M' hp h
  rw [s_popFrame] at h
  cases h
  induction ps generalizing M with
  | nil => exact hp
  | cons p ps ih =>
    rw [List.foldl_cons]
    cases p with
    | obj b off =>
      exact ih { M with blocks := M.blocks.modify b kill } (hp.modify fun _ _ h => by cases h)
    | _ => exact ih M hp

theorem KeepsParents.live (p : Ptr) : KeepsParents (Ptr.live p) :=
  Reads.parents fun M a M' h => by
    cases p with
    | obj b off => exact (live_ok h).1
    | _ => cases h; rfl

theorem KeepsParents.discard {f : M α} (h : KeepsParents f) :
    KeepsParents (Functor.discard f) := by
  intro M u M' hp hr
  cases hf : f.run M with
  | error e =>
    have := run_discard_error hf
    rw [this] at hr
    cases hr
  | ok p =>
    have := run_discard hf
    rw [this] at hr
    cases hr
    exact h M _ _ hp hf

end

/-! ## The tactic -/

open Lean Elab Tactic Meta

/-- The rules of `kin_run` for `KeepsParents`. -/
def parentRules : List (Name × Name) :=
  [``Pure.pure, ``Bind.bind, ``MonadExcept.throw, ``MonadState.get, ``ite, ``Functor.discard,
    ``Achates.ub, ``Achates.unsupported, ``Achates.Libc.abort, ``Achates.Mem.loadBytes,
    ``Achates.Mem.load, ``Achates.Mem.loadAgg, ``Achates.Mem.storeBytes, ``Achates.Mem.store,
    ``Achates.Mem.storeAgg, ``Achates.Mem.zero, ``Achates.Mem.undefine, ``Achates.Mem.alloca,
    ``Achates.Mem.popFrame, ``Achates.Ptr.live].map
      (fun op => (op, `Equiv.KeepsParents ++ op.componentsRev.head!)) ++
    [(``liftM, `Equiv.KeepsParents.lift),
      (``Achates.Libc.«__assert_fail», `Equiv.KeepsParents.assert_fail),
      (``Achates.Libc.cstr, `Equiv.KeepsParents.cstr),
      (``Achates.Libc.bytesAt, `Equiv.KeepsParents.bytesAt)]

/-- `KeepsParents` of a C function given its arguments. -/
elab "parents_run" : tactic => focus (kinRun ``Equiv.KeepsParents 2 parentRules)

/-! ## The library's reads of strings and bytes -/

theorem KeepsParents.cstr_go (s : Ptr) : ∀ (n i : Nat) (acc : List UInt8),
    KeepsParents (Libc.cstr.go s n i acc) := by
  intro n
  induction n with
  | zero => exact fun _ _ => .ub _
  | succ n ih =>
    intro i acc
    unfold Libc.cstr.go
    refine .bind (by parents_run) fun p => .bind (by parents_run) fun c => ?_
    exact .ite (.pure _) (ih _ _)

theorem KeepsParents.cstr (s : Ptr) : KeepsParents (Libc.cstr s) := by
  unfold Libc.cstr
  refine .bind (.live s) fun o => ?_
  split
  · exact .cstr_go _ _ _ _
  · exact .ub _

theorem KeepsParents.mapM {α β : Type} {f : α → Achates.M β} (h : ∀ a, KeepsParents (f a)) :
    ∀ l : List α, KeepsParents (l.mapM f) := by
  intro l
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact .bind (h a) fun _ => .bind ih fun _ => .pure _

theorem KeepsParents.bytesAt (p : Ptr) (n : Nat) : KeepsParents (Libc.bytesAt p n) := by
  unfold Libc.bytesAt
  exact .mapM (fun i => by parents_run) _

/-- What a callee's theorem says of its run, with `ParentsIn` after it. -/
theorem Equal.parents {α β : Type} {R : α → Mem → β → Prop} {c : Nat → Achates.M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hk : ∀ f, KeepsParents (c f))
    (hp : ParentsIn m) : Equal (fun a m' y => R a m' y ∧ ParentsIn m') c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact Or.inl ⟨a, m', h1, y, h2, h3, hk f m a m' hp h1⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Equiv
