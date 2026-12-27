import Equiv.SimScratch

/-!
# Where a function's result points

`normalize_url (parent, name)` of `stream_lavf.c` returns `name` itself or a
string it allocated. Its theorem says what the string is, not that it is one
of the two: a caller that writes its own struct before it reads the string
must know that the string is not in the struct.

`Ends k P f` says that every run of `f` that returns, from a memory of at
least `k` blocks, gives a value that `P` holds of. As `KeepsKin`
(`Equiv/Kin.lean`), it is a fact about the C function alone, by its steps. The
rules of `kin_run` for `strlen`, `strchr` and `memcmp`, which such functions
call, are in `Equiv/KinCopy.lean`.
-/

namespace Equiv
open Achates

/-- Every run of `f` from a memory of at least `k` blocks that returns gives
a value that `P` holds of, and loses no block. -/
def Ends {α : Type} (k : Nat) (P : α → Prop) (f : M α) : Prop :=
  ∀ M a M', k ≤ M.blocks.size → f.run M = .ok (a, M') → k ≤ M'.blocks.size ∧ P a

/-- `p` is `q`, or an address in a block from `k` on. -/
def SameOrNew (k : Nat) (q p : Ptr) : Prop := p = q ∨ ∃ b o, p = .obj b o ∧ k ≤ b

section
variable {α β : Type} {k : Nat} {P : α → Prop} {Q : β → Prop}

theorem Ends.pure {a : α} (h : P a) : Ends k P (Pure.pure a : M α) := fun _ _ _ hM hr => by
  cases hr
  exact ⟨hM, h⟩

theorem Ends.bind {f : M β} {g : β → M α} (hf : Ends k Q f) (hg : ∀ a, Q a → Ends k P (g a)) :
    Ends k P (f >>= g) := by
  intro M b M2 hM h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    obtain ⟨h1, h2⟩ := hf M a M1 hM hfm
    exact hg a h2 M1 b M2 h1 h

/-- A step whose value does not matter. -/
theorem Ends.of_kin {f : M α} (h : KeepsKin none k f) : Ends k (fun _ => True) f := fun M a M' hM hr =>
  ⟨Nat.le_trans hM (h.out nofun M a M' hM hr).size, trivial⟩

theorem Ends.of_kin_at {f : M α} {c : Ptr} (hc : ∀ b, parentOf c = some b → b < k)
    (h : KeepsKin (parentOf c) k f) : Ends k (fun _ => True) f := fun M a M' hM hr =>
  ⟨Nat.le_trans hM (h.out hc M a M' hM hr).size, trivial⟩

theorem Ends.mono {P' : α → Prop} {f : M α} (h : Ends k P f) (hP : ∀ a, P a → P' a) : Ends k P' f :=
  fun M a M' hM hr => (h M a M' hM hr).imp id (hP a)

theorem Ends.ite {c : Prop} [Decidable c] {f g : M α} (hf : Ends k P f) (hg : Ends k P g) :
    Ends k P (if c then f else g) := by
  split
  · exact hf
  · exact hg

/-- The state a round of a loop ends with. -/
def Rounds (I : β → Prop) : ForInStep β → Prop
  | .done b => I b
  | .yield b => I b

theorem Ends.loop {I : β → Prop} {body : β → M (ForInStep β)}
    (h : ∀ b, I b → Ends k (Rounds I) (body b)) : ∀ n b, I b → Ends k I (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ hr => by cases hr
  | succ n ih =>
    intro b hb
    refine Ends.bind (h b hb) fun x hx => ?_
    cases x with
    | done b => exact Ends.pure hx
    | yield b => exact ih b hx

theorem Ends.forIn_fuel {n : Nat} {I : β → Prop} {init : β} {f : Unit → β → M (ForInStep β)}
    (hi : I init) (h : ∀ b, I b → Ends k (Rounds I) (f () b)) : Ends k I (forIn (Fuel.mk n) init f) :=
  Ends.loop h n init hi

theorem Ends.forIn_once {I : β → Prop} {init : β} {f : Unit → β → M (ForInStep β)}
    (h : Ends k (Rounds I) (f () init)) : Ends k I (forIn Once.mk init f) := by
  show Ends k I (f () init >>= fun s => match s with
    | .done b => Pure.pure b
    | .yield b => Pure.pure b)
  refine Ends.bind h fun s hs => ?_
  cases s <;> exact Ends.pure hs

theorem Ends.alloc_size (ctx : Ptr) (size : U64) :
    Ends k (fun p => ∃ b o, p = .obj b o ∧ k ≤ b) (Talloc.ta_alloc_size ctx size) := by
  intro M p M' hM h
  by_cases hp : TallocParent M ctx
  · by_cases hs : size.toNat < Mem.allocLimit
    · rw [run_ta_alloc_size hp size hs] at h
      cases h
      exact ⟨by simp; omega, _, _, rfl, hM⟩
    · unfold Talloc.ta_alloc_size at h
      simp only [StateT.run_bind, run_discard (run_block hp _), except_bind_ok] at h
      unfold Mem.alloc at h
      rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
      cases h
  · obtain ⟨s, hs⟩ := run_ta_alloc_size_ub hp size
    rw [hs] at h
    cases h

/-- An operation that gives back the pointer it is handed. -/
theorem Ends.hands {f : M Ptr} {p : Ptr} (h : ∀ M a M', f.run M = .ok (a, M') → M' = M ∧ a = p) :
    Ends k (fun a => a = p) f := fun M a M' hM hr => by
  obtain ⟨rfl, rfl⟩ := h M a M' hr
  exact ⟨hM, rfl⟩

theorem Ends.set_loc (p l : Ptr) : Ends k (fun a => a = p) (Talloc.ta_dbg_set_loc p l) := by
  unfold Talloc.ta_dbg_set_loc
  exact Ends.bind (Ends.of_kin (KeepsKin.discard (KeepsKin.block _ _))) fun _ _ => Ends.pure rfl

/-- A C theorem with where its result points. -/
theorem Equal.ends {R : Ptr → Mem → β → Prop} {c : Nat → M Ptr} {m : Mem} {P : Ptr → Prop}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hk : ∀ f, Ends m.blocks.size P (c f)) :
    Equal (fun a m' y => R a m' y ∧ P a) c m r :=
  h.runs fun f a m' hr => (hk f m a m' (le_refl _) hr).2

end

/-- `Ends k (fun _ => True) f` by the steps of `f`: that `f` loses no block. -/
macro "ends_quiet" : tactic => `(tactic| (refine Ends.of_kin ?_; kin_run))

end Equiv
