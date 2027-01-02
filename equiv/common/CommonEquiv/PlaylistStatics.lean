import CommonEquiv.PlaylistFree
import Common.Statics
import Equiv.KinCopy

/-!
# The static objects stay through a change of the table

`StaticsReady` says that the memory starts with the blocks that
`Statics.init` makes. Each is a live static object (`statics_block`), so none
is a block of the table, and a step that changes only blocks of the table
(`Mid`) leaves them (`Mid.ready`). A function that calls another after it
has written needs this for the callee's assertions.

To run `Statics.init` in the kernel takes too much memory. `Fixed` says the
same of each of its steps instead.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv

/-- Each block is a live static object. -/
def AllFixed (M : Mem) : Prop := ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.live = true ∧ blk.kind = .static

/-- The step keeps `AllFixed`. -/
def Fixed {α : Type} (f : M α) : Prop := ∀ M a M', AllFixed M → f.run M = .ok (a, M') → AllFixed M'

namespace Fixed
variable {α β : Type}

theorem pure (a : α) : Fixed (Pure.pure a : M α) := fun M b M' hM h => by cases h; exact hM

theorem never {f : M α} (h : ∀ M x, f.run M ≠ .ok x) : Fixed f := fun M _ M' _ hr => absurd hr (h M _)

theorem bind {f : M α} {g : α → M β} (hf : Fixed f) (hg : ∀ a, Fixed (g a)) : Fixed (f >>= g) := by
  intro M b M2 hM h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    exact hg a M1 b M2 (hf M a M1 hM hfm) h

theorem ite {p : Prop} [Decidable p] {f g : M α} (hf : Fixed f) (hg : Fixed g) : Fixed (if p then f else g) := by
  split
  · exact hf
  · exact hg

theorem reads {f : M α} (h : ∀ M a M', f.run M = .ok (a, M') → M' = M) : Fixed f := fun M a M' hM hr => h M a M' hr ▸ hM

theorem modifies {b : Nat} {f : Block → Block} (hf : ∀ x, (f x).live = x.live ∧ (f x).kind = x.kind) :
    Fixed (modify fun m => { m with blocks := m.blocks.modify b f }) := by
  intro M _ M' hM h i blk hb
  cases h
  rw [Array.getElem?_modify] at hb
  split at hb
  · cases hm : M.blocks[i]? with
    | none => rw [hm] at hb; cases hb
    | some x =>
      rw [hm] at hb
      cases hb
      rw [(hf x).1, (hf x).2]
      exact hM i x hm
  · exact hM i blk hb

theorem storeBytes (p : Ptr) (bs : Array MByte) (al : Nat) : Fixed (Mem.storeBytes p bs al) := by
  unfold Mem.storeBytes
  refine .bind (.reads fun _ _ _ h => (access_ok h).1) fun _ => ?_
  apply modifies
  exact fun _ => ⟨rfl, rfl⟩

theorem store [CVal α] (p : Ptr) (v : α) : Fixed (Mem.store p v) := fun M u M' hM h => storeBytes p _ _ M u M' hM (store_ok h)
theorem zero (p : Ptr) (n : Nat) : Fixed (Mem.zero p n) := storeBytes _ _ _
theorem storeRaw (p : Ptr) (l : List Nat) : Fixed (Mem.storeRaw p l) := storeBytes _ _ _
theorem storeList [CVal α] (p : Ptr) (l : List α) : Fixed (Mem.storeList p l) := by
  unfold Mem.storeList
  split
  · exact .bind (.never fun _ _ h => by cases h) fun _ => storeBytes _ _ _
  · exact storeBytes _ _ _

theorem setReadonly (b : Nat) : Fixed (Mem.setReadonly b) := by
  apply modifies
  exact fun _ => ⟨rfl, rfl⟩

theorem allocStatic (e n al : Nat) : Fixed (Mem.allocStatic e n al) := by
  unfold Mem.allocStatic
  refine .bind (fun M _ M' hM h => ?_) fun p => .ite (.never fun _ _ h => by cases h) (.pure _)
  have h1 := (alloc_ok h).2
  intro i blk hb
  rw [h1, Array.getElem?_push] at hb
  split at hb
  · cases hb; exact ⟨rfl, rfl⟩
  · exact hM i blk hb

theorem allocString (e : Nat) (l : List Nat) (n : Nat) : Fixed (Mem.allocString e l n) :=
  .bind (allocStatic _ _ _) fun _ => .bind (storeRaw _ _) fun _ => setReadonly _

theorem allocOpaque (e n al : Nat) : Fixed (Mem.allocOpaque e n al) := .bind (allocStatic _ _ _) fun _ => storeBytes _ _ _

theorem lift (e : Except Err α) : Fixed (liftM e : M α) := .reads fun _ _ _ h => by
  cases e with
  | error _ => cases h
  | ok a => cases h; rfl

theorem add (p : Ptr) (n : Nat) (i : Int) : Fixed (Ptr.add p n i) := .reads (Reads.add p n i)
end Fixed

open Lean Elab Tactic Meta in
/-- The proof that `e` is `Fixed`. The rule of an operation has its name and
its arguments, and a part of `Statics.init` is opened. The term is built as
the steps are read, once each: a tactic would go through the rest of the
steps again at each of them. -/
partial def fixedProof (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Bind.bind =>
    let hk ← match args[5]! with
      | .lam n t b bi => withLocalDecl n bi t fun a => do mkLambdaFVars #[a] (← fixedProof (b.instantiate1 a))
      | k => throwError "not a step: {k}"
    return mkAppN (.const ``Fixed.bind []) #[args[2]!, args[3]!, args[4]!, args[5]!, ← fixedProof args[4]!, hk]
  | some ``liftM | some ``MonadLiftT.monadLift => return mkAppN (.const ``Fixed.lift []) #[args[3]!, args[4]!]
  | some ``Pure.pure => return mkAppN (.const ``Fixed.pure []) #[args[2]!, args[3]!]
  | some c =>
    let rule := `Equiv.Playlist.Fixed ++ .mkSimple c.getString!
    if (← getEnv).contains rule then return mkAppN (.const rule []) args
    let some v ← delta? e (· == c) | throwError "no rule for {c}"
    fixedProof v
  | none =>
    if e.isLet then return ← fixedProof (e.letBody!.instantiate1 e.letValue!)
    throwError "not an operation: {e.ctorName} {indentExpr e}"

open Lean Elab Tactic Meta in
elab "fixed_run" : tactic => do
  (← getMainGoal).assign (← fixedProof (← getMainTarget).appArg!)

theorem statics_fixed : Fixed Common.Statics.init := by fixed_run

/-- Each block that `Statics.init` makes is a live static object. -/
theorem statics_block {m0 : Mem} (h : (Common.Statics.init).run {} = .ok ((), m0)) {i : Nat} {blk : Block}
    (hb : m0.blocks[i]? = some blk) : blk.live = true ∧ blk.kind = .static :=
  statics_fixed {} () m0 (fun i blk h => by simp at h) h i blk hb

/-- The static objects are in place after the steps of a function too. -/
theorem Mid.ready {E : List Nat} {X : Role → Prop} {N N' : Names} {m M : Mem} (h : Mid E X N m N' M) (hh : Heap N m)
    (hs : StaticsReady Common.Statics.init m) : StaticsReady Common.Statics.init M := by
  obtain ⟨m0, hrun, hsz, he⟩ := hs
  refine ⟨m0, hrun, Nat.le_trans hsz h.size, fun i hi => ?_⟩
  have h0 := he i hi
  rw [h.same i (Nat.lt_of_lt_of_le hi hsz) ?_]
  · exact h0
  · intro r hr
    exfalso
    obtain ⟨blk, g1, g2⟩ := hh.good i r hr
    have h1 := statics_block hrun (Array.getElem?_eq_getElem hi)
    rw [h0] at g1
    have h2 : m0.blocks[i] = blk := by simpa using g1
    rw [h2] at h1
    have := (g2 h1.1).1
    rw [h1.2] at this
    cases this

end Equiv.Playlist
