import Equiv.SimTags
import Equiv.Freed
import Equiv.SimKept
import Equiv.SimStolen
import Equiv.SimTextCopy

/-!
# The steps of a function that makes a `struct mp_tags`

`mp_parse_icy_metadata` (`stream/network.c`) allocates a `struct mp_tags`,
sets a tag for each header line, copies the options, may convert a text to a
string of its own, sets one more tag, and frees the copy and the string. The
state between two of its steps has the world `Made m E n t v`:

* the caller's blocks are as they were at the call from `m`;
* the struct is in the block `t`, one made since the call, and holds the
  port's `v` (`Holds`);
* each other live block made since is a part of the struct, one of `E` (the
  copy of the options with its strings, the converted text), or a talloc
  allocation with no parent (`Loose`): what a callee's theorem says it may
  leave (`Grown` with a NULL context);
* no block of `E` is a part of the struct.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Tags

/-- A talloc allocation under nothing. -/
def Loose (blk : Block) : Prop := blk.kind = .talloc ∧ blk.parent = none

/-- The world of a function called at `m` with `n` locals that made a
`struct mp_tags`, in block `t`, which is the port's `v` now. -/
def Made (m : Mem) (E : Nat → Prop) (n t : Nat) (v : rmpv_stream.tags.MpTags) (M : Mem) : Prop :=
  ∃ ρ : Nat → Option Role, m.blocks.size + n ≤ M.blocks.size ∧
    (∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) ∧
    (∀ i, i < m.blocks.size + n → ρ i = none) ∧
    (∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → blk.live = true →
      ρ i ≠ none ∨ E i ∨ Loose blk) ∧
    (∀ i, E i → ρ i = none ∧ m.blocks.size + n ≤ i ∧ i < M.blocks.size) ∧
    ParentsIn M ∧ Holds M ρ t v ∧
    (∀ i blk, m.blocks.size ≤ i → i < m.blocks.size + n ∨ i = t → M.blocks[i]? = some blk →
      blk.parent = none)

/-- What a function returns that makes a `struct mp_tags` where the port's
is `some v`: `r` is a new allocation that holds `v`, and the call kept the
caller's blocks and left no block but the struct's parts and allocations
under nothing; and NULL, with nothing changed, where the port's is `none`. -/
def NewTags (m : Mem) (r : Ptr) (y : Option rmpv_stream.tags.MpTags) (M : Mem) : Prop :=
  match y with
  | none => r = .null ∧ Unchanged m M
  | some v => ∃ t, r = .obj t 0 ∧ Made m (fun _ => False) 0 t v M

section
variable {m M M' : Mem} {E E' : Nat → Prop} {n t k : Nat} {v v' : rmpv_stream.tags.MpTags} {fr : List Slot}

theorem Made.root (h : Made m E n t v M) : m.blocks.size + n ≤ t := by
  obtain ⟨ρ, -, -, h3, -, -, -, h7, -⟩ := h
  by_contra e
  have := h3 t (by omega)
  rw [h7.2.root] at this
  cases this

/-- The blocks of the struct are among the memory's. -/
theorem TagsAt.lt {ρ : Nat → Option Role} {q : I32} {xs : Bool → List (Option Str)}
    (h : TagsAt ρ M t q xs) {i : Nat} (hi : ρ i ≠ none) : i < M.blocks.size := by
  cases e : ρ i with
  | none => exact absurd e hi
  | some r => exact (h.own i r e).lt

/-- Steps that keep every block but some of `E` and the bytes of the
locals, and add none that is live but those of `E'` and allocations under
nothing. -/
theorem Made.step (h : Made m E n t v M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hE : ∀ i, E' i → m.blocks.size + n ≤ i ∧ i < M'.blocks.size ∧ (E i ∨ M.blocks.size ≤ i))
    (hsame : ∀ i, i < M.blocks.size → (i < m.blocks.size ∨ m.blocks.size + n ≤ i) → ¬ E i →
      M'.blocks[i]? = M.blocks[i]?)
    (hpar : ∀ i blk', m.blocks.size ≤ i → i < m.blocks.size + n → M'.blocks[i]? = some blk' →
      blk'.parent = none)
    (hnew : ∀ i blk', M'.blocks[i]? = some blk' → blk'.live = true → E i ∨ M.blocks.size ≤ i →
      (E' i ∨ Loose blk') ∧ ∀ p, blk'.parent = some p → p < M'.blocks.size ∧ (E i ∨ E p ∨ M.blocks.size ≤ p) ∧
        (E i → M.blocks[i]? = some blk')) :
    Made m E' n t v M' := by
  have ht := h.root
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hρ : ∀ i, ρ i ≠ none → M'.blocks[i]? = M.blocks[i]? := fun i hi =>
    hsame i (h7.2.lt hi) (.inr (by
      by_contra e
      exact hi (h3 i (by omega)))) fun e => hi (h5 i e).1
  refine ⟨ρ, by omega, fun i hi => (hsame i (by omega) (.inl hi) fun e => ?_).trans (h2 i hi), h3,
    fun i blk hi hb hl => ?_, fun i hi => ?_, parentsIn_iff.mpr fun i blk p hb hl hp => ?_,
    ⟨h7.1, h7.2.keep hρ fun i blk p hb hl hp => ?_⟩, fun i blk hi hi' hb => ?_⟩
  · have := (h5 i e).2.1
    omega
  · by_cases e : E i ∨ M.blocks.size ≤ i
    · exact .inr (hnew i blk hb hl e).1
    · have e' := not_or.mp e
      rw [hsame i (by omega) (.inr hi) e'.1] at hb
      rcases h4 i blk hi hb hl with h | h | h
      · exact .inl h
      · exact absurd h e'.1
      · exact .inr (.inr h)
  · obtain ⟨g1, g0, g2 | g2⟩ := hE i hi
    · exact ⟨(h5 i g2).1, g1, g0⟩
    · refine ⟨?_, g1, g0⟩
      by_contra e
      have := h7.2.lt e
      omega
  · by_cases e : E i ∨ M.blocks.size ≤ i
    · exact ((hnew i blk hb hl e).2 p hp).1
    · have e' := not_or.mp e
      by_cases e2 : i < m.blocks.size ∨ m.blocks.size + n ≤ i
      · rw [hsame i (by omega) e2 e'.1] at hb
        have := parentsIn_iff.mp h6 i blk p hb hl hp
        omega
      · rw [hpar i blk (by omega) (by omega) hb] at hp
        cases hp
  · by_cases e : E i ∨ M.blocks.size ≤ i
    · obtain ⟨-, g2, g3⟩ := (hnew i blk hb hl e).2 p hp
      by_cases e1 : E i
      · exact h7.2.kids' i blk p (g3 e1) hl hp
      · left
        by_contra e2
        rcases g2 with g | g | g
        · exact e1 g
        · exact e2 (h5 p g).1
        · have := h7.2.lt e2
          omega
    · have e' := not_or.mp e
      by_cases e2 : i < m.blocks.size ∨ m.blocks.size + n ≤ i
      · exact h7.2.kids' i blk p ((hsame i (by omega) e2 e'.1).symm.trans hb) hl hp
      · rw [hpar i blk (by omega) (by omega) hb] at hp
        cases hp
  · rcases hi' with g | rfl
    · exact hpar i blk hi g hb
    · exact h8 i blk hi (.inr rfl) ((hρ i (by rw [h7.2.root]; simp)).symm.trans hb)

/-- The callee left the memory as it was. -/
theorem Made.same (h : Made m E n t v M) (hU : Unchanged M M') : Made m E n t v M' := by
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  have h' := h
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  refine h.step hU.1 (fun i hi => ⟨(h5 i hi).2.1, ?_, .inl hi⟩) (fun i hi _ _ => hold i hi)
    (fun i blk' hi hi' hb => h8 i blk' hi (.inl hi') ((hold i (by omega)).symm.trans hb))
    fun i blk' hb hl hi => ?_
  · have := (h5 i hi).2.2
    have := hU.1
    omega
  have hlt : i < M.blocks.size := by
    by_contra e
    obtain ⟨g, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [hU.2.2 i g (by omega)] at hl
    cases hl
  have hE : E i := by
    rcases hi with hi | hi
    · exact hi
    · omega
  have hb0 := (hold i hlt).symm.trans hb
  exact ⟨.inl hE, fun p hp => ⟨Nat.lt_of_lt_of_le (parentsIn_iff.mp h6 i blk' p hb0 hl hp) hU.1,
    .inl hE, fun _ => hb0⟩⟩

instance : Quiet (Made m E n t v) m :=
  ⟨fun h => by obtain ⟨ρ, h1, -⟩ := h; omega, fun h => by obtain ⟨ρ, -, h2, -⟩ := h; exact h2,
    fun h hU => h.same hU⟩

/-- A write into a local. -/
theorem Made.modify (h : Made m E n t v M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Made m E n t v { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have h' := h
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  have hget : ∀ i, i ≠ m.blocks.size + j →
      (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  refine h.step (by simp only [Array.size_modify]; omega) (fun i hi => ⟨(h5 i hi).2.1, ?_, .inl hi⟩)
    (fun i hi hi' _ => hget i (by omega)) (fun i blk' hi hi' hb => ?_) fun i blk' hb hl hi => ?_
  · simp only [Array.size_modify]
    exact (h5 i hi).2.2
  · by_cases e : i = m.blocks.size + j
    · subst e
      rw [Array.getElem?_modify, if_pos rfl] at hb
      cases hm : M.blocks[m.blocks.size + j]? with
      | none => rw [hm] at hb; cases hb
      | some blk =>
        rw [hm] at hb
        cases hb
        have := congrArg Block.parent (hd blk hm)
        exact this.trans (h8 _ blk (by omega) (.inl (by omega)) hm)
    · exact h8 i blk' hi (.inl hi') ((hget i e).symm.trans hb)
  · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_modify] at hlt
    have hE : E i := by
      rcases hi with hi | hi
      · exact hi
      · omega
    have := (h5 i hE).2.1
    have hb0 := (hget i (by omega)).symm.trans hb
    exact ⟨.inl hE, fun p hp => ⟨by
      simp only [Array.size_modify]
      exact parentsIn_iff.mp h6 i blk' p hb0 hl hp, .inl hE, fun _ => hb0⟩⟩

/-- The state after a step that changed no local. -/
theorem _root_.Equiv.St.made (hS : St (Made m E n t v) m.blocks.size fr M) (hn : fr.length = n)
    (hW : Made m E' n t v' M')
    (hl : ∀ i, i < m.blocks.size + n → m.blocks.size ≤ i → M'.blocks[i]? = M.blocks[i]?) :
    St (Made m E' n t v') m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    rw [hl _ (by have := (List.getElem?_eq_some_iff.mp hj).1; omega) (Nat.le_add_right _ _)]
    exact hS.slots j s hj, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩

/-- A function that called nothing left the memory as it was. -/
theorem _root_.Equiv.St.still (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n) :
    St (Still m n) m.blocks.size fr M :=
  ⟨⟨by have := hS.world.size; omega, hS.world.old, fun i blk hi hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    have := hS.world.size
    omega, fun _ h => h⟩, hS.slots, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) f⟩

/-- What a theorem says of a call, and what follows from it. -/
theorem _root_.Equiv.Equal.weakened {α β : Type} {R R' : α → Mem → β → Prop} {c : Nat → Achates.M α}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hi : ∀ a m' y, R a m' y → R' a m' y) :
    Equal R' c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact .inl ⟨a, m', h1, y, h2, hi _ _ _ h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## A view that may be of nothing -/

/-- The `struct bstr` value `a` is a view of `s`; of an empty `s` only its
length is known, as in `(bstr){0}`, whose start is NULL. -/
def _root_.Equiv.BstrOrEmpty (m : Mem) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  a.bytes.size = 16 ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 s.length) ∧
    (s.length ≠ 0 → IsBstr m a s)

theorem _root_.Equiv.IsBstr.or_empty {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m a s) : BstrOrEmpty m a s := by
  obtain ⟨h1, _, -, h2, -⟩ := id h
  exact ⟨h1, h2, fun _ => h⟩

/-! ## Two ways to one place -/

/-- C's `if (a && b) return ..`: the ways past it meet in `J`, with the test
`b` that the state gives. -/
theorem _root_.Equiv.Sim.join_tested {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {J : Nat → Unit → β → Achates.M α}
    {B : Nat → (Unit → β → Achates.M α) → Achates.M α} (b : β)
    (hJ : Sim P (fun f => J f () b) M r)
    (hB : ∀ J' : Nat → Unit → β → Achates.M α, Sim P (fun f => J' f () b) M r →
      Sim P (fun f => B f (J' f)) M r) :
    Sim P (fun f => have jp := J f; B f jp) M r := hB J hJ

/-- A step that runs the same way for each fuel. -/
theorem _root_.Equiv.Sim.step_all {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {x : Nat → Achates.M β} {k : Nat → β → Achates.M α} {a : β}
    (hx : ∀ f, (x f).run M = .ok (a, M')) (hk : Sim P (fun f => k f a) M' r) :
    Sim P (fun f => x f >>= k f) M r :=
  Sim.cut (Q := fun a2 m2 _ => a2 = a ∧ m2 = M') (.inl ⟨0, a, M', fun f _ => hx f, rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact hk)

/-- `Sim.join_tested` for the ways that leave different states, each with `Q`. -/
theorem _root_.Equiv.Sim.meet {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {J : Nat → Unit → β → Achates.M α}
    {B : Nat → (Unit → β → Achates.M α) → Achates.M α} (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    (hJ : ∀ b M r, Q b M r → Sim P (fun f => J f () b) M r)
    (hB : ∀ J' : Nat → Unit → β → Achates.M α,
      (∀ b M r, Q b M r → Sim P (fun f => J' f () b) M r) → Sim P (fun f => B f (J' f)) M r) :
    Sim P (fun f => have jp := J f; B f jp) M r := hB J hJ

/-- `Sim.meet` for ways that leave no value. -/
theorem _root_.Equiv.Sim.meet_unit {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {J : Nat → Unit → Achates.M α}
    {B : Nat → (Unit → Achates.M α) → Achates.M α} (Q : Mem → Aeneas.Std.Result γ → Prop)
    (hJ : ∀ M r, Q M r → Sim P (fun f => J f ()) M r)
    (hB : ∀ J' : Nat → Unit → Achates.M α,
      (∀ M r, Q M r → Sim P (fun f => J' f ()) M r) → Sim P (fun f => B f (J' f)) M r) :
    Sim P (fun f => have jp := J f; B f jp) M r := hB J hJ

open Lean Elab Tactic Meta in
/-- `fun x => (the jump, fun jump => what comes before it)` of a `do` block's
expression. -/
partial def joinParts (xs : Array Expr) : Expr → MetaM (Option (Expr × Expr))
  | .letE n t v c _ => do
    if t.isForall then
      return some (← mkLambdaFVars xs v, ← mkLambdaFVars xs (.lam n t c .default))
    else joinParts xs (c.instantiate1 v)
  | .mdata _ c => joinParts xs c
  | _ => return none

open Lean Elab Tactic Meta Equiv.SimTactic in
/-- `sim_join_ways b`: the goal's next `do` block is an `if (a && b) return`, with
`b` the test that the state gives: `Sim.join_tested`, the ways to it first. -/
elab "sim_join_ways " b:term : tactic => withMainContext do
  let args ← goalArgs
  let some (jF, bF) ← lambdaBoundedTelescope args[3]! 1 fun xs c => joinParts xs c.headBeta
    | throwError "sim_join_ways: no place where two ways meet"
  let bJ ← Term.exprToSyntax jF
  let bB ← Term.exprToSyntax bF
  evalTactic (← `(tactic| refine Equiv.Sim.join_tested (J := $bJ) (B := $bB) $b ?_ ?_))
  evalTactic (← `(tactic| rotate_left))

open Lean Elab Tactic Meta Equiv.SimTactic in
/-- `sim_meet Q`: `Sim.meet` at the goal's next place where ways meet, with
what each leaves; the ways to it first. -/
elab "sim_meet " q:term : tactic => withMainContext do
  let args ← goalArgs
  let some (jF, bF) ← lambdaBoundedTelescope args[3]! 1 fun xs c => joinParts xs c.headBeta
    | throwError "sim_meet: no place where two ways meet"
  let bJ ← Term.exprToSyntax jF
  let bB ← Term.exprToSyntax bF
  let two := match jF with
    | .lam _ _ (.lam _ _ (.lam ..) _) _ => true
    | _ => false
  if two then evalTactic (← `(tactic| refine Equiv.Sim.meet (J := $bJ) (B := $bB) $q ?_ ?_))
  else evalTactic (← `(tactic| refine Equiv.Sim.meet_unit (J := $bJ) (B := $bB) $q ?_ ?_))
  evalTactic (← `(tactic| rotate_left))

/-! ## The struct made -/

/-- The block of a new `struct mp_tags`. -/
def newBlock : Block :=
  { data := Array.replicate (24 : U64).toNat (.byte 0), align := 16, kind := .talloc,
    parent := parentOf .null }

/-- `talloc_zero (NULL, struct mp_tags)`. -/
theorem _root_.Equiv.St.make_tags (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (hm : ParentsIn m) : ∃ t M', (Talloc.ta_zalloc_size .null 24).run M = .ok (.obj t 0, M') ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj t 0) loc).run M' = .ok (.obj t 0, M')) ∧
      St (Made m (fun _ => False) n t
        ⟨Aeneas.Std.alloc.vec.Vec.new _, Aeneas.Std.alloc.vec.Vec.new _⟩) m.blocks.size fr M' := by
  have hW := hS.world
  have hsz := hW.size
  have hpar := hS.parents hm
  have hget : ∀ (x : Block) i, i ≠ M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? :=
    fun x i hi => by rw [Array.getElem?_push, if_neg hi]
  have hself : ∀ x : Block, (M.blocks.push x)[M.blocks.size]? = some x := fun x => by simp
  have hf : ∀ {α : Type} [CVal α] (o : Nat) (x : α), o + CVal.size α ≤ 24 →
      (CVal.align α ≤ 1 ∨ (o % CVal.align α = 0 ∧ 16 % CVal.align α = 0)) →
      CVal.decode (α := α) ((Array.replicate 24 (MByte.byte 0)).extract o (o + CVal.size α)) = .ok x →
      FieldIs { M with blocks := M.blocks.push newBlock }
        (.obj M.blocks.size 0) o α x := fun o x h1 h2 h3 =>
    fieldIs_push_new M _ o x rfl (Int.natCast_nonneg _) (by
      simp only [newBlock, Array.size_replicate]
      have : (24 : U64).toNat = 24 := by decide
      omega) (by simpa [newBlock] using h2) (by
        show CVal.decode ((Array.replicate 24 (MByte.byte 0)).extract o _) = _
        exact h3)
  refine ⟨M.blocks.size, _, run_ta_zalloc_size (.inl rfl) 24 (by decide), fun loc =>
    run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hself _, rfl, rfl⟩) loc,
    ⟨⟨fun i => if i = M.blocks.size then some .root else none, by simp only [Array.size_push]; omega,
      fun i hi => (hget _ i (by omega)).trans (hW.old i hi), fun i hi => if_neg (by omega),
      fun i blk hi hb hl => ?_, fun _ h => h.elim, parentsIn_iff.mpr fun i blk p hb hl hp => ?_,
      ⟨rfl, ⟨fun i r hi => ?_, fun i blk p r h1 h2 h3 h4 => ?_, if_pos rfl, ?_, ?_, fun s => ?_,
        fun i blk r h1 h2 h3 => ?_⟩⟩, fun i blk hi hi' hb => ?_⟩, fun j s hj => ?_,
      fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    left
    simp only [show i = M.blocks.size by omega, if_true]
    simp
  · simp only [Array.size_push]
    by_cases e : i = M.blocks.size
    · subst e
      rw [hself] at hb
      cases hb
      cases hp
    · have := parentsIn_iff.mp hpar i blk p ((hget _ i e).symm.trans hb) hl hp
      omega
  · beta_reduce at hi
    split at hi
    · rename_i e
      subst e
      exact ⟨_, hself _, rfl, rfl, rfl, rfl, rfl⟩
    · cases hi
  · beta_reduce at h4
    split at h4
    · cases h4
      rfl
    · cases h4
  · rw [blockOf_eq (hself _)]
    simp only [Array.size_replicate]
    decide
  · exact hf 16 _ (by decide) (by decide) (by decide)
  · refine .inl ⟨by cases s <;> rfl, ?_, fun i hi => ?_⟩
    · cases s
      · exact hf 0 _ (by decide) (by decide) (by decide)
      · exact hf 8 _ (by decide) (by decide) (by decide)
    · beta_reduce at hi
      split at hi <;> cases hi
  · beta_reduce at h1
    split at h1
    · rename_i e
      exact absurd e h2
    · cases h1
  · by_cases e : i = M.blocks.size
    · subst e
      rw [hself] at hb
      cases hb
      rfl
    · exact hW.bare i blk hi ((hget _ i e).symm.trans hb)
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ _ (by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)).trans hb, hs⟩

/-! ## A tag set -/

/-- The bytes of `a` are in a block of the caller's or in one of `E`. -/
def Old (m : Mem) (E : Nat → Prop) (a : Agg) : Prop :=
  ∀ b o, Agg.get Ptr a 0 = .ok (.obj b o) → b < m.blocks.size ∨ E b

theorem Old.view {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m a s) : Old m E a := by
  intro b o ha
  obtain ⟨-, p, hp, -, b', o', blk, rfl, hb, -⟩ := h
  cases Except.ok.inj (hp.symm.trans ha)
  exact .inl (Array.getElem?_eq_some_iff.mp hb).1

/-- What the theorem of `mp_tags_set_bstr` asks of the struct, and the state
after the call. -/
theorem _root_.Equiv.St.made_set (hS : St (Made m E n t v) m.blocks.size fr M) (hn : fr.length = n)
    {init : Achates.M Unit} (hst : StaticsReady init m) :
    ∃ ρ, Holds M ρ t v ∧ ParentsIn M ∧ (∀ b, ρ b ≠ none → NotStatic init (.obj b 0)) ∧
      (∀ a, Old m E a → Outside ρ a) ∧
      ∀ v' M', Changed M ρ t v' M' → St (Made m E n t v') m.blocks.size fr M' ∧
        ∀ i, E i → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS.world
  refine ⟨ρ, h7, h6, fun b hb m0 h0 b' o he => ?_, fun a ha b o hb => ?_, ?_⟩
  · cases he
    obtain ⟨m1, h1', hx⟩ := hst
    rw [h0] at h1'
    cases h1'
    have := hx.1
    by_contra e
    exact hb (h3 b (by omega))
  · rcases ha b o hb with h | h
    · exact h3 b (by omega)
    · exact (h5 b h).1
  rintro v' M' ⟨hlen, ρ', g1, g2, g3, -, g5, g6, g7, g8⟩
  have hold : ∀ i, i < M.blocks.size → ρ i = none → ρ' i = none := fun i hi h0 => by
    by_contra e
    exact g3 i hi e h0
  refine ⟨hS.made hn ⟨ρ', by omega, fun i hi => (g2 i (by omega) (h3 i (by omega))).trans (h2 i hi),
    fun i hi => hold i (by omega) (h3 i hi), fun i blk hi hb hl => ?_, fun i hi => ?_, g6, ⟨hlen, g7⟩,
    fun i blk hi hi' hb => ?_⟩ fun i hi _ => g2 i (by omega) (h3 i hi), fun i hi =>
      g2 i (h5 i hi).2.2 (h5 i hi).1⟩
  · by_cases e : M.blocks.size + 0 ≤ i ∨ ρ i ≠ none
    · rcases g5 i blk e hb hl with h | h
      · exact .inl h
      · cases h
    · obtain ⟨e1, e2⟩ := not_or.mp e
      have e2 := not_not.mp e2
      rcases h4 i blk hi ((g2 i (by omega) e2).symm.trans hb) hl with h | h
      · exact absurd e2 h
      · exact .inr h
  · obtain ⟨k1, k2, k3⟩ := h5 i hi
    exact ⟨hold i k3 k1, k2, by omega⟩
  · rcases hi' with hi' | rfl
    · exact h8 i blk hi (.inl hi') ((g2 i (by omega) (h3 i hi')).symm.trans hb)
    · have ht : i < M.blocks.size := h7.2.lt (by rw [h7.2.root]; simp)
      have hM := Array.getElem?_eq_getElem ht
      exact (g8 blk _ hb hM).trans (h8 i _ hi (.inr rfl) hM)

/-! ## The copy of the options, and the text of its own -/

/-- The live blocks of `E` are talloc allocations with no destructor, under
nothing or under the block `b`. -/
def Copies (E : Nat → Prop) (b : Nat) (M : Mem) : Prop :=
  ∀ i blk, E i → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ blk.dtor = none ∧ (blk.parent = none ∨ blk.parent = some b)

/-- The blocks from `a` to before `c`. -/
def Span (a c i : Nat) : Prop := a ≤ i ∧ i < c

theorem Copies.same {b : Nat} (h : Copies E b M) (hs : ∀ i, E i → M'.blocks[i]? = M.blocks[i]?) :
    Copies E b M' := fun i blk hi hb hl => h i blk hi ((hs i hi).symm.trans hb) hl

theorem _root_.Equiv.St.made_parents {W : Mem → Prop} (hS : St W k fr M)
    (hW : ∀ M, W M → Made m E n t v M) : ParentsIn M := by
  obtain ⟨ρ, -, -, -, -, -, h6, -⟩ := hW M hS.world
  exact h6

/-- The state after `mp_get_config_group (NULL, ..)`. -/
theorem _root_.Equiv.St.made_copy (hS : St (Made m (fun _ => False) n t v) m.blocks.size fr M)
    (hn : fr.length = n) {r : Ptr} (hK : Host.KeptBlocks M M') (hN : Host.NewTree M M' .null r) :
    ∃ b, r = .obj b 0 ∧ St (Made m (Span M.blocks.size M'.blocks.size) n t v) m.blocks.size fr M' ∧
      Copies (Span M.blocks.size M'.blocks.size) b M' ∧ Span M.blocks.size M'.blocks.size b ∧
      ∃ blk, M'.blocks[b]? = some blk ∧ blk.live = true ∧ blk.parent = none := by
  obtain ⟨b, blk, rfl, hb0, hb, hl, hp, hnew⟩ := hN
  have hblt := (Array.getElem?_eq_some_iff.mp hb).1
  have h' := hS.world
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hK.2 i hi, Array.getElem?_eq_getElem hi]
  have hpar : ∀ i blk', M.blocks.size ≤ i → M'.blocks[i]? = some blk' → blk'.live = true →
      blk'.parent = none ∨ blk'.parent = some b := fun i blk' hi hb' hl' => by
    obtain ⟨-, -, rfl | h⟩ := hnew i blk' hi hb' hl'
    · rw [hb] at hb'
      cases hb'
      exact .inl hp
    · exact .inr h
  refine ⟨b, rfl, hS.made hn (hS.world.step hK.1 (fun i hi => ⟨by have := hi.1; omega, hi.2, .inr hi.1⟩)
    (fun i hi _ _ => hold i hi) (fun i blk' hi hi' hb' => h8 i blk' hi (.inl hi')
      ((hold i (by omega)).symm.trans hb')) fun i blk' hb' hl' hi => ?_) (fun i hi _ => hold i (by omega)),
    fun i blk' hi hb' hl' => ?_, ⟨hb0, hblt⟩, blk, hb, hl, hp⟩
  · have hi := hi.resolve_left id
    refine ⟨.inl ⟨hi, (Array.getElem?_eq_some_iff.mp hb').1⟩, fun p hp' => ?_⟩
    rcases hpar i blk' hi hb' hl' with h | h <;> rw [h] at hp' <;> cases hp'
    exact ⟨hblt, .inr (.inr hb0), fun h => h.elim⟩
  · obtain ⟨k1, k2, -⟩ := hnew i blk' hi.1 hb' hl'
    exact ⟨k1, k2, hpar i blk' hi.1 hb' hl'⟩

/-- The state after a callee that allocated under nothing: what it made joins
the copies. -/
theorem _root_.Equiv.St.made_grown {b : Nat} (hS : St (Made m E n t v) m.blocks.size fr M)
    (hn : fr.length = n) (hC : Copies E b M) (hG : Grown M M' .null)
    (hK : KinStep none M.blocks.size M M') :
    St (Made m (fun i => E i ∨ Span M.blocks.size M'.blocks.size i) n t v) m.blocks.size fr M' ∧
      Copies (fun i => E i ∨ Span M.blocks.size M'.blocks.size i) b M' ∧
      (∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) ∧
      ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → blk.parent = none := by
  have h' := hS.world
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hG.2.1 i hi, Array.getElem?_eq_getElem hi]
  have hnew : ∀ i blk', M.blocks.size ≤ i → M'.blocks[i]? = some blk' → blk'.live = true →
      blk'.kind = .talloc ∧ blk'.parent = none ∧ blk'.dtor = none := fun i blk' hi hb hl => by
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨k1, k2⟩ := hG.2.2 i hlt hi hl
    refine ⟨k1, k2, hK.plain (fun j hj ⟨x, hx, hxl⟩ => ⟨x, (hold j hj).trans hx, hxl⟩)
      (fun j x hj hx => ?_) i _ hi hb hl⟩
    have := (Array.getElem?_eq_some_iff.mp hx).1
    omega
  refine ⟨hS.made hn (hS.world.step hG.1 (fun i hi => ?_) (fun i hi _ _ => hold i hi)
    (fun i blk' hi hi' hb => h8 i blk' hi (.inl hi') ((hold i (by omega)).symm.trans hb))
    fun i blk' hb hl hi => ?_) (fun i hi _ => hold i (by omega)), fun i blk' hi hb hl => ?_, hold,
    fun i blk' hi hb hl => (hnew i blk' hi hb hl).2.1⟩
  · rcases hi with hi | hi
    · have := (h5 i hi).2
      have := hG.1
      exact ⟨by omega, by omega, .inl hi⟩
    · exact ⟨by have := hi.1; omega, hi.2, .inr hi.1⟩
  · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    by_cases e : i < M.blocks.size
    · have hE : E i := by
        rcases hi with hi | hi
        · exact hi
        · omega
      have hb0 := (hold i e).symm.trans hb
      exact ⟨.inl (.inl hE), fun p hp => ⟨Nat.lt_of_lt_of_le (parentsIn_iff.mp h6 i blk' p hb0 hl hp)
        hG.1, .inl hE, fun _ => hb0⟩⟩
    · refine ⟨.inl (.inr ⟨by omega, hlt⟩), fun p hp => ?_⟩
      rw [(hnew i blk' (by omega) hb hl).2.1] at hp
      cases hp
  · by_cases e : i < M.blocks.size
    · refine hC i blk' (hi.resolve_right fun h => ?_) ((hold i e).symm.trans hb) hl
      have := h.1
      omega
    · obtain ⟨k1, k2, k3⟩ := hnew i blk' (by omega) hb hl
      exact ⟨k1, k3, .inl k2⟩

/-! ## The frees -/

/-- `ta_free` of a live block of `E` under nothing: it and its children end. -/
theorem _root_.Equiv.St.made_free {b c : Nat} (hS : St (Made m E n t v) m.blocks.size fr M)
    (hn : fr.length = n) (hm : ParentsIn m) (hC : Copies E b M) (hc : E c)
    (hl : ∃ blk, M.blocks[c]? = some blk ∧ blk.live = true ∧ blk.parent = none) :
    ∃ M', (Talloc.ta_free (.obj c 0)).run M = .ok ((), M') ∧
      St (Made m E n t v) m.blocks.size fr M' ∧ Copies E b M' ∧
      (∀ i x, E i → M'.blocks[i]? = some x → x.live = true →
        M.blocks[i]? = some x ∧ x.parent ≠ some c) ∧
      ∀ i, i ≠ c → (∀ blk, M.blocks[i]? = some blk → blk.live = true → blk.parent = none) →
        M'.blocks[i]? = M.blocks[i]? := by
  have h' := hS.world
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  obtain ⟨blk, hb, hlv, hpn⟩ := hl
  obtain ⟨hk, hd, -⟩ := hC c blk hc hb hlv
  have hE : ∀ i, InTree M c i → E i ∧ (i = c ∨ ∃ x, M.blocks[i]? = some x ∧ x.live = true ∧
      ∃ p, x.parent = some p) := fun i hi => by
    induction hi with
    | root => exact ⟨hc, .inl rfl⟩
    | child hb' hl' hk' hp' _ ih =>
      rename_i i p x _
      refine ⟨?_, .inr ⟨x, hb', hl', p, hp'⟩⟩
      obtain ⟨g1, g2, g3⟩ := h5 p ih.1
      have hj := (Array.getElem?_eq_some_iff.mp hb').1
      by_cases e1 : i < m.blocks.size
      · have := parentsIn_iff.mp hm i x p ((h2 i e1).symm.trans hb') hl' hp'
        omega
      by_cases e2 : i < m.blocks.size + n
      · rw [h8 i x (by omega) (.inl e2) hb'] at hp'
        cases hp'
      rcases h4 i x (by omega) hb' hl' with h | h | h
      · exfalso
        cases e3 : ρ i with
        | none => exact h e3
        | some r =>
          by_cases e4 : i = t
          · rw [h8 i x (by omega) (.inr e4) hb'] at hp'
            cases hp'
          · rw [h7.2.up i x r e3 e4 hb'] at hp'
            cases hp'
            rw [h7.2.root] at g1
            cases g1
      · exact h
      · rw [h.2] at hp'
        cases hp'
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hrun : (Talloc.ta_free (.obj c 0)).run M = .ok ((), killAll M (Talloc.descendants M c)) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨c, blk, rfl, hb, hlv, hk⟩), except_bind_ok]
    refine run_freeBlocks _ fun i hi x hx => ?_
    have hi := (mem_descendants hlt).mp hi
    obtain ⟨y, hy, hyl, -⟩ := inTree_block ⟨blk, hb, hlv, hk⟩ hi
    cases hx.symm.trans hy
    exact (hC i x (hE i hi).1 hy hyl).2.1
  have hget : ∀ i, ¬ InTree M c i → (killAll M (Talloc.descendants M c)).blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [killAll_get, if_neg fun h => hi ((mem_descendants hlt).mp h)]
  have hlive : ∀ (i : Nat) (x : Block), (killAll M (Talloc.descendants M c)).blocks[i]? = some x → x.live = true →
      M.blocks[i]? = some x := fun i x hx hxl => by
    by_cases e : InTree M c i
    · rw [killAll_get, if_pos ((mem_descendants hlt).mpr e)] at hx
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hx; cases hx
      | some y => rw [hM] at hx; cases hx; cases hxl
    · exact (hget i e).symm.trans hx
  refine ⟨_, hrun, hS.made hn (hS.world.step (killAll_size ..).ge (fun i hi => ⟨(h5 i hi).2.1,
    by rw [killAll_size]; exact (h5 i hi).2.2, .inl hi⟩) (fun i _ _ hi => hget i fun h => hi (hE i h).1)
    (fun i blk' hi hi' hb' => h8 i blk' hi (.inl hi') ((hget i fun h => ?_).symm.trans hb'))
    fun i blk' hb' hl' hi => ?_) (fun i hi _ => hget i fun h => ?_),
    fun i x hi hx hxl => hC i x hi (hlive i x hx hxl) hxl, fun i x hi hx hxl => ⟨hlive i x hx hxl, fun hp => ?_⟩, fun i hi hp => hget i fun h => ?_⟩
  · have := (h5 i (hE i h).1).2.1
    omega
  · have hEi : E i := by
      rcases hi with hi | hi
      · exact hi
      · have := (Array.getElem?_eq_some_iff.mp hb').1
        rw [killAll_size] at this
        omega
    have hb0 := hlive i blk' hb' hl'
    exact ⟨.inl hEi, fun p hp => ⟨by rw [killAll_size]; exact parentsIn_iff.mp h6 i blk' p hb0 hl' hp,
      .inl hEi, fun _ => hb0⟩⟩
  · have := (h5 i (hE i h).1).2.1
    omega
  · have hx0 := hlive i x hx hxl
    have hin : InTree M c i := .child hx0 hxl (hC i x hi hx0 hxl).1 hp .root
    rw [killAll_get, if_pos ((mem_descendants hlt).mpr hin), hx0] at hx
    rw [← Option.some.inj hx] at hxl
    cases hxl
  · rcases (hE i h).2 with e | ⟨x, hx, hxl, p, hxp⟩
    · exact hi e
    · rw [hp x hx hxl] at hxp
      cases hxp

/-! ## The end -/

/-- What stays of `E` is under nothing: the world of the return. -/
theorem _root_.Equiv.St.left_made {b : Nat} (hS : St (Made m E n t v) m.blocks.size fr M)
    (hC : Copies E b M)
    (hE : ∀ i blk, E i → M.blocks[i]? = some blk → blk.live = true → blk.parent = none) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧
      Made m (fun _ => False) 0 t v M' := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  obtain ⟨ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS.world
  have hsame : ∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [hget, if_neg (by omega)]
  have hlive : ∀ (i : Nat) (x : Block), M'.blocks[i]? = some x → x.live = true →
      M.blocks[i]? = some x ∧ (i < m.blocks.size ∨ m.blocks.size + n ≤ i) := fun i x hx hxl => by
    by_cases e : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [hget, if_pos e] at hx
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hx; cases hx
      | some y => rw [hM] at hx; cases hx; cases hxl
    · exact ⟨(hsame i (by omega)).symm.trans hx, by omega⟩
  have ht : m.blocks.size + n ≤ t := hS.world.root
  refine ⟨M', hrun, ρ, by omega, fun i hi => (hsame i (.inl hi)).trans (h2 i hi),
    fun i hi => h3 i (by omega), fun i blk hi hb hl => ?_, fun _ h => h.elim,
    parentsIn_iff.mpr fun i blk p hb hl hp => ?_, ⟨h7.1, h7.2.keep (fun i hi => hsame i (.inr ?_))
      fun i blk p hb hl hp => h7.2.kids' i blk p (hlive i blk hb hl).1 hl hp⟩, fun i blk hi hi' hb => ?_⟩
  · obtain ⟨hb0, g⟩ := hlive i blk hb hl
    rcases h4 i blk (by omega) hb0 hl with h | h | h
    · exact .inl h
    · exact .inr (.inr ⟨(hC i blk h hb0 hl).1, hE i blk h hb0 hl⟩)
    · exact .inr (.inr h)
  · rw [hsz]
    exact parentsIn_iff.mp h6 i blk p (hlive i blk hb hl).1 hl hp
  · by_contra e
    exact hi (h3 i (by omega))
  · have : i = t := by omega
    subst this
    exact h8 i blk (by omega) (.inr rfl) ((hsame i (.inr ht)).symm.trans hb)

/-! ## What stays past a callee that writes nothing -/

/-- `c` is a live block of `E` under nothing. -/
def Alone (E : Nat → Prop) (c : Nat) (M : Mem) : Prop :=
  E c ∧ ∃ blk, M.blocks[c]? = some blk ∧ blk.live = true ∧ blk.parent = none

theorem Alone.same {c : Nat} (h : Alone E c M) (hs : M'.blocks[c]? = M.blocks[c]?) :
    Alone E c M' := ⟨h.1, by rw [hs]; exact h.2⟩

/-- The blocks of `E` after a callee that wrote nothing. -/
theorem _root_.Equiv.St.made_same (hS : St (Made m E n t v) m.blocks.size fr M)
    (hU : Unchanged M M') (i : Nat) (hi : E i) : M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨ρ, -, -, -, -, h5, -⟩ := hS.world
  have := (h5 i hi).2.2
  rw [hU.2.1 i this, Array.getElem?_eq_getElem this]

/-- The blocks of `E` past a store to a local. -/
theorem _root_.Equiv.St.made_free_local (hS : St (Made m E n t v) m.blocks.size fr M) {i : Nat}
    (hi : E i) : m.blocks.size + n ≤ i := by
  obtain ⟨ρ, -, -, -, -, h5, -⟩ := hS.world
  exact (h5 i hi).2.1

/-- A `struct bstr` value stored in a local: no other block changes. -/
theorem _root_.Equiv.St.made_store {Q : Array MByte → Prop} {j : Nat} {a : Agg}
    (hS : St (Made m E n t v) m.blocks.size fr M) (hj : fr[j]? = some (slotS 16 8 Q))
    (ha : a.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj (m.blocks.size + j) 0) a 8).run M = .ok ((), M') ∧
      St (Made m E n t v) m.blocks.size (fr.set j (aggS a)) M' ∧
      ∀ i, i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨M', hrun, h⟩ := hS.storeAgg hj ha
  refine ⟨M', hrun, h, fun i hi => ?_⟩
  have e := s_storeBytes (bs := a.bytes) (hS.access hj (le_refl _) (by rw [ha]; decide)
    (Or.inr ⟨rfl, rfl⟩) (a := 8))
  cases Except.ok.inj (hrun.symm.trans e)
  exact (Array.getElem?_modify ..).trans (if_neg fun h => hi h.symm)

/-- A view whose block is as it was. -/
theorem _root_.Equiv.IsBstr.at_block {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {c : Nat}
    {o : Int} (h : IsBstr M a s) (ha : Agg.get Ptr a 0 = .ok (.obj c o))
    (hs : M'.blocks[c]? = M.blocks[c]?) : IsBstr M' a s := by
  obtain ⟨hsz, q, hq, hl, c', o', blk, rfl, hb, h1⟩ := h
  cases Except.ok.inj (ha.symm.trans hq)
  exact ⟨hsz, _, hq, hl, c, o, blk, rfl, hs.trans hb, h1⟩

/-- `p != q` for the starts of two views that are not empty, of two blocks:
C answers yes, whatever the layout is. -/
theorem _root_.Equiv.views_fresh [Adjacency] {a c : Agg} {x y : Aeneas.Std.Slice Aeneas.Std.U8}
    (ha : IsBstr M a x) (hx : 0 < x.length) (hc : IsBstr M c y) (hy : 0 < y.length)
    (hne : ∀ b o b' o', Agg.get Ptr a 0 = .ok (.obj b o) → Agg.get Ptr c 0 = .ok (.obj b' o') →
      b ≠ b') :
    ∃ p q, Agg.get Ptr a 0 = .ok p ∧ Agg.get Ptr c 0 = .ok q ∧
      (Ptr.ne p q).run M = .ok (true, M) := by
  obtain ⟨-, p, hp, -, b, o, blk, rfl, hb, hl, h0, h1, -⟩ := ha
  obtain ⟨-, q, hq, -, b', o', blk', rfl, hb', hl', h0', h1', -⟩ := hc
  refine ⟨_, _, hp, hq, ?_⟩
  have hx' : 0 < x.val.length := hx
  have hy' : 0 < y.val.length := hy
  unfold Ptr.ne Ptr.eq
  simp only [StateT.run_bind]
  rw [run_live hb hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live hb' hl']
  simp only [Equiv.except_bind_ok]
  rw [if_neg (hne b o b' o' hp hq), if_neg]
  · rfl
  · simp only [beq_iff_eq]
    omega

end

end Equiv.Tags
