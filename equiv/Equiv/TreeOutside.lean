import Equiv.AppendCall

/-!
# A tree of the caller's that no write reaches

A function that reads a tree and appends to a talloc buffer writes into
two blocks: the one of the `struct bstr` and the buffer. The tree must lie
elsewhere. `memWithout m p q` is the memory `m` with those two blocks
freed: a tree that can be read there has no part in them, and reads the
same in every memory the appends leave (`LiveKept`).
-/

namespace Equiv
open Achates

/-- `m` with the blocks that `p` and `q` point into freed. -/
def memWithout (m : Mem) (p q : Ptr) : Mem :=
  { m with blocks := m.blocks.mapIdx fun i b =>
      if parentOf p = some i ∨ parentOf q = some i then { b with live := false } else b }

theorem without_blk {m : Mem} {p q : Ptr} {i : Nat} {blk : Block}
    (hb : (memWithout m p q).blocks[i]? = some blk) (hl : blk.live = true) :
    m.blocks[i]? = some blk ∧ ¬ (parentOf p = some i ∨ parentOf q = some i) := by
  simp only [memWithout, Array.getElem?_mapIdx] at hb
  cases hm : m.blocks[i]? with
  | none => rw [hm] at hb; cases hb
  | some b =>
    rw [hm] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    split at hb
    · rw [← hb] at hl; cases hl
    · rename_i hx
      exact ⟨by rw [hb], hx⟩

/-- `M` keeps every live block of `B`, but for its talloc parent. -/
def LiveKept (B M : Mem) : Prop :=
  ∀ (i : Nat) (blk : Block), B.blocks[i]? = some blk → blk.live = true →
    ∃ blk', M.blocks[i]? = some blk' ∧ { blk' with parent := blk.parent } = blk

section
variable {B M m : Mem} {p q r : Ptr}

theorem LiveKept.field {α : Type} [CVal α] (hk : LiveKept B M) {k : Int} {v : α}
    (h : FieldIs B p k α v) : FieldIs M p k α v := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, o, rfl, rfl, -⟩ := run_add_ok_obj hq
  obtain ⟨blk, hb, hl, h0, hn, hal, hd⟩ := Tree.fieldIs_blk.mp ⟨_, hq, hl⟩
  obtain ⟨blk', hb', e⟩ := hk b blk hb hl
  obtain ⟨e1, e2, -, e4, -⟩ := Tree.block_but_parent e
  refine Tree.fieldIs_blk.mpr ⟨blk', hb', ?_⟩
  rw [e1, e2, e4]
  exact ⟨hl, h0, hn, hal, hd⟩

theorem LiveKept.add (hk : LiveKept B M) {es : Nat} {i : Int}
    (h : (Ptr.add p es i).run B = .ok (q, B)) : (Ptr.add p es i).run M = .ok (q, M) := by
  obtain ⟨b, o, rfl, rfl, hok⟩ := run_add_ok_obj h
  refine s_add ?_
  unfold AddOk at hok ⊢
  split at hok
  · rename_i blk hb
    obtain ⟨blk', hb', e⟩ := hk b blk hb hok.1
    obtain ⟨e1, e2, -⟩ := Tree.block_but_parent e
    rw [hb']
    dsimp only
    rw [e1, e2]
    exact hok
  · exact hok.elim

theorem Grow.liveKept {init : Achates.M Unit} {n : Nat} {q1 : Ptr} {v : List Aeneas.Std.U8}
    (h : Grow init m p q n q1 v M) : LiveKept (memWithout m p q) M := fun i blk hb hl =>
  have ⟨h1, h2⟩ := without_blk hb hl
  h.kept i blk h2 h1

/-- A string of the tree is a string of the caller's, apart from the
buffer. -/
theorem without_region {bs : List Aeneas.Std.U8} (h : Region (memWithout m p q) r bs) :
    Region m r bs ∧ TaApartPtr p q r := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  obtain ⟨h1, h2⟩ := without_blk hb hl
  refine ⟨⟨b, o, blk, rfl, h1, hl, h0, hsz, hd⟩, ?_, ?_⟩
  · rintro b1 o1 _ _ rfl h
    cases h
    exact fun e => h2 (.inl (congrArg some e))
  · rintro b1 o1 _ _ rfl h
    cases h
    exact fun e => h2 (.inr (congrArg some e))

/-- The string without what comes after its first NUL. -/
theorem without_cstr {s : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {k : Int}
    (h : CStrField (memWithout m p q) r k s.val) :
    ∃ c z, FieldIs (memWithout m p q) r k Ptr c ∧ IsCStr m c z ∧ TaApartPtr p q c ∧
      z.val = Loop.cnt s.val := by
  obtain ⟨c, hf, hr⟩ := h
  obtain ⟨h1, h2⟩ := without_region hr
  obtain ⟨z, hz, hv⟩ := bstr0_ok (Aeneas.Std.alloc.vec.Vec.deref s)
  rw [Tree.deref_val] at hv
  refine ⟨c, z, hf, IsCStr.content (s := Aeneas.Std.alloc.vec.Vec.deref s) ?_ hz, h2, hv⟩
  show Region m c _
  rwa [Tree.deref_val]

end

/-! ## A callee that appends -/

section
variable {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot} {t : List Aeneas.Std.U8}
  {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}

/-- What the theorem of a function that appends says of the buffer. -/
def Grows (p q : Ptr) (M : Mem) (_ : β) (M' : Mem) (y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Prop :=
  TaGrown M M' p q ∧ ∃ q', TaBstr M' p q' y.val ∧ TaFits M' q' y.val.length ∧ TaFresh M q q'

/-- A call of a function that appends `u`, by its theorem. -/
theorem Sim.append_call {c : Nat → Achates.M β} {k : Nat → β → Achates.M α} (hF : Fixed init p)
    (hL : Loose fr) (h : Held init m p q fr t M) {u : List Aeneas.Std.U8}
    (hc : ∀ q1 (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), w.val = t →
      St (Grow init m p q fr.length q1 w.val) m.blocks.size fr M →
      ∃ rc y, Equal (Grows p q1 M) c M rc ∧ rc = .ok y ∧ y.val = t ++ u)
    (hfm : FuelMono c)
    (hk : ∀ M' a, Held init m p q fr (t ++ u) M' → Sim P (fun f => k f a) M' r) :
    Sim P (fun f => c f >>= k f) M r := by
  obtain ⟨q1, w, hw, hS⟩ := h
  obtain ⟨rc, y, hy, he, hyv⟩ := hc q1 w hw hS
  refine Sim.call_ok hy hfm he ?_
  rintro a M' ⟨hg, q', h1, h2, h3⟩
  exact hk M' a ⟨q', y, hyv, hS.grew hF hL hg h1 h2 h3⟩

/-- The end of a function with no locals. -/
theorem Held.grown {y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : Held init m p q [] y.val M) :
    TaGrown m M p q ∧
      ∃ q', TaBstr M p q' y.val ∧ TaFits M q' y.val.length ∧ TaFresh m q q' := by
  obtain ⟨y', hy, M', hrun, hR⟩ := h.left (a := ()) (ps := []) rfl
  cases hrun
  cases Aeneas.Std.Result.ok_injective hy
  exact hR

end

/-! ## More fuel in a function that calls itself -/

/-- `c`, which runs out with no fuel, calls itself with one fuel less. -/
theorem FuelMono.of_rec {ι α : Type} {c : Nat → ι → Achates.M α}
    (h0 : ∀ i m, (c 0 i).run m = .error .outOfFuel)
    (hs : ∀ n, (∀ i, FuelLe (c n i) (c (n + 1) i)) → ∀ i, FuelLe (c (n + 1) i) (c (n + 2) i))
    (i : ι) : FuelMono fun f => c f i := by
  have : ∀ n i, FuelLe (c n i) (c (n + 1) i) := by
    intro n
    induction n with
    | zero => exact fun i m => .inl (h0 i m)
    | succ n ih => exact hs n ih
  exact fun n => this n i

theorem Equal.succ {α β : Type} {R : α → Mem → β → Prop} {c : Nat → Achates.M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R (fun f => c (f + 1)) m r) : Equal R c m r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact h g (by omega)

theorem FuelLe.ite {α : Type} {p : Prop} [Decidable p] {a a' b b' : Achates.M α}
    (h1 : FuelLe a a') (h2 : FuelLe b b') :
    FuelLe (if p then a else b) (if p then a' else b') := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]; exact h1
  · rw [ite_eq_right h, ite_eq_right h]; exact h2

open Lean Elab Tactic Meta in
/-- `fuel_le` for the body of a function that calls itself, or of one of
two that call each other: such a call is by one of the hypotheses `ihs`. -/
partial def fuelLeRec (ihs : Array (TSyntax `ident)) : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOfArity ``Equiv.FuelLe 3 do throwError "fuel_le_rec: not a FuelLe goal: {t}"
  let l := (t.getArg! 1).consumeMData
  let r := (t.getArg! 2).consumeMData
  let again (tac : TSyntax `tactic) : TacticM Unit := focus do
    evalTactic tac
    allGoals (fuelLeRec ihs)
  let (l', r') := (Equiv.fuelZeta l, Equiv.fuelZeta r)
  if l' != l || r' != r then
    let g ← getMainGoal
    let g' ← g.replaceTargetDefEq (mkAppN (t.getAppFn) #[t.getArg! 0, l', r'])
    replaceMainGoal [g']
    fuelLeRec ihs
    return
  if l.isAppOfArity ``Bind.bind 6 then
    again (← `(tactic| refine Equiv.FuelLe.bind ?_ (fun _ => ?_)))
    return
  if l.isAppOf ``ForIn.forIn then
    again (← `(tactic| first
      | refine Equiv.FuelLe.forIn_fuel (fun _ _ => ?_)
      | refine Equiv.FuelLe.forIn_once (fun _ _ => ?_)))
    return
  if l.isAppOf ``ite then
    again (← `(tactic| refine Equiv.FuelLe.ite ?_ ?_))
    return
  evalTactic (← `(tactic| first $[| with_reducible apply $ihs]* | fuel_le))

elab "fuel_le_rec " ihs:ident+ : tactic => fuelLeRec ihs

end Equiv
