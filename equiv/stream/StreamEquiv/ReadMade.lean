import StreamEquiv.FreeMade
import StreamEquiv.LocalArgs
import StreamEquiv.TreeGather

/-!
# A stream made, read and freed by one function

`stream_read_file2` makes a stream (`Made`), reads all of it into a talloc
allocation of its caller's (`Handed`) and frees the stream. `MadeOver` is the
memory of such a function while it has the stream, `MadeLeft` its memory once
the stream is freed, and `FileGot` what its caller gets.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv
open Achates

/-! ## An allocation the model refuses -/

open Classical in
/-- `x`, undefined where `B` holds and the model refuses an allocation. -/
noncomputable def roomy {α : Type} (B : Prop) (x : M α) : M α := fun m =>
  if B ∧ ∃ n : Nat, x.run m = .error (.unsupported s!"allocation of {n} bytes") then .error (.ub "an allocation the model refuses")
  else x.run m

theorem RoomLe.roomy {α : Type} {B : Prop} (x : M α) : RoomLe B x (roomy B x) := by
  intro m
  by_cases h : B ∧ ∃ n : Nat, x.run m = .error (.unsupported s!"allocation of {n} bytes")
  · exact .inl h
  · exact .inr (by change _ = Equiv.roomy B x m; unfold Equiv.roomy; rw [if_neg h])

/-- A callee that may be refused an allocation: its caller goes on where it is not. -/
theorem Sim.roomy {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}
    {B : Prop} {x : Nat → M β} {k : Nat → β → M α} (hm : FuelMono x) (h : (B → AsksRoom x m) → Sim P (fun f => x f >>= k f) m r) :
    Sim P (fun f => Equiv.roomy B (x f) >>= k f) m r := by
  by_cases ha : B → AsksRoom x m
  · have he : ∀ f, (Equiv.roomy B (x f) >>= k f).run m = (x f >>= k f).run m := fun f => by
      have : (Equiv.roomy B (x f)).run m = (x f).run m := by
        change Equiv.roomy B (x f) m = _
        unfold Equiv.roomy
        rw [if_neg (fun ⟨hB, n, hn⟩ => ha hB f n hn)]
      rw [StateT.run_bind, StateT.run_bind, this]
    have h := h ha
    unfold Sim at h ⊢
    simpa only [he] using h
  · unfold AsksRoom at ha
    push_neg at ha
    obtain ⟨hB, f0, n, hn⟩ := ha
    have hall : ∀ f, f0 ≤ f → (x f).run m = .error (.unsupported s!"allocation of {n} bytes") := by
      intro f hf
      induction f, hf using Nat.le_induction with
      | base => exact hn
      | succ f _ ih =>
        rcases hm f m with h1 | h1
        · rw [ih] at h1; cases h1
        · rw [← h1, ih]
    refine .inr (.inl ⟨f0, fun f hf => ⟨.ub "an allocation the model refuses", ?_, trivial⟩⟩)
    have : (Equiv.roomy B (x f)).run m = .error (.ub "an allocation the model refuses") := by
      change Equiv.roomy B (x f) m = _
      unfold Equiv.roomy
      rw [if_pos ⟨hB, n, hall f hf⟩]
    rw [StateT.run_bind, this]
    rfl

namespace RoomTactic
open Lean Elab Tactic Meta

/-- On `Sim P c m r`, given `h : B → AsksRoom c m`: goes on with `roomy B (f ..)` for each call of the
function `f` in `c`, which returns a struct. -/
elab "room_in " f:ident h:term : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isAppOf ``Equiv.Sim do throwError "room_in: not a Sim goal"
  let args := t.getAppArgs
  let cn : Name ← resolveGlobalConstNoOverload f
  let c := args[args.size - 3]!
  let B ← premise ⟨h⟩
  let c' := c.replace fun e =>
    if e.isApp && e.isAppOf cn then some (mkApp3 (mkConst ``Equiv.roomy) (mkConst ``Achates.Agg) B e) else none
  let c' ← Term.exprToSyntax c'
  evalTactic (← `(tactic| refine Equiv.Sim.asks_room (c' := $c') $h (fun _ => ?_) ?_))

/-- On `Sim P c m r`: `c` without its `let`s and join points, for a short function whose tail
is repeated in few branches. -/
elab "no_joins" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Equiv.Sim do throwError "no_joins: not a Sim goal"
  let args := t.getAppArgs
  let i := args.size - 3
  let c' ← Meta.transform args[i]! (pre := fun e => do
    if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v).headBeta
    let e' := e.headBeta
    return if e' == e then .continue else .visit e')
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! i c'))]

end RoomTactic

/-- An `if` at the head of a part. -/
theorem Sim.true_in {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ} {c : Prop} [Decidable c]
    {x y : Nat → M β} {k : Nat → β → M α} (hc : c) (h : Sim P (fun f => x f >>= k f) m r) :
    Sim P (fun f => (if c then x f else y f) >>= k f) m r := by
  simpa only [if_pos hc] using h

theorem Sim.false_in {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ} {c : Prop} [Decidable c]
    {x y : Nat → M β} {k : Nat → β → M α} (hc : ¬ c) (h : Sim P (fun f => y f >>= k f) m r) :
    Sim P (fun f => (if c then x f else y f) >>= k f) m r := by
  simpa only [if_neg hc] using h

/-- `RoomLe B x y`, where `y` is `x` with calls `f ..` as `roomy B (f ..)`. -/
macro "room_same" : tactic => `(tactic| (dsimp only; repeat' first
  | with_reducible exact Equiv.RoomLe.refl _
  | with_reducible exact Equiv.RoomLe.roomy _
  | with_reducible refine Equiv.RoomLe.bind ?_ fun _ => ?_
  | with_reducible refine Equiv.RoomLe.ite ?_ ?_))

namespace StreamGen
open rmpv_stream

/-! ## What the caller gets -/

/-- The value of the `struct bstr`. -/
def BytesAre (a : Agg) (o : Option (Nat × List Aeneas.Std.U8)) : Prop :=
  match o with
  | none => a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 0)
  | some (nb, t) => a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj nb 0) ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 t.length)

/-- What a function called at `m` that reads a file returns: the bytes of the
port's vector and a NUL in one new allocation under `ctx`, or `{NULL, 0}`. No
byte of the caller's is changed, and all else that is new and lives is the
world's own. -/
def FileGot (m : Mem) (ctx : Ptr) (a : Agg) (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (m' : Mem) : Prop :=
  (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧ m.blocks.size ≤ m'.blocks.size ∧ ParentsIn m' ∧
    match o with
    | none => (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 0)) ∧
        ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true → WorldBlock blk ∧ blk.parent = none
    | some t => ∃ nb, (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj nb 0) ∧
          Agg.get U64 a 8 = .ok (UInt.ofNat 64 t.val.length)) ∧ m.blocks.size ≤ nb ∧
        Alloced m' ctx nb (t.val.length + 1) ∧ Region m' (.obj nb 0) (t.val ++ [0#u8]) ∧
        ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
          i = nb ∨ WorldBlock blk ∧ blk.parent = none

/-! ## The memory of the function -/

/-- The memory of a function with `n` locals, called at `m`: the caller's
blocks are as they were, and `N` are blocks of its own. -/
structure Over (m : Mem) (n : Nat) (ctx : Ptr) (o : Option (Nat × List Aeneas.Std.U8)) (N : List Nat) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  parents : ParentsIn M
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → i < m.blocks.size + n → M.blocks[i]? = some blk → blk.parent = none
  got : ∀ nb t, o = some (nb, t) → m.blocks.size + n ≤ nb ∧ nb ∉ N ∧ Alloced M ctx nb (t.length + 1) ∧
    Region M (.obj nb 0) (t ++ [0#u8])
  own : ∀ i ∈ N, m.blocks.size + n ≤ i
  rest : ∀ (i : Nat) (blk : Block), m.blocks.size + n ≤ i → M.blocks[i]? = some blk → blk.live = true →
    (∃ r ∈ N, InTree M r i) ∨ (∃ t, o = some (i, t)) ∨ (WorldBlock blk ∧ blk.parent = none)

section
variable {init : Achates.M Unit} {wd : World} {K K' : Nat → Prop} {d n : Nat} {ctx : Ptr} {o : Option (Nat × List Aeneas.Std.U8)}
  {N N' : List Nat} {m M M' : Mem} {fr : List Slot} {p : Ptr} {v v' : stream_h.Stream}

theorem meta_of {f b : Block} (h : { f with data := b.data } = b) :
    f.live = b.live ∧ f.kind = b.kind ∧ f.parent = b.parent ∧ f.dtor = b.dtor := by
  have h1 := congrArg Block.live h
  have h2 := congrArg Block.kind h
  have h3 := congrArg Block.parent h
  have h4 := congrArg Block.dtor h
  exact ⟨h1, h2, h3, h4⟩

theorem Over.touch (h : Over m n ctx o N M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hf : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Over m n ctx o N { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hget : ∀ i, i ≠ m.blocks.size + j → (M.blocks.modify (m.blocks.size + j) f)[i]? = M.blocks[i]? := fun i hi => by
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  have hall : ∀ (i : Nat) (blk : Block), (M.blocks.modify (m.blocks.size + j) f)[i]? = some blk → ∃ blk0 : Block, M.blocks[i]? = some blk0 ∧
      blk.parent = blk0.parent ∧ blk.live = blk0.live := by
    intro i blk hb
    by_cases hi : i = m.blocks.size + j
    · subst hi
      rw [Array.getElem?_modify, if_pos rfl] at hb
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ⟨b, hb', (meta_of (hf b hb')).2.2.1, (meta_of (hf b hb')).1⟩
    · rw [hget i hi] at hb; exact ⟨blk, hb, rfl, rfl⟩
  have hs := h.size
  refine ⟨by simpa using hs, fun i hi => (hget i (by omega)).trans (h.old i hi), fun i hi hl q hq => ?_,
    fun i blk h1 h2 hb => ?_, fun nb t he => ?_, h.own, fun i blk hi hb hl => ?_⟩
  · obtain ⟨b, h1, h2, h3⟩ := hall i _ (Array.getElem?_eq_getElem hi)
    obtain ⟨h4, rfl⟩ := Array.getElem?_eq_some_iff.mp h1
    have := h.parents i h4 (h3 ▸ hl) q (h2 ▸ hq)
    simpa using this
  · obtain ⟨b, h3, h4, -⟩ := hall i _ hb
    exact h4.trans (h.bare i b h1 h2 h3)
  · obtain ⟨g1, g2, ⟨g3, g4⟩, g5⟩ := h.got nb t he
    have hb := hget nb (by omega)
    refine ⟨g1, g2, ⟨?_, fun i hi hl hp => ?_⟩, region_of_block hb g5⟩
    · obtain ⟨blk, k1, k2⟩ := g3; exact ⟨blk, hb.trans k1, k2⟩
    · obtain ⟨b, h1, h2, h3⟩ := hall i _ (Array.getElem?_eq_getElem hi)
      obtain ⟨h4, rfl⟩ := Array.getElem?_eq_some_iff.mp h1
      exact g4 i h4 (h3 ▸ hl) (h2 ▸ hp)
  · rw [hget i (by omega)] at hb
    refine (h.rest i blk hi hb hl).imp_left fun ⟨r, hr, ht⟩ => ⟨r, hr, inTree_keep ht fun i b hb hp => (hget i fun he => ?_).trans hb⟩
    subst he
    exact hp (h.bare _ b (by omega) (by omega) hb)

/-- The stream the function has. -/
structure MadeOver (init : Achates.M Unit) (wd : World) (K' : Nat → Prop) (d : Nat) (m : Mem) (n : Nat) (ctx : Ptr)
    (o : Option (Nat × List Aeneas.Std.U8)) (p : Ptr) (v : stream_h.Stream) (N : List Nat) (M : Mem) : Prop where
  over : Over m n ctx o N M
  kept : KeptIn init K' M
  off : ∀ i, m.blocks.size ≤ i → i < m.blocks.size + n → ¬ K' i
  tree : Tree wd K' d M p v N

theorem MadeOver.touch (h : MadeOver init wd K' d m n ctx o p v N M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hf : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    MadeOver init wd K' d m n ctx o p v N { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hm : Moved M { M with blocks := M.blocks.modify (m.blocks.size + j) f } [m.blocks.size + j] [m.blocks.size + j] Nowhere := by
    refine ⟨by simp, fun i hi hn => ⟨M.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩, fun i hi => .inl hi, fun i hi hn => (hn hi).elim,
      fun i hi hs => by simp at hi; omega, fun i hi hl => ?_, fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩
    · rw [Array.getElem?_modify, if_neg (fun h => hn (by simp [h]))]; exact Array.getElem?_eq_getElem hi
    · have hi' : i < M.blocks.size := by simpa using hi
      refine .inl ⟨hi', ?_⟩
      by_cases he : i = m.blocks.size + j
      · subst he
        have := meta_of (hf M.blocks[m.blocks.size + j] (Array.getElem?_eq_getElem hi'))
        have he : (M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]'hi = f M.blocks[m.blocks.size + j] := by
          rw [Array.getElem_modify, if_pos rfl]
        change ((M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]'hi).live = true at hl
        rw [he] at hl
        change M.blocks[m.blocks.size + j].live = true ∧ ((M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]'hi).kind = _ ∧
          ((M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]'hi).parent = _ ∧ ((M.blocks.modify (m.blocks.size + j) f)[m.blocks.size + j]'hi).dtor = _
        rw [he]
        exact ⟨this.1 ▸ hl, this.2⟩
      · have he : (M.blocks.modify (m.blocks.size + j) f)[i]'hi = M.blocks[i] := by rw [Array.getElem_modify, if_neg (Ne.symm he)]
        change ((M.blocks.modify (m.blocks.size + j) f)[i]'hi).live = true at hl
        rw [he] at hl
        change M.blocks[i].live = true ∧ ((M.blocks.modify (m.blocks.size + j) f)[i]'hi).kind = _ ∧
          ((M.blocks.modify (m.blocks.size + j) f)[i]'hi).parent = _ ∧ ((M.blocks.modify (m.blocks.size + j) f)[i]'hi).dtor = _
        rw [he]
        exact ⟨hl, rfl, rfl, rfl⟩
    · change ((M.blocks.modify (m.blocks.size + j) f)[q]'hq').live = false at hd
      rw [Array.getElem_modify] at hd
      split at hd
      · rename_i he
        subst he
        rw [(meta_of (hf _ (Array.getElem?_eq_getElem hq))).1, hl] at hd
        cases hd
      · rw [hl] at hd; cases hd
  have hK : ∀ i ∈ [m.blocks.size + j], ¬ K' i := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact h.off _ (by omega) (by omega)
  refine ⟨h.over.touch hj hf, h.kept.moved hm hK (fun _ _ h => h.elim), h.off,
    h.tree.moved hm (h.kept.off hK fun _ _ h => h.elim) fun i hi => ⟨fun hc => ?_, fun _ h => h.elim⟩⟩
  obtain rfl := List.mem_singleton.mp hc
  have := h.over.own _ hi
  omega

theorem Over.frame {W : Mem → Prop} (hS : St W m.blocks.size fr M) (hs : ∀ i, m.blocks.size ≤ i → i < m.blocks.size + fr.length → M'.blocks[i]? = M.blocks[i]?)
    {W' : Mem → Prop} (hW : W' M')
    (hk : ∀ (M : Mem) (j : Nat) (f : Block → Block), j < fr.length →
      (∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) → W' M →
      W' { M with blocks := M.blocks.modify (m.blocks.size + j) f }) : St W' m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    obtain ⟨blk, h1, h2⟩ := hS.slots j s hj
    have := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨blk, (hs _ (by omega) (by omega)).trans h1, h2⟩, hk⟩

/-- No tree of new blocks holds a block of the caller's or a local. -/
theorem Over.trees (h : Over m n ctx o N M) (hp : ParentsIn m) {r i : Nat} (hr : m.blocks.size + n ≤ r) (ht : InTree M r i) :
    m.blocks.size + n ≤ i := by
  induction ht with
  | root => exact hr
  | @child i j blk hb hl _ hq _ ih =>
    by_contra hc
    by_cases hi : i < m.blocks.size
    · have he := (h.old i hi).symm.trans hb
      rw [Array.getElem?_eq_getElem hi] at he
      cases he
      have := hp i hi hl j hq
      omega
    · rw [h.bare i blk (by omega) (by omega) hb] at hq
      cases hq

/-- `stream_create` made a stream. -/
theorem Made.over (hS : St (OnlyLocals m n) m.blocks.size fr M) (hn : fr.length = n) (hp : ParentsIn m) (hK : ∀ i, K i → i < m.blocks.size)
    (h : Made init wd K [] M M' p (some v)) :
    ∃ d K' N, (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧ St (MadeOver init wd K' d m n ctx none p v N) m.blocks.size fr M' := by
  obtain ⟨h1, h2, h3, d, K', N, h4, h5, h6, h7, h8, h9⟩ := h
  have hF := hS.world
  have hsz := hF.still.size
  have hO0 : Over m n ctx none (List.range' (m.blocks.size + n) M'.blocks.size) M' :=
    ⟨by omega, fun i hi => (h1 i (by omega)).trans (hF.still.old i hi), h3,
      fun i blk k1 k2 hb => hF.bare i blk k1 ((h1 i (by omega)).symm.trans hb), fun _ _ h => (nomatch h),
      fun i hi => (List.mem_range'_1.mp hi).1, fun i blk hi hb hl => .inl ⟨i, List.mem_range'_1.mpr ⟨hi, by
        have := (Array.getElem?_eq_some_iff.mp hb).1; omega⟩, .root⟩⟩
  have hN : ∀ i ∈ N, m.blocks.size + n ≤ i := fun i hi => by have := (h8 i hi).resolve_right (by simp); omega
  have hO : Over m n ctx none N M' := by
    refine ⟨hO0.size, hO0.old, h3, hO0.bare, fun _ _ h => (nomatch h), hN, fun i blk hi hb hl => ?_⟩
    by_cases hM : i < M.blocks.size
    · rw [h1 i hM] at hb
      rw [hF.still.past i blk hi hb] at hl
      cases hl
    · rcases h9 i blk (Nat.le_of_not_lt hM) hb hl with h | h
      · exact .inr (.inr h)
      · exact .inl h
  refine ⟨d, K', N, fun i hi => (h6 i hi).imp_right (by omega), Over.frame hS (fun i k1 k2 => h1 i (by omega)) ⟨hO, h4, fun i k1 k2 hi => ?_, h7⟩
    fun M j f hj hf hW => hW.touch (hn ▸ hj) hf⟩
  rcases h6 i hi with h | h
  · have := hK i h; omega
  · omega

/-- A callee that has the stream left it as `v'`, with the blocks `N'`. `mq` is the memory without the allocation returned. -/
theorem MadeOver.next (hS : St (MadeOver init wd K' d m n ctx none p v N) m.blocks.size fr M) (hn : fr.length = n) {mq : Mem}
    (hs : mq.blocks.size = M'.blocks.size) (hq : ∀ i, (∀ t, o ≠ some (i, t)) → M'.blocks[i]? = mq.blocks[i]?)
    (hdead : ∀ i t, o = some (i, t) → ∀ b, mq.blocks[i]? = some b → b.live = true → False) (hm : Moved M mq N N' Nowhere)
    (hp : ParentsIn M') (hT : Tree wd K' d M' p v' N')
    (hgot : ∀ nb t, o = some (nb, t) → M.blocks.size ≤ nb ∧ nb ∉ N' ∧ Alloced M' ctx nb (t.length + 1) ∧ Region M' (.obj nb 0) (t ++ [0#u8])) :
    St (MadeOver init wd K' d m n ctx o p v' N') m.blocks.size fr M' := by
  have hW := hS.world
  have hO := hW.over
  have hsz := hO.size
  have hne : ∀ i, i < M.blocks.size → ∀ t, o ≠ some (i, t) := fun i hi t he => by have := (hgot i t he).1; omega
  have hsame : ∀ i, i < M.blocks.size → i ∉ N → M'.blocks[i]? = M.blocks[i]? := fun i hi hn =>
    (hq i (hne i hi)).trans (hm.same hi hn fun _ h => h)
  have hms := hm.size
  have hback : ∀ r i, InTree mq r i → InTree M' r i := fun r i ht => by
    induction ht with
    | root => exact .root
    | @child i j b hb hl hk hp _ ih =>
      refine .child ((hq i fun t he => ?_).trans hb) hl hk hp ih
      obtain ⟨-, -, -, -⟩ := hgot i t he
      exact hdead i t he b hb hl
  have hnN : ∀ i, i < m.blocks.size + n → i ∉ N := fun i hi hc => by have := hO.own i hc; omega
  refine Over.frame hS (fun i k1 k2 => hsame i (by omega) (hnN i (by omega))) ⟨⟨by omega, fun i hi => (hsame i (by omega) (hnN i (by omega))).trans (hO.old i hi),
    hp, fun i blk k1 k2 hb => hO.bare i blk k1 k2 ((hsame i (by omega) (hnN i k2)).symm.trans hb), fun nb t he => ?_, fun i hi => ?_,
    fun i blk hi hb hl => ?_⟩, ?_, hW.off, hT⟩ fun M j f hj hf hW => hW.touch (hn ▸ hj) hf
  · obtain ⟨g1, g2⟩ := hgot nb t he
    exact ⟨by omega, g2⟩
  · rcases hm.own i hi with h | h
    · exact hO.own i h
    · omega
  · by_cases ho : ∃ t, o = some (i, t)
    · exact .inr (.inl ho)
    · by_cases hN' : i ∈ N'
      · exact .inl ⟨i, hN', .root⟩
      · have hb0 := hb
        rw [hq i (fun t he => ho ⟨t, he⟩)] at hb
        obtain ⟨hi', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        by_cases hiM : i < M.blocks.size
        · by_cases hiN : i ∈ N
          · rw [hm.lost i hiN hN' hi'] at hl; cases hl
          · rw [hm.same hiM hiN fun _ h => h] at hb
            rcases hO.rest i _ hi hb hl with ⟨r, hr, ht⟩ | ⟨_, h⟩ | h
            · obtain ⟨r', hr', ht'⟩ := hm.follow (fun r hr => (hW.tree.node.tals r hr).alone) hr ht hi' hl
              exact .inl ⟨r', hr', hback _ _ ht'⟩
            · cases h
            · exact .inr (.inr h)
        · rw [hm.fresh i hi' (Nat.le_of_not_lt hiM) hN'] at hl; cases hl
  · obtain ⟨k1, m0, k2, k3, k4⟩ := hW.kept
    have hKN : ∀ i, K' i → i ∉ N := fun i hi hc => (hW.tree.apart i hc).2 hi
    exact ⟨fun i hi => by have := k1 i hi; omega, m0, k2, ⟨by have := k3.1; omega, fun i hi =>
      (hsame i (k1 i (k4 i hi)) (hKN i (k4 i hi))).trans (k3.2 i hi)⟩, k4⟩

/-- A callee that only read. -/
theorem MadeOver.quiet (hS : St (MadeOver init wd K' d m n ctx none p v N) m.blocks.size fr M) (hn : fr.length = n) (hu : Unchanged M M') :
    St (MadeOver init wd K' d m n ctx none p v N) m.blocks.size fr M' := by
  have hm : ∀ A, Moved M M' A A Nowhere := fun A => moved_unchanged hu A _
  have hW := hS.world
  exact MadeOver.next hS hn (o := none) (mq := M') rfl (fun _ _ => rfl) (fun _ _ h => (nomatch h)) (hm N) (hW.over.parents.moved (hm []))
    (hW.tree.moved (hm []) (hW.kept.off (by simp) fun _ _ h => h.elim) fun i _ => ⟨by simp, fun _ h => h.elim⟩) fun _ _ h => (nomatch h)

/-- `stream_read_complete` read it. -/
theorem MadeOver.read (hS : St (MadeOver init wd K' d m n ctx none p v N) m.blocks.size fr M) (hn : fr.length = n) {a : Agg}
    {ob : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : Handed wd K' d M p N Nowhere ctx a ob M' v') :
    ∃ N' o, (o.map Prod.snd = ob.map (·.val)) ∧ BytesAre a o ∧ St (MadeOver init wd K' d m n ctx o p v' N') m.blocks.size fr M' := by
  have hO := hS.world.over
  cases ob with
  | none =>
    obtain ⟨h1, N', h2, h3⟩ := h
    exact ⟨N', none, rfl, h1, MadeOver.next hS hn (o := none) (mq := M') rfl (fun _ _ => rfl) (fun _ _ h => (nomatch h)) h3 (hO.parents.moved h3) h2 fun _ _ h => (nomatch h)⟩
  | some t =>
    obtain ⟨nb, h1, h2, h3, h4, h5, N', h6, h7, h8⟩ := h
    refine ⟨N', some (nb, t.val), rfl, h1, MadeOver.next hS hn (mq := without M' nb) (without_size _ _) (fun i hi => ?_) (fun i u he b hb hl => ?_) h8 h4 h6 ?_⟩
    · rw [without_get, if_neg (fun he => hi t.val (by rw [he]))]
    · cases he
      rw [without_get, if_pos rfl] at hb
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      cases hl
    · rintro _ _ he
      cases he
      exact ⟨h2, h7, h3, h5⟩

/-- `free_stream` frees it. -/
theorem MadeOver.freed (hS : St (MadeOver init wd K' d m n ctx o p v N) m.blocks.size fr M) (hn : fr.length = n) (hp : ParentsIn m)
    (hc : ∀ q, parentOf ctx = some q → q < m.blocks.size) :
    ∃ rs, Chain_free_stream wd.names wd.cbs M p (some v) rs ∧ ∀ M', Freed M M' rs → St (Over m n ctx o []) m.blocks.size fr M' := by
  have hW := hS.world
  have hO := hW.over
  have hsz := hO.size
  obtain ⟨rs, g1, g2, g3⟩ := hW.tree.closable
  refine ⟨rs, g3, fun M' hF => ?_⟩
  have hin : ∀ i, i < m.blocks.size + n → ∀ r ∈ rs, ¬ InTree M r i := fun i hi r hr ht => by
    have := hO.trees hp (hO.own r (g1 r hr).1) ht
    omega
  have hsame : ∀ i, i < m.blocks.size + n → M'.blocks[i]? = M.blocks[i]? := fun i hi => hF.2.1 i (by omega) (hin i hi)
  have hms := hF.1
  refine Over.frame hS (fun i k1 k2 => hsame i (by omega)) ⟨by omega, fun i hi => (hsame i (by omega)).trans (hO.old i hi), fun i hi hl q hq => ?_,
    fun i blk k1 k2 hb => hO.bare i blk k1 k2 ((hsame i k2).symm.trans hb), fun nb t he => ?_, fun i hi => (nomatch hi),
    fun i blk hi hb hl => ?_⟩ fun M j f hj hf hW => hW.touch (hn ▸ hj) hf
  · obtain ⟨hb, -⟩ := freed_live hF (Array.getElem?_eq_getElem hi) hl
    obtain ⟨hi', hb'⟩ := Array.getElem?_eq_some_iff.mp hb
    exact Nat.lt_of_lt_of_le (hO.parents i hi' (by rw [hb']; exact hl) q (by rw [hb']; exact hq)) hF.1
  · obtain ⟨k1, k2, k3, k5⟩ := hO.got nb t he
    have hb := hF.2.1 nb k3.lt fun r hr ht => by
      have hr' := g1 r hr
      cases ht with
      | root => exact k2 hr'.1
      | child hb' _ _ hq ht =>
        obtain ⟨blk, e1, -, -, -, -, -, e2, -⟩ := k3.block
        obtain rfl := Option.some.inj (hb'.symm.trans e1)
        have := hO.trees hp (hO.own r hr'.1) ht
        have := hc _ (e2.symm.trans hq)
        omega
    refine ⟨k1, by simp, ⟨?_, fun i hi hl hq => ?_⟩, region_of_block hb k5⟩
    · obtain ⟨blk, e1, e2⟩ := k3.block; exact ⟨blk, hb.trans e1, e2⟩
    · obtain ⟨hb, -⟩ := freed_live hF (Array.getElem?_eq_getElem hi) hl
      obtain ⟨hi', hb'⟩ := Array.getElem?_eq_some_iff.mp hb
      exact k3.alone i hi' (by rw [hb']; exact hl) (by rw [hb']; exact hq)
  · obtain ⟨hb', hn'⟩ := freed_live hF hb hl
    rcases hO.rest i blk hi hb' hl with ⟨r0, h0, ht0⟩ | h | h
    · rcases hW.tree.node.tals r0 h0 with h | h
      · obtain ⟨r, hr, ht⟩ := g2 r0 h0 h
        exact absurd (inTree_trans ht ht0) (hn' r hr)
      · exact .inr (.inr (h.world_own ht0 hb'))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- There was none to free. -/
theorem Made.nothing (hS : St (OnlyLocals m n) m.blocks.size fr M) (hn : fr.length = n) (h : Made init wd K [] M M' p none) :
    ∀ M'', Freed M' M'' [] → St (Over m n ctx none []) m.blocks.size fr M'' := by
  obtain ⟨h1, h2, h3, -, h4⟩ := h
  intro M'' hF
  have hO := hS.world
  have hsz := hO.still.size
  have hms := hF.1
  have hsame : ∀ i, i < M.blocks.size → M''.blocks[i]? = M.blocks[i]? := fun i hi => (hF.2.1 i (by omega) (by simp)).trans (h1 i hi)
  refine Over.frame hS (fun i k1 k2 => hsame i (by omega)) ⟨by omega, fun i hi => (hsame i (by omega)).trans (hO.still.old i hi), fun i hi hl q hq => ?_,
    fun i blk k1 k2 hb => hO.bare i blk k1 ((hsame i (by omega)).symm.trans hb), fun _ _ h => (nomatch h), fun i hi => (nomatch hi),
    fun i blk hi hb hl => ?_⟩ fun M j f hj hf hW => hW.touch (hn ▸ hj) hf
  · obtain ⟨hb, -⟩ := freed_live hF (Array.getElem?_eq_getElem hi) hl
    obtain ⟨hi', hb'⟩ := Array.getElem?_eq_some_iff.mp hb
    exact Nat.lt_of_lt_of_le (h3 i hi' (by rw [hb']; exact hl) q (by rw [hb']; exact hq)) hF.1
  · obtain ⟨hb', -⟩ := freed_live hF hb hl
    by_cases hM : i < M.blocks.size
    · rw [h1 i hM] at hb'
      rw [hO.still.past i blk hi hb'] at hl
      cases hl
    · rcases h4 i blk (Nat.le_of_not_lt hM) hb' hl with h | ⟨r, hr, -⟩
      · exact .inr (.inr h)
      · cases hr

/-- The locals end, and the caller has the bytes. -/
theorem Over.pop (hS : St (Over m n ctx o []) m.blocks.size fr M) {a : Agg} (ha : BytesAre a o) {ob : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (ho : o.map Prod.snd = ob.map (·.val)) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ FileGot m ctx a ob M' := by
  have h := hS.world
  have hsz := h.size
  have hL : ∀ i, i ∈ (List.range n).map (m.blocks.size + ·) ↔ m.blocks.size ≤ i ∧ i < m.blocks.size + n := fun i => by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨a, h, e⟩ => by omega, fun h => ⟨i - m.blocks.size, by omega, by omega⟩⟩
  generalize hLe : (List.range n).map (m.blocks.size + ·) = L at hL
  have hget : ∀ i, i ∉ L → (killAll M L).blocks[i]? = M.blocks[i]? := fun i hi => by rw [killAll_get, if_neg hi]
  have hlive : ∀ (i : Nat) (blk : Block), (killAll M L).blocks[i]? = some blk → blk.live = true → i ∉ L := by
    intro i blk hb hl hi
    rw [killAll_get, if_pos hi] at hb
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.mp hb
    cases hl
  have hrest : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → (killAll M L).blocks[i]? = some blk → blk.live = true → (∃ t, o = some (i, t)) ∨ WorldBlock blk ∧ blk.parent = none := by
    intro i blk hi hb hl
    have hi' := hlive i blk hb hl
    rw [hget i hi'] at hb
    exact (h.rest i blk (Nat.le_of_not_lt fun h => hi' ((hL i).2 ⟨hi, h⟩)) hb hl).resolve_left (by simp)
  refine ⟨killAll M L, ?_, fun i hi => (hget i (fun h => by have := (hL i).1 h; omega)).trans (h.old i hi), by rw [killAll_size]; omega,
    fun i hi hl q hq => ?_, ?_⟩
  · rw [← run_popFrame_map, ← hLe, List.map_map]
    rfl
  · have hb := Array.getElem?_eq_getElem hi
    rw [hget i (hlive i _ hb hl)] at hb
    obtain ⟨h5, h6⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [killAll_size]
    exact h.parents i h5 (by rw [h6]; exact hl) q (by rw [h6]; exact hq)
  · cases ob with
    | none =>
      cases o with
      | some _ => cases ho
      | none => exact ⟨ha, fun i blk hi hb hl => (hrest i blk hi hb hl).resolve_left (by rintro ⟨_, h⟩; cases h)⟩
    | some t =>
      cases o with
      | none => cases ho
      | some x =>
        obtain ⟨nb, u⟩ := x
        obtain rfl : u = t.val := Option.some.inj ho
        obtain ⟨k1, -, k3, k5⟩ := h.got nb _ rfl
        have hb := hget nb (fun h => by have := (hL nb).1 h; omega)
        refine ⟨nb, ha, by omega, ⟨?_, fun i hi hl hq => ?_⟩, region_of_block hb k5, fun i blk hi hb hl => ?_⟩
        · obtain ⟨blk, e1, e2⟩ := k3.block; exact ⟨blk, hb.trans e1, e2⟩
        · have hb := Array.getElem?_eq_getElem hi
          rw [hget i (hlive i _ hb hl)] at hb
          obtain ⟨h5, h6⟩ := Array.getElem?_eq_some_iff.mp hb
          exact k3.alone i h5 (by rw [h6]; exact hl) (by rw [h6]; exact hq)
        · refine (hrest i blk hi hb hl).imp_left ?_
          rintro ⟨_, h⟩
          cases h
          rfl

end

end StreamGen
end Equiv
