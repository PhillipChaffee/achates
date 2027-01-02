import Equiv.LoopFrame
import Equiv.SeenSteps
import Equiv.SimNames

/-!
# Lists of names from a world that goes on

The calls that give a list, and the rest of a function past its last call
outside: from there on the C side leaves the world alone, so its end is seen
as the state the port had then (`Sim.rest`).
-/

namespace Equiv
open Achates

variable {α γ H : Type} {sees : Nat → H → Prop} {m M : Mem}

/-- From `m` on the C side calls nothing outside: at the end the number is
still seen as the state `h` the port had here. -/
theorem Sim.rest {P : α → Mem → Aeneas.Std.Result γ → Prop} {c : Nat → Achates.M α} {r : Aeneas.Std.Result γ} {h : H}
    (hw : sees m.world h) (hc : ∀ f, Inward (c f))
    (hs : Sim (fun a m' r => sees m'.world h → P a m' r) c m r) : Sim P c m r := by
  rcases hs with ⟨n, a, m', e, hP⟩ | hs | hs
  · exact .inl ⟨n, a, m', e, hP (seen_carry hw (hc n _ _ _ (e n (Nat.le_refl n))))⟩
  · exact .inr (.inl hs)
  · exact .inr (.inr hs)

/-- `Sim.loop_bind` in a world that goes on: `state` is the port's state in
the state `s` of its loop. -/
theorem Sim.loop_bind_seen {σ δ α β : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {rg : σ → Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ}
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (Q : β → Mem → Aeneas.Std.Result γ → Prop) (state : σ → H)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hw : sees m.world (state s)) (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s → sees m.world (state s) →
      Sim (Round Q (fun s => rg s >>= rk) (fun b m s => Inv b m s ∧ sees m.world (state s)) μ (μ s))
        (fun f => body f () b) m (rg s >>= rk))
    (hk : ∀ b m', Q b m' (rg s >>= rk) → Sim P (fun f => k f b) m' (rg s >>= rk)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (rg s >>= rk) :=
  Sim.loop_bind (fun b m s => Inv b m s ∧ sees m.world (state s)) μ Q ⟨hI, hw⟩ (fun b m s h => hbody b m s h.1 h.2) hk

/-- `Sim.fill_loop_world` in a world that goes on. -/
theorem Sim.fill_loop_world_seen {σ α β : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {rg : σ → Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec × H)}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec × H → Aeneas.Std.Result γ}
    {qs : List (Nat × List NameVec)} (K : Nat) (num : β → I32) (arr : β → Ptr)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (state : σ → H)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hw : sees M.world (state s)) (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s → sees M.world (state s) →
      Sim (Round (fun b M r => ∃ w h, r = rk (w, h) ∧ NamesFilled m qs (num b) (arr b) M w ∧
          w.val.length ≤ K ∧ sees M.world h)
        (fun s => rg s >>= rk) (fun b M s => Inv b M s ∧ sees M.world (state s)) μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M w h, NamesFilled m qs (num b) (arr b) M w → w.val.length ≤ K → sees M.world h →
      Sim P (fun f => k f b) M (rk (w, h))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind_seen Inv μ _ state hw hI hbody fun b M h => by
    obtain ⟨w, h, hr, h1, h2, h3⟩ := h
    rw [hr]
    exact hk b M w h h1 h2 h3

/-- A loop after which the C side has the value `val`, which the port's loop
gives with the state of the world, and `G` holds of the memory. -/
theorem Sim.value_loop {σ δ α β : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {rg : σ → Aeneas.Std.Result (δ × H)} {rk : δ × H → Aeneas.Std.Result γ} (val : β → δ) (G : Mem → Prop)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s →
      Sim (Round (fun b M r => ∃ h, r = rk (val b, h) ∧ G M) (fun s => rg s >>= rk) Inv μ (μ s))
        (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M h, G M → Sim P (fun f => k f b) M (rk (val b, h))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind Inv μ _ hI hbody fun b M ⟨h, hr, hG⟩ => by
    rw [hr]
    exact hk b M h hG

/-- `Sim.value_loop` in a world that goes on. -/
theorem Sim.value_loop_seen {σ δ α β : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {rg : σ → Aeneas.Std.Result (δ × H)} {rk : δ × H → Aeneas.Std.Result γ} (val : β → δ) (G : Mem → Prop)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (state : σ → H)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hw : sees M.world (state s)) (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s → sees M.world (state s) →
      Sim (Round (fun b M r => ∃ h, r = rk (val b, h) ∧ G M ∧ sees M.world h) (fun s => rg s >>= rk)
        (fun b M s => Inv b M s ∧ sees M.world (state s)) μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M h, G M → sees M.world h → Sim P (fun f => k f b) M (rk (val b, h))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.loop_bind_seen Inv μ _ state hw hI hbody fun b M ⟨h, hr, hG, h1⟩ => by
    rw [hr]
    exact hk b M h hG h1

/-- `Sim.names_call` in a world that goes on. -/
theorem Sim.names_call_seen {P : α → Mem → Aeneas.Std.Result γ → Prop} {kn : Nat} {p : Ptr} {l : List NameVec} {n : Nat} {e : Bool}
    {qs : List (Nat × List NameVec)} {c : Nat → Achates.M Ptr}
    {k : Nat → Ptr → Achates.M α}
    {rc : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec × H)}
    {rk : Aeneas.Std.alloc.vec.Vec NameVec × H → Aeneas.Std.Result γ}
    (h : NamesHeld m p l n e qs M)
    (hc : Equal (fun r m' y => NewNames kn M m' r y.1.val ∧ sees m'.world y.2) c M rc) (hf : FuelMono c)
    (hk : ∀ b M' y h', NamesHeld m p l n e ((b, y.val) :: qs) M' → Names kn y.val → sees M'.world h' →
      Sim P (fun f => k f (.obj b 0)) M' (rk (y, h'))) :
    Sim P (fun f => c f >>= k f) M (rc >>= rk) := by
  refine Sim.call hc hf ?_
  rintro a M' ⟨y, h'⟩ - ⟨hN, hw⟩
  obtain ⟨b, rfl, hH, hy⟩ := h.call hN
  exact hk b M' y h' hH hy hw

end Equiv

namespace Equiv.SimTactic

open Lean Elab Tactic

set_option hygiene false in
/-- The call of one of `hs`, which gives a new list: its block `b`, the
memory after it, the port's list `v`, its state `h` and what is known of the
list (`hv`). -/
macro "names_ask " "[" hs:ident,* "]" " as " b:ident M:ident v:ident h:ident hv:ident : tactic => `(tactic| (
  if_seen (refine Equiv.Sim.names_call_seen hH (by names_theorem [$hs,*]) (by sim_fuel_mono) (fun $b $M $v $h hH $hv h_sees => ?_))
  else (refine Equiv.Sim.names_call hH (by names_theorem [$hs,*]) (by sim_fuel_mono) (fun $b $M $v $h hH $hv => ?_))))

/-- `refine t` for a rule `R` of a loop, `t` its application, whose like for
a world that goes on is `R_seen`: that one is used where something is known
of the world, with the port's state `st` of a turn. -/
elab "seen_loop " st:term:max t:term : tactic => do
  let `($rule:ident $args*) := t | throwError "seen_loop: no rule with its arguments"
  let seen := mkIdent (rule.getId.appendAfter "_seen")
  if (← seenHyp).isNone then evalTactic (← `(tactic| refine $t))
  else evalTactic (← `(tactic| refine $seen (state := $st) (hw := $(mkIdent `h_sees)) $args*))

/-- What the goal assumes of the world, as `h_sees`. -/
elab "seen_intro" : tactic => do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  unless t.isArrow do return
  if let some d ← seenHyp then replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
  evalTactic (← `(tactic| intro $(mkIdent `h_sees):ident))

set_option hygiene false in
/-- Past the last call outside, in a function or in one turn of a loop: the
rest is as for one memory, up to its end (`seen_leaf`, `seen_yield`), which
knows how the world is seen there. -/
macro "seen_rest" : tactic => `(tactic|
  if_seen (refine Equiv.Sim.rest h_sees (fun _ => by inward) ?_; clear h_sees) else (skip))

set_option hygiene false in
/-- The end of a path of a function, whose relation `h` proves. -/
macro "seen_leaf " h:term:max : tactic => `(tactic| (
  refine Equiv.Sim.leaf ?_
  seen_intro
  seen_end
  exact $h))

set_option hygiene false in
/-- The end of a turn of a loop that goes on with the port's state `s`, for
which `h` proves the invariant and `lt` that it is nearer the end. -/
macro "seen_yield " s:term:max h:term:max lt:term:max : tactic => `(tactic| (
  refine Equiv.Sim.leaf ?_
  seen_intro
  if_seen (exact Equiv.Round.yield $s rfl ⟨$h, h_sees⟩ $lt) else (exact Equiv.Round.yield $s rfl $h $lt)))

set_option hygiene false in
/-- The end of a loop: `hs` are the parts of what holds after it, to which
how the world is seen comes last. -/
macro "seen_done " "⟨" hs:term,* "⟩" : tactic => do
  let hs := hs.getElems
  `(tactic| (
    refine Equiv.Sim.leaf ?_
    seen_intro
    if_seen (exact Equiv.Round.done ⟨$[$hs],*, h_sees⟩) else (exact Equiv.Round.done ⟨$[$hs],*⟩)))

end Equiv.SimTactic
