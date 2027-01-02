import Equiv.LoopFrame
import Equiv.SeenSteps
import Equiv.SimNames

/-!
# Lists of names from a world that goes on

The calls that give a list, and the rest of a function past its last call
outside: from there on the C side leaves the world alone, so its end is seen
as the state the port had then (`Sim.rest_seen`).
-/

namespace Equiv
open Achates

variable {α γ H : Type} {sees : Nat → H → Prop} {m M : Mem}

/-- From `m` on the C side calls nothing outside, and the port returns the
state `h` it has. -/
theorem Sim.rest_seen {R : α → Mem → γ → Prop} {c : Nat → Achates.M α} {r : Aeneas.Std.Result γ} {h : H}
    {state : γ → H} (hw : sees m.world h) (hc : ∀ f, Inward (c f)) (hr : ∀ y, r = .ok y → state y = h)
    (hs : Sim (Ret R) c m r) : Sim (Ret fun a m' y => R a m' y ∧ sees m'.world (state y)) c m r := by
  rcases hs with ⟨n, a, m', e, y, hy, hR⟩ | hs | hs
  · refine .inl ⟨n, a, m', e, y, hy, hR, ?_⟩
    rw [hr y hy]
    exact seen_carry hw (hc n _ _ _ (e n (Nat.le_refl n)))
  · exact .inr (.inl hs)
  · exact .inr (.inr hs)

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

open Lean in
set_option hygiene false in
/-- The call of one of `hs`, which gives a new list: its block `b`, the
memory after it, the port's list `v`, its state `h` and what is known of the
list (`hv`). -/
macro "names_ask " "[" hs:ident,* "]" " as " b:ident M:ident v:ident h:ident hv:ident : tactic => `(tactic| (
  if_seen (refine Equiv.Sim.names_call_seen hH (by names_theorem [$hs,*]) (by sim_fuel_mono) (fun $b $M $v $h hH $hv h_sees => ?_))
  else (refine Equiv.Sim.names_call hH (by names_theorem [$hs,*]) (by sim_fuel_mono) (fun $b $M $v $h hH $hv => ?_))))

open Lean in
set_option hygiene false in
/-- Past the last call outside: how the world is seen at the end is known
now, and the rest of the proof is as for one memory. -/
macro "seen_rest" : tactic => `(tactic|
  if_seen (
    refine Equiv.Sim.rest_seen h_sees (fun _ => by inward) (by
      intro y hy
      repeat (obtain ⟨_, _, hy⟩ := Equiv.bind_eq_ok hy)
      cases Aeneas.Std.Result.ok_injective hy
      rfl) ?_
    clear h_sees)
  else (skip))

end Equiv.SimTactic
