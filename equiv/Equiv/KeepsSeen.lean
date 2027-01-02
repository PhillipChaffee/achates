import Equiv.Inward
import Equiv.Basic
import Equiv.Budget

/-!
# Functions that keep what is known of the world outside

`Inward` is for a function that calls nothing outside. A library function
that works on its arguments alone is not known to leave the number of the
world as it was: `KeepsSeen` says only that what is known of it holds after the
call, and passes that on to the functions that call it.
-/

namespace Equiv
open Achates

/-- Where `x` returns, `S` holds of the world outside if it did before. -/
def KeepsSeen {α : Type} (S : Nat → Prop) (x : M α) : Prop :=
  ∀ m a m', S m.world → x.run m = .ok (a, m') → S m'.world

theorem Inward.keeps_seen {α : Type} {S : Nat → Prop} {x : M α} (h : Inward x) : KeepsSeen S x :=
  fun m a m' hs hr => h m a m' hr ▸ hs

namespace KeepsSeen
variable {S : Nat → Prop}

theorem bind {α β : Type} {x : M α} {k : α → M β} (hx : KeepsSeen S x) (hk : ∀ a, KeepsSeen S (k a)) :
    KeepsSeen S (x >>= k) := by
  intro m b m' hs h
  rw [StateT.run_bind] at h
  cases hr : x.run m with
  | error e => rw [hr] at h; cases h
  | ok p =>
    rw [hr] at h
    exact hk p.1 p.2 b m' (hx m p.1 p.2 hs hr) h

theorem ite {α : Type} {p : Prop} [Decidable p] {x y : M α} (hx : KeepsSeen S x) (hy : KeepsSeen S y) :
    KeepsSeen S (if p then x else y) := by
  by_cases h : p
  · rwa [if_pos h]
  · rwa [if_neg h]

theorem loop {β : Type} {body : β → M (ForInStep β)} (hb : ∀ b, KeepsSeen S (body b)) :
    ∀ n b, KeepsSeen S (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ => (Inward.throw _).keeps_seen
  | succ n ih =>
    intro b
    refine bind (hb b) fun s => ?_
    cases s with
    | done b => exact (Inward.pure _).keeps_seen
    | yield b => exact ih b

theorem forIn_fuel {β : Type} {n : Nat} {init : β} {f : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, KeepsSeen S (f u b)) : KeepsSeen S (forIn (Fuel.mk n) init f) := loop (hf ()) n init

theorem forIn_once {β : Type} {init : β} {f : Unit → β → M (ForInStep β)}
    (hf : ∀ u b, KeepsSeen S (f u b)) : KeepsSeen S (forIn Once.mk init f) := by
  refine bind (hf () init) fun s => ?_
  cases s <;> exact (Inward.pure _).keeps_seen

/-- The steps of a program, down to those that a hypothesis `KeepsSeen` is about
or that call nothing outside. -/
macro "keeps_seen" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible solve_by_elim
    | refine KeepsSeen.forIn_fuel (fun _ _ => ?_)
    | refine KeepsSeen.forIn_once (fun _ _ => ?_)
    | (with_reducible refine KeepsSeen.ite ?_ ?_)
    | (with_reducible refine KeepsSeen.bind ?_ (fun _ => ?_))
    | (with_reducible exact (Inward.lift _).keeps_seen)
    | exact Inward.keeps_seen (by inward)
    | split
    | dsimp only)

end KeepsSeen

/-- What the theorem of a function says in a world that goes on between
calls, where the function keeps what is known of the world. -/
theorem Equal.keeps_seen {α β H : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} {sees : Nat → H → Prop} {h : H} (he : Equal R c m r)
    (hw : sees m.world h) (hc : ∀ fuel, KeepsSeen (sees · h) (c fuel)) :
    Equal (fun x m' y => R x m' y ∧ sees m'.world h) c m r := by
  obtain ⟨n, hn⟩ := he
  refine ⟨n, fun fuel hf => ?_⟩
  rcases hn fuel hf with ⟨x, m', e, y, hy, hr⟩ | h1 | h1
  · exact .inl ⟨x, m', e, y, hy, hr, hc fuel m x m' hw e⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

end Equiv
