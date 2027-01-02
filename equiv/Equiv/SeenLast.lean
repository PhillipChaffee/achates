import Equiv.Basic

/-!
# The world last

A theorem about a stream's function says what the call returns, how the world
is seen after it, and last what became of the stream's blocks. A caller that
was written for one memory takes the first and the last together. This puts
them in the caller's order; it says nothing else.
-/

namespace Equiv
open Achates

theorem Equal.seen_last {α β : Type} {A B : α → Mem → β → Prop} {S : Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal (fun a m' y => (A a m' y ∧ S m' y) ∧ B a m' y) c m r) :
    Equal (fun a m' y => (A a m' y ∧ B a m' y) ∧ S m' y) c m r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun fuel hn => ?_⟩
  rcases h fuel hn with ⟨a, m', h1, b, h2, h3⟩ | h | h
  · exact .inl ⟨a, m', h1, b, h2, ⟨h3.1.1, h3.2⟩, h3.1.2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end Equiv
