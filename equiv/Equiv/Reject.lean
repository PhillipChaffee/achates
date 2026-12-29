import Equiv.LoopFrame
/-!
# A loop that draws until a number is in range

`mp_rand_in_range32` draws from the generator and masks the number until
it is below `range`. The C side draws and then tests, in one loop; the port
draws once and then calls a loop function of its own, which tests and draws
again. Nothing in either bounds how many draws that takes, so the theorem
assumes that the port's call ends (`h_ends`, `src/equiv/draws.rs`): its
result is not `div`.

* `EndsIn rej draw n s x`: from the generator's state `s`, with `x` the
  last number drawn, `n` more draws at most give one that `rej` does not
  refuse, or a draw that fails.
* `div_of_endless`: a loop function that draws again while `rej` refuses is
  `div` wherever no `n` does (by the fixpoint induction Lean gives the
  function, whose step `endless_pass` is), so a call that is not `div`
  gives an `n` (`exists_draws`), which is the C side's fuel.
* `draws_agree`: the loop rule. One pass of the C side's loop against one
  draw of the port's, and the two loops agree.
-/
open Achates
namespace Equiv.Reject

variable {σ ρ : Type} {rej : ρ → Prop} {draw : σ → Aeneas.Std.Result (ρ × σ)}

/-- From the state `s`, with `x` the last number drawn, at most `n` more
draws give a number that `rej` does not refuse, or a draw that returns
none. -/
inductive EndsIn (rej : ρ → Prop) (draw : σ → Aeneas.Std.Result (ρ × σ)) : Nat → σ → ρ → Prop
  | stop {n : Nat} {s : σ} {x : ρ} (h : ¬ rej x) : EndsIn rej draw n s x
  | fail {n : Nat} {s : σ} {x : ρ} (hd : ∀ p, draw s ≠ .ok p) (hn : draw s ≠ .div) :
      EndsIn rej draw (n + 1) s x
  | next {n : Nat} {s s' : σ} {x x' : ρ} (hd : draw s = .ok (x', s')) (h : EndsIn rej draw n s' x') :
      EndsIn rej draw (n + 1) s x

unseal Aeneas.Std.Result in
/-- That a result is `div` holds of the limit of a chain of results it
holds of. -/
theorem admissible_div {α : Type} :
    Lean.Order.admissible (fun r : Aeneas.Std.Result α => r = .div) := by
  intro c hc h
  refine Aeneas.Data.Coinductive.ITree.le_div_is_div _ (Lean.Order.csup_le hc fun y hy => ?_)
  rw [h y hy]
  exact Lean.Order.PartialOrder.rel_refl

/-- `admissible_div` for a loop function of the state and the last number
drawn, at the arguments a predicate picks. -/
theorem admissible_endless {α : Type} (P : σ → ρ → Prop) :
    Lean.Order.admissible (fun f : σ → ρ → Aeneas.Std.Result α => ∀ s x, P s x → f s x = .div) :=
  Lean.Order.admissible_pi_apply (fun (s : σ) (g : ρ → Aeneas.Std.Result α) =>
      ∀ x, P s x → g x = .div) fun s =>
    Lean.Order.admissible_pi_apply (fun (x : ρ) (r : Aeneas.Std.Result α) => P s x → r = .div)
      fun x => Lean.Order.admissible_pi (fun (r : Aeneas.Std.Result α) (_ : P s x) => r = .div)
        fun _ => admissible_div

/-- One pass where no number of draws ends the loop: the last number was
refused, and the draw and what follows it are `div`. -/
theorem endless_pass {α : Type} {f : σ → ρ → Aeneas.Std.Result α}
    (ih : ∀ s x, (∀ n, ¬ EndsIn rej draw n s x) → f s x = .div) {s : σ} {x : ρ}
    (h : ∀ n, ¬ EndsIn rej draw n s x) :
    rej x ∧ (draw s >>= fun p => f p.2 p.1) = .div := by
  refine ⟨by_contra fun hr => h 0 (.stop hr), ?_⟩
  cases hd : draw s with
  | ret p => rw [Aeneas.Std.bind_tc_ok]; exact ih _ _ fun n hn => h (n + 1) (.next hd hn)
  | vis e k =>
    exact absurd (EndsIn.fail (n := 0) (x := x) (rej := rej) (fun p => by rw [hd]; simp)
      (by rw [hd]; simp)) (h 1)
  | div => exact Aeneas.Std.bind_tc_div _

/-- The first draw and the loop after it, where the two are not `div`: some
number of draws ends the loop. -/
theorem exists_draws {α : Type} {f : σ → ρ → Aeneas.Std.Result α}
    (hf : ∀ s x, (∀ n, ¬ EndsIn rej draw n s x) → f s x = .div) {s : σ}
    (h : (draw s >>= fun p => f p.2 p.1) ≠ .div) :
    ∃ n, ∀ p, draw s = .ok p → EndsIn rej draw n p.2 p.1 := by
  by_contra hcon
  have hcon' : ∀ n, ∃ p, draw s = .ok p ∧ ¬ EndsIn rej draw n p.2 p.1 := by
    intro n
    by_contra hn
    exact hcon ⟨n, fun p hp => by_contra fun he => hn ⟨p, hp, he⟩⟩
  obtain ⟨p, hp, -⟩ := hcon' 0
  refine h ?_
  rw [hp, Aeneas.Std.bind_tc_ok]
  refine hf _ _ fun n hn => ?_
  obtain ⟨q, hq, hne⟩ := hcon' n
  rw [hp] at hq
  cases Aeneas.Std.Result.ok_injective hq
  exact hne hn

/-- More draws than are needed do. -/
theorem EndsIn.mono {n k : Nat} {s : σ} {x : ρ} (h : EndsIn rej draw n s x) (hk : n ≤ k) :
    EndsIn rej draw k s x := by
  induction h generalizing k with
  | stop h => exact .stop h
  | fail hd hn =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact .fail hd hn
  | next hd _ ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact .next hd (ih (by omega))

/-- The C side's loop, one pass of it. -/
theorem run_forIn_succ {β : Type} (n : Nat) (b : β) (f : Unit → β → M (ForInStep β)) (m : Mem) :
    (forIn (Fuel.mk (n + 1)) b f).run m =
      ((f () b).run m >>= fun p => match p.1 with
        | .done b => .ok (b, p.2)
        | .yield b => (forIn (Fuel.mk n) b f).run p.2) := by
  rw [show forIn (Fuel.mk (n + 1)) b f = (f () b >>= fun r => match r with
      | .done b => pure b
      | .yield b => forIn (Fuel.mk n) b f) from rfl, StateT.run_bind]
  congr 1
  funext p
  rcases p with ⟨a, m'⟩
  cases a <;> rfl

/-- The loop rule: a C loop that draws, tests, and leaves the loop where
the number is not refused, against a draw of the port's and its loop
function `f`. One pass from a memory that `Inv` relates to the generator's
state agrees with one draw: it goes round where the number `y.1` is refused,
with `Inv` again, and leaves with `Post` where it is not. -/
theorem draws_agree {f : σ → ρ → Aeneas.Std.Result (σ × ρ)}
    (hf : ∀ s x, f s x = (draw s >>= fun p => f p.2 p.1) ∧ rej x ∨ f s x = .ok (s, x) ∧ ¬ rej x)
    {Inv : Mem → σ → Prop} {Post : Mem → σ → ρ → Prop} (c : Unit → PUnit → M (ForInStep PUnit))
    (step : ∀ M s, Inv M s → Agree (fun r M' y =>
        (rej y.1 → r = .yield () ∧ Inv M' y.2) ∧ (¬ rej y.1 → r = .done () ∧ Post M' y.2 y.1))
      ((c () ()).run M) (draw s)) :
    ∀ (n : Nat) (s : σ) (M : Mem) (k : Nat), n < k → Inv M s →
      (∀ p, draw s = .ok p → EndsIn rej draw n p.2 p.1) →
      Agree (fun _ M' y => Post M' y.1 y.2) ((forIn (Fuel.mk k) () c).run M)
        (draw s >>= fun p => f p.2 p.1) := by
  intro n
  induction n with
  | zero =>
    intro s M k hk hI he
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [run_forIn_succ]
    rcases step M s hI with ⟨a, M', hc, y, hd, h1, h2⟩ | ⟨e, hc, hu⟩ | ⟨e, hc, hs, g, hd⟩
    · rw [hc, hd, Aeneas.Std.bind_tc_ok]
      have hr : ¬ rej y.1 := by cases he y hd with | stop h => exact h
      obtain ⟨rfl, hp⟩ := h2 hr
      rcases hf y.2 y.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h hr
      · rw [h]; exact Or.inl ⟨_, _, rfl, _, rfl, hp⟩
    · rw [hc]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
    · rw [hc, hd]; exact Or.inr (Or.inr ⟨e, rfl, hs, g, Aeneas.Std.bind_tc_fail _ _⟩)
  | succ n ih =>
    intro s M k hk hI he
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [run_forIn_succ]
    rcases step M s hI with ⟨a, M', hc, y, hd, h1, h2⟩ | ⟨e, hc, hu⟩ | ⟨e, hc, hs, g, hd⟩
    · rw [hc, hd, Aeneas.Std.bind_tc_ok]
      by_cases hr : rej y.1
      · obtain ⟨rfl, hI'⟩ := h1 hr
        rcases hf y.2 y.1 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [h]
          refine ih y.2 M' k (by omega) hI' fun p hp => ?_
          cases he y hd with
          | stop h => exact absurd hr h
          | fail hd' _ => exact absurd hp (hd' p)
          | next hd' h' =>
            rw [hp] at hd'
            cases Aeneas.Std.Result.ok_injective hd'
            exact h'
        · exact absurd hr h
      · obtain ⟨rfl, hp⟩ := h2 hr
        rcases hf y.2 y.1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h hr
        · rw [h]; exact Or.inl ⟨_, _, rfl, _, rfl, hp⟩
    · rw [hc]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
    · rw [hc, hd]; exact Or.inr (Or.inr ⟨e, rfl, hs, g, Aeneas.Std.bind_tc_fail _ _⟩)

end Equiv.Reject
