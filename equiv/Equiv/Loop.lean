import Equiv.Simp
/-!
The loop rule: a C loop (`Achates.Fuel.loop`, fuel-bounded) against a Rust
loop as Aeneas translates it with `-loops-to-rec` (a tail-recursive
function), proved once by induction on a measure.

The per-theorem work is one pass of the C body from a state the invariant
describes (`Pass`): it leaves the loop where the Rust function returns,
or reaches the invariant again where the Rust function calls itself, with a
smaller measure, or both sides stop.
-/
namespace Equiv
open Achates

/-- Sequencing: the C side runs `x` and then `f`, the Rust side `r` and then
`g`; they agree when `x` and `r` agree by `Q` and the rest agrees from every
pair of results `Q` relates. -/
theorem agree_bind {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {r : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (h : Agree Q x r) (hk : ∀ a m' y, Q a m' y → Agree R (f (a, m')) (g y)) :
    Agree R (x >>= f) (r >>= g) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · simpa only [except_bind_ok, result_bind_ok] using hk a m' y hq
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)

/-- `agree_bind` where the Rust side ends with `r`. -/
theorem agree_bind_left {α α' β : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {r : Aeneas.Std.Result β}
    (h : Agree Q x r) (hk : ∀ a m' y, Q a m' y → Agree R (f (a, m')) (.ok y)) :
    Agree R (x >>= f) r := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · exact hk a m' y hq
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, he, f', rfl⟩)

/-- `agree_bind` where the C side ends with `x`. -/
theorem agree_bind_right {α β β' : Type} {Q : α → Mem → β → Prop} {R : α → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {r : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (h : Agree Q x r) (hk : ∀ a m' y, Q a m' y → Agree R (.ok (a, m')) (g y)) :
    Agree R x (r >>= g) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · simpa only [result_bind_ok] using hk a m' y hq
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)

/-- `agree_bind`, with what the Rust step returned kept as an equation. -/
theorem agree_bind_eq {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {r : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (h : Agree Q x r) (hk : ∀ a m' y, r = .ok y → Q a m' y → Agree R (f (a, m')) (g y)) :
    Agree R (x >>= f) (r >>= g) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · simpa only [except_bind_ok, result_bind_ok] using hk a m' y rfl hq
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)

/-- A C step alone, against a Rust call whose result is known: the callee's
theorem says what the C step returns, or that it is undefined. -/
theorem agree_call {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {rc : Aeneas.Std.Result β} {y : β} {r : Aeneas.Std.Result β'}
    (h : Agree Q x rc) (hy : rc = .ok y) (hk : ∀ a m', Q a m' y → Agree R (f (a, m')) r) :
    Agree R (x >>= f) r := by
  subst hy
  rcases h with ⟨a, m', rfl, y', hy', hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', hf⟩
  · cases Aeneas.Std.Result.ok_injective hy'
    exact hk a m' hq
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · simp at hf

theorem unchanged_trans {m m' m'' : Mem} (h : Unchanged m m') (h' : Unchanged m' m'') :
    Unchanged m m'' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨Nat.le_trans h1 h1', ?_, ?_⟩
  · intro i hi
    rw [h2' i (by omega)]
    have := h2 i hi
    rw [Array.getElem?_eq_getElem (by omega)] at this
    exact this
  · intro i hi hdead
    by_cases hlt : i < m'.blocks.size
    · have := h2' i hlt
      rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at this
      rw [this]
      exact h3 i hlt hdead
    · exact h3' i hi (by omega)

/-- The caller's blocks, read in a memory that left them unchanged. -/
theorem unchanged_frame {m m' : Mem} (h : Unchanged m m') :
    ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]? := by
  intro i hi
  rw [h.2.1 i hi, Array.getElem?_eq_getElem hi]

/-- A theorem about a C function that does not use its fuel holds at every
fuel. -/
theorem equal_any_fuel {α β : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (hc : ∀ f g, c f = c g) (h : Equal R c m r) (fuel : Nat) :
    Agree R ((c fuel).run m) r := by
  obtain ⟨n, hn⟩ := h
  rw [hc fuel n]
  exact hn n (Nat.le_refl n)

theorem agree_mono {α β : Type} {Q R : α → Mem → β → Prop}
    {x : Except Err (α × Mem)} {r : Aeneas.Std.Result β}
    (h : Agree Q x r) (hk : ∀ a m' y, Q a m' y → R a m' y) : Agree R x r := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · exact Or.inl ⟨a, m', rfl, y, rfl, hk a m' y hq⟩
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · exact Or.inr (Or.inr ⟨e, rfl, he, f', rfl⟩)

/-- What one pass of a C loop body gave (`c`), against what the Rust loop
function `rf` unfolds to from the corresponding state (`r`):

* the body left the loop, the Rust side returned, and `Q` relates the two;
* the body goes round again, the Rust side is `rf s'` for a state `s'`
  that `Inv` relates to the C state, and whose measure is below `bound`;
* the C is undefined;
* both sides stopped. -/
def Pass {β γ σ : Type} (rf : σ → Aeneas.Std.Result γ) (Inv : β → Mem → σ → Prop)
    (μ : σ → Nat) (Q : β → Mem → γ → Prop) (bound : Nat)
    (c : Except Err (ForInStep β × Mem)) (r : Aeneas.Std.Result γ) : Prop :=
  (∃ b' m', c = .ok (.done b', m') ∧ ∃ y, r = .ok y ∧ Q b' m' y) ∨
  (∃ b' m' s', c = .ok (.yield b', m') ∧ r = rf s' ∧ Inv b' m' s' ∧ μ s' < bound) ∨
  (∃ e, c = .error e ∧ Undefined e) ∨
  (∃ e, c = .error e ∧ Stop e ∧ ∃ f, r = .fail f)

section
variable {β γ σ : Type} {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
  {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat}

theorem pass_done {b' : β} {m' : Mem} {y : γ} (h : Q b' m' y) :
    Pass rf Inv μ Q bound (.ok (.done b', m')) (.ok y) :=
  Or.inl ⟨b', m', rfl, y, rfl, h⟩

theorem pass_yield {b' : β} {m' : Mem} (s' : σ) (h : Inv b' m' s') (hμ : μ s' < bound) :
    Pass rf Inv μ Q bound (.ok (.yield b', m')) (rf s') :=
  Or.inr (Or.inl ⟨b', m', s', rfl, rfl, h, hμ⟩)

theorem pass_stop {e : Err} {f : Aeneas.Std.Error} (h : Stop e) :
    Pass rf Inv μ Q bound (.error e) (.fail f : Aeneas.Std.Result γ) :=
  Or.inr (Or.inr (Or.inr ⟨e, rfl, h, f, rfl⟩))

theorem pass_undef {e : Err} {r : Aeneas.Std.Result γ} (h : Undefined e) :
    Pass rf Inv μ Q bound (.error e) r :=
  Or.inr (Or.inr (Or.inl ⟨e, rfl, h⟩))

/-- `pass_yield` for a Rust state of two parts, which unification does not
find from `rf s'` alone. -/
theorem pass_yield2 {σ₁ σ₂ : Type} {rf : σ₁ × σ₂ → Aeneas.Std.Result γ}
    {Inv : β → Mem → σ₁ × σ₂ → Prop} {μ : σ₁ × σ₂ → Nat} {b' : β} {m' : Mem} (s₁ : σ₁) (s₂ : σ₂)
    (h : Inv b' m' (s₁, s₂)) (hμ : μ (s₁, s₂) < bound) :
    Pass rf Inv μ Q bound (.ok (.yield b', m')) (rf (s₁, s₂)) :=
  pass_yield _ h hμ

/-- The same for three parts. -/
theorem pass_yield3 {σ₁ σ₂ σ₃ : Type} {rf : σ₁ × σ₂ × σ₃ → Aeneas.Std.Result γ}
    {Inv : β → Mem → σ₁ × σ₂ × σ₃ → Prop} {μ : σ₁ × σ₂ × σ₃ → Nat} {b' : β} {m' : Mem}
    (s₁ : σ₁) (s₂ : σ₂) (s₃ : σ₃)
    (h : Inv b' m' (s₁, s₂, s₃)) (hμ : μ (s₁, s₂, s₃) < bound) :
    Pass rf Inv μ Q bound (.ok (.yield b', m')) (rf (s₁, s₂, s₃)) :=
  pass_yield _ h hμ

/-- Sequencing inside one pass: a step of the body that agrees with a step
of the Rust side by `Q'` (a loop nested in the body), then the rest of the
pass from every pair of results `Q'` relates. -/
theorem pass_bind {α δ : Type} {Q' : α → Mem → δ → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (ForInStep β × Mem)}
    {r : Aeneas.Std.Result δ} {g : δ → Aeneas.Std.Result γ}
    (h : Agree Q' x r) (hk : ∀ a m' y, Q' a m' y → Pass rf Inv μ Q bound (f (a, m')) (g y)) :
    Pass rf Inv μ Q bound (x >>= f) (r >>= g) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · simpa only [except_bind_ok, result_bind_ok] using hk a m' y hq
  · exact pass_undef hu
  · rw [result_bind_fail]
    exact pass_stop he

/-- `pass_bind`, with what the Rust step returned kept as an equation. -/
theorem pass_bind_eq {α δ : Type} {Q' : α → Mem → δ → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (ForInStep β × Mem)}
    {r : Aeneas.Std.Result δ} {g : δ → Aeneas.Std.Result γ}
    (h : Agree Q' x r)
    (hk : ∀ a m' y, r = .ok y → Q' a m' y → Pass rf Inv μ Q bound (f (a, m')) (g y)) :
    Pass rf Inv μ Q bound (x >>= f) (r >>= g) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · simpa only [except_bind_ok, result_bind_ok] using hk a m' y rfl hq
  · exact pass_undef hu
  · rw [result_bind_fail]
    exact pass_stop he

/-- `agree_call` inside one pass. -/
theorem pass_call {α δ : Type} {Q' : α → Mem → δ → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (ForInStep β × Mem)}
    {rc : Aeneas.Std.Result δ} {y : δ} {r : Aeneas.Std.Result γ}
    (h : Agree Q' x rc) (hy : rc = .ok y)
    (hk : ∀ a m', Q' a m' y → Pass rf Inv μ Q bound (f (a, m')) r) :
    Pass rf Inv μ Q bound (x >>= f) r := by
  subst hy
  rcases h with ⟨a, m', rfl, y', hy', hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', hf⟩
  · cases Aeneas.Std.Result.ok_injective hy'
    exact hk a m' hq
  · exact pass_undef hu
  · simp at hf

theorem pass_done_iff {b' : β} {m' : Mem} {y : γ} :
    Pass rf Inv μ Q bound (.ok (.done b', m')) (.ok y) ↔ Q b' m' y := by
  simp [Pass]

theorem pass_stop_iff {e : Err} {f : Aeneas.Std.Error} :
    Pass rf Inv μ Q bound (.error e) (.fail f : Aeneas.Std.Result γ) ↔ Stop e := by
  cases e <;> simp [Pass, Stop, Undefined]

theorem pass_done_fail {b' : β} {m' : Mem} {f : Aeneas.Std.Error} :
    Pass rf Inv μ Q bound (.ok (.done b', m')) (.fail f : Aeneas.Std.Result γ) ↔ False := by
  simp [Pass]

theorem pass_err_ok {e : Err} {y : γ} :
    Pass rf Inv μ Q bound (.error e) (.ok y) ↔ Undefined e := by
  simp [Pass]

/-- The loop rule. From a state `Inv` describes, with more fuel than the
measure, the C loop and the Rust loop function agree by `Q`. -/
theorem loop_agree (body : β → M (ForInStep β))
    (step : ∀ b m s, Inv b m s → Pass rf Inv μ Q (μ s) ((body b).run m) (rf s)) :
    ∀ n b m s, Inv b m s → μ s < n → Agree Q ((Fuel.loop body n b).run m) (rf s) := by
  intro n
  induction n with
  | zero => intro b m s _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro b m s hinv hμ
    unfold Fuel.loop
    simp only [StateT.run_bind]
    rcases step b m s hinv with ⟨b', m', hc, y, hr, hq⟩ | ⟨b', m', s', hc, hr, hinv', hμ'⟩ |
      ⟨e, hc, hu⟩ | ⟨e, hc, he, f, hr⟩
    · rw [hc, hr]
      exact Or.inl ⟨b', m', rfl, y, rfl, hq⟩
    · rw [hc, hr]
      exact ih b' m' s' hinv' (by omega)
    · rw [hc]
      exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
    · rw [hc, hr]
      exact Or.inr (Or.inr ⟨e, rfl, he, f, rfl⟩)

/-- The same for the loop as the emitted code writes it. -/
theorem forIn_agree (f : Unit → β → M (ForInStep β))
    (step : ∀ b m s, Inv b m s → Pass rf Inv μ Q (μ s) ((f () b).run m) (rf s))
    (n : Nat) (b : β) (m : Mem) (s : σ) (hinv : Inv b m s) (hμ : μ s < n) :
    Agree Q ((forIn (Fuel.mk n) b f).run m) (rf s) :=
  loop_agree (f ()) step n b m s hinv hμ

end

/-- `for _ in Once.mk do ..`: the body, once. -/
theorem once_run {β : Type} (b : β) (f : Unit → β → M (ForInStep β)) (m : Mem) :
    (forIn Once.mk b f).run m =
      ((f () b).run m >>= fun p => match p.1 with
        | .done b => .ok (b, p.2)
        | .yield b => .ok (b, p.2)) := by
  change (f () b >>= _).run m = _
  rw [StateT.run_bind]
  congr 1
  funext p
  rcases p with ⟨a, m'⟩
  cases a <;> rfl

end Equiv
