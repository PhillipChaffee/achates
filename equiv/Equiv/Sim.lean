import Equiv.FuelMono

/-!
# The two sides one step at a time, the rest of each kept as it is

The other modules of the library run the C side: they turn `(c fuel).run m`
into the outcome of each step, and the simplifier goes over what is left
of the function after every one. That is too much work for a function of
a hundred steps with callees that loop.

`Sim P c m r` keeps both programs as they are. `c` is what is left of the
C function, `m` its memory, `r` what is left of the port, and `P` what is
asked at the end. Each rule here takes the first step off `c`, off `r`, or
off both, and leaves the rest as one term it does not look into. So a
proof costs one small `refine` for each step.

One fact makes the rules compose. `Equal` gives, for every fuel above a
bound, some outcome. `Sim` asks for one outcome, the same at every fuel
above the bound. The rest of the function can then take its bound from the
value and the memory the first part left. The theorem of a callee gives
`Sim` when more fuel does not change the callee's run (`FuelMono`,
`Sim.of_equal`).

The port's binds are Aeneas's own `Aeneas.Std.bind`, which its `do` blocks
elaborate to, not `>>=`; the rules match on it.
-/

namespace Equiv
open Achates

section
variable {α β γ δ : Type}

/-- What is left of a C function (`c`, at each fuel), run from `m`, against
what is left of the port (`r`). With enough fuel the run of `c` is one run,
the same for every larger fuel, and it

* ends with a value and a memory that `P` relates to `r`, or
* is undefined, and then nothing is asked of the port, or
* stops at a failed `assert` or at `abort`, and the port fails. -/
def Sim (P : α → Mem → Aeneas.Std.Result γ → Prop) (c : Nat → M α) (m : Mem)
    (r : Aeneas.Std.Result γ) : Prop :=
  (∃ n a m', (∀ f, n ≤ f → (c f).run m = .ok (a, m')) ∧ P a m' r) ∨
  (∃ n, ∀ f, n ≤ f → ∃ e, (c f).run m = .error e ∧ Undefined e) ∨
  (∃ n, (∀ f, n ≤ f → ∃ e, (c f).run m = .error e ∧ Stop e) ∧ ∃ e, r = .fail e)

/-- The port has returned a value, and `R` relates it to what the C side
returned. -/
def Ret (R : α → Mem → γ → Prop) (a : α) (m' : Mem) (r : Aeneas.Std.Result γ) : Prop :=
  ∃ y, r = .ok y ∧ R a m' y

theorem run_bind_of_ok {x : M α} {k : α → M β} {m m' : Mem} {a : α}
    (hx : x.run m = .ok (a, m')) : (x >>= k).run m = (k a).run m' := by
  rw [StateT.run_bind, hx]
  rfl

theorem run_bind_of_err {x : M α} {k : α → M β} {m : Mem} {e : Err}
    (hx : x.run m = .error e) : (x >>= k).run m = .error e := by
  rw [StateT.run_bind, hx]
  rfl

/-! ## From and to the statement of a theorem -/

theorem Sim.equal {R : α → Mem → γ → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result γ} (h : Sim (Ret R) c m r) : Equal R c m r := by
  rcases h with ⟨n, a, m', hr, y, hy, hR⟩ | ⟨n, hr⟩ | ⟨n, hr, e', he'⟩
  · exact ⟨n, fun f hf => Or.inl ⟨a, m', hr f hf, y, hy, hR⟩⟩
  · exact ⟨n, fun f hf => Or.inr (Or.inl (hr f hf))⟩
  · refine ⟨n, fun f hf => Or.inr (Or.inr ?_)⟩
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, h1, h2, e', he'⟩

theorem Sim.of_equal {R : α → Mem → γ → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result γ} (hc : FuelMono c) (h : Equal R c m r) : Sim (Ret R) c m r := by
  obtain ⟨n, hn⟩ := h
  have hx : (c n).run m ≠ .error .outOfFuel := by
    intro hx
    rcases hn n (Nat.le_refl _) with ⟨_, _, h1, _⟩ | ⟨_, h1, hu⟩ | ⟨_, h1, hs, _⟩ <;>
      rw [hx] at h1 <;> cases h1
    · exact hu
    · exact hs
  have hsame : ∀ f, n ≤ f → (c f).run m = (c n).run m := fun f hf => hc.run_eq hf hx
  rcases hn n (Nat.le_refl _) with ⟨a, m', h1, y, h2, h3⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2, h3⟩
  · exact Or.inl ⟨n, a, m', fun f hf => (hsame f hf).trans h1, y, h2, h3⟩
  · exact Or.inr (Or.inl ⟨n, fun f hf => ⟨e, (hsame f hf).trans h1, h2⟩⟩)
  · exact Or.inr (Or.inr ⟨n, fun f hf => ⟨e, (hsame f hf).trans h1, h2⟩, h3⟩)

/-- More fuel does not change the run of a function that does not use it. -/
theorem FuelMono.of_const {c : Nat → M α} (h : ∀ f g, c f = c g) : FuelMono c := fun n => by
  rw [h n (n + 1)]
  exact FuelLe.refl _

/-! ## Steps -/

variable {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}

theorem Sim.mono {Q : α → Mem → Aeneas.Std.Result γ → Prop} {c : Nat → M α} (h : Sim P c m r)
    (hPQ : ∀ a m', P a m' r → Q a m' r) : Sim Q c m r := by
  rcases h with ⟨n, a, m', hr, hP⟩ | h | h
  · exact Or.inl ⟨n, a, m', hr, hPQ a m' hP⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- A step of the port alone. -/
theorem Sim.port {r' : Aeneas.Std.Result γ} {c : Nat → M α} (he : r = r') (h : Sim P c m r') :
    Sim P c m r := he ▸ h

/-- The C side has returned. -/
theorem Sim.leaf {a : α} (h : P a m r) : Sim P (fun _ => (Pure.pure a : M α)) m r :=
  Or.inl ⟨0, a, m, fun _ _ => rfl, h⟩

/-- The C side's first part, by what holds after it. -/
theorem Sim.cut {Q : β → Mem → Aeneas.Std.Result γ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    (h : Sim Q c m r) (hk : ∀ a m', Q a m' r → Sim P (fun f => k f a) m' r) :
    Sim P (fun f => c f >>= k f) m r := by
  rcases h with ⟨n, a, m', hr, hQ⟩ | ⟨n, hr⟩ | ⟨n, hr, hf⟩
  · rcases hk a m' hQ with ⟨n', b, m2, hr', hP⟩ | ⟨n', hr'⟩ | ⟨n', hr', hf'⟩
    · exact Or.inl ⟨max n n', b, m2, fun f hf =>
        (run_bind_of_ok (hr f (by omega))).trans (hr' f (by omega)), hP⟩
    · refine Or.inr (Or.inl ⟨max n n', fun f hf => ?_⟩)
      obtain ⟨e, h1, h2⟩ := hr' f (by omega)
      exact ⟨e, (run_bind_of_ok (hr f (by omega))).trans h1, h2⟩
    · refine Or.inr (Or.inr ⟨max n n', fun f hf => ?_, hf'⟩)
      obtain ⟨e, h1, h2⟩ := hr' f (by omega)
      exact ⟨e, (run_bind_of_ok (hr f (by omega))).trans h1, h2⟩
  · refine Or.inr (Or.inl ⟨n, fun f hf => ?_⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, run_bind_of_err h1, h2⟩
  · refine Or.inr (Or.inr ⟨n, fun f hf' => ?_, hf⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf'
    exact ⟨e, run_bind_of_err h1, h2⟩

/-- A part of the C side and the part of the port it stands for, each with
the rest of its function after it. -/
theorem Sim.both {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : Sim (Ret R) c m rc)
    (hk : ∀ a m' y, rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc rk) := by
  rcases h with ⟨n, a, m', hr, y, rfl, hR⟩ | ⟨n, hr⟩ | ⟨n, hr, e, rfl⟩
  · rw [Aeneas.Std.bind_ok]
    refine Sim.cut (Q := fun a2 m2 _ => a2 = a ∧ m2 = m') (Or.inl ⟨n, a, m', hr, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact hk _ _ y rfl hR
  · refine Or.inr (Or.inl ⟨n, fun f hf => ?_⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, run_bind_of_err h1, h2⟩
  · refine Or.inr (Or.inr ⟨n, fun f hf => ?_, e, Aeneas.Std.bind_fail _ _⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, run_bind_of_err h1, h2⟩

/-- `Sim.both` where the port ends with that part. -/
theorem Sim.both_end {R : β → Mem → γ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    (h : Sim (Ret R) c m r)
    (hk : ∀ a m' y, r = .ok y → R a m' y → Sim P (fun f => k f a) m' (.ok y)) :
    Sim P (fun f => c f >>= k f) m r := by
  have h' := Sim.both (rk := Aeneas.Std.Result.ok) h hk
  rwa [Aeneas.Std.bind_pure] at h'

/-- A callee of the C side, by its theorem, against the same call of the
port. -/
theorem Sim.call {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : Equal R c m rc)
    (hc : FuelMono c)
    (hk : ∀ a m' y, rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc rk) :=
  Sim.both (Sim.of_equal hc h) hk

/-- A callee of the C side alone, by its theorem, where the port's result
is known. -/
theorem Sim.call_ok {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {y : δ} (h : Equal R c m rc) (hc : FuelMono c) (hy : rc = .ok y)
    (hk : ∀ a m', R a m' y → Sim P (fun f => k f a) m' r) :
    Sim P (fun f => c f >>= k f) m r := by
  subst hy
  rcases Sim.of_equal hc h with ⟨n, a, m', hr, y', hy', hR⟩ | ⟨n, hr⟩ | ⟨n, hr, e, he⟩
  · cases Aeneas.Std.Result.ok_injective hy'
    exact Sim.cut (Q := fun a m' _ => R a m' y) (Or.inl ⟨n, a, m', hr, hR⟩) hk
  · refine Or.inr (Or.inl ⟨n, fun f hf => ?_⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, run_bind_of_err h1, h2⟩
  · simp at he

/-- `Sim.call`, where the port's call is the theorem's once its arguments
are rewritten (`he`). -/
theorem Sim.call_eq {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc rc' : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : Equal R c m rc)
    (hc : FuelMono c) (he : rc' = rc)
    (hk : ∀ a m' y, rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (rk y)) :
    Sim P (fun f => c f >>= k f) m (Aeneas.Std.bind rc' rk) := by
  subst he
  exact Sim.call h hc hk

/-- `Sim.call_eq` where the port ends with the call. -/
theorem Sim.call_end {R : β → Mem → γ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc rc' : Aeneas.Std.Result γ} (h : Equal R c m rc) (hc : FuelMono c) (he : rc' = rc)
    (hk : ∀ a m' y, rc = .ok y → R a m' y → Sim P (fun f => k f a) m' (.ok y)) :
    Sim P (fun f => c f >>= k f) m rc' := by
  subst he
  exact Sim.both_end (Sim.of_equal hc h) hk

/-- One step of the C side, whose run is known. -/
theorem Sim.step {x : M β} {k : Nat → β → M α} {a : β} {m' : Mem} (hx : x.run m = .ok (a, m'))
    (hk : Sim P (fun f => k f a) m' r) : Sim P (fun f => x >>= k f) m r := by
  refine Sim.cut (c := fun _ => x) (Q := fun a2 m2 _ => a2 = a ∧ m2 = m')
    (Or.inl ⟨0, a, m', fun _ _ => hx, rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact hk

/-- One step of the C side that is undefined or leaves what `Q` says. -/
theorem Sim.step_or {x : M β} {k : Nat → β → M α} {Q : β → Mem → Prop}
    (hx : (∃ a m', x.run m = .ok (a, m') ∧ Q a m') ∨ ∃ e, x.run m = .error e ∧ Undefined e)
    (hk : ∀ a m', Q a m' → Sim P (fun f => k f a) m' r) : Sim P (fun f => x >>= k f) m r := by
  refine Sim.cut (c := fun _ => x) (Q := fun a2 m2 _ => Q a2 m2) ?_ hk
  rcases hx with ⟨a, m', h1, h2⟩ | ⟨e, h1, h2⟩
  · exact Or.inl ⟨0, a, m', fun _ _ => h1, h2⟩
  · exact Or.inr (Or.inl ⟨0, fun _ _ => ⟨e, h1, h2⟩⟩)

/-- One step of the C side that is undefined. -/
theorem Sim.undef {x : M β} {k : Nat → β → M α} {e : Err} (hx : x.run m = .error e)
    (hu : Undefined e) : Sim P (fun f => x >>= k f) m r :=
  Or.inr (Or.inl ⟨0, fun _ _ => ⟨e, run_bind_of_err hx, hu⟩⟩)

/-- One step of the C side, known by what it leaves. -/
theorem Sim.step_ex {x : M β} {k : Nat → β → M α} {a : β} {Q : Mem → Prop}
    (hx : ∃ m', x.run m = .ok (a, m') ∧ Q m') (hk : ∀ m', Q m' → Sim P (fun f => k f a) m' r) :
    Sim P (fun f => x >>= k f) m r := by
  obtain ⟨m', h1, h2⟩ := hx
  exact Sim.step h1 (hk m' h2)

/-- The same for a step whose value is known by what it gives too. -/
theorem Sim.step_ex2 {x : M β} {k : Nat → β → M α} {Q : β → Mem → Prop}
    (hx : ∃ a m', x.run m = .ok (a, m') ∧ Q a m')
    (hk : ∀ a m', Q a m' → Sim P (fun f => k f a) m' r) : Sim P (fun f => x >>= k f) m r := by
  obtain ⟨a, m', h1, h2⟩ := hx
  exact Sim.step h1 (hk a m' h2)

/-- A step that leaves the memory as it is, whose value is known by what
holds of it. -/
theorem Sim.step_read {x : M β} {k : Nat → β → M α} {Q : β → Prop}
    (hx : ∃ a, x.run m = .ok (a, m) ∧ Q a) (hk : ∀ a, Q a → Sim P (fun f => k f a) m r) :
    Sim P (fun f => x >>= k f) m r := by
  obtain ⟨a, h1, h2⟩ := hx
  exact Sim.step h1 (hk a h2)

/-- A value the C side reads from one it holds, known to be there. -/
theorem Sim.lift_ok {x : Except Err β} {k : Nat → β → M α} {a : β} (hx : x = .ok a)
    (hk : Sim P (fun f => k f a) m r) : Sim P (fun f => (liftM x : M β) >>= k f) m r := by
  subst hx
  exact Sim.step rfl hk

/-- An arithmetic step of the C side, which can only fail undefined. -/
theorem Sim.lift {x : Except Err β} {k : Nat → β → M α} (hx : ∀ e, x = .error e → Undefined e)
    (hk : ∀ a, x = .ok a → Sim P (fun f => k f a) m r) :
    Sim P (fun f => (liftM x : M β) >>= k f) m r := by
  cases hx' : x with
  | error e =>
    refine Sim.undef (e := e) ?_ (hx e hx')
    rfl
  | ok a =>
    refine Sim.step (a := a) (m' := m) ?_ (hk a hx')
    rfl

theorem Sim.assoc {x : Nat → M β} {g : Nat → β → M δ} {k : Nat → δ → M α}
    (h : Sim P (fun f => x f >>= fun a => g f a >>= k f) m r) :
    Sim P (fun f => (x f >>= g f) >>= k f) m r := by
  have he : (fun f => (x f >>= g f) >>= k f) = fun f => x f >>= fun a => g f a >>= k f :=
    funext fun _ => bind_assoc _ _ _
  rw [he]
  exact h

/-- A value of the C side, then the rest. -/
theorem Sim.val {a : β} {k : Nat → β → M α} (h : Sim P (fun f => k f a) m r) :
    Sim P (fun f => (Pure.pure a : M β) >>= k f) m r :=
  Sim.step (a := a) (m' := m) rfl h

/-- The end of the C side as a first part of nothing more. -/
theorem Sim.tail {c : Nat → M α} (h : Sim P (fun f => c f >>= fun a => Pure.pure a) m r) :
    Sim P c m r := by
  have he : (fun f => c f >>= fun a => (Pure.pure a : M α)) = c := funext fun _ => bind_pure _
  rwa [he] at h

theorem Sim.ite {p : Prop} [Decidable p] {a b : Nat → M α} (ht : p → Sim P a m r)
    (he : ¬p → Sim P b m r) : Sim P (fun f => if p then a f else b f) m r := by
  by_cases h : p
  · simp only [ite_eq_left h]
    exact ht h
  · simp only [ite_eq_right h]
    exact he h

theorem Sim.ite_bind {p : Prop} [Decidable p] {a b : Nat → M β} {k : Nat → β → M α}
    (ht : p → Sim P (fun f => a f >>= k f) m r) (he : ¬p → Sim P (fun f => b f >>= k f) m r) :
    Sim P (fun f => (if p then a f else b f) >>= k f) m r := by
  by_cases h : p
  · simp only [ite_eq_left h]
    exact ht h
  · simp only [ite_eq_right h]
    exact he h

/-- The port's `let x ← if .. ; ..`, as an `if` with the rest in each
branch. -/
theorem port_ite_bind {p : Prop} [Decidable p] (x y : Aeneas.Std.Result δ)
    (f : δ → Aeneas.Std.Result γ) :
    Aeneas.Std.bind (if p then x else y) f =
      if p then Aeneas.Std.bind x f else Aeneas.Std.bind y f := by
  split <;> rfl

/-- An `if` of both sides, on conditions that say the same. -/
theorem Sim.ite_same {p q : Prop} [Decidable p] [Decidable q] {a b : Nat → M α}
    {ra rb : Aeneas.Std.Result γ} (h : p ↔ q) (ht : p → q → Sim P a m ra)
    (he : ¬p → ¬q → Sim P b m rb) :
    Sim P (fun f => if p then a f else b f) m (if q then ra else rb) := by
  refine Sim.ite (fun hp => ?_) (fun hp => ?_)
  · rw [ite_eq_left (h.mp hp)]
    exact ht hp (h.mp hp)
  · rw [ite_eq_right (mt h.mpr hp)]
    exact he hp (mt h.mpr hp)

/-- `Sim.ite_same` with more of the C side after the `if`. -/
theorem Sim.ite_bind_same {p q : Prop} [Decidable p] [Decidable q] {a b : Nat → M β}
    {k : Nat → β → M α} {ra rb : Aeneas.Std.Result γ} (h : p ↔ q)
    (ht : p → q → Sim P (fun f => a f >>= k f) m ra)
    (he : ¬p → ¬q → Sim P (fun f => b f >>= k f) m rb) :
    Sim P (fun f => (if p then a f else b f) >>= k f) m (if q then ra else rb) := by
  refine Sim.ite_bind (fun hp => ?_) (fun hp => ?_)
  · rw [ite_eq_left (h.mp hp)]
    exact ht hp (h.mp hp)
  · rw [ite_eq_right (mt h.mpr hp)]
    exact he hp (mt h.mpr hp)

/-- An `if` of both sides, where C tests what the port tests negated. -/
theorem Sim.ite_flip {p q : Prop} [Decidable p] [Decidable q] {a b : Nat → M α}
    {ra rb : Aeneas.Std.Result γ} (h : p ↔ ¬q) (ht : p → ¬q → Sim P a m rb)
    (he : ¬p → q → Sim P b m ra) :
    Sim P (fun f => if p then a f else b f) m (if q then ra else rb) :=
  Sim.port (ite_not q rb ra).symm
    (Sim.ite_same h ht fun hp hq => he hp (Decidable.not_not.mp hq))

/-- `Sim.ite_flip` with more of the C side after the `if`. -/
theorem Sim.ite_bind_flip {p q : Prop} [Decidable p] [Decidable q] {a b : Nat → M β}
    {k : Nat → β → M α} {ra rb : Aeneas.Std.Result γ} (h : p ↔ ¬q)
    (ht : p → ¬q → Sim P (fun f => a f >>= k f) m rb)
    (he : ¬p → q → Sim P (fun f => b f >>= k f) m ra) :
    Sim P (fun f => (if p then a f else b f) >>= k f) m (if q then ra else rb) :=
  Sim.port (ite_not q rb ra).symm
    (Sim.ite_bind_same h ht fun hp hq => he hp (Decidable.not_not.mp hq))

/-! ## Blocks run once -/

/-- The state a round of a loop leaves, whether the loop goes on or not. -/
@[reducible] def roundVal : ForInStep β → β
  | .done b => b
  | .yield b => b

theorem forIn_once_bind {init : β} {body : Unit → β → M (ForInStep β)} {k : β → M α} :
    (forIn Once.mk init body >>= k) = (body () init >>= fun x => k (roundVal x)) := by
  show ((body () init >>= fun s => match s with
    | .done b => pure b
    | .yield b => pure b) >>= k) = _
  rw [bind_assoc]
  congr 1
  funext s
  cases s <;> rw [pure_bind] <;> rfl

/-- A block run once: its body, then the rest from the state it left. -/
theorem Sim.once {init : β} {body : Nat → Unit → β → M (ForInStep β)} {k : Nat → β → M α}
    (h : Sim P (fun f => body f () init >>= fun x => k f (roundVal x)) m r) :
    Sim P (fun f => forIn Once.mk init (body f) >>= k f) m r := by
  have he : (fun f => forIn Once.mk init (body f) >>= k f) =
      fun f => body f () init >>= fun x => k f (roundVal x) :=
    funext fun _ => forIn_once_bind
  rw [he]
  exact h

/-! ## Loops -/

/-- What one round of a C loop gives, against what the port's loop function
`rf` unfolds to from the corresponding state (`r`): the loop ends, and `P`
holds, or it goes round again, and the port is at a state that `Inv`
relates to the C side's, with a measure below `bound`. -/
def Round {σ : Type} (P : β → Mem → Aeneas.Std.Result γ → Prop) (rf : σ → Aeneas.Std.Result γ)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (bound : Nat) (x : ForInStep β) (m' : Mem)
    (r : Aeneas.Std.Result γ) : Prop :=
  match x with
  | .done b => P b m' r
  | .yield b => ∃ s, r = rf s ∧ Inv b m' s ∧ μ s < bound

theorem Round.done {σ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop}
    {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop} {μ : σ → Nat} {bound : Nat}
    {b : β} {m' : Mem} {r : Aeneas.Std.Result γ} (h : P b m' r) :
    Round P rf Inv μ bound (.done b) m' r := h

theorem Round.yield {σ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop}
    {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop} {μ : σ → Nat} {bound : Nat}
    {b : β} {m' : Mem} {r : Aeneas.Std.Result γ} (s : σ) (hr : r = rf s) (hI : Inv b m' s)
    (hμ : μ s < bound) : Round P rf Inv μ bound (.yield b) m' r := ⟨s, hr, hI, hμ⟩

theorem fuel_loop_succ (body : β → M (ForInStep β)) (n : Nat) (b : β) :
    Fuel.loop body (n + 1) b = (body b >>= fun x => match x with
      | .done b => pure b
      | .yield b => Fuel.loop body n b) := rfl

/-- The loop rule with the fuel of the loop apart from the fuel its body
passes on: both only have to be large enough. -/
theorem Sim.loop_aux {σ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop}
    {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop} {μ : σ → Nat}
    {body : Nat → β → M (ForInStep β)}
    (hbody : ∀ b m s, Inv b m s → Sim (Round P rf Inv μ (μ s)) (fun f => body f b) m (rf s)) :
    ∀ (k : Nat) (b : β) (m : Mem) (s : σ), μ s < k → Inv b m s →
      (∃ n b' m', (∀ f g, n ≤ f → n ≤ g → (Fuel.loop (body f) g b).run m = .ok (b', m')) ∧
        P b' m' (rf s)) ∨
      (∃ n, ∀ f g, n ≤ f → n ≤ g →
        ∃ e, (Fuel.loop (body f) g b).run m = .error e ∧ Undefined e) ∨
      (∃ n, (∀ f g, n ≤ f → n ≤ g →
        ∃ e, (Fuel.loop (body f) g b).run m = .error e ∧ Stop e) ∧ ∃ e, rf s = .fail e) := by
  intro k
  induction k with
  | zero =>
    intro b m s h
    exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro b m s hk hI
    have hsucc : ∀ {n g : Nat}, n + 1 ≤ g → ∃ g', g = g' + 1 ∧ n ≤ g' :=
      fun {n g} h => ⟨g - 1, by omega, by omega⟩
    rcases hbody b m s hI with ⟨n, x, m1, hr, hx⟩ | ⟨n, hr⟩ | ⟨n, hr, hf⟩
    · cases x with
      | done b1 =>
        refine Or.inl ⟨n + 1, b1, m1, fun f g hf hg => ?_, hx⟩
        obtain ⟨g', rfl, -⟩ := hsucc hg
        rw [fuel_loop_succ, run_bind_of_ok (hr f (by omega))]
        rfl
      | yield b1 =>
        obtain ⟨s1, he, hI1, hlt⟩ := hx
        have hstep : ∀ f g', n ≤ f →
            (Fuel.loop (body f) (g' + 1) b).run m = (Fuel.loop (body f) g' b1).run m1 := by
          intro f g' hf
          rw [fuel_loop_succ, run_bind_of_ok (hr f hf)]
        rw [he]
        rcases ih b1 m1 s1 (by omega) hI1 with ⟨n1, b2, m2, h1, h2⟩ | ⟨n1, h1⟩ | ⟨n1, h1, h2⟩
        · refine Or.inl ⟨max n n1 + 1, b2, m2, fun f g hf hg => ?_, h2⟩
          obtain ⟨g', rfl, hg'⟩ := hsucc hg
          exact (hstep f g' (by omega)).trans (h1 f g' (by omega) (by omega))
        · refine Or.inr (Or.inl ⟨max n n1 + 1, fun f g hf hg => ?_⟩)
          obtain ⟨g', rfl, hg'⟩ := hsucc hg
          obtain ⟨e, h2, h3⟩ := h1 f g' (by omega) (by omega)
          exact ⟨e, (hstep f g' (by omega)).trans h2, h3⟩
        · refine Or.inr (Or.inr ⟨max n n1 + 1, fun f g hf hg => ?_, h2⟩)
          obtain ⟨g', rfl, hg'⟩ := hsucc hg
          obtain ⟨e, h3, h4⟩ := h1 f g' (by omega) (by omega)
          exact ⟨e, (hstep f g' (by omega)).trans h3, h4⟩
    · refine Or.inr (Or.inl ⟨n + 1, fun f g hf hg => ?_⟩)
      obtain ⟨g', rfl, -⟩ := hsucc hg
      obtain ⟨e, h1, h2⟩ := hr f (by omega)
      exact ⟨e, by rw [fuel_loop_succ, run_bind_of_err h1], h2⟩
    · refine Or.inr (Or.inr ⟨n + 1, fun f g hf' hg => ?_, hf⟩)
      obtain ⟨g', rfl, -⟩ := hsucc hg
      obtain ⟨e, h1, h2⟩ := hr f (by omega)
      exact ⟨e, by rw [fuel_loop_succ, run_bind_of_err h1], h2⟩

/-- A C loop against the port's loop function `rf`: `Inv` relates the C
side's state and memory to the port's state at the start of a round, one
round from there gives what `Round` says, and the measure falls. The
loop's body may call functions with loops of their own. -/
theorem Sim.loop {σ : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop}
    {rf : σ → Aeneas.Std.Result γ} (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → M (ForInStep β)} {b : β} {m : Mem} {s : σ} (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round P rf Inv μ (μ s)) (fun f => body f () b) m (rf s)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f)) m (rf s) := by
  show Sim P (fun f => Fuel.loop (body f ()) f b) m (rf s)
  rcases Sim.loop_aux (body := fun f => body f ()) hbody (μ s + 1) b m s (Nat.lt_succ_self _) hI
    with ⟨n, b', m', h1, h2⟩ | ⟨n, h1⟩ | ⟨n, h1, h2⟩
  · exact Or.inl ⟨n, b', m', fun f hf => h1 f f hf hf, h2⟩
  · exact Or.inr (Or.inl ⟨n, fun f hf => h1 f f hf hf⟩)
  · exact Or.inr (Or.inr ⟨n, fun f hf => h1 f f hf hf, h2⟩)

/-- `Sim.loop` with the rest of both functions after the loops. -/
theorem Sim.loop_both {σ : Type} {rf : σ → Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ}
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (Q : β → Mem → δ → Prop)
    {body : Nat → Unit → β → M (ForInStep β)} {k : Nat → β → M α} {b : β} {s : σ}
    (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round (Ret Q) rf Inv μ (μ s)) (fun f => body f () b) m (rf s))
    (hk : ∀ b m' y, rf s = .ok y → Q b m' y → Sim P (fun f => k f b) m' (rk y)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (Aeneas.Std.bind (rf s) rk) :=
  Sim.both (Sim.loop Inv μ hI hbody) hk

/-- `Sim.loop` with more of the C side after the loop, where the port ends
with its loop, and `Q` says where the port is then. -/
theorem Sim.loop_end {σ : Type} {rf : σ → Aeneas.Std.Result γ}
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    {body : Nat → Unit → β → M (ForInStep β)} {k : Nat → β → M α} {b : β} {s : σ}
    (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round Q rf Inv μ (μ s)) (fun f => body f () b) m (rf s))
    (hk : ∀ b m', Q b m' (rf s) → Sim P (fun f => k f b) m' (rf s)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (rf s) :=
  Sim.cut (Sim.loop Inv μ hI hbody) hk

/-- `Sim.loop_end` for a loop that carries nothing of the C side's own from
one round to the next: all it changes is memory, and only its last round
leaves another state (the value an early return gave). -/
theorem Sim.loop_same {σ : Type} {rf : σ → Aeneas.Std.Result γ}
    (Inv : Mem → σ → Prop) (μ : σ → Nat) (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    {body : Nat → Unit → β → M (ForInStep β)} {k : Nat → β → M α} {b : β} {s : σ}
    (hI : Inv m s)
    (hbody : ∀ m s, Inv m s →
      Sim (Round Q rf (fun b' m s => b' = b ∧ Inv m s) μ (μ s)) (fun f => body f () b) m (rf s))
    (hk : ∀ b m', Q b m' (rf s) → Sim P (fun f => k f b) m' (rf s)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (rf s) := by
  refine Sim.loop_end (fun b' m s => b' = b ∧ Inv m s) μ Q ⟨rfl, hI⟩ ?_ hk
  rintro _ m s ⟨rfl, h⟩
  exact hbody m s h

/-- A loop of the C side alone: the port is not in a loop, and `Inv` and the
measure are over a state that only the proof has. -/
theorem Sim.loop_alone {σ : Type} (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    (Q : β → Mem → Aeneas.Std.Result γ → Prop) {body : Nat → Unit → β → M (ForInStep β)}
    {k : Nat → β → M α} {b : β} {s : σ} (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round Q (fun _ => r) Inv μ (μ s)) (fun f => body f () b) m r)
    (hk : ∀ b m', Q b m' r → Sim P (fun f => k f b) m' r) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m r :=
  Sim.cut (Sim.loop (rf := fun _ : σ => r) Inv μ hI hbody) hk

end

end Equiv
