import StreamRec
/-!
# A world whose `talloc_free` returns

The C's `talloc_free` cannot fail. The port's is a method of the world, and
the real one panics on a handle that names no entry of its tables, one freed
before. A theorem about a function that frees streams takes, of its own run
alone, that no call of the method fails there: the run is the same in
`frees inst`, the world `inst` with a `talloc_free` that returns the state it
was given where that of `inst` fails.
-/

namespace Equiv
open Aeneas.Std

open Classical in
/-- The state `inst.talloc_free h s` returns, or `h` where it returns none. -/
noncomputable def freedState {H : Type} (inst : rmpv_stream.host.Host H) (h : H)
    (s : rmpv_stream.stream_h.Stream) : H :=
  if e : ∃ h1, inst.talloc_free h s = .ok h1 then e.choose else h

/-- The world `inst` with a `talloc_free` that always returns: what that of
`inst` returns, or the state it was given where that one fails. -/
noncomputable def frees {H : Type} (inst : rmpv_stream.host.Host H) :
    rmpv_stream.host.Host H :=
  { inst with talloc_free := fun h s => .ok (freedState inst h s) }

theorem frees_ok {H : Type} (inst : rmpv_stream.host.Host H) (h : H)
    (s : rmpv_stream.stream_h.Stream) : ∃ h1, (frees inst).talloc_free h s = .ok h1 :=
  ⟨_, rfl⟩

/-- Where the world's own `talloc_free` returns, so does that of `frees`, with
the same state. -/
theorem frees_eq {H : Type} {inst : rmpv_stream.host.Host H} {h h1 : H}
    {s : rmpv_stream.stream_h.Stream} (e : inst.talloc_free h s = .ok h1) :
    (frees inst).talloc_free h s = .ok h1 := by
  have e1 : ∃ h1, inst.talloc_free h s = .ok h1 := ⟨_, e⟩
  change Result.ok (freedState inst h s) = _
  unfold freedState
  rw [dif_pos e1, ← e1.choose_spec, e]

/-- A second time changes nothing. -/
theorem frees_frees {H : Type} (inst : rmpv_stream.host.Host H) :
    frees (frees inst) = frees inst := by
  have h : ∀ h s, (frees (frees inst)).talloc_free h s = (frees inst).talloc_free h s :=
    fun h s => frees_eq rfl
  change { inst with talloc_free := (frees (frees inst)).talloc_free } = frees inst
  rw [funext fun h' => funext (h h')]
  rfl

end Equiv
