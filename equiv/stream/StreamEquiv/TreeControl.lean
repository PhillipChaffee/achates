import StreamEquiv.TreeLeaf
import Equiv.TreeGrow
import Equiv.LocalSlot

/-!
# A stream handed to its `control`

What `Tree` says of a stream on `stream_lavf.c`'s backend, and that it holds
after a call that wrote only the `AVIOContext`'s bytes.
-/

namespace Equiv.StreamGen
open rmpv_stream Achates Equiv
set_option linter.unusedSimpArgs false

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m m1 : Mem} {b : Nat}
  {v : stream_h.Stream} {N : List Nat}

/-- The members `control` reads: the logger, and the context in `priv`, which
the port's handle names. -/
theorem Tree.lavf (h : Tree wd K d m (.obj b 0) v N) (hf : v.fill_buffer = .LavfFillBuffer)
    {k : rmpv_stream.avio.AvioContext} (hp : v.priv_ = .Lavf k) {c : Ptr}
    (hc : FieldIs m (.obj b 0) 80 Ptr c) :
    b < m.blocks.size ∧ b ∈ N ∧ (∃ log, FieldIs m (.obj b 0) 152 Ptr log) ∧ wd.names c k.id := by
  obtain ⟨⟨b', r, pp, P, he, rfl, h1, -, h3⟩, -, h5⟩ := h
  cases he
  have h6 := h1.fixed
  unfold FixedAt at h6
  refine ⟨(h5 b (by simp)).1, by simp, h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rcases h3.leaf (.inr (.inl hf)) with ⟨h, -⟩ | ⟨_, _, _, _, -, -, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ |
    ⟨k', -, h, -, -, -, -, h'⟩ | ⟨_, _, -, -, h, -⟩
  · rw [hf] at h; exact absurd h nofun
  · rw [hp] at h; exact absurd h nofun
  · rw [hp] at h; exact absurd h nofun
  · rw [hp] at h
    cases h
    exact Equiv.Tree.fieldIs_inj hc h1.priv ▸ h'
  · rw [hp] at h; exact absurd h nofun

/-- A call that wrote only bytes outside the stream. -/
theorem Tree.past (h : Tree wd K d m (.obj b 0) v N) (hk : KeptIn init K m) {i : Nat} {o : Int} {n : Nat}
    (hU : UnchangedIn m m1 [(.obj i o, n)]) (ho : Outside K N (.obj i o)) :
    Tree wd K d m1 (.obj b 0) v N ∧ KeptIn init K m1 := by
  have hm := moved_unchangedIn hU [] (by simp) (by simp)
  have hs : ∀ a j, Span (.obj i o) n a j → a ∉ N ∧ ¬ K a := by
    rintro a j ⟨rfl, -⟩
    exact ho _ _ rfl
  have hoff : Off K m [] (Span (.obj i o) n) := hk.off (by simp) fun a j h => (hs a j h).2
  have hN : ∀ a ∈ N, a ∉ ([] : List Nat) ∧ ∀ j, ¬ Span (.obj i o) n a j :=
    fun a ha => ⟨by simp, fun j h => (hs a j h).1 ha⟩
  exact ⟨⟨h.node.moved hm hoff (fun hi hb => hb.moved hm hoff hi) hN, h.nodup,
    fun a ha => ⟨hm.lt (h.apart a ha).1, (h.apart a ha).2⟩⟩,
    hk.moved hm (by simp) fun a j h => (hs a j h).2⟩

/-- The stream as it is, after nothing. -/
theorem Tree.after_self (h : Tree wd K d m (.obj b 0) v N) {W : Nat → Nat → Prop} :
    After wd K d m (.obj b 0) N W m v := ⟨N, h, Moved.refl _ _ _⟩

/-- The member `control`. -/
theorem Tree.control (h : Tree wd K d m (.obj b 0) v N) :
    FieldIs m (.obj b 0) 40 Ptr (fn_backend_ControlFn v.control) := by
  obtain ⟨⟨b', r, pp, P, he, rfl, h1, -, -⟩, -, -⟩ := h
  cases he
  exact h1.fixed.2.2.2.2.1

end Equiv.StreamGen
