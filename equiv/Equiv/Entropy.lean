import Equiv.Host
import Equiv.ArrayMember
import Equiv.Several
/-!
# Random bytes and the raw clock

`mp_rand_seed` asks the system for the state of its generator where the
caller gives it no seed, and mpv's clock where the system has no random
bytes. The port asks its outside world for the same two things. Each
contract below has the form of those of `Equiv/Host.lean`: the C callee
and the world's method answer the same, and the C callee writes the buffer
it is handed and no other byte of the model's memory.

The two clocks answer in the same unit from two different starts:
`mp_raw_time_ns` reads `CLOCK_MONOTONIC_RAW` and the port's own world reads
the time since 1970 (rmpv `crates/misc/src/host.rs`). A theorem that takes
`rawTime` is about a port whose world is asked the clock mpv reads.

`mp_rand_seed`'s theorem takes it that the system has random bytes where
the caller gives no seed (`src/equiv/draws.rs`), so its call for them is a
step of its own (`random_step`): the answer is the one that hypothesis
gives, and the clock is never asked.
-/
namespace Equiv.Host
open Achates

/-- `av_random_bytes (buf, 32)` against the world's `av_random_bytes`,
which gives four words: handed 32 writable bytes at `buf`, aligned to 8,
the C callee returns 0 exactly where the world has random bytes to give,
writes no byte of the model's memory but those 32, and where it returns 0
leaves the words there, one after the other, each as the C reads a
`uint64_t`. Where it does not return 0 it says nothing of what is in them.

libavutil documents that the call fills the buffer and returns 0, or
returns an error code. `docs/research/random-check/random_check.c` checks
against it the bytes written and the result. -/
def randomBytes {H : Type} (f : Ptr → U64 → M I32)
    (g : H → Aeneas.Std.Result (Option (Aeneas.Std.Array Aeneas.Std.U64 4#usize) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (buf : Ptr), Writable m buf 32 8 →
    Equal (fun r m' y => UnchangedIn m m' [(buf, 32)] ∧
        match y.1 with
        | none => r ≠ 0
        | some v => r = 0 ∧ FieldIs m' buf 0 U64 ⟨(elt v 0).bv⟩ ∧ FieldIs m' buf 8 U64 ⟨(elt v 1).bv⟩ ∧
            FieldIs m' buf 16 U64 ⟨(elt v 2).bv⟩ ∧ FieldIs m' buf 24 U64 ⟨(elt v 3).bv⟩)
      (fun _ => f buf (32 : U64)) m (g h)

/-- `mp_raw_time_ns ()` against the world's: the same number of
nanoseconds, and no byte of the model's memory written. -/
def rawTime {H : Type} (f : M U64) (g : H → Aeneas.Std.Result (Aeneas.Std.U64 × H)) : Prop :=
  ∀ (m : Mem) (h : H),
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = u64 r) (fun _ => f) m (g h)

/-- The call for random bytes, with the contract `hc`, where the world has
some whenever `c` holds (`hr`) and it does: the C side gets 0 and the
words, the port the same words. -/
theorem random_step {H γ δ : Type} {f : Ptr → U64 → M I32}
    {g : H → Aeneas.Std.Result (Option (Aeneas.Std.Array Aeneas.Std.U64 4#usize) × H)}
    (hc : randomBytes f g) {h : H} {c : Prop} (hr : c → ∃ v h', g h = .ok (some v, h'))
    (hcond : c) {m0 : Mem} {b : Nat} {o : Int} (hw : AccessOk m0 b o 32 8 true)
    {Q : γ → Mem → δ → Prop} {K : I32 × Mem → Except Err (γ × Mem)}
    {L : Option (Aeneas.Std.Array Aeneas.Std.U64 4#usize) × H → Aeneas.Std.Result δ}
    (hok : ∀ m1 v h', UnchangedIn m0 m1 [(.obj b o, 32)] → AccessOk m1 b o 32 8 false →
      FieldIs m1 (.obj b o) 0 U64 ⟨(elt v 0).bv⟩ → FieldIs m1 (.obj b o) 8 U64 ⟨(elt v 1).bv⟩ →
      FieldIs m1 (.obj b o) 16 U64 ⟨(elt v 2).bv⟩ → FieldIs m1 (.obj b o) 24 U64 ⟨(elt v 3).bv⟩ →
      Agree Q (K (0, m1)) (L (some v, h'))) :
    Agree Q ((f (.obj b o) (32 : U64)).run m0 >>= K) (g h >>= L) := by
  obtain ⟨v, h', hv⟩ := hr hcond
  rcases equal_cases (hc m0 h (.obj b o) ⟨b, o, rfl, hw⟩) with
    ⟨a, m1, hca, y, hy, hu, hR⟩ | ⟨s, hca⟩ | ⟨e, -, -, x, hx⟩
  · rw [hv, Aeneas.Std.Result.ok.injEq] at hy
    subst hy
    obtain ⟨rfl, h0, h1, h2, h3⟩ := hR
    have ha : AccessOk m1 b o 32 8 false := by
      have hw' := accessOk_in hu hw
      unfold AccessOk at hw' ⊢
      split at hw'
      · exact ⟨hw'.1, hw'.2.1, hw'.2.2.1, fun hf => absurd hf Bool.false_ne_true, hw'.2.2.2.2⟩
      · exact hw'.elim
    rw [hca, hv, except_bind_ok, result_bind_ok]
    exact hok m1 v h' hu ha h0 h1 h2 h3
  · rw [hca, except_bind_error]
    exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [hv] at hx
    exact absurd hx Aeneas.Std.ok_not_fail

end Equiv.Host

/-- `random_step` at the goal's call: the contract and the promise of
random bytes are hypotheses, and the seed is 0 on this path.

The struct tier runs its last step with error recovery, under which a
`case` that fails logs the error and admits its goal. The step is
therefore the first of two alternatives, where it only fails. -/
macro "random_call" : tactic => `(tactic| first
  | (refine Equiv.Host.random_step (by assumption) (by assumption) ?hcond ?hw ?hok
     case hcond =>
       first
         | assumption
         | (unfold Achates.UInt.toNat; simp only [*]; rfl)
         | (simp_all; done)
         | bvk
     case hw => first | assumption | access_among
     case' hok => intro _ _ _ _ _ _ _ _ _)
  | fail "random_call: not a call for random bytes")

macro_rules | `(tactic| struct_step) => `(tactic| random_call)
