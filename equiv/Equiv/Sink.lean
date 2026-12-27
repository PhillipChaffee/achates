import Equiv.SimHeld
/-!
# A function called through a pointer that takes bytes

A C function that is given `void (*write_cb)(void *ctx, const char *data,
size_t len)` hands its bytes on. The port's takes a trait's method and a
value in place of `ctx`. `Sink` is what the theorem asks of the two: the
callback writes nothing but its own bytes (`rs`), and leaves in them what
the method returns.
-/
namespace Equiv
open Achates

/-- The callback `call`, on its `ctx`, does what the port's `put` does:
`rel M c` says that its own memory, the regions `rs`, holds `c` in `M`.

* `keeps`: `rel` reads the blocks of `rs` alone, and of those not who their
  talloc parent is.
* `call`: from a memory where `ctx` holds `c` and `p` the bytes of `s`, at
  most `n` of them and in none of the callback's blocks, the call returns,
  has written nothing but bytes of `rs`, and `ctx` holds what `put` gives.
  It neither allocates nor frees. -/
structure Sink {C : Type} (call : Ptr → Ptr → U64 → M Unit)
    (put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C) (rel : Mem → C → Prop)
    (ctx : Ptr) (n : Nat) (rs : List (Ptr × Nat)) : Prop where
  keeps : ∀ {M M' : Mem} {c : C}, (∀ r ∈ rs, ∀ j, parentOf r.1 = some j → PastIn [] j M M') →
    rel M c → rel M' c
  call : ∀ {M : Mem} {c : C} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}, rel M c →
    Region M p s.val → (∀ r ∈ rs, OtherBlock r.1 p) → s.length ≤ n →
    ∃ c' M', put c s = .ok c' ∧ (call ctx p (UInt.ofNat 64 s.length)).run M = .ok ((), M') ∧
      UnchangedIn M M' rs ∧ rel M' c'

/-- The callback's bytes are in blocks of `m` that are none of the static
objects and none of those of `ps`. -/
def SinkApart (init : M Unit) (m : Mem) (rs : List (Ptr × Nat)) (ps : List Ptr) : Prop :=
  ∀ r ∈ rs, InMem m r.1 ∧ NotStatic init r.1 ∧ ∀ p ∈ ps, OtherBlock r.1 p

/-- A step that wrote only bytes of the block `i` kept every other. -/
theorem PastIn.other {rs : List (Ptr × Nat)} {j : Nat} {M M' : Mem} (h : PastIn rs j M M')
    (hr : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → b ≠ j) : PastIn [] j M M' := by
  intro b hb
  obtain ⟨b', hb', hin⟩ := h b hb
  refine ⟨b', hb', hin.live, hin.readonly, hin.align, hin.kind, hin.dtor, hin.size,
    fun k _ => hin.data k fun r hm => ?_⟩
  have := hr r hm
  revert this
  cases r.1 with
  | obj b o => exact fun h => .inl fun he => h b o rfl he.symm
  | _ => simp [ApartAt]

end Equiv
