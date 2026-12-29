import Equiv.Contracts
import Equiv.Host
import Equiv.Sim

/-!
# `strtoll` and `strtod`, and the `errno` a caller reads after them

`json_parse` sets `errno` to 0, calls `strtoll (p, &end, 0)` and reads
`errno`; then the same with `strtod`. The port's models of the two return
whether the number was out of range (`erange`), and it asks that.

The contract of `strtoll` (`Equiv.Contract.strtoll`) says that the call
writes `*endptr` alone, for the functions that never look at `errno`. So
the contract here is of the two calls that C makes of it, the number's
and then `__errno_location ()`: what the caller sees where it reads the
word. In the model the word takes its value when its address is asked
for.
-/

namespace Equiv.Contract
open Achates

/-- `f (p, endptr)`, which reads a number from a text, and then
`__errno_location ()`, against the port's model `g` of `f`, whose result
says by `consumed` how many bytes the number took and by `erange` that it
was out of range: from a memory where `p` holds the C string `s`, `ep` is
8 writable bytes, `e` is `errno`'s word and holds 0, and the three are
apart, the first call returns the port's number (`R`), and the second
returns `e`. They write no byte but the 8 at `ep` and the 4 at `e`; `ep`
holds `p` moved by the bytes the number took, no more than the string
has, and `e` holds 0 exactly where the number was in range.

Checked against glibc on x86-64, for `strtoll` with base 0 and `strtod`,
by `docs/research/contract-check/number_errno_check.rs`. -/
def numberErrno {α S : Type} (R : α → S → Prop) (consumed : S → Aeneas.Std.Usize)
    (erange : S → Bool) (e : Ptr) (f : Ptr → Ptr → M α) (loc : M Ptr)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result S) : Prop :=
  ∀ (m : Mem) (p ep : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    IsCStr m p s → Host.Writable m ep 8 8 → Host.Writable m e 4 4 → ApartAt ep 8 e 4 →
    ApartAt ep 8 p (s.length + 1) → ApartAt e 4 p (s.length + 1) → FieldIs m e 0 I32 0 →
    Equal (fun (r : α × Ptr) m' y => UnchangedIn m m' [(ep, 8), (e, 4)] ∧ R r.1 y ∧ r.2 = e ∧
        (consumed y).val ≤ s.length ∧ FieldIs m' ep 0 Ptr (found p (some (consumed y))) ∧
        ∃ w : I32, FieldIs m' e 0 I32 w ∧ (w = 0 ↔ erange y = false))
      (fun _ => do let r ← f p ep; let q ← loc; pure (r, q)) m (g s)

/-- `__errno_location ()` returns the address `e` every time, and writes
nothing but `errno`'s word. -/
def errnoWord (e : Ptr) (loc : M Ptr) : Prop :=
  ∀ m, ∃ m', loc.run m = .ok (e, m') ∧ UnchangedIn m m' [(e, 4)]

/-- A run of the number's call and of `__errno_location ()` after it. -/
theorem _root_.Equiv.Sim.number {α β γ S : Type} {P : β → Mem → Aeneas.Std.Result γ → Prop}
    {R : α → S → Prop} {consumed : S → Aeneas.Std.Usize}
    {erange : S → Bool} {e : Ptr} {f : Ptr → Ptr → M α} {loc : M Ptr}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result S}
    (h : numberErrno R consumed erange e f loc g) {m : Mem} {p ep : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat → α → Ptr → M β} {j : S → Aeneas.Std.Result γ}
    (hp : IsCStr m p s) (hep : Host.Writable m ep 8 8) (he : Host.Writable m e 4 4)
    (h1 : ApartAt ep 8 e 4) (h2 : ApartAt ep 8 p (s.length + 1))
    (h3 : ApartAt e 4 p (s.length + 1)) (h0 : FieldIs m e 0 I32 0)
    (hk : ∀ a m' y, UnchangedIn m m' [(ep, 8), (e, 4)] → R a y → (consumed y).val ≤ s.length →
      FieldIs m' ep 0 Ptr (found p (some (consumed y))) →
      ∀ w : I32, FieldIs m' e 0 I32 w → (w = 0 ↔ erange y = false) →
      Sim P (fun n => k n a e) m' (j y)) :
    Sim P (fun n => f p ep >>= fun a => loc >>= fun q => k n a q) m (Aeneas.Std.bind (g s) j) := by
  have := Sim.call_eq (k := fun n (r : α × Ptr) => k n r.1 r.2) (rk := j) (P := P)
    (h m p ep s hp hep he h1 h2 h3 h0) (FuelMono.of_const fun _ _ => rfl) rfl
    (fun a m' y _ ⟨h4, h5, h6, h7, h8, w, h9, h10⟩ => by
      rw [h6]
      exact hk _ _ _ h4 h5 h7 h8 w h9 h10)
  simpa only [bind_assoc, pure_bind] using this

end Equiv.Contract
