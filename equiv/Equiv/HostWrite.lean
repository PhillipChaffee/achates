import Equiv.Host
import Equiv.LoopRegion
/-!
# `write`, from a whole buffer

`Host.write` asks for the first `len` bytes of the port's buffer alone,
since a caller may hand over a longer slice than what lies at the pointer.
A function that is handed all of its buffer has more than that. This is the
contract with the whole buffer as its premise, and the step of the struct
tier that takes it.
-/

namespace Equiv.Host
open Achates

/-- `write` from a memory that holds the whole of the port's buffer. -/
def writeWhole {H : Type} (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32),
    Region m buf s.val → 0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 (SInt.toS 32 r))
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

theorem write.whole {H : Type} {f : I32 → Ptr → U64 → M I64}
    {g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)} (hc : write f g) : writeWhole f g := by
  intro m h fd buf s len hr h0 h1
  obtain ⟨b, o, blk, rfl, hb⟩ := id hr
  obtain ⟨n, hn⟩ := hc m h fd (.obj b o) s len (Loop.region_take hr _) h0 h1
  exact ⟨n, fun k hk => agree_mono (hn k hk) fun _ _ _ h => ⟨h.1, h.2.1⟩⟩

end Equiv.Host

/-- A call of `write` with the whole of the buffer at the pointer. -/
macro "host_write" : tactic => `(tactic| (
  have := Equiv.Host.write.whole (by assumption)
  host_call))

macro_rules | `(tactic| struct_step) => `(tactic| host_write)
