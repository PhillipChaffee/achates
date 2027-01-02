import Equiv.HostSeenMore
import Equiv.HostWrite

/-!
# `write`, from a whole buffer, in a world that goes on

`Equiv/HostWrite.lean` for the contracts of `Equiv/HostSeen.lean`.
-/

namespace Equiv.Host.Seen
open Achates

/-- `write` from a memory that holds the whole of the port's buffer. -/
def writeWhole {H : Type} (sees : Nat → H → Prop) (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32), sees m.world h →
    Region m buf s.val → 0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i32 (SInt.toS 32 r)) ∧ sees m'.world y.2)
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

theorem write.whole {H : Type} {sees : Nat → H → Prop} {f : I32 → Ptr → U64 → M I64}
    {g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)} (hc : Seen.write sees f g) : writeWhole sees f g := by
  intro m h fd buf s len hw hr h0 h1
  obtain ⟨b, o, blk, rfl, hb⟩ := id hr
  obtain ⟨n, hn⟩ := hc m h fd (.obj b o) s len hw (Loop.region_take hr _) h0 h1
  exact ⟨n, fun k hk => agree_mono (hn k hk) fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩

end Equiv.Host.Seen

/-- A call of `write` with the whole of the buffer at the pointer. -/
macro "host_write_seen" : tactic => `(tactic| (
  have := Equiv.Host.Seen.write.whole (by assumption)
  host_call))

macro_rules | `(tactic| struct_step) => `(tactic| host_write_seen)
