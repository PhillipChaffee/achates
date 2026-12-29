import Equiv.Host

/-!
# The contract of FFmpeg's AES

FFmpeg keeps its AES state (`struct AVAES`) to itself: the C side holds a
pointer that no block of the model's memory answers to, as `Equiv/Dtor.lean`
has it. The port holds the round keys as a value. `ciphers a k` says that
the state at `a` is that of the port's `k`; a theorem holds for any such
relation that the contract holds of.
-/

namespace Equiv.Host
open Achates

/-- `av_aes_crypt (a, dst, dst, n, NULL, 0)` against the port's own
`av_aes_crypt`: where `a` is the state of the port's `k`, and the `n` blocks
of 16 bytes at `dst` are writable and hold the first bytes of the port's
buffer, the C callee returns whenever the port's does, writes no byte of
the model's memory but those blocks, and leaves there what the port's
leaves at the start of its buffer, whose length stays. -/
def aesCrypt {κ : Type} (ciphers : Ptr → κ → Prop)
    (f : Ptr → Ptr → Ptr → I32 → Ptr → I32 → M Unit)
    (g : κ → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (a dst : Ptr) (k : κ) (n : I32) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    ciphers a k → 0 ≤ SInt.toInt n → 16 * (SInt.toInt n).toNat ≤ s.length →
    Region m dst (s.val.take (16 * (SInt.toInt n).toNat)) →
    Writable m dst (16 * (SInt.toInt n).toNat) 1 →
    Equal (fun _ m' y => UnchangedIn m m' [(dst, 16 * (SInt.toInt n).toNat)] ∧
        y.length = s.length ∧ Region m' dst (y.val.take (16 * (SInt.toInt n).toNat)))
      (fun _ => f a dst dst n Ptr.null (0 : I32)) m (g k s (Equiv.i32 n))

/-- `av_aes_alloc ()`: a pointer to a new state of FFmpeg's that holds no
key yet (`blank`), which is not NULL (the model's allocations succeed),
points to no block of the model's memory, and reads back as itself from a
member it is stored in; no block of that memory changes. -/
def aesAlloc (blank : Ptr → Prop) (f : M Ptr) : Prop :=
  ∀ m : Mem, ∃ a m', f.run m = .ok (a, m') ∧ Unchanged m m' ∧ a ≠ .null ∧
    (∀ b o, a ≠ .obj b o) ∧
    CVal.decode (CVal.encode a) = .ok a ∧ blank a

/-- `av_aes_init (a, key, key_bits, 0)` against the port's own
`av_aes_init`: where `a` is a state `av_aes_alloc` made and `key` points to
the port's bytes, the C callee returns whenever the port's does and writes
no byte of the model's memory. It returns a negative number where the
port's gives no state, and where it gives one, a number that is not
negative, and `a` is that state (`ciphers`). -/
def aesInit {κ : Type} (blank : Ptr → Prop) (ciphers : Ptr → κ → Prop)
    (f : Ptr → Ptr → I32 → I32 → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result (Option κ)) : Prop :=
  ∀ (m : Mem) (a key : Ptr) (bits : I32) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    blank a → Region m key s.val →
    Equal (fun r m' y => Unchanged m m' ∧ match y with
        | none => SInt.toInt r < 0
        | some k => 0 ≤ SInt.toInt r ∧ ciphers a k)
      (fun _ => f a key bits (0 : I32)) m (g s (Equiv.i32 bits))

end Equiv.Host
