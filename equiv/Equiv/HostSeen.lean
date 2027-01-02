import Equiv.Host
import Equiv.Inward

/-!
# Contracts with a world that goes on between calls

A contract of `Equiv/Host.lean` holds for every state `h` of the port's
world, so the C callee answers by its arguments alone: the same call has the
same answer however often it is made. The contracts here let the world go on.
The C side has the state of what lies outside as a number in its memory
(`Achates.Mem.world`), and a theorem takes any relation `sees` between such
a number and a state of the port's world. Each contract then says: where the
number before the call is seen as `h`, the C callee and the world's method do
what the contract of the same name in `Equiv/Host.lean` says, and the number
after the call is seen as the state that the method returns. So the theorem
covers a file that is read on from call to call, its end, and a cancel that
comes in the middle.

`sees` takes nothing away. For a world whose states can be listed, a number
can be the place of the state in the list, and then it tells the C side all
of the state (`Equiv/HostSeenWorld.lean` has such a world, with a file of
several pieces). With the relation that always holds, a contract here is the
one of `Equiv/Host.lean` (`read_still` and its like), so a theorem that takes
these says all that the same theorem with those says.
-/

namespace Equiv
open Achates


namespace Host.Seen

/-- The relation of a world that never changes what it answers. -/
def Still {H : Type} (_ : Nat) (_ : H) : Prop := True

variable {H : Type} (sees : Nat → H → Prop)

/-- `mp_msg` (`Host.mpMsg`). -/
def mpMsg {L A : Type} [LogArg A] (f : Ptr → I32 → Ptr → List VArg → M Unit)
    (g : H → L → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice A → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (log : Ptr) (lg : L) (lev : I32) (fmt : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (args : List VArg)
    (cs : Aeneas.Std.Slice A),
    sees m.world h → IsCStr m fmt s → ArgsAre m args cs.val →
    Equal (fun _ m' y => Unchanged m m' ∧ sees m'.world y) (fun _ => f log lev fmt args) m (g h lg (i32 lev) s cs)

/-- `mp_cancel_test` (`Host.cancelTest`). -/
def cancelTest (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), sees m.world h → Named names c k.ptr →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = r) ∧ sees m'.world y.2) (fun _ => f c) m (g h k)

/-- `fstat` (`Host.fstat`). -/
def fstat (f : I32 → Ptr → M I32)
    (g : H → Aeneas.Std.I32 →
      Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.I64) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (st : Ptr), sees m.world h → Writable m st 144 8 →
    Equal (fun r m' y => (UnchangedIn m m' [(st, 144)] ∧ (y.1.1 = true ↔ r = 0) ∧
        (y.1.1 = true → FieldIs m' st 24 U32 ⟨y.1.2.1.bv⟩ ∧ FieldIs m' st 48 I64 ⟨y.1.2.2.bv⟩)) ∧
        sees m'.world y.2)
      (fun _ => f fd st) m (g h (i32 fd))

/-- `mp_cancel_get_fd` (`Host.cancelGetFd`). -/
def cancelGetFd (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), sees m.world h → Named names c k.ptr →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i32 r) ∧ sees m'.world y.2) (fun _ => f c) m (g h k)

/-- `mp_cancel_wait` for 0.2 seconds (`Host.cancelWait`). -/
def cancelWait (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → F64 → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.cancel.Cancel), sees m.world h → Named names c k.ptr →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = r) ∧ sees m'.world y.2)
      (fun _ => f c (Float.ofBits 0x3fc999999999999a)) m (g h k 200#i32)

/-- `poll` of a descriptor and the cancel's (`Host.poll`). -/
def poll (f : Ptr → U64 → I32 → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fds : Ptr) (fd c : I32), sees m.world h → Writable m fds 16 4 →
    FieldIs m fds 0 I32 fd → FieldIs m fds 4 I16 1 → FieldIs m fds 6 I16 0 →
    FieldIs m fds 8 I32 c → FieldIs m fds 12 I16 1 → FieldIs m fds 14 I16 0 →
    Equal (fun _ m' y => (UnchangedIn m m' [(fds, 16)] ∧
        ∃ v : I16, FieldIs m' fds 14 I16 v ∧ (y.1 = true ↔ SInt.band (SInt.toS 32 v) 1 ≠ 0)) ∧
        sees m'.world y.2)
      (fun _ => f fds (SInt.toU 64 (if decide (c ≥ (0 : I32)) then (2 : I32) else (1 : I32)))
        (SInt.ofInt 32 (-1)))
      m (g h (i32 fd) (i32 c))

/-- `read` (`Host.read`). -/
def read (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32),
    sees m.world h → Writable m buf (SInt.toInt len).toNat 1 → 0 ≤ SInt.toInt len →
    SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => (y.1 = i32 (SInt.toS 32 r) ∧ -1 ≤ SInt.toInt r ∧
        ReadInto m m' buf (SInt.toInt len) (SInt.toInt r) s.val y.2.2.val) ∧ sees m'.world y.2.1)
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

/-! ## A world that never changes what it answers -/

/-- Takes the relation that always holds out of a contract. -/
macro "contract_still" n:ident : tactic => `(tactic| (
  unfold $n
  simp only [Still, and_true, forall_const, true_implies]
  rfl))

theorem mpMsg_still {L A : Type} [LogArg A] (f : Ptr → I32 → Ptr → List VArg → M Unit)
    (g : H → L → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A → Aeneas.Std.Result H) :
    mpMsg Still f g ↔ Host.mpMsg f g := by contract_still mpMsg
theorem cancelTest_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Bool × H)) :
    cancelTest Still names f g ↔ Host.cancelTest names f g := by contract_still cancelTest
theorem fstat_still (f : I32 → Ptr → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result ((Bool × Aeneas.Std.U32 × Aeneas.Std.I64) × H)) :
    fstat Still f g ↔ Host.fstat f g := by contract_still fstat
theorem cancelGetFd_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Aeneas.Std.I32 × H)) :
    cancelGetFd Still names f g ↔ Host.cancelGetFd names f g := by contract_still cancelGetFd
theorem cancelWait_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → F64 → M Bool)
    (g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) :
    cancelWait Still names f g ↔ Host.cancelWait names f g := by contract_still cancelWait
theorem poll_still (f : Ptr → U64 → I32 → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.Result (Bool × H)) :
    poll Still f g ↔ Host.poll f g := by contract_still poll
theorem read_still (f : I32 → Ptr → U64 → M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × Aeneas.Std.Slice Aeneas.Std.U8)) :
    read Still f g ↔ Host.read f g := by contract_still read

end Host.Seen
end Equiv
