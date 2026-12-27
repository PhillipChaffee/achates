import Equiv.LavfPort
import StreamRec

/-!
# The opens of the port, in one line for each step

`stream_memory.c`'s and `stream_env.c`'s `open2` as the port has them, with
what follows the copy of the bytes named.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

/-- `MSGL_FATAL`, as C passes it. -/
theorem lev_fatal : msg.MSGL_FATAL = i32 (0 : Achates.I32) := by
  first | rfl | decide | (unfold msg.MSGL_FATAL; rfl)

/-- `STREAM_ERROR`, as C returns it. -/
theorem open_error : stream_h.STREAM_ERROR = i32 (0 : Achates.I32) := by
  first | rfl | decide | (unfold stream_h.STREAM_ERROR; rfl)

/-- `"hex://"` -/
abbrev memHex : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 6#usize [ 104#u8, 101#u8, 120#u8, 58#u8, 47#u8, 47#u8 ])

/-- `"memory://"` -/
abbrev memScheme : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 9#usize [
    109#u8, 101#u8, 109#u8, 111#u8, 114#u8, 121#u8, 58#u8, 47#u8, 47#u8])

/-- `"Invalid data.\n"` -/
abbrev memFail : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 14#usize [
    73#u8, 110#u8, 118#u8, 97#u8, 108#u8, 105#u8, 100#u8, 32#u8, 100#u8, 97#u8, 116#u8, 97#u8, 46#u8,
    10#u8])

/-- `open2` of `stream_memory.c` from the copy of its bytes on. -/
def memRest {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream) (args : stream_h.StreamOpenArgs)
    (hex : Bool) (d : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  if hex then
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_decode_hex (Aeneas.Std.alloc.vec.Vec.deref d)) fun o =>
    match o with
    | none => Aeneas.Std.bind (inst.mp_msg h st.log msg.MSGL_FATAL memFail
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg))) fun h1 =>
          .ok (stream_h.STREAM_ERROR, h1, st, args)
    | some x => Aeneas.Std.bind (stream_bstr.stream_bstr_open2 st args x) fun y => .ok (y.1, h, y.2, args)
  else Aeneas.Std.bind (stream_bstr.stream_bstr_open2 st args d) fun y => .ok (y.1, h, y.2, args)

/-- The bytes it copies. -/
def memText (a : stream_h.StreamOpenArgs) (d : Aeneas.Std.Slice Aeneas.Std.U8) : Aeneas.Std.Slice Aeneas.Std.U8 :=
  match a.special_arg with
  | .Bstr x => Aeneas.Std.alloc.vec.Vec.deref x
  | _ => d

theorem mem_port {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream) (a : stream_h.StreamOpenArgs)
    (ha : ∀ ss, a.special_arg ≠ .Concat ss) :
    stream_memory.open2 inst h st a =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref st.url)) fun s1 =>
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 s1 memHex) fun y =>
      Aeneas.Std.bind (if y.1 then .ok y.2 else
        Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 y.2 memScheme) fun z => .ok z.2)
      fun d => Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrdup (memText a d)) (memRest inst h st a y.1) := by
  obtain ⟨g, c, u, f, i, sa⟩ := a
  unfold stream_memory.open2
  cases sa with
  | Concat ss => exact absurd rfl (ha ss)
  | _ =>
    dsimp only [memText]
    refine step_congr _ fun s1 => ?_
    refine lifted ?_
    refine step_congr _ fun ⟨hex, d⟩ => ?_
    cases hex
    · dsimp only
      rw [if_neg Bool.false_ne_true]
      refine (congrArg (Aeneas.Std.bind · _) (if_neg Bool.false_ne_true)).trans ?_
      refine (Aeneas.Std.bind_assoc _ _ _).trans (lifted ?_)
      refine ((Aeneas.Std.bind_assoc _ _ _).trans ?_).trans (Aeneas.Std.bind_assoc _ _ _).symm
      refine step_congr _ fun ⟨_, z⟩ => returned ((Eq.trans ?_ (returned rfl).symm))
      refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun w => returned ?_)
      rfl
    · refine returned (Eq.trans ?_ (returned rfl).symm)
      refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun w => returned ?_)
      refine step_congr _ fun o => ?_
      cases o with
      | none => exact lifted (lifted rfl)
      | some x => rfl

/-- `"env://"` -/
abbrev envScheme : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 6#usize [ 101#u8, 110#u8, 118#u8, 58#u8, 47#u8, 47#u8 ])

/-- `"Could not read from environment variable '%.*s'\n"` -/
abbrev envFail : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 48#usize [
    67#u8, 111#u8, 117#u8, 108#u8, 100#u8, 32#u8, 110#u8, 111#u8, 116#u8, 32#u8, 114#u8, 101#u8, 97#u8, 100#u8, 32#u8, 102#u8, 114#u8, 111#u8, 109#u8, 32#u8, 101#u8, 110#u8, 118#u8, 105#u8, 114#u8, 111#u8, 110#u8, 109#u8, 101#u8, 110#u8, 116#u8, 32#u8, 118#u8, 97#u8, 114#u8, 105#u8, 97#u8, 98#u8, 108#u8, 101#u8, 32#u8, 39#u8, 37#u8, 46#u8, 42#u8, 115#u8, 39#u8, 10#u8])

/-- `open2` of `stream_env.c` once `getenv` has answered. -/
def envRest {H : Type} (inst : host.Host H) (st : stream_h.Stream) (args : stream_h.StreamOpenArgs)
    (d : Slice Aeneas.Std.U8) (z : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  match z.1 with
  | none => Aeneas.Std.bind (inst.mp_msg z.2 st.log msg.MSGL_FATAL envFail
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [
        rmpv_stream.rmpv_misc.cprintf.CArg.Int (Aeneas.Std.UScalar.hcast .I32 (Slice.len d)),
        rmpv_stream.rmpv_misc.cprintf.CArg.Str (some d)]))) fun h1 =>
          .ok (stream_h.STREAM_ERROR, h1, st, args)
  | some x => Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref x)) fun s =>
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrdup s) fun w =>
      Aeneas.Std.bind (stream_bstr.stream_bstr_open2 st args w) fun y => .ok (y.1, z.2, y.2, args)

theorem env_port {H : Type} (inst : host.Host H) (h : H) (st : stream_h.Stream) (a : stream_h.StreamOpenArgs) :
    stream_env.open2 inst h st a =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref st.url)) fun s1 =>
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 s1 envScheme) fun y =>
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrdup0 y.2) fun n =>
      Aeneas.Std.bind (inst.getenv h (Aeneas.Std.alloc.vec.Vec.deref n)) (envRest inst st a y.2) := by
  unfold stream_env.open2
  refine step_congr _ fun s1 => lifted (step_congr _ fun ⟨_, d⟩ => step_congr _ fun n => ?_)
  refine step_congr _ fun ⟨val, h1⟩ => ?_
  cases val with
  | none => exact lifted (lifted (lifted rfl))
  | some x => rfl

end Equiv.StreamGen
