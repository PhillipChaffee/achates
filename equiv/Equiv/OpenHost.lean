import Equiv.Host

/-!
# What an open asks of the world

`stream_cb.c`'s `open_cb` finds the client's open function
(`mp_streamcb_lookup`), calls it, and makes a cancel object under the stream
where the client set a `cancel_fn`. The contracts of those calls.
`docs/research/contract-check/open_host_check.c` checks them against mpv's
compiled C with a scripted client.
-/

namespace Equiv
open Achates

/-- A pointer that a store keeps: loaded again it is the same. Every pointer
of a C program is one; the model also has integers converted to pointers
that no 64 bits hold. -/
def KeptPtr (p : Ptr) : Prop := CVal.decode (CVal.encode p) = .ok p

namespace Host

/-- `ip` points to a `struct mpv_stream_cb_info` of zeros, as
`stream_cb.h` promises the client's open function. -/
def CbInfoZero (m : Mem) (ip : Ptr) : Prop :=
  Writable m ip 48 8 ∧ ∀ o ∈ [(0 : Int), 8, 16, 24, 32, 40], FieldIs m ip o Ptr .null

/-- `open_fn (user_data, uri, info)`, called through the client's pointer `q`
with its `user_data` `u`, against the world's `open_ro_fn` for the client's
protocol `ro`: from a memory where `up` holds the C string `s` and `ip`
points to an `info` of zeros that the string is not in, the call returns what
the world's returns, writes no byte of the model's memory but the 48 of the
info, and where it does not fail leaves there the callbacks of the
registration the world made (`CbInfoAt`). -/
def OpensRo {H : Type} (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (g : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (q u : Ptr) (ro : rmpv_stream.client.OpenRo) : Prop :=
  ∀ (m : Mem) (h : H) (up ip : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8), IsCStr m up s →
    CbInfoZero m ip → (∀ b o b' o', ip = .obj b o → up = .obj b' o' → b ≠ b') →
    Equal (fun r m' y => UnchangedIn m m' [(ip, 48)] ∧ y.1.1 = i32 r ∧
        (0 ≤ SInt.toInt r → CbInfoAt cbs m' ip y.1.2))
      (fun _ => opn q u up ip) m (g h ro s)

/-- `mp_streamcb_lookup (global, protocol, out_user_data, out_fn)` against
the world's, for the global both name and the C string `s` at `protocol`: the
C callee returns true exactly where the world finds a client's protocol, writes
no byte of the model's memory but the two pointers it is asked for, and where
it finds one leaves there the client's `user_data` and open function, which
is no function of the program's (`Foreign`), and agrees with the world's
`open_ro_fn` for what the world found (`OpensRo`). -/
def streamCbLookup {H : Type} (opn : Ptr → Ptr → Ptr → Ptr → M I32)
    (gopen : H → rmpv_stream.client.OpenRo → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result ((Aeneas.Std.I32 × rmpv_stream.client.StreamCbInfo) × H))
    (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → Ptr → M Bool)
    (g : H → rmpv_stream.global.MpvGlobal → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option rmpv_stream.client.OpenRo × H)) : Prop :=
  ∀ (m : Mem) (h : H) (gp pp : Ptr) (gl : rmpv_stream.global.MpvGlobal)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (ub fb : Nat), names gp gl.id → IsCStr m pp s →
    Writable m (.obj ub 0) 8 8 → Writable m (.obj fb 0) 8 8 → ub ≠ fb →
    (∀ b o, pp = .obj b o → b ≠ ub ∧ b ≠ fb) →
    Equal (fun r m' y => UnchangedIn m m' [(.obj ub 0, 8), (.obj fb 0, 8)] ∧ r = y.1.isSome ∧
        ∀ ro, y.1 = some ro → ∃ u q, FieldIs m' (.obj ub 0) 0 Ptr u ∧ FieldIs m' (.obj fb 0) 0 Ptr q ∧
          q ≠ .null ∧ Foreign q ∧ OpensRo opn gopen cbs q u ro)
      (fun _ => f gp pp (.obj ub 0) (.obj fb 0)) m (g h gl s)

/-! A cancel object under a parent is one call of the world's
(`mp_cancel_new_child (parent, info)`) and three of C's: `mp_cancel_new`,
`mp_cancel_set_parent` and `mp_cancel_set_cb`. The first is related to the
world's call; the other two return, and like the first write no byte of the
model's memory: the object is the world's, as a log is, and its destructor
with it. `young p` says that `p` is an object `mp_cancel_new` just returned:
never NULL, not triggered, with no object under it, which is all that the other two may be
called for (`FileHost.lean` says why). -/

/-- `mp_cancel_new (ta_parent)`, for a parent talloc accepts, against the
world's `mp_cancel_new_child`: the C callee returns a pointer that names the
world's new object (`young`) where the world's call returns, and writes no
byte of the model's memory. -/
def cancelNewChild {H : Type} (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Ptr)
    (g : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ (m : Mem) (h : H) (tp : Ptr) (c : rmpv_stream.cancel.Cancel)
    (info : rmpv_stream.client.StreamCbInfo), TallocParent m tp →
    Equal (fun r m' y => Unchanged m m' ∧ KeptPtr r ∧ Named names r y.1.ptr ∧ young r) (fun _ => f tp) m
      (g h c info)

/-- `mp_cancel_set_parent (c, parent)`, for a new object (`young`) and a
parent or NULL: it returns, and writes no byte of the model's memory. What it does to the two
is a part of the world's `mp_cancel_new_child`. -/
def cancelChildParent {H : Type} (young : Ptr → Prop) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → M Unit)
    (_ : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ (m : Mem) (cp pp : Ptr) (c p : rmpv_stream.cancel.Cancel), young cp → Named names cp c.ptr →
    Named names pp p.ptr → ∃ m', (f cp pp).run m = .ok ((), m') ∧ Unchanged m m'

/-- `mp_cancel_set_cb (c, cancel_fn, cookie)`, for a new object (`young`) and
the `cancel_fn` and cookie of the client's registration `k`: it returns, and
writes no byte of the model's memory (nor does the client's function, which
it calls where the object is already triggered). What it does is a part of
the world's `mp_cancel_new_child`. -/
def cancelChildCb {H : Type} (young : Ptr → Prop) (cbs : Aeneas.Std.U64 → Callbacks) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → Ptr → Ptr → M Unit)
    (_ : H → rmpv_stream.cancel.Cancel → rmpv_stream.client.StreamCbInfo →
      Aeneas.Std.Result (rmpv_stream.cancel.Cancel × H)) : Prop :=
  ∀ (m : Mem) (cp : Ptr) (c : rmpv_stream.cancel.Cancel) (k : Aeneas.Std.U64), young cp → Named names cp c.ptr →
    ∃ m', (f cp (cbs k).cancel (cbs k).cookie).run m = .ok ((), m') ∧ Unchanged m m'

end Host

end Equiv
