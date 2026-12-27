//! The functions that make the arguments of an open themselves and call
//! `stream_create_with_args`, or call one that does. Each statement takes
//! what that function's does ([`super::create`]) and says of the pointer
//! returned that it is the port's stream, or NULL (`Made` in
//! `StreamEquiv/CallArgs.lean`).

use super::create::GIVEN;
use super::Whole;

/// A stream for a URL, asked of each backend.
pub(super) const CREATE: Whole = Whole {
    ops: "Mem.alloca Mem.alloca do let let let let Mem.store Ptr.add Mem.store Ptr.add Mem.store Ptr.add Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Mem.undefine call Mem.load return Mem.popFrame pure",
    c: &["Ptr", "I32", "Ptr", "Ptr"],
    rust: &["host.Host H", "H", "Slice Std.U8", "Std.I32", "cancel.Cancel", "global.MpvGlobal"],
    modules: &[
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: GIVEN,
    shape: "a URL, the open flags and the outside world, a new stream or none",
    preconditions: &[
        "the URL is a string of the caller's shorter than 1 MiB, which the calls only read, as are the static objects and `global`: the C model refuses to allocate 64 MiB or more",
        "`c` and `global` are the objects of the world's that the port names",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "more fuel changes no run of a stream's `close` function",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (c3 : Equiv.StreamGen.CloseFns) (h_close : ∀ f s, Equiv.FuelMono fun n => c3 f n s) (K : Nat → Prop) (m : Achates.Mem) (up : Achates.Ptr) (cp : Achates.Ptr) (gp : Achates.Ptr) (url : Aeneas.Std.Slice Aeneas.Std.U8) (fl : Aeneas.Std.I32) (c : @RR@.cancel.Cancel) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_url : Equiv.StreamGen.StrAt K m up url.val) (h_cancel : Equiv.Host.Named names cp c.ptr) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) (h_url_short : url.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.Made @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m m' r y.1)
      (fun fuel => @C@ fuel up (Equiv.imI32 fl) cp gp) m
      (@R@ inst h url fl c g)",
    tactic: include_str!("made_create_proof.txt"),
};
