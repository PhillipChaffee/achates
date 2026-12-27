//! The `open` functions whose stream wraps another: each makes it with
//! `stream_create_with_args`, or takes it from its arguments. The statement
//! is the contract the callers have of an `open` ([`super::open`]), over
//! functions of the fuel for all that the inner stream may be
//! ([`given::WRAPS`]), so that an induction over the depth closes it.

use super::{given, Whole};

/// `slice://start-end@url`: the range, the stream of the rest of the URL, and
/// where the slice starts.
pub(super) const SLICE: Whole = Whole {
    ops: "Mem.alloca do let let Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call let Ptr.add Mem.store Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store call let if!= return Mem.loadAgg Mem.storeAgg Ptr.add Ptr.add Mem.load Mem.store Ptr.add call let if!= return Ptr.add Mem.load Ptr.add Mem.loadBits if!= Ptr.add Mem.load Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call Ptr.add Mem.load call return else Ptr.add Mem.load Ptr.add Mem.loadBits if!= Ptr.add Mem.load Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call Ptr.add Mem.load call return Ptr.add let Mem.storeBits Ptr.add Ptr.add Mem.load Ptr.add Mem.load Mem.store Mem.load if!= call pure return Mem.popFrame pure",
    c: &["Ptr", "Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream", "stream_h.StreamOpenArgs"],
    modules: &[
        ("StreamEquiv.Wrapped", "stream/StreamEquiv/Wrapped.lean"),
        ("StreamEquiv.SlicePort", "stream/StreamEquiv/SlicePort.lean"),
        ("StreamEquiv.CbSteps", "stream/StreamEquiv/CbSteps.lean"),
        ("StreamEquiv.CreateFuel", "stream/StreamEquiv/CreateFuel.lean"),
        ("StreamEquiv.CloseFuel", "stream/StreamEquiv/CloseFuel.lean"),
        ("StreamEquiv.ReadMade", "stream/StreamEquiv/ReadMade.lean"),
        ("Equiv.StaticWalk", "Equiv/StaticWalk.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: given::WRAPS,
    shape: "a new stream, the arguments of its open and the outside world, a status, the stream over the one it wraps",
    preconditions: &[
        "`stream` is a stream that `stream_create_instance` just made, with no `priv` and no buffer, and what hangs under it is its own (`Newborn`)",
        "`args` holds what the port's arguments hold, with no `sinfo` and a NULL `special_arg`: a `slice://` stream is opened by its URL alone",
        "the URL is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "each `fill_buffer`, `seek` and `get_size` does with a stream what the port's does (`AllFill`, `AllSeek`, `AllSize`), for streams of any depth",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (cs : Equiv.StreamGen.SeekFns) (h_seek : ∀ K d, Equiv.StreamGen.AllSeek @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cs) (K : Nat → Prop) (m : Achates.Mem) (stream : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init ⟨names, cbs, keys⟩ K m stream c ip gp v) (args : Achates.Ptr) (a : @RR@.stream_h.StreamOpenArgs) (G : List Nat) (h_args : Equiv.StreamGen.ArgsAt ⟨names, cbs, keys⟩ K G m stream args a) (h_plain : a.sinfo = none ∧ a.special_arg = .Null) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K G m stream c ip gp v r m' y.2.2.1)
      (fun fuel => @C@ fuel (.obj stream 0) args) m
      (@R@ inst h v a)",
    tactic: include_str!("wraps_slice_proof.txt"),
};
