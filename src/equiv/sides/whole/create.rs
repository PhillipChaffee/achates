//! The functions of `stream.c` that make a stream: `stream_create_instance`
//! and its callers. A backend's `open` calls them again for the stream it
//! wraps, so the statements take what the opens do as a contract over
//! functions of the fuel (`AllOpen` in `StreamEquiv/Backends.lean`,
//! [`GIVEN`]): the theorems of the opens, whose callees are streams one
//! level down, are of that form.

use super::Whole;

/// What the C side calls through a `stream_info`, or names as a stream's
/// `close`, and what the statement gives each: the `open` functions are the
/// ones the contract speaks of, a `close` is any.
pub(super) const GIVEN: &[(&str, &str)] = &[
    ("Stream.Stream_avdevice_c.open_f", "c1 .AvdeviceOpenF"),
    ("Stream.Stream_cb_c.open_cb", "c1 .CbOpenCb"),
    ("Stream.Stream_edl_c.s_open", "c1 .EdlSOpen"),
    ("Stream.Stream_lavf_c.open_f", "c1 .LavfOpenF"),
    ("Stream.Stream_mf_c.mf_stream_open", "c1 .MfStreamOpen"),
    ("Stream.Stream_mpv_c.open_mpv", "c1 .MpvOpenMpv"),
    ("Stream.Stream_null_c.open_s", "c1 .NullOpenS"),
    ("Stream.Stream_aes_ctr_c.open2", "c2 .AesCtrOpen2"),
    ("Stream.Stream_concat_c.open2", "c2 .ConcatOpen2"),
    ("Stream.Stream_env_c.open2", "c2 .EnvOpen2"),
    ("Stream.Stream_file_c.open_f", "c2 .FileOpenF"),
    ("Stream.Stream_memory_c.open2", "c2 .MemoryOpen2"),
    ("Stream.Stream_slice_c.open2", "c2 .SliceOpen2"),
    ("Stream.Stream_aes_ctr_c.s_close", "c3 .AesCtrClose"),
    ("Stream.Stream_cb_c.s_close", "c3 .CbClose"),
    ("Stream.Stream_concat_c.s_close", "c3 .ConcatClose"),
    ("Stream.Stream_file_c.s_close", "c3 .FileClose"),
    ("Stream.Stream_lavf_c.close_f", "c3 .LavfCloseF"),
    ("Stream.Stream_slice_c.s_close", "c3 .SliceClose"),
];

/// One backend asked: the path of the URL for it, the stream it is handed,
/// its options, the checks of the origin, the open and the first ring.
pub(super) const INSTANCE: Whole = Whole {
    ops: "let let let Ptr.add Mem.load let Ptr.add Mem.load let let Mem.store let SInt.shl if!= Ptr.add Mem.load if return else Ptr.add Mem.load let if!= Ptr.add Mem.load match | | | | set else set let let if!= set else Ptr.add Mem.load set let let loop let if!= Ptr.add Mem.load set!= break-if let once Ptr.add Mem.load call set if!= set break break-if let SInt.add set Talloc.ta_free if!= return Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call let Ptr.add Mem.load Mem.store Ptr.add Mem.load Ext.mp_get_config_group.call let SInt.shl if!= Ptr.add Mem.load Mem.store else Ptr.add Ptr.add Mem.load Mem.load Mem.load Ext.mp_log_new.call Mem.store Mem.store Ptr.add Ptr.add Mem.load let Mem.storeBits Ptr.add Ptr.add Mem.load Mem.store Ptr.add Talloc.ta_xstrdup Mem.store Ptr.add Talloc.ta_xstrdup Mem.store Ptr.add SInt.shl let Mem.store Ptr.add Mem.load let Mem.store Ptr.add SInt.shl let Mem.storeBits SInt.shl if!= Ptr.add Mem.load Ext.mp_msg_set_max_level.call Ptr.add Mem.load Ext.mp_get_config_group.call let Ptr.add Ptr.add Mem.load Mem.storeBits Talloc.ta_free Ptr.add Mem.load Ext.mp_msg.call Libc.strlen SInt.div if> Ptr.add Mem.load Ext.mp_msg.call Talloc.ta_free_run | | return Ptr.add Mem.load SInt.shl let if!= Ptr.add Mem.load set if Ptr.add Mem.load Ext.mp_msg.call Talloc.ta_free_run | | return Ptr.add SInt.shl let Mem.store Ptr.add Mem.load if Ptr.add SInt.shl Mem.store else Ptr.add Mem.load if!= Ptr.add Ptr.add Mem.load Ptr.add Mem.load call Mem.store Ptr.add Mem.load if!= Talloc.ta_free_run | | return let Ptr.add Mem.load if!= Ptr.add Mem.load match | | | | | | | | set else Ptr.add Mem.load if!= Ptr.add Mem.load match | | | | | | | | | set if!= Talloc.ta_free_run | | return call if call return Ptr.add Mem.loadBits Ptr.add Mem.load let if== set else Libc.«__assert_fail» set Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call Ptr.add Mem.load Ext.mp_msg.call Mem.store return",
    c: &["Ptr", "Ptr", "Ptr"],
    rust: &["host.Host H", "H", "backend.StreamInfoRef", "stream_h.StreamOpenArgs"],
    modules: &[
        ("StreamEquiv.CreateEnd", "stream/StreamEquiv/CreateEnd.lean"),
        ("StreamEquiv.CreatePort", "stream/StreamEquiv/CreatePort.lean"),
        ("StreamEquiv.CreateHeap", "stream/StreamEquiv/CreateHeap.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: GIVEN,
    shape: "the arguments of an open, the place for its stream and the outside world, a status \
            returned, a new stream or none, the arguments given back",
    preconditions: &[
        "`args` is a `struct stream_open_args` whose members are the port's (`ArgsAt`), and `*ret` \
         a pointer to write, apart from it and from what is only read",
        "the URL is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "`special_arg` is what mpv hands to that backend (`SpecialFits`): `stream_memory.c` is \
         never handed the list of `stream_concat.c` nor that a `struct bstr`, and the two \
         backends that open a stream themselves get neither `sinfo` nor `special_arg`",
        "an object of the world's is a pointer that reads back as itself from the member it is \
         stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems \
         of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: \
         the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (c3 : Equiv.StreamGen.CloseFns) (K : Nat → Prop) (G : List Nat) (m : Achates.Mem) (rb : Nat) (ro : Int) (@P1@ : Achates.Ptr) (a : @RR@.stream_h.StreamOpenArgs) (si : @RR@.backend.StreamInfoRef) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_ret : Equiv.AccessOk m rb ro 8 8 true) (h_ret_k : ¬ K rb) (h_args : Equiv.StreamGen.ArgsAt ⟨names, cbs, keys⟩ K G m rb @P1@ a) (h_url_short : a.url.val.length < Equiv.allocBound) (h_special : ∀ I, @RR@.backend.stream_info si = .ok I → Equiv.StreamGen.SpecialFits I.open2 a) :
    Equiv.Equal (fun r m' y => y.1.1 = Equiv.i32 r ∧ (r = 1 ↔ y.1.2.isSome) ∧ Equiv.StreamGen.ArgsBack a y.2.2 ∧ Equiv.StreamGen.Created @CR@.Statics.init ⟨names, cbs, keys⟩ K G m rb ro m' y.1.2)
      (fun fuel => @C@ fuel (Equiv.StreamGen.infoPtr si) @P1@ (.obj rb ro)) m
      (@R@ inst h si a)",
    tactic: include_str!("create_instance_proof.txt"),
};

/// The backend that was asked for, or each in turn, and the messages where
/// none opens the URL.
pub(super) const WITH_ARGS: Whole = Whole {
    ops: "let let Ptr.add Mem.load let if!= set else Libc.«__assert_fail» set let let Mem.store Ptr.add Mem.load if!= Ptr.add Mem.load call set else let loop UInt.div break-if< let let once Ptr.add Mem.load call set if== set break if== break if== break set break break-if break-if let SInt.add set Mem.load let if!= Ptr.add Mem.load SInt.shl set!= let if Ptr.add Mem.load Ext.mp_cancel_test.call set if Mem.load Mem.load Ext.mp_log_new.call let if== Ext.mp_msg.call else if== Ptr.add Mem.load Ext.mp_msg.call Ext.mp_msg.call else Ptr.add Mem.load Ext.mp_msg.call Talloc.ta_free return",
    c: &["Ptr", "Ptr"],
    rust: &["host.Host H", "H", "stream_h.StreamOpenArgs"],
    modules: &[
        ("StreamEquiv.CreateFuel", "stream/StreamEquiv/CreateFuel.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: GIVEN,
    shape: "the arguments of an open, the place for its stream and the outside world, a status \
            returned, a new stream or none, the arguments given back",
    preconditions: &[
        "`args` is a `struct stream_open_args` whose members are the port's (`ArgsAt`), and `*ret` \
         a pointer to write, apart from it and from what is only read",
        "the URL is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "`special_arg` is what mpv hands to the backend asked for (`SpecialOk`): `stream_memory.c` \
         is never handed the list of `stream_concat.c` nor that a `struct bstr`, the two \
         backends that open a stream themselves get neither `sinfo` nor `special_arg`, and \
         without `sinfo` there is no `special_arg`",
        "an object of the world's is a pointer that reads back as itself from the member it is \
         stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems \
         of the opens say)",
        "more fuel changes no run of a stream's `close` function",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: \
         the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (c3 : Equiv.StreamGen.CloseFns) (h_close : ∀ f s, Equiv.FuelMono fun n => c3 f n s) (K : Nat → Prop) (G : List Nat) (m : Achates.Mem) (rb : Nat) (ro : Int) (@P0@ : Achates.Ptr) (a : @RR@.stream_h.StreamOpenArgs) (h_sinfo : ∀ si, a.sinfo = some si → Equiv.FieldIs m @P0@ 32 Achates.Ptr (Equiv.StreamGen.infoPtr si)) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_ret : Equiv.AccessOk m rb ro 8 8 true) (h_ret_k : ¬ K rb) (h_args : Equiv.StreamGen.ArgsAt ⟨names, cbs, keys⟩ K G m rb @P0@ a) (h_url_short : a.url.val.length < Equiv.allocBound) (h_special : Equiv.StreamGen.SpecialOk a) :
    Equiv.Equal (fun r m' y => y.1.1 = Equiv.i32 r ∧ (r = 1 ↔ y.1.2.isSome) ∧ Equiv.StreamGen.ArgsBack a y.2.2 ∧ Equiv.StreamGen.Created @CR@.Statics.init ⟨names, cbs, keys⟩ K G m rb ro m' y.1.2)
      (fun fuel => @C@ fuel @P0@ (.obj rb ro)) m
      (@R@ inst h a)",
    tactic: include_str!("create_with_args_proof.txt"),
};
