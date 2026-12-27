//! The functions that make the arguments of an open themselves and call
//! `stream_create_with_args`, or call one that does. Each statement takes
//! what that function's does ([`super::create`]) and says of the pointer
//! returned that it is the port's stream, or NULL (`Made` in
//! `StreamEquiv/CallArgs.lean`).

use super::create::GIVEN;
use super::Whole;

/// As [`GIVEN`], for a function that frees a stream too: its `close`
/// functions are the ones `free_stream`'s theorem speaks of.
const FREED: &[(&str, &str)] = &[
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
    ("Stream.Stream_aes_ctr_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .AesCtrClose"),
    ("Stream.Stream_cb_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .CbClose"),
    ("Stream.Stream_concat_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .ConcatClose"),
    ("Stream.Stream_file_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .FileClose"),
    ("Stream.Stream_lavf_c.close_f", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .LavfCloseF"),
    ("Stream.Stream_slice_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .SliceClose"),
];

/// As [`FREED`], for a function that reads the stream too: its `fill_buffer`
/// and `get_size` functions are the statement's `cf` and `cz`, and it says
/// nothing of the `write_buffer` functions, which it never calls.
const READ: &[(&str, &str)] = &[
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
    ("Stream.Stream_aes_ctr_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .AesCtrClose"),
    ("Stream.Stream_cb_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .CbClose"),
    ("Stream.Stream_concat_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .ConcatClose"),
    ("Stream.Stream_file_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .FileClose"),
    ("Stream.Stream_lavf_c.close_f", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .LavfCloseF"),
    ("Stream.Stream_slice_c.s_close", "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .SliceClose"),
    ("Stream.Stream_aes_ctr_c.fill_buffer", "cf.aesCtr"),
    ("Stream.Stream_bstr_c.bs_fill_buffer", "cf.bs"),
    ("Stream.Stream_cb_c.fill_buffer", "cf.cb"),
    ("Stream.Stream_concat_c.fill_buffer", "cf.concat"),
    ("Stream.Stream_file_c.fill_buffer", "cf.file"),
    ("Stream.Stream_lavf_c.fill_buffer", "cf.lavf"),
    ("Stream.Stream_slice_c.fill_buffer", "cf.slice"),
    ("Stream.Stream_aes_ctr_c.get_size", "cz .AesCtrGetSize"),
    ("Stream.Stream_bstr_c.bs_get_size", "cz .BsGetSize"),
    ("Stream.Stream_cb_c.get_size", "cz .CbGetSize"),
    ("Stream.Stream_concat_c.get_size", "cz .ConcatGetSize"),
    ("Stream.Stream_file_c.get_size", "cz .FileGetSize"),
    ("Stream.Stream_lavf_c.get_size", "cz .LavfGetSize"),
    ("Stream.Stream_slice_c.get_size", "cz .SliceGetSize"),
    ("Stream.Stream_file_c.write_buffer", "_"),
    ("Stream.Stream_lavf_c.write_buffer", "_"),
];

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

/// A stream to write a file; one of a directory is freed again.
pub(super) const OUTPUT: Whole = Whole {
    ops: "let let SInt.shl SInt.shl call let let if!= Ptr.add Mem.loadBits set!= if call let set return",
    c: &["Ptr", "Ptr"],
    rust: &["host.Host H", "H", "Slice Std.U8", "global.MpvGlobal"],
    modules: &[
        ("StreamEquiv.FreeMade", "stream/StreamEquiv/FreeMade.lean"),
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: FREED,
    shape: "the name of a file and the outside world, a new stream or none",
    preconditions: &[
        "the URL is a string of the caller's shorter than 1 MiB, which the calls only read, as are the static objects and `global`: the C model refuses to allocate 64 MiB or more",
        "`global` is the object of the world's that the port names",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (K : Nat → Prop) (m : Achates.Mem) (up : Achates.Ptr) (gp : Achates.Ptr) (url : Aeneas.Std.Slice Aeneas.Std.U8) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_url : Equiv.StreamGen.StrAt K m up url.val) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) (h_url_short : url.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.Made @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m m' r y.1)
      (fun fuel => @C@ fuel up gp) m
      (@R@ inst h url g)",
    tactic: include_str!("made_output_proof.txt"),
};

/// A stream over the caller's bytes; the program stops where none is made.
pub(super) const MEMORY_OPEN: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca do let let let let if≥ set else Libc.«__assert_fail» set Mem.store Ptr.add Mem.zero Ptr.add Mem.store SInt.shl SInt.shl Ptr.add Mem.store Ptr.add Mem.store Mem.undefine Mem.store Ptr.add Mem.store Ptr.add Mem.store Mem.store call loop once Mem.load let if!= Libc.abort break-if!= Mem.load return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "I32"],
    rust: &["host.Host H", "H", "global.MpvGlobal", "Slice Std.U8", "Std.I32"],
    modules: &[
        ("StreamEquiv.LocalArgs", "stream/StreamEquiv/LocalArgs.lean"),
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: GIVEN,
    shape: "bytes and their number, and the outside world, a new stream",
    preconditions: &[
        "the calls only read the static objects and `global`, the object of the world's that the port names",
        "`data` points to the bytes the port is given, `len` of them or more, and `len` is less than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "more fuel changes no run of a stream's `close` function",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (c3 : Equiv.StreamGen.CloseFns) (h_close : ∀ f s, Equiv.FuelMono fun n => c3 f n s) (K : Nat → Prop) (m : Achates.Mem) (dp : Achates.Ptr) (gp : Achates.Ptr) (data : Aeneas.Std.Slice Aeneas.Std.U8) (len : Aeneas.Std.I32) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_data : Equiv.Region m dp data.val) (h_len : len.val ≤ data.val.length) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) (h_len_short : len.val < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.Made @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m m' r (some y.1))
      (fun fuel => @C@ fuel gp dp (Equiv.imI32 len)) m
      (@R@ inst h g data len)",
    tactic: include_str!("made_memory_proof.txt"),
};

/// A stream over the caller's streams, one after the other. What the port hands
/// back of the list where it makes none is not compared: the C side leaves the
/// caller's array as it was.
pub(super) const CONCAT_OPEN: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca do let let let let Mem.store Ptr.add Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Mem.store Ptr.add Mem.store Ptr.add Mem.store SInt.shl SInt.shl Ptr.add Mem.store Ptr.add Mem.store Ptr.add Mem.store Mem.store call Mem.load return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Ptr", "I32"],
    rust: &["host.Host H", "H", "global.MpvGlobal", "cancel.Cancel", "alloc.vec.Vec stream_h.Stream"],
    modules: &[
        ("StreamEquiv.LocalArgs", "stream/StreamEquiv/LocalArgs.lean"),
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: GIVEN,
    shape: "a list of streams, a cancel object and the outside world, a new stream or none, the list given back",
    preconditions: &[
        "the calls only read the static objects and `global`, the object of the world's that the port names, as it does `c`",
        "`streams` points to an array of the pointers of the port's streams, fewer than 2^20, no two of which share a block (`StreamList`), and `num_streams` is their number",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "more fuel changes no run of a stream's `close` function",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (c3 : Equiv.StreamGen.CloseFns) (h_close : ∀ f s, Equiv.FuelMono fun n => c3 f n s) (K : Nat → Prop) (m : Achates.Mem) (gp : Achates.Ptr) (cp : Achates.Ptr) (sp : Achates.Ptr) (c : @RR@.cancel.Cancel) (streams : Aeneas.Std.alloc.vec.Vec @RR@.stream_h.Stream) (G : List Nat) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_streams : Equiv.StreamGen.StreamList ⟨names, cbs, keys⟩ K G m sp streams.val) (h_cancel : Equiv.Host.Named names cp c.ptr) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.Made @CR@.Statics.init ⟨names, cbs, keys⟩ K G m m' r y.1.1)
      (fun fuel => @C@ fuel gp cp sp (Achates.SInt.ofInt 32 streams.val.length)) m
      (@R@ inst h g c streams)",
    tactic: include_str!("made_concat_proof.txt"),
};

/// The bytes of a file, in an allocation of the caller's: the stream is made,
/// read and freed inside the call.
pub(super) const READ_FILE2: Whole = Whole {
    ops: "Mem.alloca do let let let let let Mem.store Ptr.add Mem.zero call let if!= Ptr.add Mem.loadBits if!= Ptr.add Mem.load Ext.mp_msg.call else call Mem.storeAgg call Mem.loadAgg return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "I32", "Ptr", "I32"],
    rust: &["host.Host H", "H", "Slice Std.U8", "Std.I32", "global.MpvGlobal", "Std.I32"],
    modules: &[
        ("StreamEquiv.ReadMade", "stream/StreamEquiv/ReadMade.lean"),
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: READ,
    shape: "the name of a file and the outside world, the bytes of the file or none",
    preconditions: &[
        "the URL is a string of the caller's shorter than 1 MiB, which the calls only read, as are the static objects and `global`: the C model refuses to allocate 64 MiB or more",
        "`global` is the object of the world's that the port names",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "`talloc_ctx` is NULL or a live talloc allocation that is none of the static objects, nor the name or `global`",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
        "the bytes left of the stream opened are not `2 ^ 32 * k` or one less, for `k ≥ 1`: there the C never returns (`LeftOver`)",
        "the run asks for no allocation the C model refuses (`AsksRoom`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (K : Nat → Prop) (m : Achates.Mem) (up : Achates.Ptr) (ctx : Achates.Ptr) (fl : Aeneas.Std.I32) (gp : Achates.Ptr) (mx : Aeneas.Std.I32) (url : Aeneas.Std.Slice Aeneas.Std.U8) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_url : Equiv.StreamGen.StrAt K m up url.val) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) (h_url_short : url.val.length < Equiv.allocBound) (h_ctx : Equiv.TallocParent m ctx) (h_ctx_off : Equiv.StreamGen.Outside K [] ctx) (h_left : ∀ h1 v, @RR@.stream.stream_create inst h url fl ⟨none⟩ g = .ok (some v, h1) → v.is_directory = false → Equiv.StreamGen.LeftOver inst h1 v) (h_alloc : Equiv.AsksRoom (fun fuel => @C@ fuel up ctx (Equiv.imI32 fl) gp (Equiv.imI32 mx)) m) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.FileGot m ctx r y.1 m')
      (fun fuel => @C@ fuel up ctx (Equiv.imI32 fl) gp (Equiv.imI32 mx)) m
      (@R@ inst h url fl g mx)",
    tactic: include_str!("made_read_file2_proof.txt"),
};

/// [`READ_FILE2`] with the flags every reader of a small file wants.
pub(super) const READ_FILE: Whole = Whole {
    ops: "let let let let SInt.shl SInt.shl SInt.shl call return",
    c: &["Ptr", "Ptr", "Ptr", "I32"],
    rust: &["host.Host H", "H", "Slice Std.U8", "global.MpvGlobal", "Std.I32"],
    modules: &[
        ("StreamEquiv.ReadMade", "stream/StreamEquiv/ReadMade.lean"),
        ("StreamEquiv.CallArgs", "stream/StreamEquiv/CallArgs.lean"),
        ("Equiv.MadeHost", "Equiv/MadeHost.lean"),
    ],
    structs: false,
    adjacency: true,
    named_only: true,
    given: READ,
    shape: "the name of a file and the outside world, the bytes of the file or none",
    preconditions: &[
        "the URL is a string of the caller's shorter than 1 MiB, which the calls only read, as are the static objects and `global`: the C model refuses to allocate 64 MiB or more",
        "`global` is the object of the world's that the port names",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "`talloc_ctx` is NULL or a live talloc allocation that is none of the static objects, nor the name or `global`",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
        "the bytes left of the stream opened are not `2 ^ 32 * k` or one less, for `k ≥ 1`: there the C never returns (`LeftOver`)",
        "the run asks for no allocation the C model refuses (`AsksRoom`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (K : Nat → Prop) (m : Achates.Mem) (up : Achates.Ptr) (ctx : Achates.Ptr) (gp : Achates.Ptr) (mx : Aeneas.Std.I32) (url : Aeneas.Std.Slice Aeneas.Std.U8) (g : @RR@.global.MpvGlobal) (h_kept : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (h_url : Equiv.StreamGen.StrAt K m up url.val) (h_global : Equiv.StreamGen.GlobalArg ⟨names, cbs, keys⟩ K m gp g) (h_url_short : url.val.length < Equiv.allocBound) (h_ctx : Equiv.TallocParent m ctx) (h_ctx_off : Equiv.StreamGen.Outside K [] ctx) (h_left : ∀ h1 v, @RR@.stream.stream_create inst h url 100#i32 ⟨none⟩ g = .ok (some v, h1) → v.is_directory = false → Equiv.StreamGen.LeftOver inst h1 v) (h_alloc : Equiv.AsksRoom (fun fuel => @C@ fuel up ctx gp (Equiv.imI32 mx)) m) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.FileGot m ctx r y.1 m')
      (fun fuel => @C@ fuel up ctx gp (Equiv.imI32 mx)) m
      (@R@ inst h url g mx)",
    tactic: include_str!("made_read_file_proof.txt"),
};
