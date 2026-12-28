//! `stream_lavf.c`'s functions that ask the protocol for texts
//! (`Equiv/SimTexts.lean`).

use super::cookies::{HOST, READ};
use super::{LITERALS, Whole, given};
use crate::equiv::links::{AVIO, NET_MODULE};

/// The world of a function that holds texts of the C library's.
const TEXTS: (&str, &str) = ("Equiv.SimTexts", "Equiv/SimTexts.lean");
/// The port in one line for each step.
const PORT: (&str, &str) = ("Equiv.LavfPort", "Equiv/LavfPort.lean");
/// A tag list of two texts the protocol has under names of its own, which
/// the function frees; the second is then marked as read.
pub(super) const READ_ICY: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca do let Ptr.add Mem.load let Mem.load if!= return \
          Mem.store SInt.shl Ext.av_opt_get.call if< let Mem.store Mem.undefine SInt.shl \
          Ext.av_opt_get.call if< let Mem.store let Mem.load call Mem.storeAgg Mem.loadAgg call \
          if Mem.load call Mem.loadAgg call set if!= SInt.shl Ext.av_opt_set.call pure Mem.load \
          Ext.av_free.call Mem.load Ext.av_free.call return Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[TEXTS, PORT, LITERALS],
    structs: false,
    adjacency: true,
    named_only: false,
    given: &[],
    shape: "struct pointer and the outside world, a new struct or NULL returned, struct given back",
    preconditions: &[
        "the stream's `priv` is the `AVIOContext` that the port's handle names, `global` is what \
         the port's handle names, and `log` is a pointer",
        "the world's `avio_has_av_class` tells whether the context's first member is NULL",
        "each text the world has for an option is shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (pb : @RR@.avio.AvioContext) (h_s_priv : v_s.priv_ = @RR@.backend.Priv.Lavf pb) (log gp c cls : Achates.Ptr) (h_s_log : Equiv.FieldIs m (.obj @P0@ 0) 152 Achates.Ptr log) (h_s_global : Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) (h_s_c : Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr c) (h_c_names : names c pb.id) (h_c_class : Equiv.FieldIs m c 0 Achates.Ptr cls) (h_class : ∃ h', inst.avio_has_av_class h pb = .ok (cls != .null, h')) (h_texts : ∀ (h h' : H) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → 2 * v.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.Tags.NewTags m r y.1 m' ∧ y.2.2 = v_s)
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ inst h v_s)",
    tactic: include_str!("lavf_read_proof.txt"),
};

/// A stream as the ring's functions hold it, handed to its `control`.
const TREE: (&str, &str) = (
    "StreamEquiv.TreeControl",
    "stream/StreamEquiv/TreeControl.lean",
);
/// What the function asks of the context, and its commands' arguments.
const ASKED: (&str, &str) = ("Equiv.AvioSeek", "Equiv/AvioSeek.lean");
/// The steps of the four commands.
const COMMANDS: (&str, &str) = ("Equiv.SimControl", "Equiv/SimControl.lean");

/// The commands of a stream's `control`: a seek by time, which drops what
/// the stream has buffered; whether the protocol is one of a list of names;
/// the tags of `read_icy`; anything else is not supported.
pub(super) const CONTROL: Whole = Whole {
    ops: "let let let Ptr.add Mem.load let let let once if≤ let Mem.load Ptr.add Mem.load Ptr.add \
          Mem.load Ext.avio_seek_time.call let if≥ call return break if≤ let Mem.load let if!= \
          Mem.load Ptr.add Mem.load set!= if Mem.load Ptr.add Mem.load match | | let let if!= \
          Mem.load set else set let let if!= Ptr.add Mem.load set!= if Ptr.add Mem.load match | | \
          set let loop Ptr.add Mem.load break-if!= once Ptr.add Mem.load let if!= Ptr.add \
          Mem.load Libc.strcmp set== if return let SInt.add set break if≤ call Mem.store Mem.load \
          if!= break return return",
    c: &["Ptr", "I32", "Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Std.I32", "backend.ControlArg"],
    modules: &[AVIO, ASKED, TEXTS, COMMANDS, TREE],
    structs: true,
    adjacency: true,
    named_only: false,
    given: &[],
    shape: "struct pointer, a command and what its argument points to, and the outside world, \
            scalar result, struct and argument given back",
    preconditions: &[
        "the stream at `s` is the port's, with its ring and its backend (`Tree`), and is on \
         `stream_lavf.c`'s backend, its `priv` the `AVIOContext` that the port's handle names",
        "its `global` is what the port's handle names",
        "the context is in no block of the stream's, nor in one of the static objects and texts \
         that the caller keeps (`Outside`)",
        "the world's `avio_has_av_class` and `avio_has_read_seek` tell whether two members of the \
         context are NULL, and `avio_protocol_name` gives the name that the calls through the \
         pointers of the context's classes give (`ProtocolAt`)",
        "the argument is what the command asks for (`ControlArgAt`)",
        "each text the world has for an option is shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "[@CR@.Ext.«void*(*)(void*,void*)»] [@CR@.Ext.«const_char*(*)(void*)»] (H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : @NS@.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (N : List Nat) (h_s : @NS@.Tree ⟨names, cbs, keys⟩ K d m (.obj @P0@ 0) v_s N) (pb : @RR@.avio.AvioContext) (h_fill : v_s.fill_buffer = .LavfFillBuffer) (h_s_priv : v_s.priv_ = @RR@.backend.Priv.Lavf pb) (gp c cls rs : Achates.Ptr) (h_s_global : Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) (h_s_c : Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr c) (h_c_out : @NS@.Outside K N c) (h_c_class : Equiv.FieldIs m c 0 Achates.Ptr cls) (h_c_read_seek : Equiv.FieldIs m c 136 Achates.Ptr rs) (h_class : ∃ h', inst.avio_has_av_class h pb = .ok (cls != .null, h')) (h_protocol : ∃ o h' h'', inst.avio_protocol_name h pb = .ok (o, h') ∧ Equiv.ProtocolAt @CR@.Ext.«void*(*)(void*,void*)».call @CR@.Ext.«const_char*(*)(void*)».call m c cls o ∧ inst.avio_has_read_seek h' pb = .ok (rs != .null, h'')) (h_texts : ∀ (h h' : H) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → 2 * v.val.length < Equiv.allocBound) (@P1@ : Achates.I32) (@P2@ : Achates.Ptr) (v_arg : @RR@.backend.ControlArg) (h_arg : Equiv.ControlArgAt m @P1@ @P2@ v_arg) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧
        (@P1@ = 0 → (∃ m1, Equiv.UnchangedIn m m1 [(c, Equiv.Host.avioSizeof)] ∧ @NS@.After ⟨names, cbs, keys⟩ K d m1 (.obj @P0@ 0) N Equiv.Nowhere m' y.2.2.1) ∧ y.2.2.2 = v_arg) ∧
        (@P1@ = 2 → y.2.2.1 = v_s ∧ ∃ t p m1, y.2.2.2 = .Metadata t ∧ Equiv.Tags.NewTags m p t m1 ∧ Equiv.UnchangedIn m1 m' [(@P2@, 8)] ∧ Equiv.FieldIs m' @P2@ 0 Achates.Ptr p) ∧
        (@P1@ ≠ 0 → @P1@ ≠ 2 → m' = m ∧ y.2.2.1 = v_s ∧ y.2.2.2 = v_arg))
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ inst h v_s (Equiv.i32 @P1@) v_arg)",
    tactic: include_str!("lavf_control_proof.txt"),
};

/// A stream's `control`, called where the stream has one: what `CONTROL` says
/// of `stream_lavf.c`'s, the one a stream may have, and -1 where it has none.
pub(super) const STREAM_CONTROL: Whole = Whole {
    ops: "let let let Ptr.add Mem.load let if!= Ptr.add Mem.load match | | | set else set return",
    c: &["Ptr", "I32", "Ptr"],
    rust: CONTROL.rust,
    modules: &[AVIO, ASKED, TEXTS, COMMANDS, TREE],
    structs: true,
    adjacency: true,
    named_only: true,
    given: &[],
    shape: CONTROL.shape,
    preconditions: &[
        "the stream at `s` is the port's, with its ring and its backend (`Tree`)",
        "a stream with a `control` is on `stream_lavf.c`'s backend, its `priv` the \
         `AVIOContext` that the port's handle names, its `global` what the port's handle \
         names",
        "there the context is in no block of the stream's, nor in one of the static objects \
         and texts that the caller keeps (`Outside`)",
        "there the world's `avio_has_av_class` and `avio_has_read_seek` tell whether two members \
         of the context are NULL, and `avio_protocol_name` gives the name that the calls through \
         the pointers of the context's classes give (`ProtocolAt`)",
        "there the argument is what the command asks for (`ControlArgAt`)",
        "each text the world has for an option is shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "[@CR@.Ext.«void*(*)(void*,void*)»] [@CR@.Ext.«const_char*(*)(void*)»] (H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : @NS@.KeptIn @CR@.Statics.init K m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (N : List Nat) (h_s : @NS@.Tree ⟨names, cbs, keys⟩ K d m (.obj @P0@ 0) v_s N) (pb : @RR@.avio.AvioContext) (gp c cls rs : Achates.Ptr) (h_fill : v_s.control ≠ .Null → v_s.fill_buffer = .LavfFillBuffer) (h_s_priv : v_s.control ≠ .Null → v_s.priv_ = @RR@.backend.Priv.Lavf pb) (h_s_global : v_s.control ≠ .Null → Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : v_s.control ≠ .Null → names gp v_s.global.id) (h_s_c : v_s.control ≠ .Null → Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr c) (h_c_out : v_s.control ≠ .Null → @NS@.Outside K N c) (h_c_class : v_s.control ≠ .Null → Equiv.FieldIs m c 0 Achates.Ptr cls) (h_c_read_seek : v_s.control ≠ .Null → Equiv.FieldIs m c 136 Achates.Ptr rs) (h_class : v_s.control ≠ .Null → ∃ h', inst.avio_has_av_class h pb = .ok (cls != .null, h')) (h_protocol : v_s.control ≠ .Null → ∃ o h' h'', inst.avio_protocol_name h pb = .ok (o, h') ∧ Equiv.ProtocolAt @CR@.Ext.«void*(*)(void*,void*)».call @CR@.Ext.«const_char*(*)(void*)».call m c cls o ∧ inst.avio_has_read_seek h' pb = .ok (rs != .null, h'')) (h_texts : ∀ (h h' : H) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → 2 * v.val.length < Equiv.allocBound) (@P1@ : Achates.I32) (@P2@ : Achates.Ptr) (v_arg : @RR@.backend.ControlArg) (h_arg : v_s.control ≠ .Null → Equiv.ControlArgAt m @P1@ @P2@ v_arg) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧
        (v_s.control = .Null → r = Achates.SInt.ofInt 32 (-1) ∧ m' = m ∧ y.2.2 = (v_s, v_arg)) ∧
        (v_s.control ≠ .Null →
          (@P1@ = 0 → (∃ m1, Equiv.UnchangedIn m m1 [(c, Equiv.Host.avioSizeof)] ∧ @NS@.After ⟨names, cbs, keys⟩ K d m1 (.obj @P0@ 0) N Equiv.Nowhere m' y.2.2.1) ∧ y.2.2.2 = v_arg) ∧
          (@P1@ = 2 → y.2.2.1 = v_s ∧ ∃ t p m1, y.2.2.2 = .Metadata t ∧ Equiv.Tags.NewTags m p t m1 ∧ Equiv.UnchangedIn m1 m' [(@P2@, 8)] ∧ Equiv.FieldIs m' @P2@ 0 Achates.Ptr p) ∧
          (@P1@ ≠ 0 → @P1@ ≠ 2 → m' = m ∧ y.2.2.1 = v_s ∧ y.2.2.2 = v_arg)))
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ inst h v_s (Equiv.i32 @P1@) v_arg)",
    tactic: include_str!("stream_control_proof.txt"),
};

/// The function's own allocations and the dictionary, step by step.
const SETUP: (&str, &str) = ("Equiv.NetHeads", "Equiv/NetHeads.lean");
/// A dictionary set from a list.
const DICT: (&str, &str) = ("Equiv.SimDict", "Equiv/SimDict.lean");
/// More fuel changes nothing, for a callee with many callees.
const FUEL: (&str, &str) = ("Equiv.FuelShared", "Equiv/FuelShared.lean");

/// The entries mpv's network options put in the dictionary a connection is
/// opened with, read under a talloc context of the function's own that it
/// frees.
pub(super) const NETWORK_OPTIONS: Whole = Whole {
    ops: "Mem.alloca do let let let let Talloc.ta_new_context call let \
          Ext.mp_get_config_group.call let Ptr.add Mem.load if!= Ptr.add Mem.load \
          Ext.av_dict_set.call pure Mem.load if Ptr.add Mem.load let let if!= Ptr.add Mem.load \
          set!= if Ext.mp_get_user_path.call set call let let if!= Ptr.add Mem.load set!= if \
          Ext.av_dict_set.call pure Ptr.add Mem.load Ext.av_dict_set.call Ptr.add Mem.load if!= \
          Ptr.add Mem.load Ext.mp_get_user_path.call let Ext.av_dict_set.call pure Ptr.add \
          Mem.load if!= Ptr.add Mem.load Ext.mp_get_user_path.call let Ext.av_dict_set.call pure \
          Ptr.add Mem.load if!= Ptr.add Mem.load Ext.mp_get_user_path.call let \
          Ext.av_dict_set.call pure Talloc.ta_xstrdup let Ptr.add Mem.load if!= Ptr.add Mem.load \
          Ext.ta_talloc_asprintf_append.call set Ptr.add Mem.load if!= let loop Ptr.add Mem.load \
          Ptr.add Mem.load break-if!= once Ptr.add Mem.load Ptr.add Mem.load \
          Ext.ta_talloc_asprintf_append.call set let SInt.add set Libc.strlen if!= \
          Ext.av_dict_set.call pure Ext.av_dict_set.call Ptr.add Mem.load F64.ofS if> let if!= \
          Libc.strcmp set== if Ext.mp_msg.call else Mem.undefine Ptr.add Mem.load F64.toS \
          Ext.snprintf.call Ext.av_dict_set.call pure Ptr.add Mem.load let if!= Ptr.add Mem.load \
          Ptr.add Mem.load set!= if Ptr.add Mem.load Ext.av_dict_set.call pure \
          Ext.mp_get_config_group.call let Mem.load call Talloc.ta_free pure Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Ptr", "Ptr"],
    rust: &["host.Host H", "H", "av_common.AvDictionary", "Option (Slice Std.U8)", "global.MpvGlobal", "msg.MpLog"],
    modules: &[SETUP, CONTEXT, READ, HOST, NET_MODULE, DICT, LITERALS, FUEL],
    structs: false,
    adjacency: true,
    named_only: true,
    given: given::READS_FILE,
    shape: "pointer to a dictionary, a C string or NULL and two pointers the outside world keeps, \
            no result, dictionary given back",
    preconditions: &[
        "the pointer to the dictionary is 8 writable bytes that hold what stands for the port's \
         entries (`DictAt`), in no static object",
        "the target's format is NULL where the port has none, or a C string in another block than \
         the pointer to the dictionary",
        "`global` is what the port's handle names, in another block, and starts with a pointer \
         that is not NULL",
        "the port's two questions about the timeout are answered as C answers them (`Doubles`)",
        "the header lines and the referrer are less than 64 MiB in all",
        "every block's talloc parent is a block (`ParentsIn`)",
        "the path the world gives for a file of the user's is shorter than 1 MiB: the C model \
         refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (dicts : Achates.Ptr → Equiv.Dict → Prop) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ @P1@ @P2@ @P3@ : Achates.Ptr) (v_dict : @RR@.av_common.AvDictionary) (h_@P0@ : Equiv.DictAt dicts m @P0@ v_dict) (h_@P0@_heap : Equiv.NotStatic @CR@.Statics.init @P0@) (s_@P1@ : Option (Aeneas.Std.Slice Aeneas.Std.U8)) (h_@P1@ : Equiv.OptTextIn (fun i => ∀ o, @P0@ ≠ .obj i o) m @P1@ s_@P1@) (v_global : @RR@.global.MpvGlobal) (h_@P2@ : names @P2@ v_global.id) (h_@P2@_log : ∃ b lg, @P2@ = .obj b 0 ∧ (∀ o, @P0@ ≠ .obj b o) ∧ Equiv.FieldIs m @P2@ 0 Achates.Ptr lg ∧ lg ≠ .null) (v_log : @RR@.msg.MpLog) (h_doubles : Equiv.Doubles inst) (h_lines : ∀ (h h' : H) (o : @RR@.network.MpNetworkOpts), inst.get_network_opts h v_global = .ok (o, h') → (Equiv.NetPort.refLine o.referrer).length + Equiv.NetPort.linesLen o.http_header_fields.val + 1 < Achates.Mem.allocLimit) (h_path : ∀ (h h' : H) (s : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.mp_get_user_path h v_global s = .ok (v, h') → v.val.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.DictPutOr dicts m m' @P0@ y.2)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ inst h v_dict s_@P1@ v_global v_log)",
    tactic: include_str!("lavf_net_proof.txt"),
};

/// The world of the function: the stream it fills and a talloc tree of its
/// own.
const OPEN: (&str, &str) = ("StreamEquiv.LavfOpen", "stream/StreamEquiv/LavfOpen.lean");
/// What opens a context, and what the world says of it then.
const CONTEXT: (&str, &str) = ("Equiv.AvioOpen", "Equiv/AvioOpen.lean");

/// The open of a URL by libavformat: the stream just made gets the backend's
/// functions, the context as its `priv`, and texts the protocol has.
pub(super) const OPEN_URL: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca \
          Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let once Mem.store Mem.store \
          Mem.store Talloc.ta_new_context call Mem.store Ptr.add let Mem.store Ptr.add let \
          Mem.storeBits Ptr.add Mem.load SInt.shl Mem.store Ptr.add Mem.load Mem.store Mem.load \
          if!= Ptr.add Mem.load Ext.mp_msg.call break let loop UInt.div break-if< once Mem.load \
          Ptr.add Mem.load Ptr.add Mem.load Libc.strlen Libc.strncmp if!= Mem.load Ptr.add \
          Mem.load Libc.strlen Ptr.add Mem.store let SInt.add set Mem.store Mem.load \
          Libc.strncmp let if!= Mem.load Libc.strncmp set!= if let Mem.store else Mem.load \
          Libc.strncmp if!= let Mem.store Mem.load if!= Ptr.add let Mem.store Ptr.add Mem.load \
          Mem.store Ptr.add let Mem.storeBits Mem.load Ptr.add Mem.load SInt.shl if== Ptr.add \
          let Mem.storeBits pure Mem.load Talloc.ta_free return Mem.load call Mem.storeAgg call \
          let if!= call set!= if Mem.load Ptr.add Mem.load Mem.load let if!= Mem.load set else \
          set Ext.ta_asprintf.call call Mem.store else call let if!= call set!= if Mem.load \
          Ptr.add Mem.load Mem.load let if!= Mem.load set else set Ext.ta_asprintf.call call \
          Mem.store else call let if!= call set!= if Mem.load Ptr.add Mem.load Mem.load let if!= \
          Mem.load set else set Ext.ta_asprintf.call call Mem.store Ext.av_dict_set.call \
          Ext.av_dict_set.call Ptr.add Mem.load Ptr.add Mem.load call Mem.store Ptr.add \
          Mem.store Mem.load call Mem.store Mem.load Libc.strncmp if== Ptr.add let Mem.store \
          Ptr.add let Mem.store Ext.av_dict_set.call pure Mem.load Mem.load Ext.avio_open2.call \
          Mem.store Mem.load if< Mem.load SInt.shl SInt.shl UInt.shl SInt.neg if== Ptr.add \
          Mem.load Ext.mp_msg.call break Ptr.add Mem.load Mem.load call Mem.load Mem.load if!= \
          Mem.store Mem.load SInt.shl Ext.av_opt_get.call if≥ Ptr.add Mem.load Talloc.ta_xstrdup \
          Mem.store Mem.load Ext.av_free.call Mem.store Mem.load SInt.shl Ext.av_opt_get.call \
          if≥ Mem.load Mem.load if!= Ptr.add Mem.load Talloc.ta_xstrdup Mem.store Mem.load \
          Ext.av_free.call Ptr.add Mem.load Mem.store Ptr.add Mem.load Ptr.add Mem.load SInt.shl \
          let Mem.storeBits Ptr.add Ptr.add Mem.loadBits let Mem.store Ptr.add let Mem.store \
          Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let \
          Mem.store Ptr.add let Mem.storeBits Mem.load Ptr.add Mem.load SInt.shl if== Ptr.add \
          let Mem.storeBits pure let Mem.store Ext.av_dict_free.call Mem.load Talloc.ta_free \
          Mem.load return Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[OPEN, CONTEXT, READ, HOST, DICT, NET_MODULE, LITERALS, FUEL],
    structs: false,
    adjacency: true,
    named_only: true,
    given: given::READS_FILE,
    shape: "the stream just made and the outside world, scalar result, struct filled",
    preconditions: &[
        "the stream is one `stream_create_instance` has just made (`Newborn`): an allocation of \
         its own whose members are the port's, with no backend and no ring",
        "its `info` is a `struct stream_info` whose `stream_origin` is the port's",
        "the URL has no NUL in it, and with 8 bytes more is shorter than 1 MiB",
        "NULL stands for a dictionary without entries (`dicts`)",
        "the port's two questions about the timeout are answered as C answers them (`Doubles`)",
        "the header lines and the referrer are less than 64 MiB in all",
        "what the world says of a context stays while mpv logs and asks for options \
         (`AvioAnswers`)",
        "each text the world has for an option has no NUL and is shorter than 1 MiB",
        "the path the world gives for a file of the user's is shorter than 1 MiB: the C model \
         refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (dicts : Achates.Ptr → Equiv.Dict → Prop) (ents : Achates.Ptr → Equiv.Dict → Nat → Achates.Ptr → Prop) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ c ip gp v_s) (h_info : ∃ i si, ip = .obj i 0 ∧ K i ∧ @RR@.backend.stream_info v_s.info = .ok si ∧ Equiv.FieldIs m ip 44 Achates.I32 (Equiv.imI32 si.stream_origin)) (h_url : Equiv.NulFree v_s.url.val) (h_url_small : v_s.url.val.length + 8 < Equiv.allocBound) (h_dicts : dicts .null Equiv.LavfOpen.noOpts) (h_doubles : Equiv.Doubles inst) (h_lines : ∀ (h h' : H) (o : @RR@.network.MpNetworkOpts), inst.get_network_opts h v_s.global = .ok (o, h') → (Equiv.NetPort.refLine o.referrer).length + Equiv.NetPort.linesLen o.http_header_fields.val + 1 < Achates.Mem.allocLimit) (h_path : ∀ (h h' : H) (s : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.mp_get_user_path h v_s.global s = .ok (v, h') → v.val.length < Equiv.allocBound) (Live : H → @RR@.avio.AvioContext → Bool → Achates.I32 → Prop) (h_live : Equiv.Host.AvioAnswers inst Live) (h_texts : ∀ (h h' : H) (pb : @RR@.avio.AvioContext) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → Equiv.NulFree v.val ∧ v.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m @P0@ c ip gp v_s r m' y.2.2)
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ inst h v_s)",
    tactic: include_str!("lavf_open_proof.txt"),
};
