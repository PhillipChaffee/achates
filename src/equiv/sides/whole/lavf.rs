//! `stream_lavf.c`'s functions that ask the protocol for texts
//! (`Equiv/SimTexts.lean`).

use super::Whole;
use crate::equiv::links::AVIO;

/// The world of a function that holds texts of the C library's.
const TEXTS: (&str, &str) = ("Equiv.SimTexts", "Equiv/SimTexts.lean");
/// The port in one line for each step.
const PORT: (&str, &str) = ("Equiv.LavfPort", "Equiv/LavfPort.lean");
/// The hypotheses about C's literals, one run each.
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");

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
    modules: &[AVIO, ASKED, TEXTS, COMMANDS],
    structs: true,
    adjacency: true,
    named_only: false,
    shape: "struct pointer, a command and what its argument points to, and the outside world, \
            scalar result, struct and argument given back",
    preconditions: &[
        "the stream is on `stream_lavf.c`'s backend, its `priv` the `AVIOContext` that the port's \
         handle names, its `global` what the port's handle names, and `log` a pointer",
        "the context's 208 bytes are apart from the stream and what it points to, and not a \
         static object",
        "the world's `avio_has_av_class` and `avio_has_read_seek` tell whether two members of the \
         context are NULL, and `avio_protocol_name` gives the name that the calls through the \
         pointers of the context's classes give (`ProtocolAt`)",
        "the argument is what the command asks for (`ControlArgAt`)",
        "each text the world has for an option is shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`), and the size asked for the \
         stream's buffer is one the ring takes (`RingAsk`)",
    ],
    statement: "[@CR@.Ext.«void*(*)(void*,void*)»] [@CR@.Ext.«const_char*(*)(void*)»] (H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (h_s : @NS@.Rel_stream m (.obj @P0@ 0) v_s) (h_s_own : @NS@.Own_stream m (.obj @P0@ 0) v_s) (h_s_ask : Equiv.RingAsk v_s.requested_buffer_size.val) (pb : @RR@.avio.AvioContext) (h_s_priv : v_s.priv_ = @RR@.backend.Priv.Lavf pb) (log gp c cls rs : Achates.Ptr) (h_s_log : Equiv.FieldIs m (.obj @P0@ 0) 152 Achates.Ptr log) (h_s_global : Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) (h_s_c : Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr c) (h_c_names : names c pb.id) (h_c_apart : @NS@.Apart_stream m (.obj @P0@ 0) v_s c Equiv.Host.avioSizeof) (h_c_heap : Equiv.NotStatic @CR@.Statics.init c) (h_c_class : Equiv.FieldIs m c 0 Achates.Ptr cls) (h_c_read_seek : Equiv.FieldIs m c 136 Achates.Ptr rs) (h_class : ∃ h', inst.avio_has_av_class h pb = .ok (cls != .null, h')) (h_protocol : ∃ o h' h'', inst.avio_protocol_name h pb = .ok (o, h') ∧ Equiv.ProtocolAt @CR@.Ext.«void*(*)(void*,void*)».call @CR@.Ext.«const_char*(*)(void*)».call m c cls o ∧ inst.avio_has_read_seek h' pb = .ok (rs != .null, h'')) (h_texts : ∀ (h h' : H) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → 2 * v.val.length < Equiv.allocBound) (@P1@ : Achates.I32) (@P2@ : Achates.Ptr) (v_arg : @RR@.backend.ControlArg) (h_arg : Equiv.ControlArgAt m @P1@ @P2@ v_arg) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧
        (@P1@ = 0 → (∃ m1, Equiv.UnchangedIn m m1 [(c, Equiv.Host.avioSizeof)] ∧ Equiv.Rebuffered m1 m' [(.obj @P0@ 0, 216)] [(.obj @P0@ 0, 224)]) ∧ @NS@.Rel_stream m' (.obj @P0@ 0) y.2.2.1 ∧ y.2.2.2 = v_arg) ∧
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
    modules: &[AVIO, ASKED, TEXTS, COMMANDS],
    structs: true,
    adjacency: true,
    named_only: true,
    shape: CONTROL.shape,
    preconditions: &[
        "a stream with a `control` is on `stream_lavf.c`'s backend, its `priv` the \
         `AVIOContext` that the port's handle names, its `global` what the port's handle \
         names, and `log` a pointer",
        "there the context's 208 bytes are apart from the stream and what it points to, and \
         not a static object",
        "there the world's `avio_has_av_class` and `avio_has_read_seek` tell whether two members \
         of the context are NULL, and `avio_protocol_name` gives the name that the calls through \
         the pointers of the context's classes give (`ProtocolAt`)",
        "there the argument is what the command asks for (`ControlArgAt`)",
        "each text the world has for an option is shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`), and the size asked for the \
         stream's buffer is one the ring takes (`RingAsk`)",
    ],
    statement: "[@CR@.Ext.«void*(*)(void*,void*)»] [@CR@.Ext.«const_char*(*)(void*)»] (H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (h_s : @NS@.Rel_stream m (.obj @P0@ 0) v_s) (h_s_own : @NS@.Own_stream m (.obj @P0@ 0) v_s) (h_s_ask : Equiv.RingAsk v_s.requested_buffer_size.val) (pb : @RR@.avio.AvioContext) (log gp c cls rs : Achates.Ptr) (h_s_priv : v_s.control ≠ .Null → v_s.priv_ = @RR@.backend.Priv.Lavf pb) (h_s_log : v_s.control ≠ .Null → Equiv.FieldIs m (.obj @P0@ 0) 152 Achates.Ptr log) (h_s_global : v_s.control ≠ .Null → Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : v_s.control ≠ .Null → names gp v_s.global.id) (h_s_c : v_s.control ≠ .Null → Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr c) (h_c_names : v_s.control ≠ .Null → names c pb.id) (h_c_apart : v_s.control ≠ .Null → @NS@.Apart_stream m (.obj @P0@ 0) v_s c Equiv.Host.avioSizeof) (h_c_heap : v_s.control ≠ .Null → Equiv.NotStatic @CR@.Statics.init c) (h_c_class : v_s.control ≠ .Null → Equiv.FieldIs m c 0 Achates.Ptr cls) (h_c_read_seek : v_s.control ≠ .Null → Equiv.FieldIs m c 136 Achates.Ptr rs) (h_class : v_s.control ≠ .Null → ∃ h', inst.avio_has_av_class h pb = .ok (cls != .null, h')) (h_protocol : v_s.control ≠ .Null → ∃ o h' h'', inst.avio_protocol_name h pb = .ok (o, h') ∧ Equiv.ProtocolAt @CR@.Ext.«void*(*)(void*,void*)».call @CR@.Ext.«const_char*(*)(void*)».call m c cls o ∧ inst.avio_has_read_seek h' pb = .ok (rs != .null, h'')) (h_texts : ∀ (h h' : H) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), inst.av_opt_get h pb n = .ok (some v, h') → 2 * v.val.length < Equiv.allocBound) (@P1@ : Achates.I32) (@P2@ : Achates.Ptr) (v_arg : @RR@.backend.ControlArg) (h_arg : v_s.control ≠ .Null → Equiv.ControlArgAt m @P1@ @P2@ v_arg) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧
        (v_s.control = .Null → r = Achates.SInt.ofInt 32 (-1) ∧ m' = m ∧ y.2.2 = (v_s, v_arg)) ∧
        (v_s.control ≠ .Null →
          (@P1@ = 0 → (∃ m1, Equiv.UnchangedIn m m1 [(c, Equiv.Host.avioSizeof)] ∧ Equiv.Rebuffered m1 m' [(.obj @P0@ 0, 216)] [(.obj @P0@ 0, 224)]) ∧ @NS@.Rel_stream m' (.obj @P0@ 0) y.2.2.1 ∧ y.2.2.2 = v_arg) ∧
          (@P1@ = 2 → y.2.2.1 = v_s ∧ ∃ t p m1, y.2.2.2 = .Metadata t ∧ Equiv.Tags.NewTags m p t m1 ∧ Equiv.UnchangedIn m1 m' [(@P2@, 8)] ∧ Equiv.FieldIs m' @P2@ 0 Achates.Ptr p) ∧
          (@P1@ ≠ 0 → @P1@ ≠ 2 → m' = m ∧ y.2.2.1 = v_s ∧ y.2.2.2 = v_arg)))
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ inst h v_s (Equiv.i32 @P1@) v_arg)",
    tactic: include_str!("stream_control_proof.txt"),
};
