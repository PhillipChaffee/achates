//! A `struct mp_tags` made from a stream's text (`Equiv/SimMade.lean`).

use super::Whole;

/// The state of a function that makes a tag list, and the port's lengths.
const STEPS: (&str, &str) = ("Equiv.SimMade", "Equiv/SimMade.lean");
const PORT: (&str, &str) = ("Equiv.MetaPort", "Equiv/MetaPort.lean");
/// Two locals one call fills.
const PAIR: (&str, &str) = ("Equiv.SimPair", "Equiv/SimPair.lean");
/// The length of the title converted.
const CONVERTED: (&str, &str) = ("Equiv.SanitizeLen", "Equiv/SanitizeLen.lean");
/// The hypotheses about C's literals, one run each.
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");

/// The struct the texts are members of, before and after.
const MEMBERS: (&str, &str) = ("Equiv.IcyTags", "Equiv/IcyTags.lean");

/// The tags of the texts of a `struct mp_icy`, once each time they change.
pub(super) const GET: Whole = Whole {
    ops: "let let Ptr.add Mem.load if return Ptr.add let Mem.store Ptr.add Mem.loadAgg Ptr.add \
          Mem.loadAgg call return",
    c: &["Ptr", "Ptr"],
    rust: &["host.Host H", "H", "network.MpIcy", "stream_h.Stream"],
    modules: &[MEMBERS],
    structs: false,
    adjacency: true,
    named_only: false,
    given: &[],
    shape: "two struct pointers and the outside world, a new struct or NULL returned, struct given \
            back",
    preconditions: &[
        "the struct is a talloc allocation of its size, with two talloc buffers of its own \
         (`IcyAt`), and not a static object",
        "the stream is another block, its `global` is what the port's handle names, and `log` is \
         a pointer",
        "the headers are shorter than 1 MiB and the packet shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (qh qp : Achates.Ptr) (v_i : @RR@.network.MpIcy) (h_i : Equiv.IcyAt m @P0@ qh qp ⟨v_i.metaint, v_i.data_read, @RR@.network.IcyState.casesOn v_i.state 0 1 2, v_i.meta_pending, v_i.meta_pos, v_i.meta_buf.val, v_i.headers.val, v_i.packet.val, v_i.dirty⟩) (h_i_heap : Equiv.NotStatic @CR@.Statics.init (.obj @P0@ 0)) (h_headers_small : v_i.headers.val.length < Equiv.allocBound) (h_packet_small : 2 * v_i.packet.val.length < Equiv.allocBound) (@P1@ : Nat) (h_apart : @P1@ ≠ @P0@) (v_s : @RR@.stream_h.Stream) (log gp : Achates.Ptr) (h_s_log : Equiv.FieldIs m (.obj @P1@ 0) 152 Achates.Ptr log) (h_s_global : Equiv.FieldIs m (.obj @P1@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) :
    Equiv.Equal (fun r m' y => (∃ m1, Equiv.UnchangedIn m m1 [(.obj @P0@ 4160, 1)] ∧ Equiv.Tags.NewTags m1 r y.1 m') ∧ Equiv.IcyAt m' @P0@ qh qp ⟨y.2.2.metaint, y.2.2.data_read, @RR@.network.IcyState.casesOn y.2.2.state 0 1 2, y.2.2.meta_pending, y.2.2.meta_pos, y.2.2.meta_buf.val, y.2.2.headers.val, y.2.2.packet.val, y.2.2.dirty⟩)
      (fun fuel => @C@ fuel (.obj @P0@ 0) (.obj @P1@ 0)) m
      (@R@ inst h v_i v_s)",
    tactic: include_str!("meta_get_proof.txt"),
};

/// A tag for each header line, and one for the title between two literals of
/// the packet, converted to UTF-8 from the charset an option names.
pub(super) const PARSE: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let \
          Mem.storeAgg Mem.storeAgg Ptr.add Mem.load let if!= Ptr.add Mem.load set!= if return \
          Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call let loop Ptr.add Mem.load break-if!= \
          Mem.loadAgg call call Mem.storeAgg Mem.undefine Mem.undefine Mem.loadAgg \
          Ext.bstr_split_tok.call if Mem.loadAgg Mem.loadAgg call call Mem.storeAgg Mem.loadAgg \
          Mem.loadAgg call let if≥ Mem.loadAgg Ptr.add Mem.load call Mem.storeAgg Mem.loadAgg \
          call call let if≥ Mem.loadAgg call Mem.storeAgg let Ptr.add Mem.load \
          Ext.mp_get_config_group.call let Ptr.add Mem.load Mem.loadAgg Ptr.add Mem.load call \
          let let if!= call set if Ptr.add Mem.load Mem.loadAgg call Mem.storeAgg Mem.load let \
          if!= Mem.load Mem.load Ptr.ne set if let set Mem.loadAgg Mem.storeAgg call Mem.loadAgg \
          call Talloc.ta_free if Mem.load Talloc.ta_free return Mem.popFrame pure",
    c: &["Ptr", "Agg", "Agg"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Slice Std.U8", "Slice Std.U8"],
    modules: &[STEPS, PORT, PAIR, CONVERTED, LITERALS],
    structs: false,
    adjacency: true,
    named_only: false,
    given: &[],
    shape: "struct pointer and two bstr arguments and the outside world, a new struct or NULL \
            returned",
    preconditions: &[
        "the stream's `global` is what the port's handle names, and `log` is a pointer",
        "each of the two texts is a `struct bstr` of its bytes; of an empty one only the length \
         is asked, so `{NULL, 0}` is one",
        "the headers are shorter than 1 MiB and the packet shorter than 512 KiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Nat) (v_s : @RR@.stream_h.Stream) (log gp : Achates.Ptr) (h_s_log : Equiv.FieldIs m (.obj @P0@ 0) 152 Achates.Ptr log) (h_s_global : Equiv.FieldIs m (.obj @P0@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) (@P1@ : Achates.Agg) (s_headers : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_headers : Equiv.BstrOrEmpty m @P1@ s_headers) (h_headers_small : s_headers.length < Equiv.allocBound) (@P2@ : Achates.Agg) (s_packet : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_packet : Equiv.BstrOrEmpty m @P2@ s_packet) (h_packet_small : 2 * s_packet.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.Tags.NewTags m r y.1 m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ inst h v_s s_headers s_packet)",
    tactic: include_str!("meta_parse_proof.txt"),
};
