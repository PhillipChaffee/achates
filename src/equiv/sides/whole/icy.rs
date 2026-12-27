//! `struct mp_icy` and the text appended to its two talloc buffers
//! (`Equiv/SimIcy.lean`, `Equiv/Spell.lean`).

use super::Whole;

/// The steps, and the contract of `vsnprintf` for a text the port builds
/// without it.
const STEPS: (&str, &str) = ("Equiv.SimIcySteps", "Equiv/SimIcySteps.lean");
const LOCALS: (&str, &str) = ("Equiv.PortLen", "Equiv/PortLen.lean");
/// Two locals one call fills, and the port's side of a text it prints.
const PAIR: (&str, &str) = ("Equiv.SimPair", "Equiv/SimPair.lean");
const PRINT: (&str, &str) = ("Equiv.PrintPort", "Equiv/PrintPort.lean");

/// A header line split at its first `tok`: a number in one member of the
/// struct, or the line's two parts appended to one of its buffers.
pub(super) const ADD_HEADER: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca do let Mem.storeAgg Mem.undefine Mem.undefine \
          Mem.loadAgg Ext.bstr_split_tok.call if return Mem.loadAgg call \
          Ext.bstr_case_startswith.call if return Mem.loadAgg Ext.bstr_strip.call Mem.storeAgg \
          Mem.loadAgg call if== Mem.loadAgg Ext.bstrtoll.call let if> let Mem.store return \
          Ptr.add Ptr.add Mem.load Mem.load let if!= Mem.load set else set Ptr.add Mem.load \
          Mem.load let if!= Mem.load set else set call Ptr.add let Mem.store pure Mem.popFrame \
          pure",
    c: &["Ptr", "Agg"],
    rust: &["network.MpIcy", "Slice Std.U8"],
    modules: &[STEPS, LOCALS, PAIR, PRINT],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "struct pointer and bstr arguments, no result, struct given back",
    preconditions: &[
        "the struct is a talloc allocation of its size, with two talloc buffers of its own \
         (`IcyAt`), and neither it nor the headers' buffer is a static object",
        "the line is shorter than 2^30 - 1 bytes, so that the text made of it is shorter than \
         2^31, and in another block than the struct and the headers' buffer",
        "the headers' bytes stay below 2 MiB (`TaRoom`), the bound of every talloc buffer that \
         grows here",
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (@P0@ : Nat) (qh qp : Achates.Ptr) (v_i : @RR@.network.MpIcy) (h_i : Equiv.IcyAt m @P0@ qh qp ⟨v_i.metaint, v_i.data_read, @RR@.network.IcyState.casesOn v_i.state 0 1 2, v_i.meta_pending, v_i.meta_pos, v_i.meta_buf.val, v_i.headers.val, v_i.packet.val, v_i.dirty⟩) (h_i_heap : Equiv.NotStatic @CR@.Statics.init (.obj @P0@ 0)) (h_qh_heap : Equiv.NotStatic @CR@.Statics.init qh) (@P1@ : Achates.Agg) (s_line : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_line : Equiv.IsBstr m @P1@ s_line) (h_line_i : Equiv.OtherView (.obj @P0@ 0) @P1@) (h_line_qh : Equiv.OtherView qh @P1@) (h_line_short : s_line.length < 2 ^ 30 - 1) (h_room : ∃ y, @R@ v_i s_line = .ok y ∧ Equiv.TaRoom y.headers.val) :
    Equiv.Equal (fun _ m' y => Equiv.HeldAt m 0 [(.obj @P0@ 0, 8), (.obj @P0@ 4128, 16), (.obj @P0@ 4160, 1)] [qh] m' ∧ ∃ qh', Equiv.TaFresh m qh qh' ∧ Equiv.IcyAt m' @P0@ qh' qp ⟨y.metaint, y.data_read, @RR@.network.IcyState.casesOn y.state 0 1 2, y.meta_pending, y.meta_pos, y.meta_buf.val, y.headers.val, y.packet.val, y.dirty⟩)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_i s_line)",
    tactic: include_str!("icy_header_proof.txt"),
};

/// The memory between two steps of the parser, and the port's states.
const RUN: (&str, &str) = ("Equiv.SimIcyRun", "Equiv/SimIcyRun.lean");
const PORT: (&str, &str) = ("Equiv.IcyPort", "Equiv/IcyPort.lean");

/// A parser of a stream with text in it: a loop on its state, which hands
/// the stream's own bytes to a callback and appends the text to one of the
/// struct's buffers.
pub(super) const PROCESS: Whole = Whole {
    ops: "let let let let let call if if!= match | | return let loop break-if< Ptr.add Mem.load \
          let let once if≤ Mem.load Ptr.add Mem.load let let Ptr.add match | | let set Ptr.add \
          Mem.load let Mem.store Ptr.add Mem.load Mem.load if== Ptr.add let Mem.store break if≤ \
          let let set Ptr.add Mem.load let if== Ptr.add let Mem.store Ptr.add let Mem.store else \
          Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store break if≤ Ptr.add \
          Mem.load let if> Ptr.add Mem.load set else set let Ptr.add Ptr.add Mem.load Ptr.add \
          Ptr.add Libc.memcpy Ptr.add Mem.load let Mem.store Ptr.add Mem.load let Mem.store let \
          set Ptr.add Mem.load if== Ptr.add Ptr.add Mem.load Ptr.add let Mem.store Ptr.add let \
          Mem.store Ptr.add Ptr.add call Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let \
          Mem.store break pure",
    c: &["Ptr", "Ptr", "U64", "Ptr", "Ptr"],
    rust: &[
        "network.MpIcyWriteFn F C",
        "network.MpIcy",
        "Slice Std.U8",
        "Std.Usize",
        "F",
        "C",
    ],
    modules: &[RUN, PORT],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "struct pointer, read-only bytes, a length and a callback with its context, no result, \
            struct and context given back",
    preconditions: &[
        "`usize` has 64 bits, as C's `size_t` has here",
        "the struct is a talloc allocation of its size, with two talloc buffers of its own \
         (`IcyAt`), and neither it nor the packet's buffer is a static object",
        "in the state `Meta` the metadata collected and still to come are at most 4080 bytes, \
         which every state the parser leaves satisfies",
        "the stream's bytes are in another block than the struct and the packet's buffer, and \
         `len` is at most their number",
        "the callback does what the port's does (`Sink`): it writes nothing but its own memory, \
         which is apart from the struct, its buffers, the bytes and the static objects, and \
         neither allocates nor frees",
    ],
    statement: "[@CR@.Ext.«void(*)(void*,const_char*,unsigned_long)»] {C F : Type} (inst : @RR@.network.MpIcyWriteFn F C) (h_usize : Aeneas.Std.UScalarTy.Usize.numBits = 64) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (@P0@ : Nat) (qh qp : Achates.Ptr) (v_i : @RR@.network.MpIcy) (h_i : Equiv.IcyAt m @P0@ qh qp ⟨v_i.metaint, v_i.data_read, @RR@.network.IcyState.casesOn v_i.state 0 1 2, v_i.meta_pending, v_i.meta_pos, v_i.meta_buf.val, v_i.headers.val, v_i.packet.val, v_i.dirty⟩) (h_i_heap : Equiv.NotStatic @CR@.Statics.init (.obj @P0@ 0)) (h_qp_heap : Equiv.NotStatic @CR@.Statics.init qp) (h_i_meta : v_i.state = .Meta → v_i.meta_pos.val + v_i.meta_pending.val ≤ 4080) (@P1@ : Achates.Ptr) (s_buf : Aeneas.Std.Slice Aeneas.Std.U8) (h_buf : Equiv.Region m @P1@ s_buf.val) (h_buf_i : Equiv.OtherBlock (.obj @P0@ 0) @P1@) (h_buf_qp : Equiv.OtherBlock qp @P1@) (v_len : Aeneas.Std.Usize) (h_len : v_len.val ≤ s_buf.length) (@P3@ @P4@ : Achates.Ptr) (v_cb : F) (v_ctx : C) (rel : Achates.Mem → C → Prop) (rs : List (Achates.Ptr × Nat)) (h_sink : Equiv.Sink (@CR@.Ext.«void(*)(void*,const_char*,unsigned_long)».call @P3@) (inst.call v_cb) rel @P4@ v_len.val rs) (h_ctx : rel m v_ctx) (h_sink_apart : Equiv.SinkApart @CR@.Statics.init m rs [.obj @P0@ 0, qh, qp, @P1@]) :
    Equiv.Equal (fun _ m' y => Equiv.HeldAt m 0 (rs ++ Equiv.icyOut @P0@) [qp] m' ∧ rel m' y.2 ∧ (y.1.state = .Meta → y.1.meta_pos.val + y.1.meta_pending.val ≤ 4080) ∧ ∃ qp', Equiv.TaFresh m qp qp' ∧ Equiv.IcyAt m' @P0@ qh qp' ⟨y.1.metaint, y.1.data_read, @RR@.network.IcyState.casesOn y.1.state 0 1 2, y.1.meta_pending, y.1.meta_pos, y.1.meta_buf.val, y.1.headers.val, y.1.packet.val, y.1.dirty⟩)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ (Achates.UInt.ofNat 64 v_len.val) @P3@ @P4@) m
      (@R@ inst v_i s_buf v_len v_cb v_ctx)",
    tactic: include_str!("icy_process_proof.txt"),
};
