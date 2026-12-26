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
    Equiv.Equal (fun _ m' y => Equiv.Held m 0 [(.obj @P0@ 0, 8), (.obj @P0@ 4128, 16), (.obj @P0@ 4160, 1)] [qh] m' ∧ ∃ qh', Equiv.TaFresh m qh qh' ∧ Equiv.IcyAt m' @P0@ qh' qp ⟨y.metaint, y.data_read, @RR@.network.IcyState.casesOn y.state 0 1 2, y.meta_pending, y.meta_pos, y.meta_buf.val, y.headers.val, y.packet.val, y.dirty⟩)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_i s_line)",
    tactic: include_str!("icy_header_proof.txt"),
};
