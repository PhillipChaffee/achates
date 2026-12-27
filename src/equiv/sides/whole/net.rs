//! `network.c`'s functions with a talloc context of their own
//! (`Equiv/SimScratch.lean`).

use super::Whole;

/// The world of such a function.
const SCRATCH: (&str, &str) = ("Equiv.SimScratch", "Equiv/SimScratch.lean");
/// Two locals one call fills.
const PAIR: (&str, &str) = ("Equiv.SimPair", "Equiv/SimPair.lean");
/// The hypotheses about C's literals, one run each.
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");

/// The file name in a header of `name=value` parts, each value quoted or not,
/// converted to UTF-8 from the charset it names or an option names.
pub(super) const DISPOSITION: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca \
          Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let Mem.storeAgg \
          Talloc.ta_new_context call let Mem.store Ptr.add Mem.zero Mem.store Ptr.add Mem.zero \
          loop Ptr.add Mem.load break-if!= Mem.loadAgg Ext.bstrchr.call let Mem.loadAgg \
          Ext.bstrchr.call let if≥ if< break Mem.loadAgg SInt.add call Mem.storeAgg continue \
          Mem.loadAgg call Ext.bstr_strip.call Mem.storeAgg Mem.loadAgg SInt.add call \
          Ext.bstr_lstrip.call Mem.storeAgg Mem.undefine call if Mem.loadAgg Ext.bstrchr.call \
          let let if< Mem.loadAgg set else Mem.loadAgg call set Mem.storeAgg Mem.loadAgg Ptr.add \
          Mem.load call Mem.storeAgg Mem.loadAgg Ext.bstrchr.call set else Mem.loadAgg \
          Ext.bstrchr.call set let if< Mem.loadAgg set else Mem.loadAgg call set \
          Ext.bstr_strip.call Mem.storeAgg let if< Mem.undefine Mem.store Ptr.add Mem.zero \
          Mem.loadAgg set else Mem.loadAgg SInt.add call set Mem.storeAgg Mem.loadAgg call if== \
          Mem.loadAgg Mem.storeAgg else Mem.loadAgg call if== Mem.loadAgg Mem.storeAgg Mem.store \
          Ptr.add Mem.zero Mem.undefine Mem.undefine Mem.loadAgg Ext.bstr_split_tok.call let \
          if!= Mem.loadAgg Mem.undefine Mem.store Ptr.add Mem.zero Ext.bstr_split_tok.call set!= \
          if Mem.loadAgg call call call Mem.storeAgg Mem.loadAgg Mem.loadAgg call call \
          Mem.storeAgg Ptr.add Mem.load let if!= Ptr.add Mem.load set!= if Ptr.add Mem.load \
          Ext.mp_get_config_group.call let Mem.loadAgg Ptr.add Mem.load call Mem.storeAgg \
          Mem.loadAgg call Mem.loadAgg call let if> Mem.loadAgg call set else Mem.loadAgg call \
          set let Mem.loadAgg SInt.add call Ext.bstr_strip.call Mem.storeAgg Ptr.add Mem.load \
          let if!= Mem.loadAgg call set else set let Talloc.ta_free return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Agg"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Slice Std.U8"],
    modules: &[SCRATCH, PAIR, LITERALS],
    structs: true,
    adjacency: true,
    shape: "talloc parent, struct pointer and bstr arguments and the outside world, an allocated \
            C string or NULL returned",
    preconditions: &[
        "the stream's `global` is what the port's handle names, and `log` is a pointer",
        "the header is shorter than 1 MiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ : Achates.Ptr) (h_ctx : Equiv.TallocParent m @P0@) (@P1@ : Nat) (v_s : @RR@.stream_h.Stream) (h_s : @NS@.Rel_stream m (.obj @P1@ 0) v_s) (h_s_log : @NS@.Handle_stream_log m (.obj @P1@ 0) v_s) (gp : Achates.Ptr) (h_s_global : Equiv.FieldIs m (.obj @P1@ 0) 160 Achates.Ptr gp) (h_s_names : names gp v_s.global.id) (@P2@ : Achates.Agg) (s_value : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_value : Equiv.IsBstr m @P2@ s_value) (h_value_small : s_value.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.GrownOrLoose m m' @P0@ ∧ Equiv.OptCStr m' r (y.1.map (·.val)))
      (fun fuel => @C@ fuel @P0@ (.obj @P1@ 0) @P2@) m
      (@R@ inst h v_s s_value)",
    tactic: include_str!("net_disposition_proof.txt"),
};
