//! `stream_lavf.c`'s functions that ask the protocol for texts
//! (`Equiv/SimTexts.lean`).

use super::Whole;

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
