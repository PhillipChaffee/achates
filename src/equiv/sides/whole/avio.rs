//! The functions that change the `AVIOContext` a stream's `priv` is
//! (`StreamEquiv/TreeWrite.lean`).

use super::Whole;
use crate::equiv::links::AVIO;

/// The two calls on a stream by the blocks it owns, and their file.
const STEPS: (&str, &str) = ("StreamEquiv.TreeWrite", "stream/StreamEquiv/TreeWrite.lean");

/// A buffer written to the context, which is flushed, and whether that
/// failed: C reads it out of the context, the port asks its world.
pub(super) const WRITE: Whole = Whole {
    ops: "let let let Ptr.add Mem.load let Ext.avio_write.call Ext.avio_flush.call Ptr.add \
          Mem.load if!= return return",
    c: &["Ptr", "Ptr", "I32"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Slice Std.U8", "Std.I32"],
    modules: &[AVIO, STEPS],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "a stream by the blocks it owns, read-only bytes and a scalar argument and the outside \
            world, scalar result, struct given back",
    preconditions: &[
        "the stream is the port's with what it wraps (`Tree`), and its `priv` is the \
         `AVIOContext` that the port's handle names",
        "the context is in no block of the stream's, and in none that holds what the stream only \
         reads (`Outside`)",
        "`len` is more than 0 and at most the length of the port's buffer, whose first `len` \
         bytes the C buffer holds",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (N : List Nat) (h_@P0@ : Equiv.StreamGen.Tree ⟨names, cbs, keys⟩ K d m @P0@ v_@P0@ N) (pb : @RR@.avio.AvioContext) (h_@P0@_priv : v_@P0@.priv_ = .Lavf pb) (c : Achates.Ptr) (h_c : Equiv.FieldIs m @P0@ 80 Achates.Ptr c) (h_c_names : names c pb.id) (h_c_off : Equiv.StreamGen.Outside K N c) (@P1@ : Achates.Ptr) (s_@P1@ : Aeneas.Std.Slice Aeneas.Std.U8) (@P2@ : Achates.I32) (h_@P1@ : Equiv.Region m @P1@ (s_@P1@.val.take (Achates.SInt.toInt @P2@).toNat)) (h_@P2@ : 0 < Achates.SInt.toInt @P2@) (h_@P2@_room : Achates.SInt.toInt @P2@ ≤ (s_@P1@.length : Int)) :
    Equiv.Equal (fun r m' y => (y.1 = Equiv.i32 r ∧ Achates.SInt.toInt r ≤ Achates.SInt.toInt @P2@) ∧ Equiv.StreamGen.After ⟨names, cbs, keys⟩ K d m @P0@ N (Equiv.Span c Equiv.Host.avioSizeof) m' y.2.2)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@) m
      (@R@ inst h v_@P0@ s_@P1@ (Equiv.i32 @P2@))",
    tactic: "exact Equiv.StreamGen.lavf_writes inst @Equiv.Host.avioWrite@ @Equiv.Host.avioFlush@ m h @P0@ \
             v_@P0@ N @P1@ s_@P1@ @P2@ h_statics h_@P0@ pb c h_@P0@_priv h_c h_c_names h_c_off \
             h_@P1@ h_@P2@ h_@P2@_room\n",
};
