//! The functions that change the `AVIOContext` a stream's `priv` is
//! (`Equiv/SimAvio.lean`).

use super::Whole;
use crate::equiv::links::AVIO;

/// The tactics, and their file.
const STEPS: (&str, &str) = ("Equiv.SimAvio", "Equiv/SimAvio.lean");

/// A buffer written to the context, which is flushed, and whether that
/// failed: C reads it out of the context, the port asks its world.
pub(super) const WRITE: Whole = Whole {
    ops: "let let let Ptr.add Mem.load let Ext.avio_write.call Ext.avio_flush.call Ptr.add \
          Mem.load if!= return return",
    c: &["Ptr", "Ptr", "I32"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Slice Std.U8", "Std.I32"],
    modules: &[AVIO, STEPS],
    structs: true,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "struct pointer, read-only bytes and scalar arguments and the outside world, scalar \
            result, struct given back",
    preconditions: &[
        "the `struct stream` is on `stream_lavf.c`'s backend: its `priv` is the `AVIOContext` that \
         the port's handle names",
        "the context's 208 bytes are apart from the stream and what it points to",
        "`len` is from 0 to the length of the port's buffer",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (h_@P0@ : @NS@.Rel_stream m @P0@ v_@P0@) (h_@P0@_backend : @NS@.Backend_stream_lavf names m @P0@ v_@P0@) (c : Achates.Ptr) (h_c : Equiv.FieldIs m @P0@ 80 Achates.Ptr c) (h_c_apart : @NS@.Apart_stream m @P0@ v_@P0@ c Equiv.Host.avioSizeof) (@P1@ : Achates.Ptr) (s_@P1@ : Aeneas.Std.Slice Aeneas.Std.U8) (h_@P1@ : Equiv.Region m @P1@ s_@P1@.val) (@P2@ : Achates.I32) (h_@P2@_pos : 0 ≤ Achates.SInt.toInt @P2@) (h_@P2@ : Achates.SInt.toInt @P2@ ≤ (s_@P1@.length : Int)) :
    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(c, Equiv.Host.avioSizeof)] ∧ y.1 = (Equiv.i32 r) ∧ @NS@.Rel_stream m' @P0@ y.2.2)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@) m
      (@R@ inst h v_@P0@ s_@P1@ (Equiv.i32 @P2@))",
    tactic: "sim_avio_write @NS@.Rel_stream @NS@.Apart_stream m @P0@ v_@P0@ h_@P0@ h_@P0@_backend \
             c h_c h_c_apart h_@P1@ h_@P2@_pos h_@P2@ @Equiv.Host.avioWrite@ \
             @Equiv.Host.avioFlush@ @C@ port @R@\n",
};
