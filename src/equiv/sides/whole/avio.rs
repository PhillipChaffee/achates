//! The functions that change the `AVIOContext` a stream's `priv` is
//! (`StreamEquiv/TreeWrite.lean`).

use super::Whole;
use crate::equiv::closing::CONTEXT;
use crate::equiv::links::AVIO;

/// The two calls on a stream by the blocks it owns, and their file.
const STEPS: (&str, &str) = ("StreamEquiv.TreeWrite", "stream/StreamEquiv/TreeWrite.lean");

/// What leaves a stream's memory as it was, and its file.
const STILL: (&str, &str) = ("StreamEquiv.TreeStill", "stream/StreamEquiv/TreeStill.lean");

/// Where the context is.
const LAVF: &str = "the stream is the port's with what it wraps (`Tree`) and has this function: \
                    so its `priv` is the `AVIOContext` that the port's handle names, one of the \
                    stream's own blocks (`CtxAt`), whose bytes the call may change";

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
        LAVF,
        "`len` is more than 0 and at most the length of the port's buffer, whose first `len` \
         bytes the C buffer holds",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (N : List Nat) (h_@P0@ : Equiv.StreamGen.Tree ⟨names, cbs, keys⟩ K d m @P0@ v_@P0@ N) (h_@P0@_write : v_@P0@.write_buffer = .LavfWriteBuffer) (@P1@ : Achates.Ptr) (s_@P1@ : Aeneas.Std.Slice Aeneas.Std.U8) (@P2@ : Achates.I32) (h_@P1@ : Equiv.Region m @P1@ (s_@P1@.val.take (Achates.SInt.toInt @P2@).toNat)) (h_@P2@ : 0 < Achates.SInt.toInt @P2@) (h_@P2@_room : Achates.SInt.toInt @P2@ ≤ (s_@P1@.length : Int)) :
    Equiv.Equal (fun r m' y => (y.1 = Equiv.i32 r ∧ Achates.SInt.toInt r ≤ Achates.SInt.toInt @P2@) ∧ Equiv.StreamGen.After ⟨names, cbs, keys⟩ K d m @P0@ N Equiv.Nowhere m' y.2.2)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@) m
      (@R@ inst h v_@P0@ s_@P1@ (Equiv.i32 @P2@))",
    tactic: "⟪refine Equiv.Equal.and_last ?_\n⟫exact Equiv.StreamGen.lavf_writes⟪_seen⟫ inst @Equiv.Host.avioWrite@ @Equiv.Host.avioFlush@ m h⟪ h_sees⟫ @P0@ \
             v_@P0@ N @P1@ s_@P1@ @P2@ h_statics h_@P0@ h_@P0@_write h_@P1@ h_@P2@ h_@P2@_room\n",
};

/// A seek of the context, and whether it failed.
pub(super) const SEEK: Whole = Whole {
    ops: "let let Ptr.add Mem.load let Ext.avio_seek.call if< return return",
    c: &["Ptr", "I64"],
    rust: &["host.Host H", "H", "stream_h.Stream", "Std.I64"],
    shape: "a stream by the blocks it owns, a scalar argument and the outside world, scalar \
            result, struct given back",
    preconditions: &[LAVF],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (N : List Nat) (h_@P0@ : Equiv.StreamGen.Tree ⟨names, cbs, keys⟩ K d m @P0@ v_@P0@ N) (h_@P0@_seek : v_@P0@.seek = .LavfSeek) (@P1@ : Achates.I64) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ Equiv.StreamGen.After ⟨names, cbs, keys⟩ K d m @P0@ N Equiv.Nowhere m' y.2.2)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ inst h v_@P0@ (Equiv.i64 @P1@))",
    tactic: "⟪refine Equiv.Equal.and_last ?_\n⟫exact Equiv.StreamGen.lavf_seeks⟪_seen⟫ inst @Equiv.Host.avioSeek@ m h⟪ h_sees⟫ @P0@ v_@P0@ N @P1@ \
             h_statics h_@P0@ h_@P0@_seek\n",
    ..WRITE
};

/// The size the context has. No byte of memory that was in use changes
/// (`Stays`).
pub(super) const SIZE: Whole = Whole {
    modules: &[AVIO, STILL],
    ops: "let Ptr.add Mem.load let Ext.avio_size.call return",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    shape: "a stream by the blocks it owns and the outside world, scalar result, struct given back",
    preconditions: &[LAVF],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (d : Nat) (m : Achates.Mem) (h_statics : Equiv.StreamGen.KeptIn @CR@.Statics.init K m) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (N : List Nat) (h_@P0@ : Equiv.StreamGen.Tree ⟨names, cbs, keys⟩ K d m @P0@ v_@P0@ N) (h_@P0@_size : v_@P0@.get_size = .LavfGetSize) :
    Equiv.Equal (fun r m' y => Equiv.StreamGen.Stays ⟨names, cbs, keys⟩ K d m @P0@ v_@P0@ N r m' y.1 y.2.2)
      (fun fuel => @C@ fuel @P0@) m
      (@R@ inst h v_@P0@)",
    tactic: "exact Equiv.StreamGen.lavf_stays⟪_seen⟫ inst @Equiv.Host.avioSize@ m h⟪ h_sees⟫ @P0@ v_@P0@ N \
             h_statics h_@P0@ h_@P0@_size\n",
    ..WRITE
};

/// The end of the context, which is freed; the stream keeps a pointer to it,
/// and the port's stream no handle.
pub(super) const CLOSE: Whole = Whole {
    ops: "let Ptr.add Mem.load let if!= Ext.avio_close.call pure pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[CONTEXT],
    structs: true,
    shape: "struct pointer and the outside world, no result, the context freed, struct given back",
    preconditions: &[
        "the stream runs on `stream_lavf.c`'s backend (`Backend_stream_lavf`): its `priv` is the \
         `AVIOContext` that the port's handle names",
        "that context is open: a block of the world's in the model's memory, `c`, with nothing \
         under it (`CtxAt`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.stream_h.Stream) (h_@P0@_backend : @NS@.Backend_stream_lavf names m @P0@ v_@P0@) (c : Nat) (h_c : Equiv.FieldIs m @P0@ 80 Achates.Ptr (.obj c 0)) (h_c_open : Equiv.CtxAt m c) :
    Equiv.Equal (fun r m' y => Equiv.Freed m m' [c] ∧ y.2.priv_ = .Null ∧ ∀ m p, @NS@.Rel_stream m p v_@P0@ → @NS@.Rel_stream m p y.2)
      (fun fuel => @C@ fuel @P0@) m
      (@R@ inst h v_@P0@)",
    tactic: include_str!("avio_close_proof.txt"),
    ..WRITE
};
