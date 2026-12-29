//! The open of `stream_file.c` (`open_f`): a descriptor from an `fd://` URL,
//! one of the two the program was started with, or a file's, and what `fstat`,
//! `lseek` and `fstatfs` say of it.

use super::Whole;
use super::open::{ARGS, MEMORY, NO_NULL, STREAM};

/// Every way to a descriptor, and then the one record the stream keeps.
pub(super) const FILE: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let Talloc.ta_alloc_size Talloc.ta_dbg_set_loc call let Mem.undefine Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Mem.loadAgg Mem.storeAgg Ptr.add Mem.store Ptr.add let Mem.storeBits Ptr.add Mem.load SInt.shl let Ptr.add Mem.load SInt.shl let let Ptr.add Mem.load let let if Ptr.add Mem.load call call let if!= Ptr.add Mem.store set Ptr.add Mem.load set Libc.strncmp let Libc.strncmp if== Ptr.add let Mem.storeBits Ptr.add Mem.load Ext.strstr.call Ptr.add let Mem.store Ext.strtol.call let Mem.store Mem.load Ptr.eq let if Mem.load Ptr.add Mem.load set!= let if Mem.load set< if Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Mem.load Ext.fcntl.call if== Ptr.add Mem.load Mem.load Ext.mp_msg.call return if Ptr.add let Mem.store else let if Libc.strcmp set!= if Ptr.add let Mem.storeBits if Ptr.add Mem.load Ext.mp_msg.call let Mem.store else Ptr.add Mem.load Ext.mp_msg.call let Mem.store else Ptr.add Mem.load call call if Ptr.add let Mem.store let SInt.shr SInt.shr SInt.shr SInt.shr SInt.shr SInt.shr let set if let set Ext.«open».call Mem.store Mem.load if< Ptr.add Mem.load Mem.undefine Mem.storeList Ptr.add Mem.zero Ext.«__errno_location».call Mem.load Ext.mp_strerror_buf.call Ext.mp_msg.call return Ptr.add let Mem.store Mem.undefine let Mem.load Ext.fstat.call if== Ptr.add Mem.load if== Ptr.add let Mem.storeBits pure else Ptr.add Mem.load if== Ptr.add let Mem.store Ptr.add let Mem.storeBits Mem.load Ext.fcntl.call let Mem.load Ext.fcntl.call pure else Ptr.add Mem.load let if== Ptr.add Mem.load set== let set Ptr.add let Mem.store Mem.load Ext.lseek.call let Mem.load Ext.lseek.call if!= Ptr.add let Mem.store Ptr.add let Mem.storeBits pure Ptr.add let Mem.storeBits Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store let if!= Mem.load call set!= if Ptr.add let Mem.storeBits pure Ptr.add call Mem.store Ptr.add Ext.mp_cancel_new.call Mem.store Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load Ext.mp_cancel_set_parent.call return Mem.popFrame pure",
    modules: &[(
        "StreamEquiv.FileSteps",
        "stream/StreamEquiv/FileSteps.lean",
    )],
    adjacency: true,
    preconditions: &[STREAM, ARGS, NO_NULL],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (young : Achates.Ptr → Prop) (h_null : ∀ n, ¬ names Achates.Ptr.null n) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ c ip gp v_s) (@P1@ : Achates.Ptr) (v_a : @RR@.stream_h.StreamOpenArgs) (G : List Nat) (h_args : Equiv.StreamGen.ArgsAt ⟨names, cbs, keys⟩ K G m @P0@ @P1@ v_a) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = v_a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K G m @P0@ c ip gp v_s r m' y.2.2.1)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ inst h v_s v_a)",
    tactic: include_str!("open_file_proof.txt"),
    ..MEMORY
};
