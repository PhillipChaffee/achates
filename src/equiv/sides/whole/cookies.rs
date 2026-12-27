//! `cookies.c`'s functions, which read a file of cookies into a list and
//! write the list out (`Equiv/Cookies.lean`).

use super::Whole;

/// The list in memory, the contract of `stream_read_file2`, and a line of the
/// file.
const FILE: (&str, &str) = ("Equiv.CookieLine", "Equiv/CookieLine.lean");
/// The arguments of a message, on both sides.
const MESSAGE: (&str, &str) = ("Equiv.CtrPort", "Equiv/CtrPort.lean");
/// The text `cookies_lavf` builds of the list.
const TEXT: (&str, &str) = ("Equiv.CookieText", "Equiv/CookieText.lean");
/// The hypotheses about C's literals, one run each.
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");
/// More fuel changes nothing, for a callee with many callees.
const FUEL: (&str, &str) = ("Equiv.FuelShared", "Equiv/FuelShared.lean");

/// A file cut into cookies, each a struct of a list, the last one first.
pub(super) const LOAD: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let let let \
          Ext.mp_msg.call SInt.shl SInt.shl SInt.shl SInt.shl call Mem.storeAgg Mem.load if!= \
          Ext.mp_msg.call return Mem.undefine Mem.store Ptr.add Mem.store Mem.loadAgg call \
          Mem.load Mem.store let loop Mem.load Mem.load break-if!= Mem.undefine call if!= \
          Mem.undefine Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call Mem.store Mem.load \
          Mem.load Ptr.add Mem.load call Mem.store Mem.load Ptr.add Mem.load Ptr.add Mem.load \
          call Mem.store Mem.load Ptr.add Mem.load Ptr.add Mem.load call Mem.store Mem.load \
          Ptr.add Mem.load Ptr.add Mem.load call Mem.store Mem.load Ptr.add Ptr.add Mem.load \
          Mem.load let if== Ptr.add Mem.load Mem.load set== let Mem.store Mem.load Ptr.add \
          Mem.store Mem.load set return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Ptr", "Ptr"],
    rust: &["host.Host H", "H", "global.MpvGlobal", "msg.MpLog", "Slice Std.U8"],
    modules: &[FILE, MESSAGE, TEXT, LITERALS, FUEL],
    structs: false,
    adjacency: true,
    shape: "talloc parent, two pointers the outside world keeps and a C string, list of structs \
            returned",
    preconditions: &[
        "every block's talloc parent is a block (`ParentsIn`)",
        "the file name and `global` are not in the block of the talloc parent, which is no static \
         object",
        "`global` is what the port's handle names, and starts with a pointer",
        "`stream_read_file2` agrees with the port's (`h_read`, `Contract.readFile`): it is mpv's \
         own and has no theorem yet",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ @P1@ @P2@ @P3@ : Achates.Ptr) (h_@P0@ : Equiv.TallocParent m @P0@) (h_@P0@_heap : Equiv.NotStatic @CR@.Statics.init @P0@) (v_global : @RR@.global.MpvGlobal) (h_@P1@ : names @P1@ v_global.id) (h_@P1@_log : ∃ b lg, @P1@ = .obj b 0 ∧ Equiv.parentOf @P0@ ≠ some b ∧ Equiv.FieldIs m @P1@ 0 Achates.Ptr lg) (v_log : @RR@.msg.MpLog) (s_@P3@ : Aeneas.Std.Slice Aeneas.Std.U8) (h_@P3@ : ∃ b o, @P3@ = .obj b o ∧ Equiv.parentOf @P0@ ≠ some b ∧ Equiv.IsCStr m @P3@ s_@P3@) @I@ (h_read : Equiv.Contract.readFile @CR@.Statics.init names @CR@.Stream.Stream_c.stream_read_file2 (@RR@.stream.stream_read_file2 inst)) :
    Equiv.Equal (fun r m' y => Equiv.TwoDeep m m' @P0@ ∧ Equiv.Cookies.ListAt m' m.blocks.size m'.blocks.size r y.1.val.reverse ∧ Equiv.Cookies.size y.1.val ≤ 7000000)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ inst h v_global v_log s_@P3@)",
    tactic: include_str!("cookies_load_proof.txt"),
};
