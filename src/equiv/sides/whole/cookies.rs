//! `cookies.c`'s functions, which read a file of cookies into a list and
//! write the list out (`Equiv/Cookies.lean`).

use super::{LITERALS, Whole, given};

/// The list in memory and a line of the file.
const FILE: (&str, &str) = ("Equiv.CookieLine", "Equiv/CookieLine.lean");
/// What `stream_read_file2` leaves its caller.
pub(super) const READ: (&str, &str) = (
    "StreamEquiv.CookieRead",
    "stream/StreamEquiv/CookieRead.lean",
);
/// The world's calls that hand out a pointer of its own.
pub(super) const HOST: (&str, &str) = ("Equiv.MadeHost", "Equiv/MadeHost.lean");
/// The arguments of a message, on both sides.
const MESSAGE: (&str, &str) = ("Equiv.CtrPort", "Equiv/CtrPort.lean");
/// The text `cookies_lavf` builds of the list.
const TEXT: (&str, &str) = ("Equiv.CookieText", "Equiv/CookieText.lean");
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
    modules: &[FILE, READ, HOST, MESSAGE, TEXT, LITERALS, FUEL],
    structs: false,
    adjacency: true,
    named_only: true,
    given: given::READS_FILE,
    shape: "talloc parent, two pointers the outside world keeps and a C string, list of structs \
            returned",
    preconditions: &[
        "every block's talloc parent is a block (`ParentsIn`)",
        "the file name and `global` are not in the block of the talloc parent, which is no static \
         object",
        "`global` is what the port's handle names, and starts with a pointer that is not NULL",
        "the file name, with 8 bytes more, is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ @P1@ @P2@ @P3@ : Achates.Ptr) (h_@P0@ : Equiv.TallocParent m @P0@) (h_@P0@_heap : Equiv.NotStatic @CR@.Statics.init @P0@) (v_global : @RR@.global.MpvGlobal) (h_@P1@ : names @P1@ v_global.id) (h_@P1@_with_log : ∃ b lg, @P1@ = .obj b 0 ∧ Equiv.parentOf @P0@ ≠ some b ∧ Equiv.FieldIs m @P1@ 0 Achates.Ptr lg ∧ lg ≠ .null) (v_log : @RR@.msg.MpLog) (s_@P3@ : Aeneas.Std.Slice Aeneas.Std.U8) (h_@P3@_short : s_@P3@.val.length + 8 < Equiv.allocBound) (h_@P3@ : ∃ b o, @P3@ = .obj b o ∧ Equiv.parentOf @P0@ ≠ some b ∧ Equiv.IsCStr m @P3@ s_@P3@) :
    Equiv.Equal (fun r m' y => Equiv.TwoDeep m m' @P0@ ∧ Equiv.Cookies.ListAt m' m.blocks.size m'.blocks.size r y.1.val.reverse ∧ Equiv.Cookies.size y.1.val ≤ 7000000)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ inst h v_global v_log s_@P3@)",
    tactic: include_str!("cookies_load_proof.txt"),
};

/// The list written into one text, a line for each cookie, under a talloc
/// context of the function's own that it frees.
pub(super) const LAVF: Whole = Whole {
    ops: "let let let let Talloc.ta_new_context call let let let if!= Ptr.add Mem.load set!= if \
          call set Talloc.ta_xstrdup let loop break-if!= Mem.load Ptr.add Mem.load Ptr.add \
          Mem.load Ptr.add Mem.load Ptr.add Mem.load Ext.ta_talloc_asprintf_append_buffer.call \
          set Ptr.add Mem.load set Talloc.ta_free return",
    c: &["Ptr", "Ptr", "Ptr", "Ptr"],
    rust: &["host.Host H", "H", "global.MpvGlobal", "msg.MpLog", "Slice Std.U8"],
    modules: &[FILE, READ, HOST, TEXT, LITERALS, FUEL],
    structs: false,
    adjacency: true,
    named_only: true,
    given: given::READS_FILE,
    shape: "talloc parent, two pointers the outside world keeps and a C string or NULL, allocated \
            string returned",
    preconditions: &[
        "every block's talloc parent is a block (`ParentsIn`)",
        "the file name is a C string, or NULL where the port's is empty",
        "`global` is what the port's handle names, and starts with a pointer that is not NULL",
        "the file name, with 8 bytes more, is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
        "an object of the world's is a pointer that reads back as itself from the member it is stored in",
        "each `open` does with a new stream what the port's does (`AllOpen`, what the theorems of the opens say)",
        "the world's `global_log`, `mp_null_log` and `talloc_free` return",
        "the option `stream-buffer-size` is at least 4 KiB, as its table asks, and at most 16 MiB: the C model refuses to allocate 64 MiB or more",
        "each `fill_buffer` and `get_size` does with a stream what the port's does (`AllFill`, `AllSize`), for streams of any depth",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) [Achates.Adjacency] (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (h_names_kept : ∀ p n, names p n → Achates.CVal.decode (Achates.CVal.encode p) = .ok p) (h_global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y) (h_null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y) (h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) (h_ring : Equiv.Host.RingOption inst.get_stream_opts) (c1 : Equiv.StreamGen.OpenFns) (c2 : Equiv.StreamGen.Open2Fns) (h_open : Equiv.StreamGen.AllOpen @CR@.Statics.init ⟨names, cbs, keys⟩ inst c1 c2) (cf : Equiv.StreamGen.FillFns) (h_fill : ∀ K d, Equiv.StreamGen.AllFill @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cf) (cz : Equiv.StreamGen.SizeFns) (h_size : ∀ K d, Equiv.StreamGen.AllSize @CR@.Statics.init ⟨names, cbs, keys⟩ K d inst cz) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ @P1@ @P2@ @P3@ : Achates.Ptr) (h_@P0@ : Equiv.TallocParent m @P0@) (v_global : @RR@.global.MpvGlobal) (h_@P1@ : names @P1@ v_global.id) (h_@P1@_with_log : ∃ b lg, @P1@ = .obj b 0 ∧ Equiv.FieldIs m @P1@ 0 Achates.Ptr lg ∧ lg ≠ .null) (v_log : @RR@.msg.MpLog) (s_@P3@ : Aeneas.Std.Slice Aeneas.Std.U8) (h_@P3@_short : s_@P3@.val.length + 8 < Equiv.allocBound) (h_@P3@ : Equiv.Cookies.FileAt m @P3@ s_@P3@) :
    Equiv.Equal (fun r m' y => Equiv.GrownOr m m' @P0@ ∧ Equiv.IsCStr m' r y.1.slice ∧ ∀ x ∈ y.1.val, x ≠ 0#u8)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ inst h v_global v_log s_@P3@)",
    tactic: include_str!("cookies_lavf_proof.txt"),
};
