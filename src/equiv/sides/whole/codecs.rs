//! `struct mp_decoder_list`, a talloc array of entries with three strings
//! each (`common/codecs.c`, `CommonEquiv/Codecs.lean`).

use super::{Whole, tags};

/// The relation of the list and of an entry, and each step of a function
/// that adds one.
const LIST: (&str, &str) = (
    "CommonEquiv.CodecsPort",
    "common/CommonEquiv/CodecsPort.lean",
);

/// What a list that grows is, for the reader of the theorem.
const GROWS: &str = "the list is a talloc allocation whose `entries` is NULL or a talloc array \
                     under it with room for `num_entries` entries, none of whose strings lies in \
                     either, and neither has a destructor or is the parent of another live \
                     allocation but the list (`CommonCodecs.ListAt`)";
const PARENTS: &str = "every block's talloc parent is a block (`ParentsIn`)";

/// Three strings copied under the struct, the entry built in a local, the
/// array grown when it is full and the entry copied to its end.
pub(super) const ADD: Whole = Whole {
    ops: "Mem.alloca do let let let let Talloc.ta_xstrdup Mem.store Talloc.ta_xstrdup Ptr.add \
          Mem.store Talloc.ta_xstrdup Ptr.add Mem.store loop once loop once Ptr.add Mem.load let \
          Mem.load Talloc.ta_get_size UInt.div if≥ loop once Mem.load \
          Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
          Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Mem.load Ptr.add Mem.load Ptr.add \
          Mem.loadAgg Mem.storeAgg Ptr.add Mem.load SInt.add Mem.store break-if!= pure \
          Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Ptr", "Ptr"],
    rust: &["codecs.MpDecoderList", "Slice Std.U8", "Slice Std.U8", "Option (Slice Std.U8)"],
    modules: &[LIST],
    shape: "struct pointer and three string arguments, no result, struct given back",
    preconditions: &[
        GROWS,
        "the list has fewer than 2^20 entries, and each string is a C string shorter than 1 MiB; \
         the description may be NULL",
        PARENTS,
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (S : Nat → Prop) (@P0@ : Nat) (q : Achates.Ptr) (n : Achates.I32) (v_list : @RR@.codecs.MpDecoderList) (h_list : Equiv.CommonCodecs.ListAt S m @P0@ q n v_list) (h_count : v_list.entries.val.length < Equiv.allocBound) (@P1@ : Achates.Ptr) (s_codec : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_codec : Equiv.IsCStr m @P1@ s_codec) (h_codec_small : s_codec.length < Equiv.allocBound) (@P2@ : Achates.Ptr) (s_decoder : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_decoder : Equiv.IsCStr m @P2@ s_decoder) (h_decoder_small : s_decoder.length < Equiv.allocBound) (@P3@ : Achates.Ptr) (s_desc : Option (Aeneas.Std.Slice Aeneas.Std.U8)) (h_desc : Equiv.CommonCodecs.MaybeStr m @P3@ s_desc) (h_desc_small : ∀ y, s_desc = some y → y.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.CommonCodecs.Added m @P0@ q S y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@ @P3@) m
      (@R@ v_list s_codec s_decoder s_desc)",
    tactic: include_str!("codecs_add_proof.txt"),
    ..tags::SET
};

/// An entry handed on if it is there and its codec is the one asked for.
pub(super) const ADD_NEW: Whole = Whole {
    ops: "let let let let if!= let if!= Mem.load Libc.strcmp set!= set if return Mem.load Ptr.add \
          Mem.load Ptr.add Mem.load call pure",
    c: &["Ptr", "Ptr", "Ptr"],
    rust: &["codecs.MpDecoderList", "Option codecs.MpDecoderEntry", "Option (Slice Std.U8)"],
    shape: "struct pointer, entry pointer and string arguments, no result, struct given back",
    preconditions: &[
        GROWS,
        "the list has fewer than 2^20 entries",
        "the entry is NULL or three C strings shorter than 1 MiB, of which the description may be \
         NULL, and the codec is NULL or a C string",
        PARENTS,
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (S : Nat → Prop) (t : Nat) (q : Achates.Ptr) (n : Achates.I32) (v_to : @RR@.codecs.MpDecoderList) (h_to : Equiv.CommonCodecs.ListAt S m t q n v_to) (h_count : v_to.entries.val.length < Equiv.allocBound) (@P1@ : Achates.Ptr) (v_entry : Option @RR@.codecs.MpDecoderEntry) (h_entry : Equiv.CommonCodecs.MaybeEntry m @P1@ v_entry) (h_entry_small : ∀ e, v_entry = some e → Equiv.CommonCodecs.Short e) (@P2@ : Achates.Ptr) (s_codec : Option (Aeneas.Std.Slice Aeneas.Std.U8)) (h_codec : Equiv.CommonCodecs.MaybeStr m @P2@ s_codec) :
    Equiv.Equal (fun _ m' y => Equiv.CommonCodecs.Added m t q S y m')
      (fun fuel => @C@ fuel (.obj t 0) @P1@ @P2@) m
      (@R@ v_to v_entry s_codec)",
    tactic: include_str!("codecs_new_proof.txt"),
    ..ADD
};

/// Every entry of one list handed to [`ADD_NEW`] for another.
pub(super) const APPEND: Whole = Whole {
    ops: "let let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add call let SInt.add set \
          pure",
    c: &["Ptr", "Ptr"],
    rust: &["codecs.MpDecoderList", "codecs.MpDecoderList"],
    shape: "two struct pointer arguments, no result, the first struct given back",
    preconditions: &[
        GROWS,
        "the other list shares no allocation with that one's struct and array \
         (`CommonCodecs.Apart`), and each of its strings is shorter than 1 MiB",
        "the two lists have fewer than 2^20 entries together",
        PARENTS,
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (S : Nat → Prop) (@P0@ : Nat) (q : Achates.Ptr) (n : Achates.I32) (v_list : @RR@.codecs.MpDecoderList) (h_list : Equiv.CommonCodecs.ListAt S m @P0@ q n v_list) (S_a : Nat → Prop) (@P1@ : Nat) (q_a : Achates.Ptr) (n_a : Achates.I32) (v_a : @RR@.codecs.MpDecoderList) (h_a : Equiv.CommonCodecs.Reads S_a m @P1@ q_a n_a v_a) (h_apart : Equiv.CommonCodecs.Apart m @P0@ q S_a @P1@ q_a) (h_a_small : ∀ e ∈ v_a.entries.val, Equiv.CommonCodecs.Short e) (h_count : v_list.entries.val.length + v_a.entries.val.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.CommonCodecs.Added m @P0@ q S y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) (.obj @P1@ 0)) m
      (@R@ v_list v_a)",
    tactic: include_str!("codecs_append_proof.txt"),
    ..ADD
};
