//! `struct mp_tags`, two talloc arrays of talloc strings beside each other
//! (`Equiv/Tags.lean`).

use super::{COMMON_ROOT, Whole};

/// The relation of the struct with what each step does to it, and the
/// steps of a function that has one.
const MAP: (&str, &str) = ("Equiv.Tags", "Equiv/Tags.lean");
const STEPS: (&str, &str) = ("Equiv.SimTags", "Equiv/SimTags.lean");
/// The same for the port of `common/`, whose struct is a type of its own.
const COMMON: (&str, &str) = ("CommonEquiv.Tags", "common/CommonEquiv/Tags.lean");

/// The namespace of the relations with the port's struct in the selection
/// whose C root is `root` (`@TAGS@`).
pub(super) fn relations(root: &str) -> &'static str {
    if root == COMMON_ROOT {
        "Equiv.CommonTags"
    } else {
        "Equiv.Tags"
    }
}

/// A value put at the place of its key, or a pair put at the end of two
/// arrays that grow by one: a string freed, two arrays reallocated and two
/// strings made under the struct.
pub(super) const SET: Whole = Whole {
    ops: "Mem.alloca Mem.alloca do let Mem.storeAgg Mem.storeAgg let loop Ptr.add Mem.load \
          break-if< once Mem.loadAgg Mem.load Ptr.add Mem.load call if== Ptr.add Mem.load \
          Ptr.add Mem.load Talloc.ta_free Ptr.add Mem.load Ptr.add Mem.loadAgg call Mem.store \
          return let SInt.add set loop once Mem.load Ptr.add Mem.load SInt.add \
          Talloc.ta_calc_array_size Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc Mem.store \
          break-if!= loop once Ptr.add Ptr.add Mem.load Ptr.add Mem.load SInt.add \
          Talloc.ta_calc_array_size Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc Mem.store \
          break-if!= Mem.load Ptr.add Mem.load Ptr.add Mem.loadAgg call Mem.store Ptr.add \
          Mem.load Ptr.add Mem.load Ptr.add Mem.loadAgg call Mem.store Ptr.add Mem.load SInt.add \
          Mem.store pure Mem.popFrame pure",
    c: &["Ptr", "Agg", "Agg"],
    rust: &["tags.MpTags", "Slice Std.U8", "Slice Std.U8"],
    modules: &[MAP, STEPS],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "struct pointer and two bstr arguments, no result, struct given back",
    preconditions: &[
        "the struct is a talloc allocation of its own whose `keys` and `values` are NULL or \
         talloc arrays with room for `num_keys` pointers, each to a C string in a talloc \
         allocation of its own, and none of these has a destructor, another live allocation \
         under it but the struct, or is a static object (`Tags.Holds`)",
        "the key's and the value's bytes lie in none of these allocations and are shorter than \
         1 MiB, and the map has fewer than 2^20 entries",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_heap : ∀ b, ρ b ≠ none → Equiv.NotStatic @CR@.Statics.init (.obj b 0)) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsBstr m @P1@ s_key) (h_key_t : Equiv.Tags.Outside ρ @P1@) (h_key_small : s_key.length < Equiv.allocBound) (@P2@ : Achates.Agg) (s_value : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_value : Equiv.IsBstr m @P2@ s_value) (h_value_t : Equiv.Tags.Outside ρ @P2@) (h_value_small : s_value.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ v_t s_key s_value)",
    tactic: include_str!("tags_set_proof.txt"),
};

/// [`SET`] for the port of `common/`.
pub(super) const SET_COMMON: Whole = Whole {
    modules: &[MAP, STEPS, COMMON],
    ..SET
};

/// What a theorem asks of a map it is given.
const HELD: &str = "the struct is a talloc allocation of its own whose `keys` and `values` are NULL or \
     talloc arrays with room for `num_keys` pointers, each to a C string in a talloc \
     allocation of its own, and none of these has a destructor, another live allocation \
     under it but the struct, or is a static object (`Tags.Holds`)";

/// The value of the first key that is the one asked for, or NULL: a loop
/// over the two arrays that changes nothing.
pub(super) const GET: Whole = Whole {
    ops: "Mem.alloca do let Mem.storeAgg let loop Ptr.add Mem.load break-if< once Mem.loadAgg \
          Mem.load Ptr.add Mem.load call if== Ptr.add Mem.load Ptr.add Mem.load return let \
          SInt.add set return Mem.popFrame pure",
    c: &["Ptr", "Agg"],
    rust: &["tags.MpTags", "Slice Std.U8"],
    shape: "struct pointer and bstr arguments, C string or NULL result",
    preconditions: &[HELD, "the map has fewer than 2^20 entries"],
    statement: "(m : Achates.Mem) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsBstr m @P1@ s_key) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.OptCStr m' r (y.map (·.val)))
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_t s_key)",
    tactic: include_str!("tags_get_proof.txt"),
    ..SET_COMMON
};

/// [`GET`] by a C string.
pub(super) const GET_STR: Whole = Whole {
    ops: "let let call call return",
    c: &["Ptr", "Ptr"],
    shape: "struct pointer and C string arguments, C string or NULL result",
    statement: "(m : Achates.Mem) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Ptr) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsCStr m @P1@ s_key) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.OptCStr m' r (y.map (·.val)))
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_t s_key)",
    tactic: include_str!("tags_get_str_proof.txt"),
    ..GET
};

/// [`SET`] by two C strings.
pub(super) const SET_STR: Whole = Whole {
    ops: "let let let call call call pure",
    c: &["Ptr", "Ptr", "Ptr"],
    shape: "struct pointer and two C string arguments, no result, struct given back",
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_heap : ∀ b, ρ b ≠ none → Equiv.NotStatic @CR@.Statics.init (.obj b 0)) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Ptr) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsCStr m @P1@ s_key) (h_key_t : @TAGS@.OutsidePtr ρ @P1@) (h_key_small : s_key.length < Equiv.allocBound) (@P2@ : Achates.Ptr) (s_value : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_value : Equiv.IsCStr m @P2@ s_value) (h_value_t : @TAGS@.OutsidePtr ρ @P2@) (h_value_small : s_value.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ v_t s_key s_value)",
    tactic: include_str!("tags_set_str_proof.txt"),
    ..SET_COMMON
};

/// Each pair of one map set in another: a loop that calls [`SET_STR`].
pub(super) const MERGE: Whole = Whole {
    ops: "let let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add Mem.load Ptr.add Mem.load \
          Ptr.add Mem.load call let SInt.add set pure",
    c: &["Ptr", "Ptr"],
    rust: &["tags.MpTags", "tags.MpTags"],
    shape: "two struct pointer arguments, no result, the first struct given back",
    preconditions: &[
        HELD,
        "the second map is held so too, and the two share no allocation",
        "the two maps have fewer than 2^20 entries together, and each string of the second is \
         shorter than 1 MiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_heap : ∀ b, ρ b ≠ none → Equiv.NotStatic @CR@.Statics.init (.obj b 0)) (ρ_src : Nat → Option Equiv.Tags.Role) (@P1@ : Nat) (v_src : @RR@.tags.MpTags) (h_src : @TAGS@.Holds m ρ_src @P1@ v_src) (h_apart : ∀ b, ρ_src b ≠ none → ρ b = none) (h_small : v_t.keys.val.length + v_src.keys.val.length < Equiv.allocBound) (h_src_small : @TAGS@.Short v_src) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) (.obj @P1@ 0)) m
      (@R@ v_t v_src)",
    tactic: include_str!("tags_merge_proof.txt"),
    ..SET_COMMON
};

/// The port's side of a place taken out of the two arrays.
const REMOVED: (&str, &str) = (
    "CommonEquiv.TagsRemove",
    "common/CommonEquiv/TagsRemove.lean",
);

/// Every pair of one key taken out: two strings freed and the rest of each
/// array moved one place down.
pub(super) const REMOVE: Whole = Whole {
    ops: "Mem.alloca do let Mem.storeAgg let loop Ptr.add Mem.load break-if< once Mem.loadAgg \
          Mem.load Ptr.add Mem.load call if== Mem.load Ptr.add Mem.load Talloc.ta_free Ptr.add \
          Mem.load Ptr.add Mem.load Talloc.ta_free Ptr.add Mem.load let loop once let let if< set \
          else Libc.«__assert_fail» set Mem.load Ptr.add Mem.load Ptr.add Ptr.add Libc.memmove let \
          SInt.sub set break-if!= loop once let Ptr.add Mem.load let if< set else \
          Libc.«__assert_fail» set Ptr.add Mem.load Ptr.add Ptr.add Mem.load Ptr.add Ptr.add \
          Ptr.add Mem.load Libc.memmove Ptr.add Mem.load SInt.sub Mem.store break-if!= let \
          SInt.add set pure Mem.popFrame pure",
    c: &["Ptr", "Agg"],
    rust: &["tags.MpTags", "Slice Std.U8"],
    modules: &[MAP, STEPS, COMMON, REMOVED],
    shape: "struct pointer and bstr arguments, no result, struct given back",
    preconditions: &[
        HELD,
        "the key's bytes lie in none of these allocations, and the map has fewer than 2^20 entries",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsBstr m @P1@ s_key) (h_key_t : Equiv.Tags.Outside ρ @P1@) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_t s_key)",
    tactic: include_str!("tags_remove_proof.txt"),
    ..SET_COMMON
};

/// [`REMOVE`] by a C string.
pub(super) const REMOVE_STR: Whole = Whole {
    ops: "let let call call pure",
    c: &["Ptr", "Ptr"],
    shape: "struct pointer and C string arguments, no result, struct given back",
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Ptr) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsCStr m @P1@ s_key) (h_key_t : @TAGS@.OutsidePtr ρ @P1@) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ v_t s_key)",
    tactic: include_str!("tags_remove_str_proof.txt"),
    ..REMOVE
};

/// The steps of a map made empty.
const CLEARED: (&str, &str) = ("CommonEquiv.TagsClear", "common/CommonEquiv/TagsClear.lean");

/// A map made empty: the struct zeroed, then all under it freed.
pub(super) const CLEAR: Whole = Whole {
    ops: "Mem.alloca do let Mem.undefine Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Mem.loadAgg \
          Mem.storeAgg Talloc.ta_free_children pure Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["tags.MpTags"],
    modules: &[MAP, STEPS, COMMON, CLEARED],
    shape: "struct pointer argument, no result, struct given back",
    preconditions: &[
        HELD,
        FULL,
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_full : @TAGS@.Full m ρ) :
    Equiv.Equal (fun _ m' y => @TAGS@.Cleared m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ v_t)",
    tactic: include_str!("tags_clear_proof.txt"),
    ..SET_COMMON
};

/// What a theorem asks of a map that it clears.
const FULL: &str = "no live allocation is under the struct but the map's own (`Full`): \
     `talloc_free_children` frees every other one too";

/// The steps of a map filled with the tags of another.
const REPLACED: (&str, &str) = (
    "CommonEquiv.TagsReplace",
    "common/CommonEquiv/TagsReplace.lean",
);

/// A map made empty and filled with a copy of each tag of another: both
/// arrays allocated at their last size, then a loop over the places.
pub(super) const REPLACE: Whole = Whole {
    ops: "let let call loop once Mem.load Ptr.add Mem.load Talloc.ta_calc_array_size \
          Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc Mem.store break-if!= loop once Ptr.add \
          Ptr.add Mem.load Ptr.add Mem.load Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
          Talloc.ta_dbg_set_loc Mem.store break-if!= Ptr.add Ptr.add Mem.load Mem.store let loop \
          Ptr.add Mem.load break-if< once Mem.load Ptr.add Mem.load Ptr.add Mem.load \
          Talloc.ta_xstrdup Mem.store Ptr.add Mem.load Ptr.add Ptr.add Mem.load Ptr.add Mem.load \
          Talloc.ta_xstrdup Mem.store let SInt.add set pure",
    c: &["Ptr", "Ptr"],
    rust: &["tags.MpTags", "tags.MpTags"],
    modules: &[MAP, STEPS, COMMON, CLEARED, REPLACED],
    shape: "two struct pointer arguments, no result, the first struct given back",
    preconditions: &[
        HELD,
        FULL,
        "the second map is held so too, and the two share no allocation",
        "the second map has fewer than 2^20 entries, and each of its strings is shorter than 1 MiB",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P0@ v_t) (h_full : @TAGS@.Full m ρ) (ρ_src : Nat → Option Equiv.Tags.Role) (@P1@ : Nat) (v_src : @RR@.tags.MpTags) (h_src : @TAGS@.Holds m ρ_src @P1@ v_src) (h_apart : ∀ b, ρ_src b ≠ none → ρ b = none) (h_src_count : v_src.keys.val.length < Equiv.allocBound) (h_src_small : @TAGS@.Short v_src) :
    Equiv.Equal (fun _ m' y => @TAGS@.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) (.obj @P1@ 0)) m
      (@R@ v_t v_src)",
    tactic: include_str!("tags_replace_proof.txt"),
    ..SET_COMMON
};

/// The steps of a map made under another allocation.
const DUPED: (&str, &str) = ("CommonEquiv.TagsDup", "common/CommonEquiv/TagsDup.lean");

/// A map made and filled with a copy of another: a struct of zeros, then
/// [`REPLACE`].
pub(super) const DUP: Whole = Whole {
    ops: "let let Talloc.ta_zalloc_size Talloc.ta_dbg_set_loc call let call return",
    c: &["Ptr", "Ptr"],
    rust: &["tags.MpTags"],
    modules: &[MAP, STEPS, COMMON, CLEARED, REPLACED, DUPED],
    shape: "talloc parent and struct pointer arguments, a new struct given back",
    preconditions: &[
        HELD,
        "the map has fewer than 2^20 entries, and each of its strings is shorter than 1 MiB",
        "the new struct's parent is NULL or a live talloc allocation, and no array or string of \
         the map",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (@P0@ : Achates.Ptr) (h_parent : Equiv.TallocParent m @P0@) (ρ : Nat → Option Equiv.Tags.Role) (@P1@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : @TAGS@.Holds m ρ @P1@ v_t) (h_under : ∀ p, Equiv.parentOf @P0@ = some p → ρ p = none ∨ ρ p = some .root) (h_t_count : v_t.keys.val.length < Equiv.allocBound) (h_t_small : @TAGS@.Short v_t) :
    Equiv.Equal (fun r m' y => @TAGS@.Made m m' (Equiv.parentOf @P0@) r y)
      (fun fuel => @C@ fuel @P0@ (.obj @P1@ 0)) m
      (@R@ v_t)",
    tactic: include_str!("tags_dup_proof.txt"),
    ..SET_COMMON
};
