//! `struct mp_tags`, two talloc arrays of talloc strings beside each other
//! (`Equiv/Tags.lean`).

use super::Whole;

/// The relation of the struct with what each step does to it, and the
/// steps of a function that has one.
const MAP: (&str, &str) = ("Equiv.Tags", "Equiv/Tags.lean");
const STEPS: (&str, &str) = ("Equiv.SimTags", "Equiv/SimTags.lean");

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
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (ρ : Nat → Option Equiv.Tags.Role) (@P0@ : Nat) (v_t : @RR@.tags.MpTags) (h_t : Equiv.Tags.Holds m ρ @P0@ v_t) (h_t_heap : ∀ b, ρ b ≠ none → Equiv.NotStatic @CR@.Statics.init (.obj b 0)) (h_t_small : v_t.keys.val.length < Equiv.allocBound) (@P1@ : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : Equiv.IsBstr m @P1@ s_key) (h_key_t : Equiv.Tags.Outside ρ @P1@) (h_key_small : s_key.length < Equiv.allocBound) (@P2@ : Achates.Agg) (s_value : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_value : Equiv.IsBstr m @P2@ s_value) (h_value_t : Equiv.Tags.Outside ρ @P2@) (h_value_small : s_value.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.Tags.Changed m ρ @P0@ y m')
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@ @P2@) m
      (@R@ v_t s_key s_value)",
    tactic: include_str!("tags_set_proof.txt"),
};
