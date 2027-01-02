//! `mp_dup_str_array` of `common/common.c`, a list of strings copied into a
//! new talloc array (`CommonEquiv/StrArray.lean`).

use super::{Whole, tags};

/// The array as it fills, and what the function leaves.
const ARRAY: (&str, &str) = ("CommonEquiv.StrArray", "common/CommonEquiv/StrArray.lean");

/// A walk over a list that ends with NULL, a copy of each string appended
/// to an array that grows when it is full, and NULL appended after the last.
pub(super) const DUP: Whole = Whole {
    ops: "let let let let let loop let if!= Ptr.add Mem.load set!= break-if once loop once loop \
          once let Talloc.ta_get_size UInt.div if≥ loop once Talloc.ta_calc_prealloc_elems \
          Talloc.ta_calc_array_size Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc set break-if!= \
          break-if!= Ptr.add Ptr.add Mem.load Talloc.ta_xstrdup Mem.store let SInt.add set \
          break-if!= let SInt.add set if!= loop once loop once let Talloc.ta_get_size UInt.div if≥ \
          loop once Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size \
          Talloc.ta_xrealloc_size Talloc.ta_dbg_set_loc set break-if!= break-if!= Ptr.add let \
          Mem.store let SInt.add set break-if!= return",
    c: &["Ptr", "Ptr"],
    rust: &["Slice (alloc.vec.Vec Std.U8)"],
    modules: &[ARRAY],
    shape: "talloc parent and an array of C strings that ends with NULL, such an array returned",
    preconditions: &[
        "every block's talloc parent is a block (`ParentsIn`)",
        "`tctx` is NULL or a live talloc allocation",
        "the list is an array of C strings that ends with NULL, or it is NULL and the port's is \
         empty; the port's holds the strings without the NULL at the end",
        "the list has fewer than 2^20 strings, and each is shorter than 1 MiB",
    ],
    statement: "(m : Achates.Mem) (h_parents : Equiv.ParentsIn m) (@P0@ @P1@ : Achates.Ptr) (h_ctx : Equiv.TallocParent m @P0@) (s_list : Aeneas.Std.Slice (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (h_list : (@P1@ = .null ∧ s_list.val = []) ∨ Equiv.StrList m @P1@ s_list.val) (h_count : s_list.val.length < Equiv.allocBound) (h_small : ∀ x ∈ s_list.val, x.slice.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.CommonStrs.Copied m m' @P0@ r y.val)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ s_list)",
    tactic: include_str!("strs_dup_proof.txt"),
    ..tags::SET
};
