//! A hypothesis for a function that takes a talloc parent and frees an
//! allocation itself (`bstr_decode_hex`'s `talloc_free(arr)` where a byte
//! is not a hex digit): every live talloc allocation of the memory names
//! as its parent, if it has one, a block the memory holds
//! (`Equiv.ParentsIn`, `equiv/Equiv/Parents.lean`).
//!
//! The C model's `ta_free` frees the allocation and every live allocation
//! whose chain of parents reaches it. A call's allocation takes the next
//! block number, so in a memory where a live allocation names a parent
//! number past the end, freeing the call's allocation would free that one
//! too, which the port never touches. No C program builds such a memory:
//! talloc sets a parent only from a live allocation, and frees an
//! allocation's children with it. `docs/research/parents-check` runs
//! mpv's talloc to check this.

use super::{Arg, Param};
use crate::equiv::lean::Def;

/// The binder and the precondition in words, for `c` with the parameters
/// `params`, where it takes a talloc parent and calls `ta_free` itself.
pub(super) fn held(c: &Def, params: &[Param<'_>]) -> Vec<(String, String)> {
    if !params.iter().any(|p| p.arg == Arg::Parent) || !c.body.contains("Talloc.ta_free ") {
        return Vec::new();
    }
    vec![(
        "(h_parents : Equiv.ParentsIn m)".to_owned(),
        "every live talloc allocation names as its parent, if it has one, a block the memory \
         holds: talloc sets a parent only from a live allocation and frees an allocation's \
         children with it"
            .to_owned(),
    )]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(body: &str) -> Def {
        Def {
            name: "M.B.f".to_owned(),
            params: Vec::new(),
            ret: "M Bool".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn param<'a>(name: &'a str, arg: Arg<'a>) -> Param<'a> {
        Param {
            name,
            lean: "Ptr",
            ir: "ptr<void>",
            rust: "",
            arg,
            backend: None,
        }
    }

    /// The part of `bstr_decode_hex` that frees its array.
    const FREES: &str = "      if ((decide (a_3 < (0 : I32))) || (decide (b_4 < (0 : I32)))) then\n        \
        Talloc.ta_free arr_1\n        return ((0 : I32) != 0)\n";

    #[test]
    fn a_function_that_frees_under_a_parent_it_takes_assumes_the_parents_are_held() {
        let params = [param("talloc_ctx", Arg::Parent), param("hex", Arg::Bstr)];
        let out = held(&def(FREES), &params);
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_parents : Equiv.ParentsIn m)")
        );
        assert!(
            out.iter()
                .all(|(_, w)| w.contains("frees an allocation's children"))
        );
        // No `ta_free`, or no parent: nothing to assume.
        assert!(held(&def("  pure true\n"), &params).is_empty());
        assert!(held(&def(FREES), &params[1..]).is_empty());
    }
}
