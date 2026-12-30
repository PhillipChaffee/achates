//! The template for a C parameter that points to a tagged tree which the
//! C side writes into a caller's talloc buffer: `src` of
//! `json_append(b, src, indent)`, where the port takes the tree by
//! reference. The tree is related to the port's in the memory without the
//! buffer (`Equiv.memWithout`, `equiv/Equiv/TreeOutside.lean`): no node, no
//! list and no string of it is in the block of the `struct bstr` or in the
//! one of its `start`, which the C side writes while it still reads the
//! tree.
//!
//! A function that takes a tree without such a buffer is another
//! template's (`sides/trees.rs`).

use super::{Arg, Param, StructArgs, tabuf, tastr};

/// The relation of a tagged tree argument, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct TreeArg {
    /// The relation's full name.
    pub(crate) rel: String,
    /// The Rust enum's full name.
    pub(crate) rust: String,
}

/// The nodes a tree may have: the library's word for the doubles the C
/// model prints as C does (`equiv/Equiv/SimWriteTree.lean`).
const PRINTED: &str = "Equiv.Json.Printed";

/// The tree the port takes as `rust` for the C pointer `ir`, if it is one.
pub(super) fn arg<'a>(ir: &str, rust: &str, structs: &'a StructArgs) -> Option<Arg<'a>> {
    let t = structs.trees.get(rust)?;
    ir.starts_with("ptr<").then_some(Arg::Tree(t))
}

/// The one talloc buffer of a function that takes a tree.
fn buffer<'p, 'a>(params: &'p [Param<'a>]) -> Option<&'p Param<'a>> {
    params.iter().find(|p| tabuf::back_type(p).is_some())
}

/// What the parameter `b` points to, in words, and the bytes the call
/// appends to.
fn buffer_text(b: &Param<'_>) -> (&'static str, String) {
    match b.arg {
        Arg::TaStr => ("pointer or of the string", tastr::text(b.name)),
        _ => (
            "`struct bstr` or of its `start`",
            format!("v_{}.val", b.name),
        ),
    }
}

/// Fails for a tree without a talloc buffer beside it, which this template
/// does not state.
pub(super) fn check(params: &[Param<'_>]) -> Result<(), String> {
    match params.iter().find(|p| matches!(p.arg, Arg::Tree(_))) {
        Some(p) if buffer(params).is_none() => Err(format!("argument `{}` ↔ `{}`", p.ir, p.rust)),
        _ => Ok(()),
    }
}

/// The binders, the port's argument, the kind and the hypothesis in words
/// of the tree `p`; where it lies is stated with the buffer ([`held`]).
pub(super) fn param_text(
    p: &Param<'_>,
    t: &TreeArg,
) -> (String, String, &'static str, Option<String>) {
    let n = p.name;
    (
        format!("({n} : Achates.Ptr) (v_{n} : {})", t.rust),
        format!("v_{n}"),
        "tagged tree",
        None,
    )
}

/// What the statement assumes of each tree: that it is the port's, outside
/// the buffer, and that the text the call appends is short. `call` is the
/// Rust call, which gives the vector back after a status.
pub(super) fn held(params: &[Param<'_>], call: &str) -> Vec<(String, String)> {
    let Some(b) = buffer(params) else {
        return Vec::new();
    };
    let ((it, bytes), b) = (buffer_text(b), b.name);
    params
        .iter()
        .filter_map(|p| match p.arg {
            Arg::Tree(t) => Some((p, t)),
            _ => None,
        })
        .flat_map(|(p, t)| {
            let n = p.name;
            [
                (
                    format!(
                        "(h_{n} : Equiv.Tree.Holds ({} {PRINTED}) (Equiv.memWithout m {b} q_{b}) \
                         {n} v_{n})",
                        t.rel
                    ),
                    format!(
                        "`{n}` (`{}`) points to the tree `v_{n}`, to some depth, as `{}` relates \
                         them, with no part of it in the block of `{b}`'s {it}, and with no `double` that is a NaN with its sign bit set: C \
                         prints `-nan` for one, and the C model's `double` has one NaN, without a \
                         sign",
                        p.ir, t.rel
                    ),
                ),
                (
                    format!(
                        "(h_{n}_small : ∀ y, {call} = .ok y → y.2.val.length < {bytes}.length + \
                         Equiv.allocBound)"
                    ),
                    format!(
                        "the text the call appends for `v_{n}` is shorter than 1 MiB: the C model \
                         refuses to allocate 64 MiB or more"
                    ),
                ),
            ]
        })
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn param<'a>(name: &'a str, ir: &'a str, rust: &'a str, arg: Arg<'a>) -> Param<'a> {
        Param {
            name,
            lean: "Ptr",
            ir,
            rust,
            arg,
            backend: None,
        }
    }

    fn node() -> TreeArg {
        TreeArg {
            rel: "Equiv.Gen.Rel_n".to_owned(),
            rust: "r.Node".to_owned(),
        }
    }

    #[test]
    fn a_tree_is_related_outside_the_buffer_the_call_grows() {
        let t = node();
        let b = param("b", "ptr<struct bstr>", "alloc.vec.Vec Std.U8", Arg::TaBstr);
        let src = param("src", "ptr<struct n>", "Node", Arg::Tree(&t));
        let params = [b, src];
        assert!(check(&params).is_ok());
        let held = held(&params, "(f v_b v_src)");
        let [(tree, words), (small, _)] = held.as_slice() else {
            panic!("two hypotheses of the tree: {held:?}");
        };
        assert_eq!(
            tree,
            "(h_src : Equiv.Tree.Holds (Equiv.Gen.Rel_n Equiv.Json.Printed) \
             (Equiv.memWithout m b q_b) src v_src)"
        );
        assert!(words.contains("NaN with its sign bit set"));
        assert_eq!(
            small,
            "(h_src_small : ∀ y, (f v_b v_src) = .ok y → y.2.val.length < v_b.val.length + \
             Equiv.allocBound)"
        );
    }

    #[test]
    fn a_tree_without_a_buffer_is_another_template_s() {
        let t = node();
        let src = param("src", "ptr<struct n>", "Node", Arg::Tree(&t));
        assert_eq!(
            check(&[src]),
            Err("argument `ptr<struct n>` ↔ `Node`".to_owned())
        );
    }

    #[test]
    fn a_type_that_is_no_tree_is_no_tree_argument() {
        let mut structs = StructArgs::new();
        structs.trees.insert("Node".to_owned(), node());
        assert!(arg("ptr<struct n>", "Node", &structs).is_some());
        assert_eq!(arg("ptr<struct n>", "Other", &structs), None);
        assert_eq!(arg("int:i32", "Node", &structs), None);
    }
}
