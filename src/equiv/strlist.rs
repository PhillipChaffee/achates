//! A NULL-terminated array of C strings the C side reads (`bstr.c`'s
//! `bstr_find_in_list0 (struct bstr str, char **list, ..)`), where the
//! port takes the strings' bytes as a slice of vectors: the array holds,
//! at each place, a pointer to the bytes of that vector and a NUL, and
//! then NULL (`Equiv.StrList`, `equiv/Equiv/StrList.lean`). A list the C
//! side returns is a result of its own (`Res::StrList`): a new array that
//! holds the names of the port's vector, and nothing else new that lives
//! (`Equiv.NewNames`). The relation bounds how many names there are, for a
//! caller that appends them to its own array: the model has no array of
//! 2^26 bytes, so a loop that appends without a bound is not equal.

use std::collections::{BTreeMap, BTreeSet};

use super::{Arg, Param, Statement};
use crate::equiv::calls;
use crate::equiv::lean::Def;

/// The C type of a NULL-terminated array of C strings.
pub(super) const IR: &str = "ptr<ptr<char:i8>>";

/// The port's type for the strings of a list it reads.
const RUST: &str = "Slice (alloc.vec.Vec Std.U8)";

/// A list of C strings the C side reads, where the port takes their bytes.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (c_lean == "Ptr" && ir == IR && rust == RUST).then_some(Arg::StrList)
}

/// The binders, the port's argument, the kind and the hypothesis in words
/// of the list `p`.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice (Aeneas.Std.alloc.vec.Vec \
             Aeneas.Std.U8)) (h_{n} : Equiv.StrList m {n} s_{n}.val)"
        ),
        format!("s_{n}"),
        "list of C strings",
        Some(format!(
            "`{n}` (`{ir}`) points to an array that holds, for each vector of `s_{n}` in \
             order, a pointer to live memory holding its bytes and then a NUL, and then NULL"
        )),
    )
}

/// The relation of a new list the C side returns.
pub(crate) const NEW: &str = "Equiv.NewNames ";

/// The world gives a list of fewer than two to this many names
/// (`Equiv.Host.strList`).
const GIVEN: u32 = 12;

/// The C type of a function that returns a list, or any other pointer.
const POINTER: &str = "M Ptr";

/// How the C side matches on a function pointer.
const THROUGH: &str = "| Ptr.fn \"";

/// The relation of the new list `r` the C side returns to the port's names
/// `y`, bounded as if the world gave it ([`counted`]).
pub(super) fn result_text(y: &str) -> String {
    format!("{NEW}{GIVEN} m m' r {y}")
}

/// `st`, the statement of `c`, with the bound of its result's names, if
/// that is a list, taken from the lists `c` builds it of.
pub(crate) fn counted(st: &mut Statement, c: &Def, c_defs: &BTreeMap<String, Def>) {
    let k = width(c, c_defs, &mut BTreeSet::new());
    st.text = st
        .text
        .replacen(&format!("{NEW}{GIVEN} "), &format!("{NEW}{k} "), 1);
}

/// The exponent of a bound of the names `c` returns: four times the names
/// of the longest list of a function it calls, or sixteen times where it
/// calls the function through a pointer, which a static table gives it
/// for each of a few rows. It says which theorem is tried; the proof
/// shows that it holds. `seen` are the functions that lead to `c`: one
/// among them calls itself.
fn width(c: &Def, c_defs: &BTreeMap<String, Def>, seen: &mut BTreeSet<String>) -> u32 {
    if !seen.insert(c.name.clone()) {
        return GIVEN;
    }
    let mut widest = |names: Vec<String>, more: u32| {
        names
            .iter()
            .filter_map(|n| c_defs.get(n))
            .filter(|d| d.ret == POINTER)
            .map(|d| width(d, c_defs, seen) + more)
            .max()
    };
    let named = widest(calls::callees(c, c_defs), 2);
    let pointed = widest(through(c), 4);
    let given = c.body.contains(" ← Ext.").then_some(GIVEN + 2);
    seen.remove(&c.name);
    named.max(pointed).max(given).unwrap_or(GIVEN)
}

/// The functions `c` may call through a pointer, by their full names, in
/// the order of the arms that match on it.
pub(crate) fn through(c: &Def) -> Vec<String> {
    let root = c.name.split('.').next().unwrap_or_default();
    c.body
        .lines()
        .filter_map(|l| l.trim().strip_prefix(THROUGH)?.split('"').next())
        .map(|n| format!("{root}.{n}"))
        .collect()
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(name: &str, body: &str) -> (String, Def) {
        let text = format!("def {name} (fuel : Nat) : M Ptr := do\n{body}\n");
        let d = crate::equiv::lean::parse(&text).remove(0);
        (name.to_owned(), d)
    }

    #[test]
    fn a_list_built_of_others_is_bounded_by_theirs() {
        let defs: BTreeMap<String, Def> = [
            def("C.safe", "  let t1 : Ptr ← Ext.protocols.call"),
            def("C.other", "  let t1 : Ptr ← safe fuel"),
            def(
                "C.all",
                "  let t2 : Ptr ← (match t1 with\n    | Ptr.fn \"safe\" => Ext.C_safe.call\n    \
                 | Ptr.fn \"other\" => Ext.C_other.call\n    | _ => ub \"\")",
            ),
            def("C.itself", "  let t1 : Ptr ← itself fuel"),
        ]
        .into();
        let of = |n: &str| width(&defs[n], &defs, &mut BTreeSet::new());
        assert_eq!(through(&defs["C.all"]), ["C.safe", "C.other"]);
        assert_eq!(
            [of("C.safe"), of("C.other"), of("C.all"), of("C.itself")],
            [14, 16, 20, 12]
        );
    }

    #[test]
    fn a_list_of_c_strings_the_port_takes_as_a_slice_is_a_str_list() {
        assert_eq!(arg("Ptr", IR, RUST), Some(Arg::StrList));
        // A string the C side appends to, or a cursor, is not.
        assert_eq!(arg("Ptr", IR, "alloc.vec.Vec Std.U8"), None);
        assert_eq!(arg("Ptr", "ptr<char:i8>", RUST), None);
        let p = Param {
            name: "list",
            lean: "Ptr",
            ir: IR,
            rust: RUST,
            arg: Arg::StrList,
            backend: None,
        };
        let (binders, r_arg, kind, why) = param_text(&p);
        assert!(binders.contains("(h_list : Equiv.StrList m list s_list.val)"));
        assert_eq!((r_arg.as_str(), kind), ("s_list", "list of C strings"));
        assert!(why.is_some_and(|w| w.contains("and then NULL")));
    }
}
