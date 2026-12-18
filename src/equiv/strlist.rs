//! A NULL-terminated array of C strings the C side reads (`bstr.c`'s
//! `bstr_find_in_list0 (struct bstr str, char **list, ..)`), where the
//! port takes the strings' bytes as a slice of vectors: the array holds,
//! at each place, a pointer to the bytes of that vector and a NUL, and
//! then NULL (`Equiv.StrList`, `equiv/Equiv/StrList.lean`). A list the C
//! side returns is a result of its own (`Res::StrList`).

use super::{Arg, Param};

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

#[cfg(test)]
mod tests {
    use super::*;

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
