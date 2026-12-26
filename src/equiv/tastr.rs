//! The template for a C parameter that points to the caller's pointer to a
//! C string in a talloc buffer, which the C side makes longer and may move:
//! `dst` of `json_append_str(dst, src, indent)`. The port takes the
//! string's bytes as a `Vec<u8>` and gives it back. The relation
//! (`Equiv.TaStr`, `Equiv/TaStr.lean`) is the one of a talloc buffer
//! (`tabuf`) with the 8 bytes of a pointer for the `struct bstr`, and a NUL
//! after the bytes.
//!
//! The C side reads the string up to its first NUL, so the bounds of the
//! buffer are over those bytes (`Equiv.Loop.cnt`). The result says which
//! bytes the buffer holds after the call and not that a NUL follows them:
//! no theorem of a function that appends to a talloc buffer says so.

use super::{Arg, Param};

/// The C type of such a parameter.
const IR: &str = "ptr<ptr<char:i8>>";

/// The kind of the C parameter `ir` that the port takes as `rust`, if it
/// points to a string the port takes as the vector `vec`.
pub(super) fn arg(ir: &str, rust: &str, vec: &str) -> Option<Arg<'static>> {
    (ir == IR && rust == vec).then_some(Arg::TaStr)
}

/// The bytes the string at the parameter `n` starts with.
pub(super) fn text(n: &str) -> String {
    format!("(Equiv.Loop.cnt v_{n}.val)")
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (q_{n} : Achates.Ptr) (v_{n} : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) \
             (h_{n} : Equiv.TaStr m {n} q_{n} v_{n}.val)"
        ),
        format!("v_{n}"),
        "talloc string",
        Some(format!(
            "`{n}` (`{ir}`) points to a pointer the C side may read and write, in another block than what it \
             points to, `q_{n}`, which is NULL and `v_{n}` is empty, or the start of a live talloc allocation \
             the C side may write, holding the bytes of `v_{n}` and then a NUL"
        )),
    )
}

/// The hypotheses that bound the buffer of such a parameter, as
/// `tabuf::small` has them for a `struct bstr`.
pub(super) fn small(p: &Param<'_>) -> (String, String) {
    let n = p.name;
    let bytes = text(n);
    (
        format!(
            "(h_{n}_fits : Equiv.TaFits m q_{n} {bytes}.length) (h_{n}_short : Equiv.TaRoom {bytes})"
        ),
        format!(
            "the allocation at `q_{n}` holds at most 1 MiB or twice the length of the string and one byte, \
             whichever is more, and the string is shorter than 2 MiB: the C model refuses to allocate 64 MiB \
             or more, and `resize_append` keeps the first bound"
        ),
    )
}

/// The frame of a call that gives such a parameter back.
pub(super) fn frame(p: &Param<'_>) -> String {
    format!("Equiv.TaStrGrown m m' {} q_{}", p.name, p.name)
}

/// What such a parameter, given back as `yk`, points to after the call.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> String {
    let n = p.name;
    format!(
        "∃ q', Equiv.TaStrOut m' {n} q' {yk}.val ∧ Equiv.TaFits m' q' {yk}.val.length ∧ \
         Equiv.TaFresh m q_{n} q'"
    )
}

#[cfg(test)]
mod tests {
    use super::super::tabuf;
    use super::*;

    const VEC: &str = "alloc.vec.Vec Std.U8";

    fn dst() -> Param<'static> {
        Param {
            name: "dst",
            lean: "Ptr",
            ir: IR,
            rust: VEC,
            arg: Arg::TaStr,
            backend: None,
        }
    }

    #[test]
    fn a_pointer_to_a_string_is_a_talloc_string_where_the_port_takes_a_vector() {
        assert_eq!(tabuf::arg("Ptr", IR, VEC), Some(Arg::TaStr));
        assert_eq!(tabuf::arg("Ptr", IR, "Slice Std.U8"), None);
        assert_eq!(tabuf::arg("Ptr", "ptr<char:i8>", VEC), None);
        assert_eq!(tabuf::arg("Agg", IR, VEC), None);
    }

    #[test]
    fn the_string_is_given_back_in_its_own_frame() {
        let p = dst();
        assert_eq!(tabuf::back_type(&p), Some(VEC));
        assert_eq!(tabuf::frame(&p), "Equiv.TaStrGrown m m' dst q_dst");
        assert_eq!(
            tabuf::back_text(&p, "y.2"),
            "∃ q', Equiv.TaStrOut m' dst q' y.2.val ∧ Equiv.TaFits m' q' y.2.val.length ∧ \
             Equiv.TaFresh m q_dst q'"
        );
        let (binders, call, kind, why) = tabuf::param_text(&p);
        assert!(binders.ends_with("(h_dst : Equiv.TaStr m dst q_dst v_dst.val)"));
        assert_eq!((call.as_str(), kind), ("v_dst", "talloc string"));
        assert!(why.is_some_and(|w| w.contains("then a NUL")));
    }

    #[test]
    fn the_bounds_are_over_the_bytes_before_the_first_nul() {
        let (binders, _) = tabuf::small(&dst());
        assert_eq!(
            binders,
            "(h_dst_fits : Equiv.TaFits m q_dst (Equiv.Loop.cnt v_dst.val).length) \
             (h_dst_short : Equiv.TaRoom (Equiv.Loop.cnt v_dst.val))"
        );
    }

    #[test]
    fn a_string_the_port_keeps_is_refused() {
        let params = [dst()];
        assert_eq!(tabuf::check_given_back(&params, &[0]), Ok(()));
        let why = tabuf::check_given_back(&params, &[]);
        assert!(why.is_err_and(|w| w.contains("does not give `dst`")));
    }
}
