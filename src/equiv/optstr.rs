//! The template for a C string argument that may be NULL, where the port
//! takes an `Option` of the bytes before the NUL: `mp_url_escape`'s set of
//! characters to leave alone.

use super::Param;

/// Whether a C parameter that Achates gives the Lean type `c_lean` and
/// whose C type is `ir` is such a string against the port's `rust`.
pub(super) fn is(c_lean: &str, ir: &str, rust: &str) -> bool {
    c_lean == "Ptr" && super::is_char_ptr(ir) && rust == "Option (Slice Std.U8)"
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Option (Aeneas.Std.Slice Aeneas.Std.U8)) (h_{n} : Equiv.OptCStr m {n} (s_{n}.map (·.val)))"
        ),
        format!("s_{n}"),
        "optional C string",
        Some(format!(
            "`{n}` (`{ir}`) is NULL where `s_{n}` is `none`, and points to live memory holding the bytes of the slice and then a NUL where it is `some`"
        )),
    )
}
