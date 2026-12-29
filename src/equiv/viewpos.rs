//! The template for a `const unsigned char **` through which the C side
//! may store a pointer into the bytes of its `struct bstr` argument, where
//! the port takes and returns the position as a `usize`: `cut_pos` of
//! `int term_disp_width(bstr str, int max_width, const unsigned char
//! **cut_pos)`. The C side leaves the caller's pointer alone where it cuts
//! nothing, and the port then returns the position it was given, whatever
//! that is, so the statement holds for every position and does not relate
//! it to the pointer there before the call (`Equiv.PosAfter`,
//! `Equiv/ViewPos.lean`). A `char **` the C side also reads through is a
//! [`cursor`], which takes the bytes and the position.

use super::{Arg, Param, cursor};

/// The module of the predicates, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.ViewPos", "Equiv/ViewPos.lean");

/// What a statement of this kind assumes of the pointer.
pub(crate) const SLOT: &str = "Equiv.PtrSlot ";

/// The Rust type of the position.
const POSITION: &str = "Std.Usize";

/// Whether the C parameter `ir` (Lean type `c_lean`) against the Rust
/// parameter `rust` is such a pointer: one to a `char *`, against a
/// position alone.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (rust == POSITION && cursor::is_cursor(c_lean, ir)).then_some(Arg::ViewPos)
}

/// The Rust type such a parameter comes back as: the position.
pub(super) fn back_type<'a>(p: &Param<'a>) -> Option<&'a str> {
    (p.arg == Arg::ViewPos).then_some(p.rust)
}

/// The `struct bstr` whose bytes the positions are into: the only one, or
/// none.
fn view<'a>(params: &[Param<'a>]) -> Option<&'a str> {
    let mut views = params.iter().filter(|p| p.arg == Arg::Bstr);
    match (views.next(), views.next()) {
        (Some(p), None) => Some(p.name),
        _ => None,
    }
}

/// Fails where the parameters given back (`back`, their indices) leave out
/// such a position, or where no one `bstr` argument holds the bytes it is
/// into.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    for (k, p) in params.iter().enumerate() {
        if p.arg != Arg::ViewPos {
            continue;
        }
        if !back.contains(&k) {
            return Err(format!(
                "output through a pointer: the port does not return the position the C side \
                 stores through `{}` (`{}`)",
                p.name, p.ir
            ));
        }
        if view(params).is_none() {
            return Err(format!(
                "output through a pointer: which bytes `{}` (`{}`) is a position into",
                p.name, p.ir
            ));
        }
    }
    Ok(())
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!("({n} : Achates.Ptr) (x_{n} : Aeneas.Std.Usize) (h_{n} : {SLOT}m {n})"),
        format!("x_{n}"),
        "position output",
        Some(format!(
            "`{n}` (`{ir}`) points to 8 bytes the C side may write a pointer into; the position \
             `x_{n}` the port takes for it is any number"
        )),
    )
}

/// The apartness of such a pointer `g` and the `bstr` `o`: it lies in
/// another block than the bytes. None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    (g.arg == Arg::ViewPos && o.arg == Arg::Bstr)
        .then(|| format!("Equiv.OtherView {} {}", g.name, o.name))
}

/// For such a parameter given back as `yk`: the region the C side may
/// write, and what is there after the call.
pub(super) fn back_text(params: &[Param<'_>], p: &Param<'_>, yk: &str) -> (String, String) {
    let n = p.name;
    let view = view(params).unwrap_or_default();
    (
        format!("({n}, 8)"),
        format!("Equiv.PosAfter m m' {n} {view} x_{n} {yk}"),
    )
}

#[cfg(test)]
#[path = "viewpos_tests.rs"]
mod tests;
