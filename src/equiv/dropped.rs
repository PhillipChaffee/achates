//! The template for a logger the port does not take: the C side's
//! `struct mp_log *log`, where the C side never reads it. `mp_iconv_to_utf8`
//! is the one: this build of mpv has no iconv (`HAVE_ICONV`), and what is
//! left of the function logs nothing. The theorem then holds for every
//! pointer the caller passes, and the port takes nothing for it.
//!
//! Where the C side logs through it, a line mpv prints is one the port does
//! not (`mp_charset_guess`): no statement of this kind says that the two do
//! the same.

use super::Param;
use crate::equiv::lean::Def;

/// The C type of a logger, and the name mpv gives such a parameter.
const IR: &str = "ptr<struct mp_log>";
const NAME: &str = "log";

/// How often `text` has the word `w`.
fn count(text: &str, w: &str) -> usize {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
        .filter(|t| *t == w)
        .count()
}

/// Whether the body of `c` only copies its pointer parameter `n` into its
/// local, and names neither again: the C side never reads it.
pub(super) fn copied_only(c: &Def, n: &str) -> bool {
    let copy = format!("let mut {n}_v : Ptr := {n}");
    c.body.lines().filter(|l| l.trim() == copy).count() == 1
        && count(&c.body, n) == 1
        && count(&c.body, &format!("{n}_v")) == 1
}

/// Whether the parameter `(n, ir)` of `c` is a logger the C side never
/// reads.
pub(super) fn unread(c: &Def, n: &str, ir: &str) -> bool {
    n == NAME && ir == IR && copied_only(c, n)
}

/// Fails where the C function `c` takes a logger it uses.
pub(super) fn check(c: &Def, params: &[(&str, &str)]) -> Result<(), String> {
    if params.iter().any(|(n, ir)| *n == NAME && !unread(c, n, ir)) {
        return Err("logger: the C side takes a `struct mp_log`, which the port drops".to_owned());
    }
    Ok(())
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    (
        format!("({} : Achates.Ptr)", p.name),
        String::new(),
        "unread logger",
        None,
    )
}

#[cfg(test)]
#[path = "dropped_tests.rs"]
mod tests;
