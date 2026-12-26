//! The template for a logger the port does not take: the C side's
//! `struct mp_log *log`, where the C side never reads it. `mp_iconv_to_utf8`
//! is the one: this build of mpv has no iconv (`HAVE_ICONV`), and what is
//! left of the function logs nothing. The theorem then holds for every
//! pointer the caller passes, and the port takes nothing for it.
//!
//! Where the C side logs through it, the port takes a logger of its own and
//! the outside world, whose `mp_msg` contract relates no two loggers: the
//! theorem then holds for every pointer and every logger. A port that takes
//! none prints nothing where mpv prints a line: no statement of this kind
//! says that the two do the same.
//!
//! And the template for a talloc parent the C side never reads
//! (`mp_charset_guess`'s, for a detector this build has not): any pointer,
//! and what the function allocates, nothing, needs no parent.

use super::{Arg, Param};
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

/// The port's logger, in the crate that has one.
const RUST: &str = "msg.MpLog";

/// Whether the Rust type `rust` is the port's logger.
fn is_logger(rust: &str) -> bool {
    rust.strip_suffix(RUST)
        .is_some_and(|root| root.is_empty() || root.ends_with('.'))
}

/// The kind of a C parameter of the Lean type `c_lean` and the C type
/// `ir` against the port's `rust`, in the crate `root`, if both are
/// loggers.
pub(super) fn logger<'a>(c_lean: &str, ir: &str, rust: &str, root: &'a str) -> Option<Arg<'a>> {
    (c_lean == "Ptr" && ir == IR && is_logger(rust)).then_some(Arg::Logger(root))
}

/// Fails where the C function `c` takes a logger it uses, and none of the
/// port's parameters `rust` is one.
pub(super) fn check(
    c: &Def,
    params: &[(&str, &str)],
    rust: &[(String, String)],
) -> Result<(), String> {
    if params.iter().any(|(n, ir)| *n == NAME && !unread(c, n, ir))
        && !rust.iter().any(|(_, ty)| is_logger(ty))
    {
        return Err("logger: the C side takes a `struct mp_log`, which the port drops".to_owned());
    }
    Ok(())
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let n = p.name;
    match p.arg {
        Arg::Logger(root) => (
            format!("({n} : Achates.Ptr) (v_{n} : {root}.{RUST})"),
            format!("v_{n}"),
            "logger",
            Some(format!(
                "nothing relates the logger `{n}` to the port's `v_{n}`: the theorem holds for \
                 any pointer and any logger"
            )),
        ),
        Arg::NoParent => (
            format!("({n} : Achates.Ptr)"),
            String::new(),
            "unread talloc parent",
            None,
        ),
        _ => (
            format!("({n} : Achates.Ptr)"),
            String::new(),
            "unread logger",
            None,
        ),
    }
}

#[cfg(test)]
#[path = "dropped_tests.rs"]
mod tests;
