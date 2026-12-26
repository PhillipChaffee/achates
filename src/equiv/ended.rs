//! The NUL that `bstr_xappend` leaves after the bytes of a talloc buffer
//! (`Equiv/TaEnded.lean`), said of a callee that grows such a buffer. The
//! theorems that `achates equiv` proves do not say it, but for that of a
//! function that reads escapes ([`stated`]), whose caller hands the bytes on
//! as a C string. Its script states the theorems of its callees again with
//! the NUL ([`with_nul`]), and proves them there by their own scripts.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::equiv::calls::Summary;

/// The module of the script of a function that reads escapes into a buffer.
pub(crate) const ESCAPES: &str = "Equiv.SimUnescape";

/// The statement `text` of a theorem whose script imports `imports`: with the
/// NUL, if the script is that of a function that reads escapes.
pub(crate) fn stated(text: String, imports: &BTreeSet<String>) -> String {
    if imports.contains(ESCAPES) {
        ended(&text)
    } else {
        text
    }
}

/// The callee's theorem `h`, and those its proof states, with the fact that
/// a NUL follows the bytes of the buffer if one did before the call.
pub(crate) fn with_nul(mut h: Summary) -> Summary {
    h.statement = ended(&h.statement);
    h.tactic = ended(&h.tactic);
    h
}

/// `text` where each buffer said to be the one before the call or a new
/// one, and to fit its length, is also said to be ended as it was.
fn ended(text: &str) -> String {
    const FITS: &str = "Equiv.TaFits m' q' ";
    const FRESH: &str = ".length ∧ Equiv.TaFresh m q_";
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once(FITS) {
        out.push_str(before);
        out.push_str(FITS);
        rest = after;
        let Some((len, tail)) = after.split_once(FRESH) else {
            continue;
        };
        let Some((buf, tail)) = tail.split_once(" q'") else {
            continue;
        };
        if len.contains([' ', '(']) || buf.contains(' ') {
            continue;
        }
        let _ = write!(
            out,
            "{len}.length ∧ Equiv.TaFreshEnd m m' q_{buf} v_{buf}.val.length q' {len}.length"
        );
        rest = tail;
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
#[path = "ended_tests.rs"]
mod tests;
