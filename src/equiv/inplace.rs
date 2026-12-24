//! The template for a `struct bstr` passed by value whose bytes the C side
//! writes, `bstr_lower(struct bstr str)`, against a port that takes the
//! slice as `&mut` and so gives it back: the argument itself is a copy, and
//! what the call leaves is in the bytes its `start` points to.
//!
//! The statement names that pointer (`p_<n>`, the `start` member), so that
//! the frame can name the bytes the call may write; after the call the same
//! `struct bstr` value holds the port's slice.

use super::{Arg, Param, bstr_binders};
use crate::equiv::lean::Def;

/// The Rust type of the slice.
const SLICE: &str = "Slice Std.U8";

/// The names `let <v> : <ty> ← <call>` gives the results of the calls of
/// `lines` that `call` accepts.
fn given<'a>(lines: &[&'a str], ty: &str, call: impl Fn(&str) -> bool) -> Vec<&'a str> {
    let sep = format!(" : {ty} ← ");
    lines
        .iter()
        .filter_map(|l| l.strip_prefix("let ")?.split_once(&sep))
        .filter(|(_, f)| call(f))
        .map(|(v, _)| v)
        .collect()
}

/// Whether the C function `c` stores through the `start` member of its
/// copy of the argument `n`: at the pointer it loads from the copy, moved
/// by an index of bytes.
pub(super) fn writes(c: &Def, n: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let copy = format!("Mem.load Ptr {n}_p");
    let starts = given(&lines, "Ptr", |f| f == copy);
    let places = given(&lines, "Ptr", |f| {
        starts
            .iter()
            .any(|s| f.starts_with(&format!("Ptr.add {s} 1 ")))
    });
    lines.iter().any(|l| {
        places
            .iter()
            .any(|p| l.starts_with(&format!("Mem.store {p} ")))
    })
}

/// The kind of the argument `n` of `c`, found to be `arg`: a `struct bstr`
/// whose bytes the C side writes has its own.
pub(super) fn arg<'a>(c: &Def, n: &str, arg: Arg<'a>) -> Arg<'a> {
    if arg == Arg::Bstr && writes(c, n) {
        Arg::BstrBytes
    } else {
        arg
    }
}

/// The Rust type a parameter of this kind comes back as.
pub(super) fn back_type(p: &Param<'_>) -> Option<&'static str> {
    (p.arg == Arg::BstrBytes && p.rust == SLICE).then_some(SLICE)
}

/// Fails when the parameters given back (`back`, their indices) leave out
/// one whose bytes the C side writes: a statement would lose that write.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let lost = params
        .iter()
        .enumerate()
        .find(|(k, p)| p.arg == Arg::BstrBytes && !back.contains(k));
    match lost {
        Some((_, p)) => Err(format!(
            "output through a pointer: the C side writes the bytes of `{}` (`{}`), and the port does not \
             give them back",
            p.name, p.ir
        )),
        None => Ok(()),
    }
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "{} (p_{n} : Achates.Ptr) (h_{n}_ptr : Achates.Agg.get Achates.Ptr {n} 0 = .ok p_{n})",
            bstr_binders(n, p.rust)
        ),
        format!("s_{n}"),
        "bstr",
        Some(format!(
            "`{n}` (`{ir}`) is a view of `s_{n}`: its start, `p_{n}`, is an object pointer to live memory \
             holding those bytes"
        )),
    )
}

/// The region the C side may write, and what the argument holds after the
/// call, for the port's slice `yk`.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("(p_{n}, s_{n}.length)"),
        format!("Equiv.IsBstr m' {n} {yk}"),
    )
}

#[cfg(test)]
#[path = "inplace_tests.rs"]
mod tests;
