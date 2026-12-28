//! That the bytes of the pointer arguments of a statement are apart: the
//! hypotheses Rust's borrow rules give for a parameter the port gives back,
//! or carries in its result, and every other pointer parameter.

use super::{
    Arg, Param, Signature, StructArg, bstrref, byref, columns, intout, printf, read_only, tabuf,
    viewpos,
};
use crate::equiv::errno;
use crate::equiv::lean::Def;

/// The number of bytes at a pointer parameter's address that its Rust
/// value stands for, as Lean text: none for a struct, whose bytes its
/// predicates name.
fn bytes_of(p: &Param<'_>) -> Option<String> {
    match p.arg {
        Arg::Buffer | Arg::Bytes => Some(format!("s_{}.length", p.name)),
        Arg::CStr => Some(format!("(s_{}.length + 1)", p.name)),
        Arg::ScalarRef(ty) => Some(byref::size(ty).to_string()),
        Arg::Cursor => Some("8".to_owned()),
        Arg::Columns => columns::bytes(p),
        _ => None,
    }
}

/// What a statement assumes of `errno`'s word, where the C side `c`
/// (with the port's root namespace) reaches it
/// ([`errno::held`]): among others that it is apart from the bytes of every
/// pointer argument, or why no predicate says so yet.
pub(super) fn errno_word(
    (c, rust): (&Def, &Def),
    sig: &Signature<'_>,
    statics: Option<&str>,
) -> Result<Vec<(String, String)>, String> {
    if !sig.errno {
        return Ok(Vec::new());
    }
    let mut regions = Vec::new();
    for p in &sig.params {
        if matches!(
            p.arg,
            Arg::Scalar(_) | Arg::Count(_) | Arg::Parent | Arg::Dropped
        ) {
            continue;
        }
        let Some(len) = bytes_of(p) else {
            return Err(format!(
                "no apartness yet for `errno` and `{}` (`{}`)",
                p.name, p.ir
            ));
        };
        regions.push((p.name.to_owned(), format!("{} {len}", p.name)));
    }
    let root = rust.name.split('.').next().unwrap_or_default();
    Ok(errno::held((c, root), statics, &regions))
}

/// That the bytes of the parameter `gp` are apart from those that what it
/// points to points to.
fn from_own(params: &[Param<'_>], gp: &Param<'_>) -> Vec<(String, String)> {
    match gp.arg {
        Arg::Struct(StructArg { own: Some(own), .. }) => {
            let a = gp.name;
            vec![(
                format!("(h_{a}_own : {own} m {a} v_{a})"),
                format!("what the members of `{a}` point to lies outside its bytes"),
            )]
        }
        Arg::Columns => columns::away(params, gp).into_iter().collect(),
        _ => Vec::new(),
    }
}

/// For each parameter given back, or carried in the port's result
/// (`carried`), and each other pointer parameter, that their bytes are
/// apart, as Rust's borrow rules make a `&mut` and any other borrow; or
/// why no predicate says so yet. A struct given back whose members point
/// to memory is also apart from what they point to: Rust keeps a member's
/// bytes in an allocation of their own.
pub(super) fn apartness(
    params: &[Param<'_>],
    back: &[usize],
    carried: Option<usize>,
) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for &g in back.iter().chain(&carried) {
        // A struct the C side does not write needs no apartness of its
        // own: each one it writes is apart from it already.
        let Some(gp) = params.get(g).filter(|p| !read_only(p)) else {
            continue;
        };
        out.extend(from_own(params, gp));
        for (k, o) in params.iter().enumerate() {
            if k == g
                || matches!(o.arg, Arg::Scalar(_) | Arg::Parent | Arg::Tree(_))
                || (back.contains(&k) && !read_only(o) && (k < g || carried == Some(g)))
            {
                continue;
            }
            let (a, b) = (gp.name, o.name);
            let fact = match (gp.arg, o.arg, bytes_of(gp), bytes_of(o)) {
                _ if let Some(f) = bstrref::apart(gp, o) => f,
                _ if let Some(f) = tabuf::apart(gp, o) => f,
                _ if let Some(f) = intout::apart(gp, o) => f,
                _ if let Some(f) = printf::apart(gp, o) => f,
                _ if let Some(f) = viewpos::apart(gp, o) => f,
                // The struct the C side reads lies, with what its members
                // point to, apart from the one it writes.
                (Arg::Struct(s), Arg::Struct(t), _, _) => {
                    format!("{} m {b} v_{b} {a} {}", t.apart, s.size)
                }
                (Arg::Struct(s), Arg::Bstr, _, _) => {
                    format!("Equiv.ViewApart ({} m {a} v_{a}) {b} s_{b}.length", s.apart)
                }
                (Arg::Struct(s), _, _, Some(len)) => format!("{} m {a} v_{a} {b} {len}", s.apart),
                (_, Arg::Struct(s), Some(len), _) => format!("{} m {b} v_{b} {a} {len}", s.apart),
                (_, _, Some(la), Some(lb)) => format!("Equiv.ApartAt {a} {la} {b} {lb}"),
                _ => {
                    return Err(format!(
                        "no apartness yet for `{a}` (`{}`), given back, and `{b}` (`{}`)",
                        gp.ir, o.ir
                    ));
                }
            };
            out.push((
                format!("(h_{a}_{b} : {fact})"),
                format!(
                    "the bytes of `{a}` and of `{b}` are apart, as Rust's borrow rules make them"
                ),
            ));
        }
    }
    Ok(out)
}
