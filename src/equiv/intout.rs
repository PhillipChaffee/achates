//! The template for a C parameter that points to an integer the C side
//! only writes, and may be NULL, where the port returns the integer after
//! its result and takes nothing for it: `lang_start` and `flags` of
//! `bstr mp_guess_lang_from_filename(bstr name, int *lang_start,
//! enum track_flags *flags)`, against the port's `(&[u8], i32, u32)`. The
//! bytes there need only be ones the C side may write (`Equiv.IntSlot`,
//! `Equiv/IntOut.lean`); after the call, a pointer that is not NULL points
//! to the port's integer (`Equiv.IntOutIs`).

use super::{Arg, Param, byref};
use crate::equiv::lean::Def;

/// The module of `Equiv.IntSlot` and `Equiv.IntOutIs`, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.IntOut", "Equiv/IntOut.lean");

/// The predicate a statement of this kind names.
pub(crate) const SLOT: &str = "Equiv.IntSlot ";

/// The integer types a C side stores through such a pointer.
const TYPES: [&str; 8] = ["U8", "U16", "U32", "U64", "I8", "I16", "I32", "I64"];

/// The type of the integer the C side of `c` stores through its parameter
/// `n`, where it does so in every call in which `n` is not NULL and before
/// it reads anything there: the first use of `n`'s local is
/// `if (n_v != Ptr.null) then` over a store through it, and nothing
/// returns before that.
fn stored(c: &Def, n: &str) -> Option<&'static str> {
    let var = format!("{n}_v");
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let copy = lines
        .iter()
        .position(|l| *l == format!("let mut {var} : Ptr := {n}"))?;
    let after = lines.get(copy + 1..)?;
    let test = after.iter().position(|l| l.contains(&var))?;
    let (before, from) = after.split_at_checked(test)?;
    let mut from = from.iter();
    if before.iter().any(|l| l.starts_with("return "))
        || from.next() != Some(&format!("if ({var} != Ptr.null) then").as_str())
    {
        return None;
    }
    let mut lets = Vec::new();
    for l in from {
        if let Some(value) = l.strip_prefix(&format!("Mem.store {var} ")) {
            return lets
                .iter()
                .find(|(t, _)| *t == value)
                .and_then(|(_, ty)| TYPES.into_iter().find(|t| t == ty));
        }
        let (t, rest) = l.strip_prefix("let ")?.split_once(" : ")?;
        lets.push((t, rest.split(' ').next()?));
    }
    None
}

/// The C parameters `params` (their names and C types) that the C side
/// only writes integers through, by their indices, with the integers'
/// types, where it has `extra` parameters more than the port: none where
/// they are not that many.
pub(super) fn outputs(
    c: &Def,
    params: &[(&str, &str)],
    extra: usize,
) -> Option<Vec<(usize, Arg<'static>)>> {
    let found: Vec<(usize, Arg<'static>)> = params
        .iter()
        .enumerate()
        .filter(|(_, (_, ir))| ir.starts_with("ptr<") && !ir.starts_with("ptr<const "))
        .filter_map(|(k, (n, _))| Some((k, Arg::IntOut(stored(c, n)?))))
        .collect();
    (extra > 0 && found.len() == extra).then_some(found)
}

/// The type of the integer the port returns for such a parameter.
const fn integer(p: &Param<'_>) -> Option<&'static str> {
    match p.arg {
        Arg::IntOut(ty) => Some(ty),
        _ => None,
    }
}

/// Whether such a parameter comes back as the Rust type `ty`.
pub(super) fn comes_back_as(p: &Param<'_>, ty: &str) -> bool {
    integer(p).is_some_and(|t| ty.strip_prefix("Std.") == Some(t))
}

/// Fails when the parameters given back (`back`, their indices) leave out
/// such an integer: a statement would lose that write.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let lost = params
        .iter()
        .enumerate()
        .find(|(k, p)| integer(p).is_some() && !back.contains(k));
    match lost {
        Some((_, p)) => Err(format!(
            "output through a pointer: the port does not return what the C side writes to `{}` \
             (`{}`)",
            p.name, p.ir
        )),
        None => Ok(()),
    }
}

/// The binders of such a parameter, of an integer of type `ty`, the Rust
/// argument it gives, the kind of its argument for the shape, and the
/// hypothesis it adds, in words.
pub(super) fn param_text(
    p: &Param<'_>,
    ty: &str,
) -> (String, String, &'static str, Option<String>) {
    let (n, ir, size) = (p.name, p.ir, byref::size(ty));
    (
        format!("({n} : Achates.Ptr) (h_{n} : {SLOT}m {n} {size})"),
        String::new(),
        "integer output",
        Some(format!(
            "`{n}` (`{ir}`) is NULL or points to {size} bytes the C side may write an integer into"
        )),
    )
}

/// The apartness of such a parameter, `g`, and another pointer parameter
/// `o`: its bytes are in another block than the bytes of a `bstr` or a C
/// string, and apart from another such integer. None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    let (a, b) = (g.name, o.name);
    let size = byref::size(integer(g)?);
    match o.arg {
        Arg::Bstr => Some(format!("Equiv.OtherView {a} {b}")),
        Arg::CStr => Some(format!("Equiv.OtherBlock {a} {b}")),
        Arg::IntOut(ty) => Some(format!("Equiv.ApartAt {a} {size} {b} {}", byref::size(ty))),
        _ => None,
    }
}

/// That such a parameter points to no static object, where the C side reads
/// them (`init` builds them). The model lets a function write through a
/// pointer to a string literal; the C side stores through this one before
/// it reads its literals, so the store could change one of them.
pub(super) fn heap(p: &Param<'_>, init: &str) -> (String, String) {
    let n = p.name;
    (
        format!("(h_{n}_heap : Equiv.NotStatic {init} {n})"),
        format!(
            "`{n}` is NULL or points to a local or an allocation, not to a variable at file \
             scope or a string literal"
        ),
    )
}

/// For such a parameter given back as `yk`: the region the C side may
/// write, and what it holds after the call.
pub(super) fn back_text(p: &Param<'_>, ty: &str, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("({n}, {})", byref::size(ty)),
        format!("Equiv.IntOutIs m' {n} Achates.{ty} ⟨{yk}.bv⟩"),
    )
}

#[cfg(test)]
#[path = "intout_tests.rs"]
mod tests;
