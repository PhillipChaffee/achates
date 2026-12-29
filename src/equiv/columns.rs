//! The template for an array of pointers into the string of a [`cursor`],
//! which the C side writes: `cols` of `int parse_line(char **ptr, char
//! *cols[7])`, against the port's `[usize; 7]` of offsets into the bytes,
//! which it takes and gives back. A caller need not have filled the array,
//! so a statement asks only that the bytes are there to write
//! (`Equiv.PtrSlots`, `Equiv/Columns.lean`), for every array of the port's.

use super::{Arg, Param, cursor};

/// The module of the predicates, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Columns", "Equiv/Columns.lean");

/// What a statement of this kind assumes of the array.
pub(crate) const SLOTS: &str = "Equiv.PtrSlots ";

/// How many offsets the port's array of the type `rust` holds.
fn count(rust: &str) -> Option<u64> {
    rust.strip_prefix("Array Std.Usize ")?
        .strip_suffix("#usize")?
        .parse()
        .ok()
}

/// How many pointers the array holds, if the parameter is one.
fn entries(p: &Param<'_>) -> Option<u64> {
    (p.arg == Arg::Columns).then(|| count(p.rust)).flatten()
}

/// Whether the C parameter `ir` (Lean type `c_lean`) against the Rust
/// parameter `rust` is such an array.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (count(rust).is_some() && cursor::is_cursor(c_lean, ir)).then_some(Arg::Columns)
}

/// The Rust type such a parameter comes back as.
pub(super) fn back_type<'a>(p: &Param<'a>) -> Option<&'a str> {
    (p.arg == Arg::Columns).then_some(p.rust)
}

/// The array's length in bytes, as Lean text.
pub(super) fn bytes(p: &Param<'_>) -> Option<String> {
    entries(p).map(|n| (8 * n).to_string())
}

/// The cursor whose string the offsets are into: the only one, or none.
fn string<'a>(params: &[Param<'a>]) -> Option<&'a str> {
    let mut cursors = params.iter().filter(|p| p.arg == Arg::Cursor);
    match (cursors.next(), cursors.next()) {
        (Some(p), None) => Some(p.name),
        _ => None,
    }
}

/// Fails where the parameters given back (`back`, their indices) leave out
/// such an array, or where no one cursor's string holds what it points to.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let mut arrays = params.iter().enumerate();
    let Some((k, p)) = arrays.find(|(_, p)| p.arg == Arg::Columns) else {
        return Ok(());
    };
    if !back.contains(&k) {
        return Err(format!(
            "output through a pointer: the port does not give the offsets of `{}` (`{}`) back",
            p.name, p.ir
        ));
    }
    if string(params).is_none() {
        return Err(format!(
            "output through a pointer: which string `{}` (`{}`) points into",
            p.name, p.ir
        ));
    }
    Ok(())
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    let len = entries(p).unwrap_or_default();
    (
        format!(
            "({n} : Achates.Ptr) (x_{n} : Aeneas.Std.Array Aeneas.Std.Usize {len}#usize) \
             (h_{n} : {SLOTS}m {n} {len})"
        ),
        format!("x_{n}"),
        "columns output",
        Some(format!(
            "`{n}` (`{ir}`) points to {len} pointers the C side may write, which need not hold \
             any; the array `x_{n}` the port takes for them is any"
        )),
    )
}

/// That the array `g` shares no byte with the string its entries point
/// into, which the cursor's hypotheses name by its block and offset.
pub(super) fn away(params: &[Param<'_>], g: &Param<'_>) -> Option<(String, String)> {
    let (n, s, len) = (g.name, string(params)?, bytes(g)?);
    Some((
        format!("(h_{n}_away : Equiv.ApartAt {n} {len} (.obj b_{s} o_{s}) (s_{s}.length + 1))"),
        format!("the bytes of `{n}` are apart from the string `{s}` points into, and its NUL"),
    ))
}

/// For such a parameter given back as `yk`: the region the C side may
/// write, and what is there after the call.
pub(super) fn back_text(params: &[Param<'_>], p: &Param<'_>, yk: &str) -> (String, String) {
    let n = p.name;
    let s = string(params).unwrap_or_default();
    (
        format!("({n}, {})", bytes(p).unwrap_or_default()),
        format!("Equiv.ColumnsAre m m' {n} b_{s} o_{s} x_{n}.val {yk}.val"),
    )
}

#[cfg(test)]
#[path = "columns_tests.rs"]
mod tests;
