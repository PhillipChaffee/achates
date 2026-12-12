//! The template for a C parameter that points to a `struct bstr` the C
//! side may write. Either the port takes the slice and gives it back
//! (`s` of `bstr_eatstart(bstr *s, bstr prefix)`), or the C side only
//! writes it and the port returns the slice without taking anything for
//! it (`rest` of `bstr_splitchar(bstr str, bstr *rest, char c)`). The 16
//! bytes there hold a `bstr` whose bytes are in another block
//! (`Equiv.BstrIn`, `Equiv/BstrRef.lean`); before an output, they need
//! only be 16 bytes the C side may write (`Equiv.BstrSlot`).

use super::{Arg, Param};

/// The C type of such a parameter.
const IR: &str = "ptr<struct bstr>";

/// The Rust type of the slice it stands for.
const RUST: &str = "Slice Std.U8";

/// The bytes of a `struct bstr`.
const SIZE: u32 = 16;

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to a `bstr` the port takes as a slice.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (c_lean == "Ptr" && ir == IR && rust == RUST).then_some(Arg::BstrRef)
}

/// The C parameters, by their indices in `irs` (their C types), that the
/// C side only writes, where it has `extra` parameters more than the
/// port: its `struct bstr *` parameters, if it has that many; none where
/// `extra` is 0.
pub(super) fn outputs(irs: &[&str], extra: usize) -> Option<Vec<usize>> {
    let found: Vec<usize> = irs
        .iter()
        .enumerate()
        .filter(|(_, ir)| **ir == IR)
        .map(|(k, _)| k)
        .collect();
    match extra {
        0 => Some(Vec::new()),
        n => (found.len() == n).then_some(found),
    }
}

/// Fails where the C side may leave an output unwritten: a store into it
/// under a test of more than the pointer, or a `return` before the first
/// store. The statement says what the output holds after every call.
pub(super) fn check_outputs(body: &str, params: &[Param<'_>]) -> Result<(), String> {
    for p in params.iter().filter(|p| p.arg == Arg::BstrOut) {
        let var = format!("{}_v", p.name);
        let lines: Vec<&str> = body.lines().collect();
        let stores = lines.iter().enumerate().filter(|(_, l)| {
            let l = l.trim_start();
            l.starts_with(&format!("Mem.storeAgg {var} "))
                || l.starts_with(&format!("Mem.store {var} "))
        });
        for (k, line) in stores {
            let before = lines.get(..k).unwrap_or_default();
            let depth = line.len() - line.trim_start().len();
            let test = before
                .iter()
                .rev()
                .find(|l| !l.trim().is_empty() && l.len() - l.trim_start().len() < depth);
            let guarded = test.is_some_and(|t| {
                let t = t.trim();
                t.starts_with("if ") || t == "else" || t.starts_with("else ")
            });
            let null_test = format!("if ({var} != Ptr.null) then");
            let only_null = test.is_some_and(|t| t.trim() == null_test);
            let returned = before
                .iter()
                .any(|l| l.trim_start().starts_with("return "));
            if (guarded && !only_null) || returned {
                return Err(format!(
                    "output through a pointer: the C side writes `{}` (`{}`) only on some paths",
                    p.name, p.ir
                ));
            }
        }
    }
    Ok(())
}

/// The Rust type a parameter of this kind comes back as: the slice.
pub(super) fn back_type(p: &Param<'_>) -> Option<&'static str> {
    matches!(p.arg, Arg::BstrRef | Arg::BstrOut).then_some(RUST)
}

/// Fails when the parameters given back (`back`, their indices) leave out
/// a `bstr` the C side may write: a statement would lose that write.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let lost = params
        .iter()
        .enumerate()
        .find(|(k, p)| back_type(p).is_some() && !back.contains(k));
    match lost {
        Some((_, p)) => Err(format!(
            "output through a pointer: the port does not give `{}` (`{}`) back",
            p.name, p.ir
        )),
        None => Ok(()),
    }
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    if p.arg == Arg::BstrOut {
        return (
            format!("({n} : Achates.Ptr) (h_{n} : Equiv.BstrSlot m {n})"),
            String::new(),
            "bstr output",
            Some(format!(
                "`{n}` (`{ir}`) points to 16 bytes the C side may write a `struct bstr` into"
            )),
        );
    }
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.BstrIn m {n} s_{n})"
        ),
        format!("s_{n}"),
        "bstr pointer",
        Some(format!(
            "`{n}` (`{ir}`) points to a `struct bstr` the C side may read and write, a view of `s_{n}` in another block"
        )),
    )
}

/// The apartness of a parameter given back, `g`, that points to a `bstr`,
/// and another pointer parameter `o`: its 16 bytes are in another block
/// than the bytes of a `bstr` or a C string, and apart from the 16 bytes
/// of another such parameter. None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    let (a, b) = (g.name, o.name);
    back_type(g)?;
    match o.arg {
        Arg::Bstr => Some(format!("Equiv.OtherView {a} {b}")),
        Arg::CStr => Some(format!("Equiv.OtherBlock {a} {b}")),
        Arg::BstrRef | Arg::BstrOut => Some(format!("Equiv.ApartAt {a} {SIZE} {b} {SIZE}")),
        _ => None,
    }
}

/// For such a parameter given back as `yk`: the region the C side may
/// write, and what it holds after the call.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> (String, String) {
    let n = p.name;
    (format!("({n}, {SIZE})"), format!("Equiv.BstrIn m' {n} {yk}"))
}

#[cfg(test)]
#[path = "bstrref_tests.rs"]
mod tests;
