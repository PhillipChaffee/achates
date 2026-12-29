//! The template for a C parameter that points to a `struct bstr` the C
//! side may write. Either the port takes the slice and gives it back
//! (`s` of `bstr_eatstart(bstr *s, bstr prefix)`), or the C side only
//! writes it and the port returns the slice without taking anything for
//! it (`rest` of `bstr_splitchar(bstr str, bstr *rest, char c)`). The 16
//! bytes there hold a `bstr` whose bytes are in another block
//! (`Equiv.BstrIn`, `Equiv/BstrRef.lean`); before an output, they need
//! only be 16 bytes the C side may write (`Equiv.BstrSlot`). Or the C side
//! only reads it, through a pointer to `const`, and the port takes the
//! slice (`key` of `lang_compare(const void *key, const void *lang)`,
//! `structs::read_as`): the 16 bytes hold a `bstr` as for the first.

use super::{Arg, Param, Res};
use crate::equiv::nullbstr::null_returns;

/// The C type of such a parameter.
const IR: &str = "ptr<struct bstr>";

/// Its C type where the C side only reads it.
const READ: &str = "ptr<const struct bstr>";

/// The Rust type of the slice it stands for.
const RUST: &str = "Slice Std.U8";

/// The bytes of a `struct bstr`.
const SIZE: u32 = 16;

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to a `bstr` the port takes as a slice.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    if c_lean != "Ptr" || rust != RUST {
        return None;
    }
    match ir {
        IR => Some(Arg::BstrRef),
        READ => Some(Arg::BstrRead),
        _ => None,
    }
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

/// The result's variable `r` where `test` is a test that the result is not
/// negative, and of no more than that and the pointer `var`:
/// `if ((decide (r ≥ (0 : I32))) && (var != Ptr.null)) then`, or without
/// the pointer's part.
fn not_negative<'a>(test: &'a str, var: &str) -> Option<&'a str> {
    let both = test
        .strip_prefix("if ((decide (")
        .and_then(|t| t.strip_suffix(&format!(" ≥ (0 : I32))) && ({var} != Ptr.null)) then")));
    both.or_else(|| {
        test.strip_prefix("if (decide (")
            .and_then(|t| t.strip_suffix(" ≥ (0 : I32))) then"))
    })
}

/// In which calls the C side writes an output, where not in every one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum When {
    /// Where its result is not negative (`bstr_decode_utf8`).
    NotNegative,
    /// Where it returns a view, not `(bstr){0}` (`bstr_split_utf8`).
    View,
}

/// An output the C side does not write in every call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Sometimes {
    /// Its index among the parameters.
    pub(super) k: usize,
    pub(super) when: When,
    /// The slice the port gives back in its place in the other calls.
    kept: String,
}

/// The definition of the relation of a result and an output where the C
/// side writes the output only with a view, and its module.
pub(crate) const SPLIT: &str = "Equiv.SplitOrNull ";
pub(crate) const SPLIT_MODULE: (&str, &str) = ("Equiv.SplitOrNull", "Equiv/SplitOrNull.lean");

/// In which calls the C side makes the store at `lines[k]` into the output
/// `var` (none: in every one), or why no template says so.
fn store_paths(lines: &[&str], k: usize, var: &str) -> Result<Option<When>, &'static str> {
    let (before, line) = (
        lines.get(..k).unwrap_or_default(),
        lines.get(k).unwrap_or(&""),
    );
    let depth = line.len() - line.trim_start().len();
    let test = before
        .iter()
        .rev()
        .find(|l| !l.trim().is_empty() && l.len() - l.trim_start().len() < depth)
        .map(|t| t.trim());
    let returns = |l: &str| l.trim_start().starts_with("return ");
    if before.iter().any(|l| returns(l)) {
        // `(bstr){0}` before the store, and never after it.
        let nulls = null_returns(lines);
        let split = lines
            .iter()
            .enumerate()
            .filter(|(_, l)| returns(l))
            .all(|(i, _)| nulls.contains(&i) == (i < k));
        let always = test.is_none_or(|t| t == format!("if ({var} != Ptr.null) then"));
        return if split && always {
            Ok(Some(When::View))
        } else {
            Err(", and returns before the store on others")
        };
    }
    let mut returned = lines.iter().map(|l| l.trim()).filter(|l| returns(l));
    let result = test.and_then(|t| not_negative(t, var));
    let all_of = |r: &str| returned.all(|l| l == format!("return {r}"));
    match test {
        _ if result.is_some_and(all_of) => Ok(Some(When::NotNegative)),
        Some(t) if t == format!("if ({var} != Ptr.null) then") => Ok(None),
        Some(t) if t.starts_with("if ") || t == "else" || t.starts_with("else ") => {
            Err(", under a test of more than its result's sign")
        }
        _ => Ok(None),
    }
}

/// The outputs (indices into `params`) that the C side does not write in
/// every call, with the calls in which it does: where its result is not
/// negative (each store is under a test of the result alone, and of the
/// pointer, and every `return` returns that result, after the store:
/// `bstr_decode_utf8`), or where it returns a view (each `return` before
/// the store is of `(bstr){0}`, and none after it: `bstr_split_utf8`).
/// Fails where the C side may leave an output unwritten otherwise. The
/// statement says what the output holds after every call, or in which
/// calls it is written. The output the port carries in its result
/// (`carried`, `truthout`) is checked there.
pub(super) fn check_outputs(
    body: &str,
    params: &[Param<'_>],
    carried: Option<usize>,
) -> Result<Vec<(usize, When)>, String> {
    let lines: Vec<&str> = body.lines().collect();
    let mut out = Vec::new();
    for (j, p) in params
        .iter()
        .enumerate()
        .filter(|(j, p)| p.arg == Arg::BstrOut && carried != Some(*j))
    {
        let var = format!("{}_v", p.name);
        let stores: Vec<usize> = (0..lines.len())
            .filter(|&k| {
                let l = lines.get(k).map_or("", |l| l.trim_start());
                l.starts_with(&format!("Mem.storeAgg {var} "))
                    || l.starts_with(&format!("Mem.store {var} "))
            })
            .collect();
        let paths: Vec<Option<When>> = stores
            .iter()
            .map(|&k| store_paths(&lines, k, &var))
            .collect::<Result<_, _>>()
            .map_err(|why| {
                format!(
                    "output through a pointer: the C side writes `{}` (`{}`) only on some paths{why}",
                    p.name, p.ir
                )
            })?;
        // An output some store writes in every call is written in every
        // call, and one written in two kinds of calls in neither alone.
        if let Some(Some(when)) = paths.first()
            && paths.iter().all(|p| *p == Some(*when))
        {
            out.push((j, *when));
        } else if !paths.is_empty() && !paths.contains(&None) {
            return Err(format!(
                "output through a pointer: the C side writes `{}` (`{}`) at stores for \
                 different results",
                p.name, p.ir
            ));
        }
    }
    Ok(out)
}

/// The output that is not written in every call (`checked`, from
/// [`check_outputs`]), with the slice the port gives back in its place in
/// the other calls: the one it takes for the C side's one `bstr` argument.
/// That needs one such output, and a result that says which calls they are
/// (an `int`, or a `struct bstr`).
pub(super) fn sometimes(
    checked: &[(usize, When)],
    params: &[Param<'_>],
    result: Res<'_>,
) -> Result<Option<Sometimes>, String> {
    let [(k, when)] = *checked else {
        return match checked.len() {
            0 => Ok(None),
            _ => {
                Err("output through a pointer: more than one written only in some calls".to_owned())
            }
        };
    };
    let bstrs: Vec<&Param<'_>> = params.iter().filter(|p| p.arg == Arg::Bstr).collect();
    match (bstrs.as_slice(), when, result) {
        ([b], When::NotNegative, Res::Scalar(_)) | ([b], When::View, Res::Bstr) => {
            Ok(Some(Sometimes {
                k,
                when,
                kept: format!("s_{}", b.name),
            }))
        }
        _ => {
            let (calls, ret) = match when {
                When::NotNegative => ("where the result is not negative", "an `int`"),
                When::View => ("where the result is not `(bstr){0}`", "a `bstr`"),
            };
            Err(format!(
                "output through a pointer: `{}` is written {calls}, and the function does not \
                 take one `bstr` and return {ret}",
                params.get(k).map_or("", |p| p.name)
            ))
        }
    }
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
    let may = if p.arg == Arg::BstrRead {
        "`struct bstr`"
    } else {
        "`struct bstr` the C side may read and write"
    };
    (
        format!(
            "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.BstrIn m {n} s_{n})"
        ),
        format!("s_{n}"),
        "bstr pointer",
        Some(format!(
            "`{n}` (`{ir}`) points to a {may}, a view of `s_{n}` in another block"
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

/// For such a parameter given back as `yk`, the `k`th: the region the C
/// side may write, and what it holds after the call. Where `sometimes`
/// names it, the C side writes it only where its result `r` is not
/// negative, or is a view (the port's is `y`); in the other calls the C
/// side writes nothing, and the port gives back the slice it took for the
/// `bstr` the C side read.
pub(super) fn back_text(
    p: &Param<'_>,
    (y, yk): (&str, &str),
    sometimes: Option<&Sometimes>,
    k: usize,
) -> (String, String) {
    let n = p.name;
    let held = format!("Equiv.BstrIn m' {n} {yk}");
    let held = match sometimes.filter(|s| s.k == k) {
        None => held,
        Some(Sometimes {
            when: When::NotNegative,
            kept,
            ..
        }) => format!(
            "(0 ≤ Achates.SInt.toInt r → {held}) ∧ \
             (Achates.SInt.toInt r < 0 → Equiv.Unchanged m m' ∧ {yk} = {kept})"
        ),
        Some(Sometimes { kept, .. }) => format!("{SPLIT}m m' {n} r {y} {yk} {kept}"),
    };
    (format!("({n}, {SIZE})"), held)
}

#[cfg(test)]
#[path = "bstrref_tests.rs"]
mod tests;
