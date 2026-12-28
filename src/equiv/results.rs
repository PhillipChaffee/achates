//! The relation a statement ends with: the memory after the call, the
//! result, and each parameter the port gives back.

use std::fmt::Write as _;

use super::{
    Arg, Conv, Leaves, Param, Res, Signature, apply, bstrref, byref, columns, cursor, inplace,
    intout, printf, read_only, stolen, strlist, tabuf, taroom, truthout, viewpos,
};
use crate::equiv::{cstr_views, errno};

/// How a statement says that an allocated `struct bstr` is in a block that
/// the caller's memory did not have, and the module that defines it.
pub(crate) const FRESH: &str = "Equiv.FreshBstr ";
pub(crate) const FRESH_MODULE: (&str, &str) = ("Equiv.SimGrow", "Equiv/SimGrow.lean");

/// The projection of the part `i` of `n` parts of a right-nested tuple
/// `y`.
pub(super) fn proj(i: usize, n: usize) -> String {
    let mut s = String::from("y");
    for _ in 0..i {
        s.push_str(".2");
    }
    if i + 1 < n {
        s.push_str(".1");
    }
    s
}

/// The part of the Rust result `y` that the `j`-th parameter given back
/// comes back as.
pub(super) fn back_part(sig: &Signature<'_>, j: usize) -> String {
    let offset = usize::from(sig.leading_result);
    let n = offset + sig.back.len() + usize::from(sig.world.is_some());
    let i = offset + j;
    proj(i + usize::from(sig.world.is_some_and(|w| w <= i)), n)
}

/// The frame of a call that allocates without a talloc parent.
pub(super) const ORPHANS: &str = "Equiv.Grown m m' Achates.Ptr.null";

/// Whether the result may be a `struct bstr` the C side allocates. (A
/// `char *` result without a parent is a string literal.)
pub(super) const fn owned(result: Res<'_>) -> bool {
    matches!(result, Res::BstrOwned | Res::OptBstr(_))
}

/// Whether the C side writes an output only where it returns a view.
fn on_view(sig: &Signature<'_>) -> bool {
    sig.sometimes
        .as_ref()
        .is_some_and(|s| s.when == bstrref::When::View)
}

/// What the C side returns where it fails and leaves the reason in
/// `errno`, for a result `r` that can say so: NULL or a negative number.
fn failed(result: Res<'_>) -> Option<&'static str> {
    match result {
        Res::OptCStr => Some("r = Achates.Ptr.null"),
        Res::Scalar(Conv::Fn("Equiv.i32" | "Equiv.i64")) => Some("Achates.SInt.toInt r < 0"),
        _ => None,
    }
}

/// The relation of the result `r` (the port's `y`), if it has one, and
/// its kind in words.
fn result_rel(sig: &Signature<'_>, y: &str) -> (Option<String>, &'static str) {
    match sig.result {
        Res::Scalar(conv) => (Some(format!("{y} = {}", apply(conv, "r"))), "scalar"),
        Res::Truth => (Some(format!("r = Equiv.ofBool {y}")), "truth value"),
        // The output's relation says what the result is, too.
        Res::Bstr if on_view(sig) => (None, "bstr view or `(bstr){0}`"),
        Res::Bstr => (Some(format!("Equiv.IsBstr m' r {y}")), "bstr view"),
        Res::Unit => (None, "no"),
        Res::CStr => (Some(format!("Equiv.IsCStr m' r {y}.slice")), "C string"),
        Res::CBytes => (
            Some(format!("Equiv.IsCStr m' r {y}")),
            "C string argument or literal",
        ),
        Res::OptCStr => (
            Some(format!("Equiv.OptCStr m' r ({y}.map (·.val))")),
            "optional C string",
        ),
        Res::CTail => (
            sig.params
                .iter()
                .find(|p| p.arg == Arg::CStr)
                .map(|p| cstr_views::relation(p.name, y)),
            "pointer into a C string argument",
        ),
        Res::OptMoved(p) => (
            p.map(|p| cstr_views::moved_relation(p, y)),
            "pointer into a C string argument or NULL",
        ),
        Res::BstrOwned => (
            Some(format!("Equiv.IsBstr m' r {y}.slice")),
            "allocated bstr",
        ),
        Res::OptBstr(arg) => (
            Some(arg.map_or_else(
                || {
                    format!(
                        "Equiv.OrNull Equiv.IsNullBstr (fun r v => Equiv.IsBstr m' r v.slice) r {y}"
                    )
                },
                // Not the argument, it is in a block of its own: the caller
                // may free or move it.
                |a| {
                    format!(
                        "Equiv.OrNull (· = {a}) (fun r v => Equiv.IsBstr m' r v.slice ∧ {FRESH}m r) r {y}"
                    )
                },
            )),
            "allocated bstr or none",
        ),
        Res::Struct(s) => (
            Some(s.own.as_ref().map_or_else(
                || format!("{} m' r {y}", s.rel),
                |own| format!("{} m' r {y} ∧ {own} m' r {y}", s.rel),
            )),
            "allocated struct",
        ),
        Res::Value(s) => (Some(format!("{} r {y}", s.rel)), "struct by value"),
        // `truthout::relation` relates it, with the frame.
        Res::Carried => (None, "truth value"),
        Res::StrList => (
            Some(strlist::result_text(&format!("{y}.val"))),
            "list of C strings",
        ),
        Res::Printf => (Some(printf::relation(y)), "printf count"),
    }
}

/// What the parameter `p`, the `k`-th, is after the call, where the port
/// gives it back as `yk`, next to its result `y`: the region of it the C
/// side may write, if the frame names one, its relation to `yk`, and its
/// kind for the shape.
fn given_back(
    sig: &Signature<'_>,
    p: &Param<'_>,
    k: usize,
    (y, yk): (&str, &str),
) -> (Option<String>, String, &'static str) {
    let name = p.name;
    let written = |(region, held): (String, String), kind| (Some(region), held, kind);
    match p.arg {
        Arg::Struct(s) => {
            let held = format!("{} m' {name} {yk}", s.rel);
            if read_only(p) {
                (None, held, "read-only struct")
            } else {
                (Some(format!("({name}, {})", s.size)), held, "struct")
            }
        }
        Arg::Buffer => (
            Some(format!("({name}, s_{name}.length)")),
            format!("Equiv.Region m' {name} {yk}.val"),
            "buffer",
        ),
        Arg::ScalarRef(ty) => written(byref::back_text(p, ty, yk), "integer"),
        Arg::BstrRef | Arg::BstrOut => written(
            bstrref::back_text(p, (y, yk), sig.sometimes.as_ref(), k),
            "bstr",
        ),
        Arg::Cursor => written(cursor::back_text(p, yk), "cursor"),
        Arg::TaBstr | Arg::TaStr => (None, tabuf::back_text(p, yk), "talloc buffer"),
        Arg::BstrBytes => written(inplace::back_text(p, yk), "bstr's bytes"),
        Arg::IntOut(ty) => written(intout::back_text(p, ty, yk), "integer"),
        Arg::ViewPos => written(viewpos::back_text(&sig.params, p, yk), "position"),
        Arg::Columns => written(columns::back_text(&sig.params, p, yk), "columns"),
        _ => (
            Some(format!("({name}, s_{name}.length + 1)")),
            format!("Equiv.IsCStr m' {name} {yk}"),
            "C string",
        ),
    }
}

/// The relation of the results and the memory after, and the result's
/// kind for the shape. Each parameter given back is a region the C side
/// may write, and nothing else; afterwards it relates to the value given
/// back.
pub(super) fn text(sig: &Signature<'_>) -> (String, String) {
    let offset = usize::from(sig.leading_result);
    // The parts of the Rust tuple, the world's among them; `at` is where
    // a part of the C side's result is, past the world's.
    let n = offset + sig.back.len() + usize::from(sig.world.is_some());
    let at = |i: usize| i + usize::from(sig.world.is_some_and(|w| w <= i));
    let y = proj(at(0), n);
    let (rel, kind) = result_rel(sig, &y);
    let mut regions = Vec::new();
    let mut after = Vec::new();
    let mut backs = Vec::new();
    for (j, &k) in sig.back.iter().enumerate() {
        let Some(p) = sig.params.get(k) else { continue };
        let yk = back_part(sig, j);
        let (region, held, kind) = given_back(sig, p, k, (&y, &yk));
        let held = truthout::or_view(&sig.params, sig.carried, p, (&yk, held));
        regions.extend(region);
        after.push(held);
        backs.push(kind);
    }
    let room = taroom::of(&sig.params);
    after.extend(room.map(|(p, need)| taroom::back_text(p, need)));
    if let (true, Some(w)) = (sig.errno, sig.world) {
        regions.push(errno::region());
        after.extend(failed(sig.result).map(|f| errno::after(f, &proj(w, n))));
    }
    let parent = sig.params.iter().find(|p| p.arg == Arg::Parent);
    let buffer = sig
        .back
        .iter()
        .filter_map(|&k| sig.params.get(k))
        .find(|p| tabuf::back_type(p).is_some())
        .or_else(|| room.map(|(p, _)| p));
    // The frame of a call that also writes the regions `extra`.
    let frame = |extra: &[String]| match (buffer, parent) {
        (Some(b), _) if extra.is_empty() => tabuf::frame(b),
        (Some(b), _) => truthout::buffer_frame(b, extra),
        // The strings the world gave it stay, too.
        (None, Some(p)) if sig.leaves == Leaves::GivenStrings => format!(
            "{}m m' {} [{}]",
            errno::GROWN_WORLD,
            p.name,
            [&regions[..], extra].concat().join(", ")
        ),
        (None, Some(p))
            if sig.leaves == Leaves::Unmoved && regions.is_empty() && extra.is_empty() =>
        {
            stolen::frame(p)
        }
        (None, Some(p)) if regions.is_empty() && extra.is_empty() => {
            format!("Equiv.Grown m m' {}", p.name)
        }
        (None, Some(p)) => truthout::parent_frame(p, &[&regions[..], extra].concat()),
        // What it allocates has no parent.
        (None, None) if owned(sig.result) && regions.is_empty() && extra.is_empty() => {
            ORPHANS.to_owned()
        }
        (None, None) if regions.is_empty() && extra.is_empty() => "Equiv.Unchanged m m'".to_owned(),
        (None, None) => format!(
            "Equiv.UnchangedIn m m' [{}]",
            [&regions[..], extra].concat().join(", ")
        ),
    };
    let carried = sig.carried.and_then(|(k, c)| Some((sig.params.get(k)?, c)));
    let (frame, rel, mut kind) = match carried {
        Some((p, carry)) => {
            let (frame, rel, kind) = truthout::relation(p, carry, &y, buffer.is_some(), &frame);
            (frame, Some(rel), kind.to_owned())
        }
        // The relation of a new list says what else the memory holds.
        None if sig.result == Res::StrList && buffer.is_none() && regions.is_empty() => {
            (None, rel, format!("{kind} result"))
        }
        None => (Some(frame(&[])), rel, format!("{kind} result")),
    };
    let parts: Vec<String> = frame.into_iter().chain(rel).chain(after).collect();
    backs.dedup();
    for b in backs {
        let _ = write!(kind, ", {b} given back");
    }
    if room.is_some() {
        kind.push_str(", room made in a talloc buffer");
    }
    (parts.join(" ∧ "), kind)
}
