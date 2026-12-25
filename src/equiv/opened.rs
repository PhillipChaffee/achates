//! The memory after a call that opens a struct on a backend
//! (`stream_bstr_open2`): it allocates the backend's record under the
//! struct with `talloc_zero`, points the struct's `void *` member at it and
//! keeps it, and may move another allocation under it with
//! `ta_set_parent`. `UnchangedIn`, which says that no block after the
//! caller's is live and that each block keeps its parent, is false of that.
//!
//! A theorem whose C side allocates under a struct argument it gives back,
//! in its own body or through a callee it passes the struct to as the
//! talloc parent (`stream_env.c`'s `bstrdup0(stream, …)`), or to a callee
//! that opens it in turn (`stream_bstr_open2`), states its memory after by
//! `Equiv.Opened`
//! (`Equiv/Open2.lean`): every block of the memory before is there with
//! its bytes but for the regions written, and its talloc parent is the
//! same or a block the call made; every block after them that is live is a
//! talloc allocation with no destructor, under the struct's block or under
//! another block the call made.
//!
//! Where the port's own body keeps a backend's state in the struct (it
//! builds the variant of one of the struct's backends), the theorem also
//! states that the struct then runs on that backend (`Backend_<stem>`):
//! once the call returns what the port returns next to that state, which
//! is what callers test (`STREAM_OK`).

use std::collections::{BTreeMap, BTreeSet};

use super::lean::{self, Def};
use super::shape::{BackendArg, Passed, Statement, StructArgs};

/// The module of the struct tier's steps for such a theorem, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Open2", "Equiv/Open2.lean");

/// The module `MODULE` imports for the stores of a bit-field member
/// (`s->seekable = true`), and its file: its text is in the key of each
/// theorem that imports `MODULE`.
pub(crate) const BITS: (&str, &str) = ("Equiv.Bits", "Equiv/Bits.lean");

/// The frame the template gives a function that writes a struct.
const FRAME: &str = "Equiv.UnchangedIn m m' [";

/// The frame of a function that opens a struct, before the struct's name.
pub(crate) const OPENED: &str = "Equiv.Opened m m' ";

/// The talloc calls that make an allocation under their first argument.
const ALLOCATORS: [&str; 5] = [
    "ta_alloc_size",
    "ta_zalloc_size",
    "ta_xstrdup",
    "ta_xstrndup",
    "ta_xmemdup",
];

/// What the struct tier unfolds and rewrites with for such a theorem, past
/// the definitions it reaches: a `struct bstr` argument and its apartness,
/// the reads through a bit-field store, the steps through a changed
/// parent, a member of a struct passed by value read back from its copy,
/// and the arithmetic of the offsets they leave.
const UNFOLD: [&str; 26] = [
    "Equiv.IsBstr",
    "Equiv.ViewApart",
    "Equiv.run_loadBits_wr_val_other",
    "Equiv.run_loadBits_wr_val_same",
    "Equiv.setVal_ok",
    "Equiv.setVal_error",
    "Equiv.run_add_reparent",
    "Equiv.run_load_reparent",
    "Equiv.run_loadBits_reparent",
    "Equiv.accessOk_reparent",
    "Equiv.addOk_reparent",
    "Equiv.bytesAt_reparent",
    "Equiv.wr_reparent",
    "Equiv.kill_reparent",
    "Equiv.reparentOf",
    "Equiv.parentOf",
    "Equiv.obj_bne_null",
    "Equiv.run_load_wr_agg",
    "Equiv.decode_bstr_start",
    "Equiv.decode_bstr_len",
    "Equiv.bytesAt_wr_push_new",
    "true_implies",
    "Int.reduceSub",
    "Int.reduceToNat",
    "Nat.reduceAdd",
    "Aeneas.Std.alloc.vec.Vec.length",
];

/// Whether the statement `st` is of a function that opens a struct, and
/// maybe another inside the call.
pub(crate) fn opens(st: &Statement) -> bool {
    st.text.contains(OPENED) || st.text.contains(super::inner::OPENED)
}

/// What the proof of `st`, which opens a struct, unfolds past what it
/// reaches: [`UNFOLD`], and the injectivity of each backend variant its
/// claim names, which takes the state out of it. `structs` are the struct
/// arguments; `root` is the port's root namespace.
pub(crate) fn unfold(st: &Statement, structs: &StructArgs, root: &str) -> Vec<String> {
    let variants: BTreeSet<String> = structs
        .relations
        .values()
        .flatten()
        .flat_map(|s| s.backends.values())
        .filter(|b| st.relations.contains(&b.pred))
        .map(|b| format!("{root}.{}.injEq", b.variant))
        .collect();
    UNFOLD
        .iter()
        .map(|&n| n.to_owned())
        .chain(variants)
        .collect()
}

/// `st`, the statement of `c` and the port's `rust`, with the frame of a
/// function that opens a struct argument it gives back: one it allocates
/// under, itself or through the callees of `c_defs`. Where `rust`'s own
/// body keeps a backend's state in that struct, the claim that the struct
/// then runs on it, and the backend's relations in `st.relations`; no
/// claim for a backend whose predicate takes a value of the outside world.
/// `structs` are the struct arguments; `root` is the port's root
/// namespace.
pub(crate) fn open(
    st: &mut Statement,
    (c, c_defs): (&Def, &BTreeMap<String, Def>),
    rust: &Def,
    structs: &StructArgs,
    root: &str,
) {
    if !st.text.contains(FRAME) {
        return;
    }
    let opened: Vec<&String> = st
        .back
        .iter()
        .filter_map(|&k| st.passed.get(k))
        .filter(|(n, how)| *how == Passed::Struct && allocates_under(c, n, c_defs, DEPTH))
        .map(|(n, _)| n)
        .collect();
    // One struct opened: the frame names its block.
    let [p] = opened[..] else {
        return;
    };
    let p = p.clone();
    st.text = st.text.replacen(FRAME, &format!("{OPENED}{p} ["), 1);
    let Some(rel) = structs.relations.values().flatten().find(|s| {
        st.text
            .contains(&format!("(h_{p} : {} m {p} v_{p})", s.rel))
    }) else {
        return;
    };
    // A predicate that takes a value of the outside world (`names`, `cbs`)
    // makes no claim here: the statement of an open binds none.
    let Some((b, code)) = rel
        .backends
        .values()
        .filter(|b| b.takes.is_none())
        .find_map(|b| Some((b, returned_with(&rust.body, &b.variant)?)))
    else {
        return;
    };
    let post = |pat: &str| {
        st.text
            .split_once(pat)
            .and_then(|(_, rest)| rest.split_whitespace().next())
            .map(|y| y.trim_end_matches(')').to_owned())
    };
    let result = st
        .text
        .split_once(" = (Equiv.i32 r)")
        .and_then(|(head, _)| head.rsplit(' ').next())
        .map(str::to_owned);
    let (Some(result), Some(y)) = (result, post(&format!("{} m' {p} ", rel.rel))) else {
        return;
    };
    let claim = format!(" ∧ ({result} = {root}.{code} → {} m' {p} {y}))", b.pred);
    st.text = st.text.replacen(
        ")\n      (fun fuel =>",
        &format!("{claim}\n      (fun fuel =>"),
        1,
    );
    add_relations(st, b);
}

/// The backend's predicate and its record's relation, once each.
fn add_relations(st: &mut Statement, b: &BackendArg) {
    for r in [Some(&b.pred), b.rel.as_ref()].into_iter().flatten() {
        if !st.relations.contains(r) {
            st.relations.push(r.clone());
        }
    }
}

/// How deep [`allocates_under`] follows callees.
const DEPTH: usize = 4;

/// Whether the C definition `c` makes an allocation under its parameter
/// `p`, or under its local copy (`p_v`): as a talloc call's first
/// argument, or as the argument of a callee of `defs` (to `depth` calls
/// down) whose parameter there is a talloc parent (`talloc_ctx`) or one it
/// allocates under in turn.
fn allocates_under(c: &Def, p: &str, defs: &BTreeMap<String, Def>, depth: usize) -> bool {
    let local = format!("{p}_v");
    let ours = |a: &str| a == p || a == local;
    let direct = ALLOCATORS.iter().any(|a| {
        [format!("Talloc.{a} {p} "), format!("Talloc.{a} {local} ")]
            .iter()
            .any(|call| c.body.contains(call.as_str()))
    });
    direct
        || depth > 0
            && c.body.lines().any(|line| {
                calls(defs, &c.name, line).into_iter().any(|(d, args)| {
                    d.params.iter().zip(args).any(|((q, _), a)| {
                        ours(a)
                            && (super::shape::PARENTS.contains(&q.as_str())
                                || allocates_under(d, q, defs, depth - 1))
                    })
                })
            })
}

/// The calls on the line `line` of the definition `name` to definitions of
/// `defs`, each with its arguments: the words after the callee's name, a
/// parenthesized one as one.
fn calls<'a>(
    defs: &'a BTreeMap<String, Def>,
    name: &str,
    line: &'a str,
) -> Vec<(&'a Def, Vec<&'a str>)> {
    let named = lean::named_in(defs, name, line);
    let words = words(line);
    words
        .iter()
        .enumerate()
        .filter_map(|(i, w)| {
            let d = named
                .iter()
                .find(|n| *n == w || n.ends_with(&format!(".{w}")))
                .and_then(|n| defs.get(n))?;
            Some((d, words.get(i + 1..)?.to_vec()))
        })
        .collect()
}

/// The words of `line`, split at spaces outside parentheses.
fn words(line: &str) -> Vec<&str> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0usize, None);
    for (i, ch) in line.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if ch == ' ' && depth == 0 {
            if let Some(s) = start.take() {
                out.push(&line[s..i]);
            }
        } else if start.is_none() {
            start = Some(i);
        }
    }
    out.extend(start.map(|s| &line[s..]));
    out
}

/// The constant the port's body `body` returns first next to a value it
/// builds with `variant` (`ok (stream_h.STREAM_OK, … (backend.Priv.Bstr
/// …) …)`), or that it returns after a call it hands the value to. None
/// where the variant is not built there, where two such returns differ, or
/// where the first value is not a constant's name.
fn returned_with(body: &str, variant: &str) -> Option<String> {
    let uses = [
        format!("({variant} "),
        format!("{variant} {{"),
        format!("({variant}\n"),
    ];
    let codes: BTreeSet<Option<String>> = uses
        .iter()
        .flat_map(|pat| body.match_indices(pat.as_str()))
        .map(|(at, _)| returned_after(body, at))
        .collect();
    match codes.into_iter().collect::<Vec<_>>().as_slice() {
        [code] => code.clone(),
        _ => None,
    }
}

/// The first value of the `ok (…)` that the place `at` of `body` is in, or
/// of the next one after it, where it is a constant's name.
fn returned_after(body: &str, at: usize) -> Option<String> {
    const OK: &str = "ok (";
    let within = enclosing(body.get(..at)?)
        .into_iter()
        .find_map(|open| body.get(..=open)?.ends_with(OK).then_some(open + 1));
    let from = within.or_else(|| Some(at + body.get(at..)?.find(OK)? + OK.len()))?;
    let code = body.get(from..)?.split(',').next()?.trim();
    let named = code.contains('.')
        && code
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_' || ch == '.')
        && !code.starts_with(|ch: char| ch.is_ascii_digit());
    named.then(|| code.to_owned())
}

/// The places of the parentheses that `text` leaves open, the innermost
/// first.
fn enclosing(text: &str) -> Vec<usize> {
    let mut open = Vec::new();
    for (i, ch) in text.char_indices() {
        match ch {
            '(' => open.push(i),
            ')' => {
                open.pop();
            }
            _ => {}
        }
    }
    open.reverse();
    open
}

#[cfg(test)]
#[path = "opened_tests.rs"]
mod tests;
