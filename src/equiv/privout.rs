//! Values the port returns next to its status that the C side writes into
//! its backend's own record: `stream_slice.c`'s `parse_slice_range` stores
//! the two ends it parses in the `struct priv` that `stream->priv` points
//! to and returns `STREAM_OK`, where the port returns
//! `(STREAM_OK, slice_start, slice_max_end)`.
//!
//! The template states the theorem with the status alone as the result,
//! then adds the record: the pointer the struct's `void *` member holds is
//! a binder of the theorem, which takes that the record there holds zeros
//! (its file's `open2` allocates it with `talloc_zero` just before the
//! call) and is apart from the struct; the call may write the record; and
//! where the port returns the status it returns with the values, the
//! members the record's relation relates hold them, in order.

use std::fmt::Write as _;

use super::lean::Def;
use super::shape::{self, Passed, Statement, StructArgs};
use super::structs::Relation;

/// The port's function `rust` with the first part of its result cut to
/// the status that leads it, and the types of the values after the
/// status: none where that part is not a tuple of a status and values.
pub(crate) fn split(rust: &Def) -> Option<(Def, Vec<String>)> {
    let ret = rust.ret.strip_prefix("Result ")?;
    let parts = shape::components(shape::unparen(ret));
    let first = parts.first()?;
    let inner = shape::components(first);
    let (status, outs) = inner.split_first()?;
    if outs.is_empty() || *status != "Std.I32" || first == status {
        return None;
    }
    let later = parts.get(1..).unwrap_or_default();
    let kept: Vec<&str> = std::iter::once(*status)
        .chain(later.iter().copied())
        .collect();
    let mut cut = rust.clone();
    cut.ret = format!("Result ({})", kept.join(" × "));
    Some((cut, outs.iter().map(|o| (*o).to_owned()).collect()))
}

/// `st`, stated for the port's `rust` with its result cut by [`split`],
/// with the values `outs` written into the record of the backend of `c`'s
/// own file. `relations` are the selection's; `root` is the port's root
/// namespace. Or why the values are not that record's.
pub(crate) fn outputs(
    st: &mut Statement,
    (c_def, r_def): (&Def, &Def),
    outs: &[String],
    (structs, relations): (&StructArgs, &[Relation]),
    root: &str,
) -> Result<(), String> {
    let stem = stem(&c_def.name).ok_or("no file of the C function")?;
    let (p, arg, backend) = st
        .passed
        .iter()
        .filter(|(_, how)| *how == Passed::Struct)
        .find_map(|(p, _)| {
            structs.relations.values().flatten().find_map(|a| {
                let takes = st
                    .text
                    .contains(&format!("(h_{p} : {} m {p} v_{p})", a.rel));
                Some((p.clone(), a, a.backends.get(&stem).filter(|_| takes)?))
            })
        })
        .ok_or_else(|| format!("no struct argument runs on `{stem}.c`'s backend"))?;
    let def = |full: &str| {
        let short = full.rsplit('.').next().unwrap_or(full);
        relations
            .iter()
            .find_map(|r| definition(&r.text, short).map(|d| (d, r.size)))
    };
    let byte = def(&backend.pred)
        .and_then(|(d, _)| member_byte(d))
        .ok_or("no `void *` member of the backend's record")?;
    let (record, size) = backend
        .rel
        .as_deref()
        .and_then(def)
        .ok_or("the backend's state is not a record of the model")?;
    let facts = facts(record);
    let types: Vec<&str> = facts.iter().map(|(_, t)| t.as_str()).collect();
    let wanted: Vec<String> = outs.iter().map(|o| o.replace("Std.", "Achates.")).collect();
    if types != wanted {
        return Err(format!(
            "the values `{}` are not the members `{}` of the backend's record",
            outs.join(" × "),
            types.join(" × ")
        ));
    }
    let ok = success(&r_def.body).ok_or("no status the port returns with the values")?;
    let q = format!("{p}_priv");
    let fact = |mem: &str, (o, t): &(u64, String), value: &str| {
        format!("Equiv.FieldIs {mem} {q} {o} {t} {value}")
    };
    let zeros: Vec<String> = facts.iter().map(|f| fact("m", f, "⟨0⟩")).collect();
    let after: Vec<String> = facts
        .iter()
        .enumerate()
        .map(|(i, f)| fact("m'", f, &format!("⟨{}.bv⟩", part(i + 1, facts.len()))))
        .collect();
    let mut binders = String::new();
    let _ = write!(
        binders,
        " ({q} : Achates.Ptr) (h_{q} : Equiv.FieldIs m {p} {byte} Achates.Ptr {q}) \
         (h_{q}_zero : {}) (h_{q}_apart : {} m {p} v_{p} {q} {size})",
        zeros.join(" ∧ "),
        arg.apart
    );
    st.text = st
        .text
        .replacen(BINDERS_END, &format!("{binders}{BINDERS_END}"), 1);
    let frame = format!("{FRAME}({p}, {}", arg.size);
    let Some((head, tail)) = st.text.split_once(&frame) else {
        return Err("no frame that names the struct".to_owned());
    };
    st.text = format!(
        "{head}{frame}{}",
        tail.replacen(']', &format!(", ({q}, {size})]"), 1)
    );
    let claim = format!(
        "y.1.1 = (Equiv.i32 r) ∧ (y.1.1 = {root}.{ok} → {})",
        after.join(" ∧ ")
    );
    if !st.text.contains(RESULT) {
        return Err("no status in the claim".to_owned());
    }
    st.text = st.text.replacen(RESULT, &claim, 1);
    st.preconditions.push(format!(
        "`{p}`'s `void *` member at byte {byte} points to `{q}`, a record of {size} bytes \
         apart from `{p}` and what its members point to, which holds zeros: `{stem}.c`'s \
         `open2` allocates it with `talloc_zero` just before it makes the call"
    ));
    Ok(())
}

/// The frame of a statement that writes a struct, before its list.
const FRAME: &str = "Equiv.UnchangedIn m m' [";

/// The claim of the status, as the template states it.
const RESULT: &str = "y.1 = (Equiv.i32 r)";

/// Where the statement's binders end.
const BINDERS_END: &str = " :\n    Equiv.Equal";

/// The stem of the file of the C definition `name`
/// (`Stream.Stream.Stream_slice_c.parse_slice_range` gives `stream_slice`).
fn stem(name: &str) -> Option<String> {
    let file = name.rsplit('.').nth(1)?;
    Some(file.strip_suffix("_c")?.to_lowercase())
}

/// The definition `name` in the text `text`, up to the next one.
fn definition<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let at = text.find(&format!("def {name} "))?;
    let rest = &text[at..];
    let end = rest[1..].find("\ndef ").map_or(rest.len(), |e| e + 1);
    let doc = rest[..end].rfind("\n/--").unwrap_or(end);
    Some(&rest[..doc])
}

/// The byte of the `void *` member a backend's predicate reads.
fn member_byte(text: &str) -> Option<u64> {
    let (_, rest) = text.split_once("Equiv.FieldIs m p ")?;
    let (byte, rest) = rest.split_once(' ')?;
    rest.starts_with("Achates.Ptr ")
        .then(|| byte.parse().ok())?
}

/// The scalar members a record's relation relates, in order: each one's
/// byte and C type.
fn facts(text: &str) -> Vec<(u64, String)> {
    text.split("Equiv.FieldIs m p ")
        .skip(1)
        .filter_map(|f| {
            let mut words = f.split_whitespace();
            let byte = words.next()?.parse().ok()?;
            let ty = words.next()?;
            let value = words.next()?;
            (value.starts_with("⟨v.") && ty != "Achates.Ptr").then(|| (byte, ty.to_owned()))
        })
        .collect()
}

/// The `k`th of `n` values after the status in the port's result: the
/// last is the tuple's last part, each other the first of what follows.
fn part(k: usize, n: usize) -> String {
    let mut s = "y.1".to_owned();
    for _ in 0..k {
        s.push_str(".2");
    }
    if k < n {
        s.push_str(".1");
    }
    s
}

/// The status the port's body `body` returns with values that are not all
/// zero: the constant that leads such a return (`ok ((stream_h.STREAM_OK,
/// slice_start, parsed), …)`).
fn success(body: &str) -> Option<String> {
    body.split("ok ((").skip(1).find_map(|r| {
        let tuple = r.split(')').next()?;
        let mut parts = tuple.split(',').map(str::trim);
        let status = parts.next()?;
        let values: Vec<&str> = parts.collect();
        let named = status.contains('.') && !status.contains('#');
        (named && values.iter().any(|v| !v.starts_with("0#"))).then(|| status.to_owned())
    })
}

#[cfg(test)]
#[path = "privout_tests.rs"]
mod tests;
